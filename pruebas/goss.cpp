// Integer test for Goss's bound at odd k. No external libraries or input data.
// g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/goss-check
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using Small = std::int32_t;
using Row = std::vector<I>;
using Matrix = std::vector<Row>;
constexpr int max_k = 201;
constexpr I limit = (I(1)<<62)-1;
constexpr I radix = I(1)<<31;

static void require(bool test, const char* message) {
    if (!test) throw std::runtime_error(message);
}

struct Form {
    int k, n;
    I regular = 2, last, multiplier = 1;
    Row diagonal;
    explicit Form(int size) : k(size), n(size*size), last(size-3), diagonal(n) {
        int cap = k-1, bonus = k, shift = 0;
        // For each of these four sizes we use a separate small test.
        if (k==3) { cap=5; bonus=3; last=2; }
        if (k==5) { cap=10; bonus=3; last=2; }
        if (k==7) { cap=18; bonus=13; shift=1; last=4; }
        if (k==9) { cap=10; bonus=7; shift=1; last=4; }
        I cost = 0;
        for (int i=0; i<n; ++i) {
            diagonal[i] = std::min({i+1+shift, n-i+shift, cap});
            if (i%((k+1)/2)==0) diagonal[i]+=bonus;
            cost+=diagonal[i];
        }
        I budget=last;
        for (int d=1; d<=k; ++d) budget+=2*(n-(k-1)*d);
        if (k<11) {
            regular*=cost;
            last*=cost;
            multiplier=budget;
        } else {
            require(cost==budget+1, "incorrect diagonal mass");
        }
        require(regular>0 && last>0, "nonpositive progression weight");
    }

    // Row x of the form, from column x to the right, with positions from 0.
    void row(int x, Row& a) const {
        std::fill(a.begin()+x, a.end(), 0);
        for (int d=1; d<=k; ++d) {
            const int left=x/d, right=(n-1-x)/d;
            const int lo=std::max(0,k-1-right);
            for (int r=0; r<=std::min(k-1,right); ++r) {
                int hi=std::min(left,k-1-r);
                if (hi>=lo) a[x+r*d]+=regular*(hi-lo+1);
            }
        }
        if (x%(k+1)==0)
            for (int y=x; y<n; y+=k+1) a[y]+=last;
        a[x]-=multiplier*diagonal[x];
    }

    // Reflection splits the test into two matrices with about n/2 rows.
    // The upper triangle stores entry (i,j) at b[i][j-i].
    Matrix block(bool plus) const {
        const int center=n/2, m=center+int(plus);
        Matrix b(m);
        Row a(n);
        for (int i=0; i<m; ++i) {
            b[i].resize(m-i);
            row(i,a);
            for (int j=i; j<center; ++j)
                b[i][j-i]=a[j]+(plus?a[n-1-j]:-a[n-1-j]);
            if (plus) b[i][center-i]=2*a[center];
        }
        return b;
    }
};

static I isqrt(I x) {
    require(x>0 && x<=limit, "square root out of range");
    I l=0,h=radix;
    while (l+1<h) {
        I t=(l+h)/2;
        if (t*t<=x) l=t;
        else h=t;
    }
    return l;
}

// Subtract v*v^t on the part [i,stop) of row i. Each row accumulates
// squares at most limit. Cauchy-Schwarz bounds the sum of products by
// the same limit. The initial entry was in [-limit,limit] as well.
static void subtract(I* a, const Small* v, int i, int stop) {
    const I u=v[i];
    for (int j=i; j<stop; ++j) a[j-i]-=u*v[j];
}

static I certify(Matrix b) {
    const int m=static_cast<int>(b.size());
    I largest=0;
    for (int i=0; i<m; ++i) {
        require(b[i][0]>0, "bad diagonal");
        for (int j=i; j<m; ++j) largest=std::max(largest,std::abs(b[i][j-i]));
    }
    const I scale=limit/largest;
    require(scale>0,"rescaling failed");
    Row budget(m);
    for (int i=0; i<m; ++i) {
        for (int j=i; j<m; ++j) b[i][j-i]*=scale;
        budget[i]=b[i][0];
    }
    // Leave more on each diagonal than the total error in that row.
    const I reserve=(m-1)*(radix/2)+1;
    constexpr int width=64;
    std::vector<std::vector<Small>> panel(width,std::vector<Small>(m));
    I smallest=limit;
    for (int l=0; l<m; l+=width) {
        const int end=std::min(l+width,m);
        for (int t=l; t<end; ++t) {
            auto& v=panel[t-l];
            require(budget[t]==b[t][0] && b[t][0]>reserve, "inconclusive pivot");
            const I p=isqrt(b[t][0]-reserve);
            smallest=std::min(smallest,p);
            v[t]=static_cast<Small>(p);
            for (int i=t+1; i<m; ++i) {
                const I x=b[t][i-t], r=x%p;
                const I y=x/p+(2*r>p)-(2*r< -p);
                require(-radix<y && y<radix, "factor out of range");
                require(y*y<budget[i], "inconclusive column");
                budget[i]-=y*y;
                v[i]=static_cast<Small>(y);
            }
            for (int i=t+1; i<end; ++i)
                subtract(b[i].data(),v.data(),i,m);
        }
        // Reuse the same factor entries in consecutive rows.
        for (int i=end; i<m; i+=4) {
            const int cut=std::min(i+4,m);
            for (int t=l; t<end; ++t) {
                const Small* v=panel[t-l].data();
                for (int r=i; r<cut; ++r) subtract(b[r].data(),v,r,cut);
                if (cut==m) continue;
                I* p0=b[i].data();
                I* p1=b[i+1].data();
                I* p2=b[i+2].data();
                I* p3=b[i+3].data();
                const I x0=v[i];
                const I x1=v[i+1];
                const I x2=v[i+2];
                const I x3=v[i+3];
                for (int j=cut; j<m; ++j) {
                    p0[j-i]-=x0*v[j];
                    p1[j-i-1]-=x1*v[j];
                    p2[j-i-2]-=x2*v[j];
                    p3[j-i-3]-=x3*v[j];
                }
            }
        }
    }
    return smallest;
}

static int number(const char* x) {
    int value=0;
    const auto end=x+std::char_traits<char>::length(x);
    auto r=std::from_chars(x,end,value);
    require(r.ec==std::errc{} && r.ptr==end && 3<=value && value<=max_k && value%2==1,
            "expected odd endpoint from 3 to 201");
    return value;
}

int main(int argc, char** argv) {
    try {
        require(argc<=3,"usage: goss-check [first-odd [last-odd]]");
        const int first=argc>=2?number(argv[1]):3;
        const int last=argc>=3?number(argv[2]):(argc==2?first:31);
        require(first<=last,"empty range");
        for (int k=first; k<=last; k+=2) {
            const Form form(k);
            const I p=certify(form.block(true)), m=certify(form.block(false));
            std::cout << k << ' ' << p << ' ' << m << std::endl;
        }
    } catch (const std::exception& e) {
        std::cerr << "NOT VERIFIED: " << e.what() << '\n';
        return 1;
    }
    return 0;
}
