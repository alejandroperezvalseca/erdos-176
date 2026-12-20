// Integer test for Goss's bound at odd k. No external libraries or input data.
// g++ -O3 -march=native -std=c++17 pruebas/goss.cpp -o tmp/goss-check
#include "goss_form.hpp"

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
