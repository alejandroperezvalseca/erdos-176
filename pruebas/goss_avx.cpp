// Certified accelerated test. See notes/goss.md for the integer error allowance.
// g++ -O3 -mavx2 -fopenmp -std=c++17 pruebas/goss_avx.cpp -o tmp/check-avx
#include "goss_form.hpp"
#include <immintrin.h>
#include <array>
#include <memory>
#include <omp.h>

#if !defined(__AVX2__)
#error Build for AVX2
#endif

constexpr int B=144;
static_assert(B%24==0);
template<class T> struct alignas(64) Tile { T x[B][B]; };
using Factors = Tile<Small>;
using Work = Tile<I>;
using Pack = std::array<I,B*B>;

// The left panel is packed by columns in groups of six. The right
// panel is packed in groups of eight. Each update uses one integer multiply and subtraction.
static void pack_left(const Factors& src, Pack& dst) {
    for (int i=0; i<B; i+=6)
        for (int t=0; t<B; ++t)
            for (int u=0; u<6; ++u)
                dst[i*B+t*6+u]=src.x[t][i+u];
}
static void pack_right(const Factors& src, Pack& dst) {
    for (int j=0; j<B; j+=8)
        for (int t=0; t<B; ++t)
            for (int u=0; u<8; ++u)
                dst[j*B+t*8+u]=src.x[t][j+u];
}

static inline void update(Work& w, int i, int j, int length, const Pack& a, const Pack& b) {
    __m256i c[6][2];
    for (int r=0; r<6; ++r) {
        c[r][0]=_mm256_load_si256((const __m256i*)(w.x[i+r]+j));
        c[r][1]=_mm256_load_si256((const __m256i*)(w.x[i+r]+j+4));
    }
    const I* x=a.data()+i*B;
    const I* y=b.data()+j*B;
    for (int t=0; t<length; ++t) {
        const __m256i v0=_mm256_loadu_si256((const __m256i*)(y+8*t));
        const __m256i v1=_mm256_loadu_si256((const __m256i*)(y+8*t+4));
        for (int r=0; r<6; ++r) {
            const __m256i u=_mm256_set1_epi64x(x[6*t+r]);
            c[r][0]=_mm256_sub_epi64(c[r][0],_mm256_mul_epi32(u,v0));
            c[r][1]=_mm256_sub_epi64(c[r][1],_mm256_mul_epi32(u,v1));
        }
    }
    for (int r=0; r<6; ++r) {
        _mm256_store_si256((__m256i*)(w.x[i+r]+j),c[r][0]);
        _mm256_store_si256((__m256i*)(w.x[i+r]+j+4),c[r][1]);
    }
}

static void subtract_tile(Work& w, const Pack& a, const Factors& src) {
    Pack b;
    pack_right(src,b);
    for (int j=0; j<B; j+=8)
        for (int i=0; i<B; i+=6) update(w,i,j,B,a,b);
}

// Use the same signed rounding and exact square budgets as the scalar check.
static Small entry(I a, I p, I& remaining) {
    const I r=a%p, y=a/p+(2*r>p)-(2*r< -p);
    require(-radix<y && y<radix, "factor out of range");
    require(y*y<remaining, "inconclusive column");
    remaining-=y*y;
    return static_cast<Small>(y);
}

// Complete the pivot tile in order using the exact diagonal budgets.
static I solve_diag(Work& w, Factors& out, int size, I* budget, I reserve) {
    I smallest=limit;
    for (int t=0; t<size; ++t) {
        require(budget[t]>reserve, "inconclusive pivot");
        const I p=isqrt(budget[t]-reserve);
        smallest=std::min(smallest,p);
        out.x[t][t]=static_cast<Small>(p);
        for (int j=t+1; j<size; ++j)
            out.x[t][j]=entry(w.x[t][j],p,budget[j]);
        for (int i=t+1; i<size; ++i)
            for (int j=i+1; j<size; ++j)
                w.x[i][j]-=I(out.x[t][i])*I(out.x[t][j]);
    }
    return smallest;
}

// The diagonal tile precedes every tile to its right. Within a group of
// six rows we finish each row before using it in any subsequent row.
static void solve_right(Work& w, const Factors& diag, const Pack& left, Factors& out,
                        int width, I* budget) {
    Pack right{};
    for (int i=0; i<B; i+=6) {
        for (int j=0; j<B; j+=8) update(w,i,j,i,left,right);
        for (int t=i; t<i+6; ++t) {
            for (int j=0; j<width; ++j) {
                I x=w.x[t][j];
                for (int r=i; r<t; ++r)
                    x-=I(diag.x[r][t])*I(out.x[r][j]);
                const Small v=entry(x,diag.x[t][t],budget[j]);
                out.x[t][j]=v;
                right[(j/8)*8*B+t*8+j%8]=v;
            }
        }
    }
}

static I reserve_for(int m) {
    return (m-1)*(radix/2)+1;
}

static I certify(const Form& form, bool plus) {
    const int n=form.n, center=n/2, m=center+int(plus);
    const int blocks=(m+B-1)/B;
    const I reserve=reserve_for(m);
    I largest=0;
    Row budget(m),row(n);
    for (int i=0; i<m; ++i) {
        // Only two entries are needed to initialize each diagonal budget.
        auto coefficient = [&](int j) {
            I v=0;
            for (int d=1; d<=form.k; ++d) {
                if ((j-i)%d) continue;
                int lo=std::max(0,form.k-1-(n-1-i)/d);
                int hi=std::min(i/d,form.k-1-(j-i)/d);
                if (lo<=hi) v+=form.regular*(hi-lo+1);
            }
            if (i%(form.k+1)==0 && j%(form.k+1)==0) v+=form.last;
            if (i==j) v-=form.multiplier*form.diagonal[i];
            return v;
        };
        I v=coefficient(i)+(plus?1:-1)*coefficient(n-1-i);
        require(v>0,"invalid diagonal");
        largest=std::max(largest,v);
        budget[i]=v;
    }
    const I scale=limit/largest;
    require(scale>0,"invalid scale");
    for (I& x:budget) x*=scale;
    const Row diagonal=budget;
    std::vector<std::unique_ptr<Factors>> tiles(blocks*(blocks+1)/2);
    auto at = [&](int u,int v)->Factors& { return *tiles[v*(v+1)/2+u]; };
    I smallest=limit;
    for (int h=0; h<blocks; ++h) {
        const int start=h*B, count=std::min(B,m-start);
        std::vector<Work> workspace(blocks-h);
        auto work = [&](int v)->Work& { return workspace[v-h]; };
        for (int v=h; v<blocks; ++v) tiles[v*(v+1)/2+h]=std::make_unique<Factors>();
        for (int i=start; i<start+count; ++i) {
            form.row(i,row);
            for (int j=i; j<m; ++j) {
                I x=row[j]+(plus?row[n-1-j]:-row[n-1-j]);
                require(-largest<=x && x<=largest,"invalid coefficient");
                if (j==i) require(x*scale==diagonal[i],"diagonal mismatch");
                work(j/B).x[i%B][j%B]=x*scale;
            }
        }
        std::vector<Pack> left(h+1);
        for (int u=0; u<h; ++u) pack_left(at(u,h),left[u]);
        auto reduce_tile = [&](int v) {
            for (int u=0; u<h; ++u) subtract_tile(work(v),left[u],at(u,v));
        };
        reduce_tile(h);
        smallest=std::min(smallest,solve_diag(work(h),at(h,h),count,budget.data()+start,reserve));
        if (h+1==blocks) break;
        pack_left(at(h,h),left[h]);
        int failed=0;
        #pragma omp parallel for schedule(static) reduction(|:failed)
        for (int v=h+1; v<blocks; ++v) {
            try {
                reduce_tile(v);
                solve_right(work(v),at(h,h),left[h],at(h,v),std::min(B,m-v*B),budget.data()+v*B);
            } catch (const std::exception&) {
                failed=1;
            }
        }
        require(!failed,"inconclusive trailing tile");
    }
#ifdef GOSS_AUDIT
    // Slow cross-check. Rebuild the whole block and subtract the actual
    // integer factors again, independently of packing and vector instructions.
    Matrix a=form.block(plus);
    for (int i=0; i<m; ++i) {
        for (I& x:a[i]) x*=scale;
        for (int t=0; t<=i; ++t) {
            I x=at(t/B,i/B).x[t%B][i%B];
            for (int j=i; j<m; ++j)
                a[i][j-i]-=x*at(t/B,j/B).x[t%B][j%B];
        }
        require(a[i][0]>=reserve,"bad residual diagonal");
        for (int j=i+1; j<m; ++j)
            require(-radix/2<=a[i][j-i] && a[i][j-i]<=radix/2,"bad residual entry");
    }
#endif
    return smallest;
}

int main(int argc, char** argv) {
    try {
        require(argc<=3,"usage: check-avx [first-odd [last-odd]]");

        const int first=argc>=2?number(argv[1]):3;
        const int last=argc>=3?number(argv[2]):(argc==2?first:31);
        require(first<=last,"empty range");
        for (int k=first; k<=last; k+=2) {
            Form form(k);
            const I p=certify(form,true), m=certify(form,false);
            std::cout << k << ' ' << p << ' ' << m << std::endl;
        }
    } catch (const std::exception& e) {
        std::cerr << "NOT VERIFIED: " << e.what() << '\n';
        return 1;
    }
    return 0;
}
