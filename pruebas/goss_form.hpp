#pragma once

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
constexpr int max_k = 401;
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
        if (k>=185) {
            cap=k-2;
            bonus=(3*k-1)/2;
            last=(3*k-13)/2;
        }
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

static int number(const char* x) {
    int value=0;
    const auto end=x+std::char_traits<char>::length(x);
    auto r=std::from_chars(x,end,value);
    require(r.ec==std::errc{} && r.ptr==end && 3<=value && value<=max_k && value%2==1,
            "expected odd endpoint from 3 to 401");
    return value;
}
