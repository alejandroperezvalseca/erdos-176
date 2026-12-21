# An elementary bound for the exceptional primes

Alejandro Perez-Valseca · 21 December 2026 · [The linear term](second-order.md) · [Lean theorem](../formal/Erdos176/Sieve/Primes.lean) · [Finite checks](../pruebas/sieve.py)

The [argument with two systems of columns](second-order.md) gives a finite bound on the discrepancy threshold. Here we count the primes to which it applies. This proof uses finite sums, divisibility and a binomial coefficient. In particular it gives a way to verify the density conclusion without the prime number theorem in arithmetic progressions.

The [finite estimate](second-order.md) covers a prime $p$ if there exist integers $H,r$ with

```math
H\ge10000,\qquad H^{100}\le p,\qquad
3\le r\le H,\qquad r\equiv1\pmod 2,\qquad r\mid p+1 .
```

Write $\pi(N)$ for the number of primes up to and including $N$. Let $E(N)$ count the primes up to $N$ that fail this condition.

**Theorem.** For integers $t\ge7$ and $2^{400t}\le N\le 2^{800t}$,

```math
t^2 E(N)\le257N,\qquad
tE(N)\le822400\,\pi(N).
\qquad (1)
```

The first estimate holds for every $N\ge2^{400t}$. The constants keep the arithmetic simple. The bound is asymptotic and gives no useful estimate for the small primes in the [table of exact values](../RESULTS.md#exact-thresholds).

**Consequence.** Except for $O(N/(\log N)^2)$ primes up to $N$,

```math
2\le N(p,2)-p(p-1)\le4p^{99/100}.
\qquad (2)
```

The fraction of primes failing (2) tends to zero. This determines the linear term in $N(p,2)$ on a set of primes of relative density one. The finite estimate excludes primes of the form $2^m-1$, since $p+1$ has no odd divisor greater than one there. Their [exact threshold](universal.md) is $p^2$.

## 1. Two excluded residue classes

Let $Z$ be a positive integer. Call $n$ a survivor if for every odd prime $q\le Z$ neither $n$ nor $n+1$ is divisible by $q$. Write $\mathcal D$ for the odd squarefree integers $1\le d\le Z$, and $\omega(d)$ for the number of distinct primes dividing $d$. For a prime $q$ and an integer $n$ put

```math
f_q(n)=\frac{2}{q}-\mathbf{1}_{q\mid n\ \mathrm{or}\ q\mid n+1},
\qquad F_d(n)=\prod_{q\mid d} f_q(n).
```

Here and below products indexed by $q\mid d$ are over primes. For $d=1$ the product is one. On a survivor the sum of these functions has a known value,

```math
S(n)=\sum_{d\in\mathcal D} F_d(n)
=\sum_{d\in\mathcal D}\frac{2^{\omega(d)}}d=:W .
```

To bound the number of survivors, expand the sum of squares of $S(n)$. We have $|f_q|\le1$ and, on one complete period,

```math
\sum_{a=0}^{q-1}f_q(a)=0,\qquad
\sum_{a=0}^{q-1}f_q(a)^2=2-\frac4q\le2.
```

For distinct $d,e\in\mathcal D$, some prime divides exactly one of them. The sum of $F_d F_e$ over a complete period of length $\mathrm{lcm}(d,e)$ is zero. Indeed the Chinese remainder theorem turns the sum into a product of local sums and that prime supplies a zero factor. For $d=e$ the sum of $F_d^2$ over a period of length $d$ is at most $2^{\omega(d)}$.

An incomplete final period costs at most $Z^2$ for each ordered pair. There are at most $(Z+1)^2$ pairs. If $A$ is any set of survivors in $[0,X)$ then

```math
|A|W^2\le \sum_{n=0}^{X-1} S(n)^2
\le XW+(Z+1)^4.
```

As $W\ge1$, for $X\ge(Z+1)^4$ this gives

```math
|A|W\le2X.
\qquad (3)
```

[Lean checks the complete periods](../formal/Erdos176/Sieve/Products.lean), [the remainders](../formal/Erdos176/Sieve/Remainder.lean) and [the survivor bound](../formal/Erdos176/Sieve/Upper.lean).

## 2. A lower bound on the weight

Let $B=2^t$, $t\ge1$, and $Z=B^2$. Put $`U=\sum_{1\le a < B,\ a\ \mathrm{odd}}1/a`$. We have $U\ge t/4$. The first term contributes one and every block $[2^i,2^{i+1})$ for $1\le i < t$ contributes at least $1/4$.

The total weight of ordered pairs of positive odd integers $a,b < B$ with weight $1/(ab)$ is $U^2$. A pair with nonsquarefree product has an odd prime $q$ satisfying at least one of

```math
q^2\mid a,\qquad q^2\mid b,\qquad q\mid a\ \mathrm{and}\ q\mid b .
```

For a fixed $q$ each event costs at most $U^2/q^2$, by dividing out the indicated factors. Even summing over all odd integers greater than one costs at most $3U^2/4$, since

```math
\frac1{(2i+3)^2}\le\frac14\left(\frac1{i+1}-\frac1{i+2}\right)
\quad(i\ge0).
```

Hence squarefree products retain at least $U^2/4$. Each $d=ab$ among those products is in $\mathcal D$ and has at most $2^{\omega(d)}$ ordered representations. The primes going to $a$ determine the pair. Thus

```math
W\ge\frac{U^2}{4}\ge\frac{t^2}{64}.
\qquad (4)
```

The formal proof uses [odd harmonic sums](../formal/Erdos176/Sieve/Harmonic.lean), [the cost of the three events](../formal/Erdos176/Sieve/Loss.lean) and [the multiplicity of each product](../formal/Erdos176/Sieve/Fibres.lean).

## 3. Count the primes left out

Now $t\ge7$ and $2^{400t}\le N$. With $Z=2^{2t}$ we have $Z\ge10000$ and $Z^{200}\le N$. Every uncovered prime $p$ with $Z^{100}\le p\le N$ survives. In fact $p>Z$ rules out the first forbidden class, and an odd prime $q\le Z$ dividing $p+1$ would satisfy the condition with $H=Z$ and $r=q$.

Taking $X=N+1$ in (3) and using (4) gives at most $128(N+1)/t^2$ such primes. Below $Z^{100}$ the elementary bound $Z^{100}t^2\le Z^{200}\le N$ suffices. Together these bounds give $t^2E(N)\le257N$.

To compare with all primes, put $n=\lfloor N/2\rfloor$. For $n\ge4$ we have

```math
2^n\le\binom{2n}{n}\le N^{\pi(N)}.
```

The lower bound follows from the product of $(n+i)/i$ for $1\le i\le n$. For the upper bound, the exponent of any prime $q$ in the binomial coefficient is a sum of differences $\lfloor 2n/q^j\rfloor-2\lfloor n/q^j\rfloor$, each either zero or one. Consequently the entire contribution from that prime is at most $2n$. If $N\le2^{800t}$ then $N\le4n\le3200t\pi(N)$. This proves (1).

Take $t=\lfloor(\log_2 N)/400\rfloor$ for sufficiently large $N$. The two size conditions both hold and $t$ tends to infinity. Thus (1) gives $E(N)=O(N/(\log N)^2)$ and $E(N)/\pi(N)=O(1/\log N)$.

The [prime count](../formal/Erdos176/Sieve/PrimeCount.lean) in Lean uses mathlib's bound on the exponent of a prime in a binomial coefficient. The [density proof](../formal/Erdos176/Sieve/Density.lean) uses integer logarithms.

## 4. Return to the discrepancy problem

For a covered prime choose the greatest $H$ such that $H^{100}\le p$. It still satisfies all the hypotheses with the original divisor $r$. Write $D=N(p,2)-p(p-1)$. The [finite theorem](../formal/Erdos176/Linear/Bound.lean) gives $2\le D\le\lceil p/H\rceil$. Thus $DH\le2p$ and $p < (H+1)^{100}\le(2H)^{100}$. Raising the first inequality to the power 100 and using the second gives

```math
D^{100}H^{100}\le2^{100}p^{99}p\le4^{100}p^{99}H^{100}.
```

This is (2). The [Lean statement](../formal/Erdos176/Sieve/Primes.lean) keeps this final comparison in natural numbers. For every integer $M>0$ the fraction of primes up to $N$ failing the two inequalities is at most $1/M$ for all sufficiently large $N$.

## 5. Reproduction

From the repository root with the pinned Lean toolchain, run

```sh
python3 pruebas/sieve.py
cd formal
export LEAN_NUM_THREADS=1
lake exe cache get
lake build Erdos176.Sieve.Primes
lake lean CheckDensity.lean
```

The [independent tests](../pruebas/sieve.py) sum every complete period directly for moduli up to 65, check every prefix through 4,096 using a common integer denominator, and enumerate the weighted pairs for each $2\le B\le80$. The [Lean check](../formal/CheckDensity.lean) writes the counted set explicitly and checks the axioms of ten results, including the final density theorem.
