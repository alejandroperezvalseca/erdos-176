# The square bound for fixed-length progression discrepancy

Alejandro Perez-Valseca · 22 December 2026 · Version 3 · [Read the paper](../output/pdf/goss-square-bound.pdf) · [Typesetting source](square.typ)

The article proves $N(k,2)\le k^2$ for all $k\ge2$ and derives equality at $k=2^m-1$ from the earlier stripe construction. It includes the mathematical estimates, the finite inequalities and the instructions to rerun them. Each section starts on its numbered page. The bookmarks follow the same numbering.

| Sections | Argument |
|---|---|
| 1–2 | Statement, consequences, relation to earlier work and the even case |
| 3–4 | Positive definiteness of the two reflection blocks at 101 odd lengths |
| 5–11 | Lower bounds on the number of opposite signs in columns |
| 12–17 | An upper estimate using complementary steps and four slots |
| 18–23 | A lower estimate from the two orientations of each progression |
| 24 | Uniform estimates for the infinite range |
| 25–27 | Integer comparisons for 860 lengths and the remaining eight |
| 28 | Reproduction of the integer comparisons and factorizations |
| 29 | Formal proof of the bound, the equality at Mersenne lengths and the two limits |
| 30 | References, attribution and version history |

## Check the theorem

The programs used for the article are fixed at [revision `c392adf`](https://github.com/alejandroperezvalseca/erdos-176/tree/c392adf0a5fd9b73457bb6b19280173718902420). The [reproduction guide](../notes/square.md#5-reproduction) gives both the portable and the AVX2 commands. Only the run with `--matrix` rebuilds the two matrices at every required length. The shorter default run checks the format and coverage of the pivot table and recomputes the 868 comparisons.

Section 29 describes a complete proof in Lean at [revision `ababa5f`](https://github.com/alejandroperezvalseca/erdos-176/tree/ababa5f317641f426a26fdd8c739980fda654bb6). Its [reproduction guide](https://github.com/alejandroperezvalseca/erdos-176/blob/ababa5f317641f426a26fdd8c739980fda654bb6/notes/universal.md) gives the build commands and the checks on 20 declarations. The [first edition](https://github.com/alejandroperezvalseca/erdos-176/blob/3c78cdd623d27ad08bcfb9c23d16c36c69de22d9/output/pdf/goss-square-bound.pdf) of 20 December and the [second](https://github.com/alejandroperezvalseca/erdos-176/blob/5cdfc4911d618d31972fe24199ec99ddb818a7af/output/pdf/goss-square-bound.pdf) of 21 December remain available. The second describes [revision `3f7d05e`](https://github.com/alejandroperezvalseca/erdos-176/tree/3f7d05e0a8cebb1da8b4e8d819ead3bb978cf8f4), with 63 matrix lengths. Sections 2–28 are identical in the three editions.

### Repeating the 101 factorizations

We rebuilt the AVX2 checker from a clean archive of revision `c392adf` and repeated the integer elimination for all 101 lengths in Sections 3 and 4. All 202 minima agreed with the original table. The least pivot in the plus blocks was 44,509,403 at $k=183$. The least in the minus blocks was 89,883,954 at $k=205$. This run repeats the same algorithm. The separate Lean implementation below supplies an independent check on a smaller range.

To compare just the 101 lines used by the paper, run the following from the repository root using the AVX2 executable built in the [reproduction guide](../notes/square.md#5-reproduction).

~~~sh
set -e
for k in $(seq 3 2 201) 205; do
    OMP_NUM_THREADS=3 tmp/check-avx "$k"
done > tmp/paper-pivots.txt
awk '$1 <= 201 || $1 == 205' resultados/goss.txt > tmp/expected-pivots.txt
diff -u tmp/expected-pivots.txt tmp/paper-pivots.txt
sha256sum tmp/paper-pivots.txt
~~~

The SHA-256 digest of the 101 output lines with LF endings is `b62aa397bbb1840b134eba74389045984dc6dba182dfdac47218f501374351ce`.

### An alternative for the last eight lengths

After the 101 factorizations were reproduced, the same test from Sections 3 and 4 also succeeded for $207,211,213,217,225,231,235,241$. The [expanded pivot table](../notes/square.md#6-an-alternative-with-109-matrices) gives a second route through the proof that omits the column scores in Sections 26 and 27. The article and its original computation remain available at the revisions above.

### The Lean proof

After the first edition we formalized the [matrix criterion in Sections 3 and 4](../notes/goss.md#a-lean-proof-of-the-matrix-criterion). The [Lean theorem](../formal/Erdos176/Goss/Diagonal.lean) derives the discrepancy bound for any odd length from the two integer factorizations, with all weights fixed. The original calculations produce the factors in C++.

The [full theorem in Lean](../formal/Erdos176/Goss/Universal.lean) uses native computations at 62 odd lengths and an [analytic reduction](../notes/sectors.md) from 148. The numerical inputs for Sections 2–28 remain unchanged.

The [executable Lean proof](../notes/goss.md#running-the-proof-in-lean) independently reconstructs the factors. It extends the consecutive range in Lean [through 39](../formal/Erdos176/Goss/Extended.lean). A [separate computation at 63](../formal/Erdos176/Goss/SixtyThree.lean) yields the exact threshold 3969. A [faster implementation](../notes/goss.md#a-faster-matrix-check-in-lean) proves all lengths [through 207](../formal/Erdos176/Goss/Through207.lean) using matrices and odd divisors. It also proves [the exact threshold 16129 at 127](../formal/Erdos176/Goss/OneTwentySeven.lean). The [integer bounds](../formal/Erdos176/Goss/Bounded.lean) apply in any order of accumulation.

The [projection after subtracting the end average](../notes/residual.md) uses the [alternating sum](../notes/twist.md) and the [interior projection](../notes/interior.md). With [the shorter diagonal exclusion](../notes/trim.md) and [both orientations](../notes/mirror.md) it covers all $k\ge422$. The [finite periodic average](../notes/projection.md) extends the Lean result to all $k\ge278$ and all $k\equiv3\pmod4$ from 268. The [two interlaced grids](../notes/interlace.md) and [the quartet calculation](../notes/quartets.md) extend the proof to $k\ge242$. The [revised step count](../notes/restore.md) and a [second truncation](../notes/truncation.md) lower the threshold to 218. Lean proves $N(255,2)=65\,025$, $N(511,2)=261\,121$ and $N(1023,2)=1\,046\,529$ with the standard mathlib axioms.

## Build the PDF

Use Python 3.11 or later from the repository root. The following dependencies are for typesetting only.

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py
~~~

[The build script](build.py) compiles the article with the embedded Typst fonts, verifies the section breaks, adds running heads and page numbers, and retains the outline and source links. It writes `output/pdf/goss-square-bound.pdf`. The optional `--body` flag writes the typeset body to `tmp/pdfs/body.pdf` for inspection.
