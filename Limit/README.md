# Orthogonal associative operations at fourth powers

For [Araújo, Bentz, Cameron, Hendrey and Kinyon, *Complete Mappings of Semigroups*, Problem 15.7, page 60](https://arxiv.org/pdf/2608.25092#page=60), let $M(n)$ be the largest size of a set of associative binary operations on a fixed $n$-element set $X$ such that
$$(x,y)\longmapsto(f(x,y),g(x,y))$$
is bijective from $X^2$ to $X^2$ for each distinct pair $f,g$ in the set. The source also asks for the extremizers.

**Lean theorem.** [Orth.Asy.problem15_7_limit](Leading.lean) proves
$$\lim_{\substack{p\to\infty\\ p\ \mathrm{prime}}}\frac{M(p^4)}{p^2}=3.$$
The limit ranges over all primes. The proof does not restrict the operations to linear, commutative or unital semigroups. [Orth.Asy.maximum_spec](AsyLimit.lean) identifies the supremum with an attained maximum for any finite carrier of the given size, and `Orth.Asy.prime_filter_neBot` verifies that the filter is nontrivial.

## Finite bounds

Let $n=p(p-1)$ and $k=(p+1)/2$ for odd $p$. All of these inequalities are proved in Lean.

| Prime condition | Conclusion | Declaration in `Orth.Asy` |
|---|---|---|
| All primes | $M(p^4)\le3p^2-6p+18$ | [maximum_upper](AsyLimit.lean) |
| $p\equiv1\bmod4$ | $3p^2-10p+10\le M(p^4)$ | [maximum_lower_one](AsyLimit.lean) |
| $p\ge7$, $p\equiv3\bmod4$ | $3p^2-6p\log p-9p\le M(p^4)$ | [log_lower](Leading.lean) |
| Same | $3n k/(k+1)^{1+1/k}\le M(p^4)$ | [sharp](Leading.lean) |
| Same, $0\le m\le n$ | $3n[\binom{n-1}{m}-\binom{n-1-k}{m}]\le\binom n m M(p^4)$ | [fixed_deletion](Leading.lean) |

The upper bound follows from the stronger rounded inequality $M+p\lceil M/3\rceil\le p^3+p^2+p+1$ in [Orth.fourth_upper](OrthFourth.lean), where $M=M(p^4)$. For $p\ge17$ this permits $M=3(p^2-2p+6)$. Attainment, the exact maximum in general and the classification of extremizers remain unresolved here. The [prior exact values at 625 and 2401](https://github.com/Fierthraix/orthogonal-semigroup-families/tree/ebdc88d7f081f72eb2a5e27c2639f64bda2f97b0) are stronger for those two orders. The earlier local Uniform package contains the equality restrictions.

## Guide to the proof

1. [Uniform.lean](Uniform.lean) supplies the general upper bound on all allowable sets, together with the symmetric construction for $p\equiv1\bmod4$. Its operation predicate uses [actual bijections](Orth.lean). The construction has three rotations of a decomposition into one plane and two lines. It excludes a few directions per norm circle.
2. For $p\equiv3\bmod4$, the [matrix construction](Asymmetric.md) replaces the symmetric pairing in the mixed test with three possibly asymmetric pairings. [AsymParameters.lean](AsymParameters.lean) and [AsymMatrixData.lean](AsymMatrixData.lean) realize these simultaneously. [Pencil.lean](Pencil.lean), [Forms.lean](Forms.lean) and [Rays.lean](Rays.lean) provide skew planes, incidences and candidate points.
3. [RowFrame.lean](RowFrame.lean) constructs the associative operations on a dual space and proves paired bijectivity, including [scalar elimination](Blocking.lean). [Assembly.lean](Assembly.lean) realizes any selection satisfying the two exclusions, transports to an arbitrary carrier, and checks the cardinality as a set of distinct laws.
4. **Short proof of the limit.** [Incidence.lean](Incidence.lean) assigns each label $k$ disjoint pairs of blockers, extending partial assignments via [FillPairs.lean](FillPairs.lean). Color labels independently with $m$ colors. Delete color zero and discard a label if none of its own pairs has both ends deleted. From a coloring missing every pair at a given label, recolor one pair zero, recording the two old colors. The unique all-zero pair recovers its index. This [injection](SelectPairs.lean) bounds the missed fraction by $m^2/(k+m^2)$. The resulting [pair_deletion](Leading.lean) estimate implies $M(p^4)\ge(3-9/m)p^2$ for $p\ge 2m^3+m$ in this class. Taking $m$ arbitrarily large proves the limit together with the first class and the upper bound.
5. **Sharper finite estimates.** [AsymHeavy.lean](AsymHeavy.lean) and [AsymSync.lean](AsymSync.lean) synchronize the blockers into triples. [Cycle.lean](Cycle.lean) rules out a label blocking itself. [Chosen.lean](Chosen.lean) and [Blocking.lean](Blocking.lean) count the selections for any fixed number of deleted triples. [Average.lean](Average.lean) combines those finite inequalities with binomial weights and bounds the loss by $6p\log p+9p$, with natural logarithms. These estimates and the short route use the same matrices and paired bijectivity theorem.

The original source and quantifiers were rechecked. Searches by paper title, problem number and orthogonal associative operations did not establish priority. No priority claim is made. The 15 imported modules beginning with Orth are unchanged from the public commit linked above. Seven more modules come unchanged from the prior Uniform package. Its license is retained. All requested Lean proofs are local and make no use of the Python examples.

## Reproduction

[Recheck.txt](Recheck.txt) records a clean dependency-ordered Lean build. [Audit.lean](Audit.lean) queries 43 declarations. [audit.py](audit.py) checks that the queries are all present, in order, with dependencies limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The imported Lean dependencies were read from the pinned Lean Pool environment. The script creates a fresh private build directory on each run. It requires Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its compiled dependencies. The local Lean Pool checkout was `fe4ae180880786344abaeff253be34ce33a7915b`.

Run from this directory in WSL with the pinned checkout available.

```bash
sha256sum -c Checksums.sha256
POOL_ROOT=/tmp/lean-josh-ueD5ui bash verify.sh
python3 Check.py | diff -u Check.txt -
```

For a standalone installation set `ALGEBRA_LEAN_BIN` and `ALGEBRA_LEAN_PATH` to the Lean executable and the dependency-only search path. The proof uses two threads, a 150-second limit per module and warnings as errors. The Python checks are independent tests and play no role in Lean.
