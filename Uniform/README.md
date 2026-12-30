# Orthogonal associative operations at fourth powers

For [Araújo, Bentz, Cameron, Hendrey and Kinyon, *Complete Mappings of Semigroups*, Problem 15.7, page 60](https://arxiv.org/pdf/2608.25092#page=60), let $M(n)$ be the largest size of a set of associative binary operations on a fixed $n$-element set $X$ such that
$$(x,y)\longmapsto(f(x,y),g(x,y))$$
is bijective from $X^2$ to $X^2$ for each distinct pair $f,g$ in the set. The source also asks for the extremizers.

**Fourth-power asymptotic.** The arguments here give $M(p^4)/p^2\to3$ as $p$ tends to infinity through primes. The proof for primes congruent to 1 modulo 4 is backed by explicit Lean inequalities. For primes congruent to 3 modulo 4 the leading constant 3 uses an additional [written proof](Asymmetric.md).

## Status by result

| Scope | Conclusion | Verification |
|---|---|---|
| Every prime $p\equiv1\bmod4$ | $3p^2-10p+10\le M(p^4)\le3p^2-6p+18$ | [Orth.problem15_7_uniform](Uniform.lean) in Lean |
| Every prime $p\equiv3\bmod4$ | $2p^2-6p+6\le M(p^4)\le3p^2-6p+18$ | [Orth.problem15_7_two](Uniform.lean) in Lean |
| Every odd finite field of order $q$ | The corresponding lower bound with $p$ replaced by $q$ | [Orth.uniform_field and Orth.uniform_two](Uniform.lean) in Lean |
| Every prime $p\ge7$, $p\equiv3\bmod4$ | $M(p^4)\ge3n k/(k+1)^{1+1/k}$ for $n=p(p-1), k=(p+1)/2$ | [Written proof](Asymmetric.md), with two [conditional steps](Blocking.lean) in Lean |
| Every prime $p\ge17$ at equality | Exact profile counts and at least two thirds rectangular groups | [Orth.Dense.rigidity](DenseFourth.lean) in Lean |
| Small independent examples | Matrix rank and incidence checks | [Check.py](Check.py) and [output](Check.txt) in Python |

In the first class the gap is at most $4p+8$. In the second the written bound gives a loss of at most $6p\log p+9p$ from $3p^2$. The lower bounds are compatible with the [prior exact values $M(625)=57$ and $M(2401)=120$](https://github.com/Fierthraix/orthogonal-semigroup-families/tree/ebdc88d7f081f72eb2a5e27c2639f64bda2f97b0). The prior exact results are stronger for those orders. General attainment and classification remain open in this work.

## Source and hypotheses

[Uniform.lean](Uniform.lean) uses actual sets of binary laws and records associativity and bijectivity explicitly in `Orth.allowable`. The only assumptions on the carrier are finiteness and its given size. The upper inequality and equality restrictions apply to arbitrary semigroup operations. The constructions use linear coordinates. Distinct indices necessarily give distinct laws on a nontrivial carrier.

The prior [fourth-power bound](OrthFourth.lean) is $m+p\lceil m/3\rceil\le p^3+p^2+p+1$. If $m>3p^2-6p+18$, its left hand side is at least $3p^2-6p+19+p(p^2-2p+7)$, which is too large. For $p\ge17$, $m=3(p^2-2p+6)$ satisfies the numerical bound with slack $p-17$.

The original question was rechecked against the source. Searches for related fourth-power bounds by paper title, problem number and orthogonal associative operations did not establish priority. The [previous public commit](https://github.com/Fierthraix/orthogonal-semigroup-families/tree/ebdc88d7f081f72eb2a5e27c2639f64bda2f97b0) and the local algebra inventory were checked for overlap. No priority claim is made. Local read-only copies of the 15 imported files with names beginning with `Orth` match that commit. The new modules have different filenames. The license is preserved.

## The Lean construction

Work in $V=E^2$ with $E=F(\omega)$, $\omega^2=d$ a nonsquare, over the odd field $F$ of order $q$. Put $\bar\omega=-\omega$, $N(x)=x\bar x$, and
$$\beta((x,y),(z,w))=\operatorname{Re}(\bar xz-\bar yw).$$
Each frame has two perpendicular vectors $B,C$ of nonzero norms, a plane $D=\langle B,C\rangle$ and its perpendicular complement $T$. Use the direct sum $T\oplus FB\oplus FC$ to make a law whose three coordinates are those of $x,y,x+y$, in that order. Rotating the input assignments gives the other two types of laws. Associativity holds coordinatewise.

### Why pairs work

For two laws of the same type it suffices that their $D$ planes be disjoint outside zero and that their $T$ planes also be disjoint outside zero. For consecutive types $i,j$, require
$$B_j\notin T_i,\qquad C_i\notin T_j,\qquad Q(B_i)\text{ square},\quad Q(C_j)\text{ nonsquare},$$
where $Q(v)=\beta(v,v)$. In the kernel of a paired output, use differences $x,y,z$ with $x+y+z=0$. Rotating their names, we have $x=uB_i+vC_i$ and $z=sB_j+tC_j$. Write $a,b,c,d'$ rowwise for the cross Gram matrix of $(B_i,C_i)$ against $(B_j,C_j)$. The four remaining scalar equations are
$$ua+vc=0,\quad sc+td'=0,\quad uQ(B_i)+sa+tb=0,\quad ub+vd'+tQ(C_j)=0.$$
Elimination gives determinant $(ad'-bc)^2-c^2 Q(B_i)Q(C_j)$. A zero determinant would require $c=0$ by the square classes, then $a=0$ or $d'=0$, contrary to the two incidence exclusions. [Polar.lean](Polar.lean) proves the paired tests and their assembly into a family.

### The planes and deleted slopes

For $u\in E$ with $N(u)\ne1$, take the plane $D$ consisting of $(\sigma x,ux)$, where $\sigma$ is identity or conjugation. Use the same type $\sigma$ within any one family at any given radius $N(u)$. Then distinct $D$ planes in that family are skew, by comparing norms first and slopes second. Their polars have equations $\sigma z=\bar u w$ in coordinates $(z,w)$ and are also pairwise skew. On $D$ the norm is $(1-N(u))N(x)$ and $x,\omega x$ give orthogonal directions. See [Radii.lean](Radii.lean).

Choose the types so that across different families reciprocal radii always have opposite types. A selected vector $(\sigma x,ux)$ of nonzero first coordinate belongs to another polar of slope $v$ only if $N(v)N(u)=1$. With opposite types the equation is $\bar x=\bar v ux$. At each admissible nonzero radius omit two slopes $v_0$ and $\eta v_0$ for a fixed unit-norm $\eta$. For each $u$ of reciprocal radius the equation $\bar x=\bar v_0 u x$ has a nonzero solution because $\bar v_0u$ has norm one. Such a vector avoids all retained polars. At $u=0$ there is no restriction.

* If $q\equiv1\bmod4$, take $\eta=-1$. The two deleted slopes provide the directions $x,\omega x$. Their norm ratio is $-d$, a nonsquare, so order them with $B$ square and $C$ nonsquare. All three families use the same choice of type on each non-self-reciprocal pair of radii, with opposite choices at the two radii. At radius $-1$ keep two families with opposite types and omit the third. This gives the three-family construction of [Select.lean](Select.lean).
* If $q\equiv3\bmod4$, take $d=-1$ and $t\in E$ of norm $-1$ using a sum of two squares. Take $\eta=t/\bar t$. Use two families only, one of each type at every radius. Each $u$ has visible candidate directions $x,tx$ with opposite norm signs. In the first family use the square choice for $C$ and its $\omega$ multiple for $B$. In the second use the nonsquare choice for $B$ and its $\omega$ multiple for $C$. Since $N(\omega)=1$, the one required mixed test holds. This gives [Two.lean](Two.lean).

Every nonzero norm circle has at most $q+1$ points, by parametrizing with a projective line. From $q^2$ slopes the first two families each lose at most $q+1+2(q-2)$ and the third loses at most $2(q+1)+2(q-3)$. [Count.lean](Count.lean) proves these counts. Summing gives the lower bounds.

## What equality would force

For $p\ge17$, put $q=p^2-2p+6$. A family of $3q$ laws has exactly $q$ laws of each of the profiles
$$(p^2,p,p),\qquad (p,p^2,p),\qquad (p,p,p^2).$$
The three entries count the two kinds of principal ideals and the size of a local group. In Lean they are the two translation fiber sizes and the size of the intersection of the two principal ideals through a point. Their product is $p^4$. For each of the three lists $w$, $\sum_i(w_i-1)\le p^4-1$. The earlier exponent argument is extended in [DenseFourth.lean](DenseFourth.lean) to count each profile and obtain exact sums. The proof bounds each $p^e$ below by the line through $(1,p),(2,p^2)$ and charges a further $(p-1)^2$ at $e=0$.

Each of the first two profiles forces a rectangular group. In such a group, up to a bijective change of coordinates, $(i,g,j)(i',g',j')=(i,gg',j')$. Here is the reason for rigidity even with positive slack. The unused partner count in either translation budget is $D=(p-1)(p-17)<q-1$. Suppose two kernel blocks of size $p^2$ through a point differ as the other input varies. Choose $z$ in the first block outside the second. For every other law with equally large blocks choose one of its partitions. Its block through $z$ meets the second block exactly once, because that block is a transversal by collision uniqueness. Those $q-1$ intersection points are distinct and outside the first block. They would require $q-1$ additional partners at the common point, a contradiction. [DenseKernel.lean](DenseKernel.lean) proves this argument abstractly. The resulting fixed kernel gives the rectangular coordinates by [OrthRect.lean](OrthRect.lean).

## Reproduction

[Recheck.txt](Recheck.txt) records a clean dependency-ordered Lean build. [Audit.lean](Audit.lean) queries 29 declarations. [audit.py](audit.py) checks that the queries are all present, in order, with dependencies limited to the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The imported Lean dependencies were read from the pinned Lean Pool environment. The script creates a fresh private build directory on each run. It requires Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its compiled dependencies. The local Lean Pool checkout was `fe4ae180880786344abaeff253be34ce33a7915b`.

Run from this directory in WSL with the pinned checkout available.

```bash
sha256sum -c Checksums.sha256
POOL_ROOT=/path/to/pinned/lean-install bash verify.sh
python3 Check.py | diff -u Check.txt -
```

For a standalone installation set `ALGEBRA_LEAN_BIN` and `ALGEBRA_LEAN_PATH` to the Lean executable and the dependency-only search path. The proof uses two threads, a 150-second limit per module and warnings as errors. The Python checks are independent tests and play no role in Lean.
