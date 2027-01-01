# The exact maximum at prime sixth powers

Let $M(n)$ count the largest possible set of associative binary operations on an $n$-element set $X$ for which every two distinct operations $f,g$ give a bijection
$$(x,y)\longmapsto(f(x,y),g(x,y))\colon X^2\to X^2.$$
[Araújo, Bentz, Cameron, Hendrey and Kinyon, Complete Mappings of Semigroups, Problem 15.7, page 60](https://arxiv.org/pdf/2608.25092#page=60) asks for $M(n)$ and the extremal families.

**For every prime $p$,**
$$\boxed{M(p^6)=p^4+p^2+1.}$$

[Orth.Six.problem15_7_sixth](SixExact.lean) states this as an attained maximum over actual sets of binary laws on any fixed carrier of this cardinality. The upper bound allows all associative operations. There is no commutativity, identity, linear structure or prescribed form in the hypotheses.

[Orth.Six.explicit_classification](SixClass.lean) characterizes the labelled families attaining this number by coordinate data and a difference test. Every extremal law is a rectangular group with **three coordinates of size $p^2$**, and its group is abelian. The characterization can give multiple presentations of the same family. It does not count isomorphism classes or assert uniqueness of the field construction.

## Construction

Put $q=p^2$, $F=\mathbb F_q$, $E=\mathbb F_{q^3}$ and take $w$ such that $1,w,w^2$ is an $F$-basis of $E$. For each of the $q^2+q+1$ projective points in the dual choose a nonzero functional $t$ representing it. Use coordinates
$$d_t(x)=(t(x),t(wx),t(w^2x)).$$
These form a bijection, since a nonzero vector in the kernel would give an entire basis on which $t$ vanishes. Define
$$d_t(f_t(x,y))=(t(x),t(wy),t(w^2(x+y))).$$
Each coordinate law is associative. Equal outputs under two distinct labels imply that the three differences $x,wy,w^2(x+y)$, now using $x,y$ for input differences, lie in a common line. If $x=0$, linear independence forces $y=0$. Otherwise $wy=rx$ and $w^2(x+y)=sx$ imply $w^2+rw=s$ with $r,s\in F$, impossible. This proves orthogonality. [SixLower.lean](SixLower.lean) uses [the prior cubic construction](OrthCube.lean) with a cubic extension of the field of order $p^2$.

## Upper bound

Write $n=p^6$ and let a family contain $m\ge2$ operations. For each operation $f$, every output has exactly $n$ preimages, by pairing with another operation. This balance and associativity give uniform parameters
$$a=|\{y:f(x,y)=f(x,x)\}|,\quad b=|\{y:f(y,x)=f(x,x)\}|,\quad h=|xX\cap Xx|,\quad abh=n.$$
They are independent of $x$, and the intersection is a group for the restricted law. The first two parameters count principal right and left ideals. Write $c(x)=|\{y:f(y,x)=f(x,y)\}|$. Each other point can contribute a collision of a particular kind for at most one law. This gives three bounds
$$\sum a\le n+m-1,\qquad\sum b\le n+m-1,\qquad\sum c(x)\le n+m-1.$$
Here and below sums over laws run over the whole family. See [OrthCost.lean](OrthCost.lean), [OrthCubeUpper.lean](OrthCubeUpper.lean), [OrthUpper.lean](OrthUpper.lean) and [OrthProfile.lean](OrthProfile.lean).

### Why a weighted count is needed

When $h\le p^2$ the local groups are abelian, so $c(x)=h$. For $h=p^3$ a nonabelian group is possible. Its center has at least $p$ elements, and every other element commutes with at least $p^2$ elements, since its centralizer contains the center and is strictly larger. Consequently its mean centralizer size is at least
$$\frac{p\cdot p^3+(p^3-p)p^2}{p^3}=p^2+p-1.$$
[SixGroup.lean](SixGroup.lean) counts the central points across the whole carrier, giving this bound without assuming a common labelling of the local groups.

Set $C(p^3)=p^2+p-1$ and $C(h)=h$ otherwise. Then $\sum C(h)\le n+m-1$. Indeed averaging suffices if $h\le p^3$ for all laws. If one law has $h>p^3$, then every other one has $h<p^3$ by the earlier [common idempotent identity](OrthDiv.lean) $h_f h_g|E_f\cap E_g|=n$, with $E_f$ the set of idempotents. Evaluate the commuting bound at any idempotent of that exceptional law, where its entire local group commutes with the base point.

For positive powers or zeroth powers of $p$ with $abh=p^6$,
$$a+b+pC(h)\ge (p+2)p^2.$$
For $h=1,p,p^2,p^3$ the least possible $a+b$ is respectively $2p^3,p^3+p^2,2p^2,p^2+p$, by bringing the exponents as close as possible. Substitution proves the inequality. For $h>p^3$ the last term alone exceeds the target. [SixCost.lean](SixCost.lean) verifies the integer exponents and inequalities symbolically in $p$. The coefficient $p$ makes the cases $h=p$ and $h=p^3$ meet the same lower bound as $h=p^2$.

Summing now gives
$$m(p+2)p^2\le(p+2)(p^6+m-1),$$
whence $m\le(p^6-1)/(p^2-1)=p^4+p^2+1$. See [SixBudget.lean](SixBudget.lean) and [SixBounds.lean](SixBounds.lean).

## Equality and rigidity

At equality all three budgets for $a,b,C(h)$ are tight. The strict case $h>p^3$ is impossible. Thus the actual commuting bound is an equality at every point, since its average is already maximal.

Saturation in $b$ makes all right-translation kernels of each operation identical. For any $y,t$, the blocks $\{x:f(x,t)=f(y,t)\}$ exhaust all other points exactly once as $f$ varies. If $x\ne y$ also belongs to such a block for $g$ at $s$, choose $u,v$ with $f(u,v)=t$ and $g(u,v)=s$. Associativity transports both coincidences to the common second argument $u$, using $u\in tX$ for $f$ and $u\in sX$ for $g$. Orthogonality forces $f=g$. The resulting fixed kernels give [rectangular coordinates](OrthRect.lean)
$$d(x)=(l(x),g(x),r(x)),\qquad d(f(x,y))=(l(x),g(x)g(y),r(y)).$$

### Why a nonabelian local group cannot occur at equality

For any two orthogonal rectangular group laws $f,j$, [SixCov.lean](SixCov.lean) proves the identity
$$n\sum_{x\in X} c_f(x)c_j(x)=\left(\sum_x c_f(x)\right)\left(\sum_x c_j(x)\right).$$
For each law use conjugation by $g(x)$ on its group coordinate, placing the answer between two **fixed** outer coordinates. Call the transformation $R_f(x)$. It satisfies $R_f(y)R_f(x)=R_f(f(y,x))$ and its fixed-point count is $c_f(x)$. Let $P$ be the sum over $x$ of the simultaneous transformation matrices for the two laws on $X^2$. Orthogonality separates the two factors in $P^2$. Also $P^3=nP^2$ since translating the uniformly weighted group coordinates preserves their distribution. Thus $(nP-P^2)^2=0$, giving $n\operatorname{tr}P=\operatorname{tr}(P^2)$. Evaluating the two traces gives the identity.

This gives zero covariance for every pair of commuting counts. Their sum is constant, so its zero variance is the sum of their individual variances. Each $c_f$ is constant, hence equals $h_f$ by evaluation at an idempotent. Now $a+b+h\ge3p^2$ with equality only at $a=b=h=p^2$. Summing the three original budgets forces equality for each law. The local groups of order $p^2$ are abelian.

### The complete coordinate test

Choose $p^4+p^2+1$ bijections $d_i:X\to L_i\times G_i\times R_i$ with all three factors of order $p^2$ and $G_i$ an abelian group. Use the rectangular operation above. For each pair $i,j$ put $G(x)=(g_i(x),g_j(x))$. Form
* $U$ from $G(x)^{-1}G(y)$ for distinct points agreeing in both left coordinates.
* $V$ from $G(x)G(y)^{-1}$ for distinct points agreeing in both right coordinates.

Require $U,V$ disjoint and neither containing the identity. Equality of the paired outputs is exactly the pair of outer equalities and equality of these two group differences, allowing an unchanged argument to give the identity. Thus this is necessary and sufficient. [OrthCharts.lean](OrthCharts.lean) verifies the test and [SixClass.lean](SixClass.lean) includes both directions of the classification with the stated coordinate sizes.

## Source, scope and replay

The source question was checked directly. Searches by paper title, problem number, prime sixth powers and orthogonal semigroup operations, together with the pinned Lean Pool inventory, did not establish priority. No priority claim is made. The result treats the entire prime sixth-power subfamily. The original question at arbitrary $n$ remains unresolved here. Fifteen modules beginning with Orth are unchanged from the [earlier public commit](https://github.com/Fierthraix/orthogonal-semigroup-families/tree/ebdc88d7f081f72eb2a5e27c2639f64bda2f97b0). The eight Six modules extend that proof base.

[Recheck.txt](Recheck.txt) records a clean build of 23 proof modules and the 28 queries in [Audit.lean](Audit.lean). [audit.py](audit.py) permits only propext, Classical.choice and Quot.sound. The proof uses Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 from Lean Pool checkout fe4ae180880786344abaeff253be34ce33a7915b. Run in WSL with this checkout and precompiled dependencies.

```bash
sha256sum -c Checksums.sha256
POOL_ROOT=/tmp/lean-josh-ueD5ui bash verify.sh
python3 Check.py | diff -u Check.txt -
```

Or supply ALGEBRA_LEAN_BIN and ALGEBRA_LEAN_PATH for the Lean executable and dependency-only search path. Each run creates a private build directory and checks sequentially with two Lean threads, 150 seconds per module and warnings as errors. An independent review checked the target and the upper bound, saturation and equality implications. [Check.py](Check.py) is an independent diagnostic. At order 64 it constructs the full 21 multiplication tables, verifies all triples for associativity and all pairs for full image. It also checks the arithmetic profiles at the first 25 primes. [Check.txt](Check.txt) records the results. No Python output is imported into Lean.
