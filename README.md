# Exact maxima for orthogonal associative operations of orders 625 and 2,401

For [Problem 15.7 in Araújo, Bentz, Cameron, Hendrey and Kinyon, *Complete Mappings of Semigroups*](https://arxiv.org/pdf/2608.25092#page=60), let $M(n)$ be the maximum number of associative binary operations on a fixed set $X$ of size $n$ such that for each pair of distinct operations $f,g$ the map
$$
X^2\longrightarrow X^2,\qquad (x,y)\longmapsto(f(x,y),g(x,y))
$$
is a bijection.

**Theorem.** $M(625)=57$ and $M(2401)=120$. Both attain the fourth-power bound. At order 2,401 every extremizer consists entirely of rectangular groups, with 40 operations of each of the three possible size profiles.

| Conclusion | Lean proof |
|---|---|
| Maximum over actual sets of operations on **any** set of the specified size | [Orth.problem15_7_625 and Orth.problem15_7_2401](SetMaximum.lean) |
| Constructions, orthogonality, optimality over indexed families | [Order 625](Maximum625.lean) · [Order 2,401](Maximum2401.lean) |
| Necessary parameter restrictions and labelled family descriptions | [Order 625](Profile625.lean) · [Order 2,401](Profile2401.lean) |
| General fourth-power bound | [Orth.fourth_upper](OrthFourth.lean) |
| Complete dependency check | [Verification log](Recheck.txt) · [Audit](Audit.lean) |

The proofs work for arbitrary finite associative laws in the upper bound. Only the constructions use linear maps. The general question remains open in this work. These findings supersede earlier lower bounds of 51 and 93 in the preserved snapshot. No priority claim is made.

## Why these numbers are upper bounds

Suppose $m\ge2$ operations are pairwise orthogonal and $n=p^4$. Each output of each operation occurs exactly $n$ times, by pairing it with one other law. For a single multiplication, write $a$ for the number of principal right ideals, $b$ for the number of principal left ideals and $h$ for the size of an intersection of one of each.

These ideals partition $X$ on each side. Indeed multiplication sends $(xX)\times X$ into $xX$, so the product preimage of $xX$ is exactly $(xX)\times X$ by counting. This gives $x\in xX$. For $y=xz\in xX$, associativity gives $yX\subseteq xX$. To see the reverse inclusion, use the product preimage of $yX$ on $xz=y\in yX$, giving $x\in yX$. The dual argument gives the column partition. Now each left multiplication by $x$ sends any $yX$ onto $xX$, and reversing $x,y$ gives equal sizes, hence bijectivity on each such ideal. Row and column fibers have sizes $a,b$. Intersections have size $h=n/(ab)$ by counting the preimage of an intersection, and both translations within one intersection are bijective, making it a group. See [OrthCost](OrthCost.lean) and [OrthCubeUpper](OrthCubeUpper.lean).

**One common point for counting.** For two laws $f,g$ with idempotent sets $E_f,E_g$, we have
$$h_fh_g\,|E_f\cap E_g|=n.$$
For the proof let $T_{uv}$ count the $x$ carrying $u=(u_1,u_2)$ to $v=(f(x,u_1),g(x,u_2))$. Two successive multipliers give all pairs of multipliers exactly once. Hence $T^2$ has entries $b_fb_g$ on transitions preserving both principal left ideals and zero elsewhere. Thus $T^3=nT^2$, so $(nT-T^2)^2=0$. Taking traces gives $n\operatorname{tr}T=n^2b_fb_g$. A left multiplier fixing any element is idempotent, since $xy=y$ gives $x=yv$ for some $v$ and $x^2=xyv=x$. Conversely an idempotent $x$ fixes exactly $xX$. Thus $\operatorname{tr}T=|E_f\cap E_g|n^2/(a_fa_g)$, yielding the identity. See [OrthTrace](OrthTrace.lean) and [Orth.common](OrthDiv.lean).

At most one law can have $h>p^2$. Choose an idempotent $e$ of that law, or any point if it does not exist. The group at $e$ then has $e$ central for every law, since all the remaining groups have order $1,p$ or $p^2$. Commuting elements necessarily share both ideal labels. The numbers of solutions $x$ of $ex=ee$, $xe=ee$, $ex=xe$ are therefore $a,b,h$ respectively. For each equation and each $x\ne e$, two laws satisfying it would violate orthogonality. Thus for each list $z=a,b,h$ we have $\sum_i(z_i-1)\le p^4-1$.

Write $z_i=p^{d_i}$. Across the three lists the exponents total $4m$. One list has sum at least $m+\lceil m/3\rceil$. Summing $p^d\ge p+(d-1)(p^2-p)$ for that list and dividing by $p-1$ yields
$$m+p\lceil m/3\rceil\le p^3+p^2+p+1.$$
At $p=5$ the right side is 156 and $58+5\cdot20=158$. At $p=7$ it is 400 and $121+7\cdot41=408$. This excludes all larger families.

## The two constructions

On $X=\mathbb F_p^4$ let $A,B,C$ be ordered lists of linear forms such that stacking their rows gives an invertible matrix $D$. Define the output $z$ by
$$
Dz=(Ax,\ By,\ C(x+y)).
$$
This is an associative binary operation, since the three coordinate laws are first projection, second projection and addition. For each triple take all three cyclic rotations. A four-digit string denotes the four coefficients of a row vector.

**Order 625.** Take the following 19 triples over $\mathbb F_5$. The two entries in the first column of each line belong to $A$. The slashes separate $A,B,C$.

```
0010 0001/1000/1300
1031 0134/1104/1410
1021 0102/1143/1423
1003 0124/1113/1422
1044 0123/1224/1332
1020 0122/1234/1333
1041 0110/1202/1340
1033 0141/1314/1243
1040 0144/1311/1213
1032 0120/1330/1204
1014 0131/1024/0132
1011 0121/1034/0133
1030 0103/1002/0140
1010 0101/0114/1043
1023 0112/0111/1013
1022 0142/0130/1004
1012 0113/1420/1103
1042 0104/1441/1131
1001 0143/1444/1121
```

These give $19\cdot3=57$ laws. The search exploited order-three symmetry on two-dimensional extension-field coordinates. The displayed forms suffice for verification without any extension field.

**Order 2,401.** Over $\mathbb F_7$ start with two triples and the following matrix.

```
1000 5563/1260/4004
0524 0055/2366/4665
```

$$
R=\begin{pmatrix}
4&4&3&2\\
5&4&6&3\\
2&5&4&4\\
1&2&5&4
\end{pmatrix}.
$$
For $j=0,\ldots,19$ multiply every row on the **right** by $R^j$ and take the three rotations. This gives $20\cdot2\cdot3=120$ laws. The search used two orbits of a projective action. The matrix satisfies $R^{20}=5I$, as checked in [Check2401.py](Check2401.py). The Lean proof only needs the transport relations between consecutive groups of six.

### How to check the certificates

1. For each coordinate system form the four-row matrix $T=[A,0\,;\,0,B\,;\,C,C]$, where the three block rows are stacked. For two operations, the determinant of $\left[\begin{smallmatrix}T_i\\T_j\end{smallmatrix}\right]$ must be nonzero. This recovers both inputs from the paired outputs since the individual $D_i,D_j$ are invertible. The Python checkers use expansion by subsets of columns to compute these determinants in the base field. They check every unordered pair with no symmetry reduction.

| Order | Residues, beginning at zero, for $\det D$ | Residues, beginning at zero, for paired determinants |
|---|---|---|
|625|0, 15, 7, 14, 21|0, 344, 408, 492, 352|
|2,401|0, 21, 20, 20, 19, 19, 21|0, 1365, 1332, 1043, 1363, 1011, 1026|

2. Independently of this determinant test, compute $P=D^{-1}[A;0;C]$ and $Q=D^{-1}[0;B;C]$ in block-row notation. The actual law is $Px+Qy$. Lean checks $P^2=P$, $Q^2=Q$, $PQ=QP$ directly, which proves associativity by expansion. Each supplied pair certificate consists of four $4\times4$ blocks of a candidate left inverse for $\left[\begin{smallmatrix}P_i&Q_i\\P_j&Q_j\end{smallmatrix}\right]$. Lean checks their product with that matrix is the identity. The recovered inputs give injectivity, hence bijectivity on the finite square.

3. At 625 this covers all 1,596 pairs. At 2,401 index the laws by $0,\ldots,119$, grouped by increasing $j$. The 699 base pairs are $i<k$ with $i<6$. For any larger $i$ Lean checks $R P_i=P_{i-6}R$ and $R Q_i=Q_{i-6}R$, and checks a left inverse for $R$. Thus applying $R$ to an output collision gives one for indices $i-6,k-6$ on transformed inputs. Induction on $i$ and injectivity of $R$ eliminate the collision. See [Orth.Seven.transform and pair](Maximum2401.lean).
4. Each $4\times4$ matrix is stored in a 48-bit word with entries in row order, three bits per entry, least significant first. The four blocks of each inverse are concatenated in row order. For fixed $i$ the certificates are packed in increasing order of the second label. [Block625](Block625.lean) and [Block2401](Block2401.lean) define the decoder. [Inverses625](Inverses625.lean) and [Inverses2401](Inverses2401.lean) use `decide +kernel`. Python produces data and independent checks. It supplies no proof axiom. The formal proof takes the decoded $P,Q$ as its definition of the operations. Regeneration checks their link to the human-readable triples.

Distinct labels give distinct laws, since two equal laws would have paired image in the diagonal. The formal [set-cardinality transfer](SetMaximum.lean) checks this step and identifies the indexed and set-based attainable sizes. Transport along any bijection gives the result on every ground set of the required size.

## Which labelled families attain equality?

Write $(a,b,h)$ in the order of the two ideal counts and the group size. The counts are intrinsic to each multiplication. A Rees chart consists of a bijection $d(x)=(A(x),C(x),B(x))$ from $X$ to $I\times G\times J$, where $G$ is a group, and a matrix $P:J\times I\to G$. Its law in these coordinates is
$$
(A(x),\,C(x)P(B(x),A(y))C(y),\,B(y)).
$$
The sizes of $I,J,G$ are $a,b,h$. Balance and associativity give such a chart directly by [Orth.full_coordinates](OrthGeneral.lean). In brief, at an idempotent $e$ use $C(x)=exe$, choose the unique $i_x\in xX$ with $ei_x=e$, and the unique $j_x\in Xx$ with $j_xe=e$. Then $i_xex=x=xej_x$ by cancellation on the appropriate ideals. This gives $x=i_xC(x)j_x$ and $P(j,i)=ejie$. The representation of balanced finite semigroups also follows from classical results on supports of idempotent probability measures, reviewed in [Schwarz (1964), p. 121](https://dml.cz/bitstream/handle/10338.dmlcz/100605/CzechMathJ_14-1964-1_9.pdf#page=2).

### Order 2,401

The parameter sum is at least 63 per law since $abh=7^4$. Equality requires a permutation of $(49,7,7)$. The three budgets together allow only $3(2400+120)=120\cdot63$, so every law has this profile and every axis sums to 2,520. Therefore each axis has exactly 40 occurrences of 49. The local groups are abelian.

In fact every law can be given a chart with $P=1$. Here is the rigidity argument. For distinct $x,y$ at most one law $f$ can satisfy $f(x,s)=f(y,s)$ for even one $s$. Otherwise a second law $g$ has the same equality at $t$. Find $u,v$ with $f(u,v)=s$, $g(u,v)=t$. In each law $u$ belongs to the corresponding right ideal $sX$ or $tX$. Associativity transports both equalities to the argument $u$, contradicting orthogonality. For any fixed argument $t$ the corresponding classes through $x$ have sizes $b_i$. Since $\sum_i(b_i-1)=2400$, all $y\ne x$ are accounted for. By uniqueness, a collision at one argument holds at all arguments for that law. In particular $(xe)e=xe$ gives $(xe)y=xy$. Thus the coordinate $exe$ multiplies without a sandwich entry. See [OrthTight](OrthTight.lean), [OrthRect](OrthRect.lean) and [Profile2401](Profile2401.lean).

**Parametrization.** Take 120 such direct charts, with 40 of each type. For two charts use their paired labels $A,B,C$ and the direct product of their groups. Form
$$
U=\{C(x)^{-1}C(z):x\ne z,\ A(x)=A(z)\},\qquad
V=\{C(y)C(w)^{-1}:y\ne w,\ B(y)=B(w)\}.
$$
Require $U,V$ disjoint and neither containing the identity. These conditions are necessary and sufficient, by comparing outputs on $(x,y)$ and $(z,w)$. When one input agrees, the other difference must be the identity. When both differ, the differences must agree. Conversely each forbidden event gives such a collision. This gives every labelled extremizer, with possible repetitions of the same presentation. See [Orth.chart_test](OrthCharts.lean) and [Orth.order2401_classification](Profile2401.lean).

### Order 625

Each parameter sum is at least 35. The three budgets leave $3\cdot681-57\cdot35=48$ above that minimum. The allowed shapes are permutations of $(25,5,5)$ and $(25,25,1)$, with at most three of the latter. All other triples cost at least 131. With $D$ entries of size 25 and $Z$ singletons on one axis its sum is $285+20D-4Z\le681$. Therefore $D\le19+Z$, with strict inequality for $Z\ge2$. Summing gives equality since the total number of 25s is 57 plus the total number of ones. Each axis has either 19 large entries and no singleton or 20 large entries and one singleton. [Profile625](Profile625.lean) proves all these restrictions.

Here use the more general test in [Orth.Atlas.test_iff](OrthAtlas.lean). Choose 57 Rees charts. For a pair combine labels, groups and matrices componentwise, using the same letters for the combined maps. Form
$$
U_{b,b'}=\{C(x)^{-1}C(z):A(x)=A(z), B(x)=b, B(z)=b'\},
$$
$$
V_{a,a'}=\{C(y)C(w)^{-1}:B(y)=B(w), A(y)=a, A(w)=a'\}.
$$
For $u\in U_{b,b'}$, $v\in V_{a,a'}$ require
$$u=P(b,a)vP(b',a')^{-1}\implies b=b',\ a=a',\ u=v=1.$$
The antecedent is exactly equality of paired middle coordinates, and the conclusion forces equality of both inputs by chart injectivity. This parametrization is necessary and sufficient. We do not know whether all such laws at 625 must be rectangular. A [further argument](Rigidity625.md) bounds the possible exceptions. Neither parametrization counts isomorphism classes.

## Reproducing the results

Run `bash verify.sh` in this directory. [The script](verify.sh) runs [Check625.py](Check625.py) and [Check2401.py](Check2401.py) with Python 3.10 or later, compares regenerated matrices byte for byte, and compiles the [30 proof modules](Modules.txt) serially in a new build directory. Each Lean invocation uses two threads, a 150-second timeout and warnings as errors. [Audit.lean](Audit.lean) prints dependencies for 42 declarations, and [audit.py](audit.py) checks the list, order and permitted axioms. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. [Recheck.txt](Recheck.txt) records the fresh run.

The compiler was Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), with existing dependencies from [Lean Pool fe4ae180](https://github.com/LeanPool/lean-pool/tree/fe4ae180880786344abaeff253be34ce33a7915b) and [Mathlib fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). To use an existing equivalent installation elsewhere, supply `ALGEBRA_LEAN_BIN` and `ALGEBRA_LEAN_PATH` as absolute paths, the latter colon-separated. No package installation is performed. The original archives were left unchanged.

**Status.** The paper asks for all orders. This AI-assisted work proves two more exact cases and structural restrictions. Earlier work in this lane proved the fourth-power bound and attained it at 16 and 81. The source search covered the paper, its arXiv identifier, combinations of orthogonal associative and semigroup operations, the specific orders and bound, the local Lean Pool and Mathlib. No earlier matching construction was located. Negative searches are incomplete. These results have not been externally reviewed or submitted in this pass.


### Portable setup
Install Lean using the pinned lean-toolchain. A Lake package and pinned manifest are included for dependency setup; a fresh network installation was not tested. Run lake build and lake env lean Audit.lean, or pass preinstalled dependency paths to the verification script as described above. The verification script needs POOL_ROOT pointing to the pinned shared installation, or both ALGEBRA_LEAN_BIN and ALGEBRA_LEAN_PATH.

## Prime fourth powers: uniform results

See [Uniform/README.md](Uniform/README.md) for checked bounds on every odd prime fourth power, exact equality-profile requirements for primes at least 17, and the separately labelled written asymptotic argument for primes congruent to 3 modulo 4. The earlier exact results remain unchanged. The new subdirectory is a standalone checksum-verified proof packet with its own verification entry point; shared proof modules are unchanged copies.

## All-prime asymptotics and exact sixth powers

Two additional independently checked Lean snapshots strengthen the fourth-power work and include a new exact family:

- [Limit](Limit/README.md): M(p^4)/p^2 tends to 3 as p tends to infinity through all primes, including a fully formal asymmetric construction for p = 3 mod 4. The finite lower bound for p >= 7 in that residue class is 3p^2 - 6p log p - 9p. The general exact fourth-power maximum remains open.
- [Sixth](Sixth/README.md): M(p^6) = p^4 + p^2 + 1 for every prime p, together with explicit coordinate criteria for all labelled extremizers. This is not a classification up to isomorphism.

The snapshots contain overlapping dependencies and are independently reproducible; see their separate checksums and replay logs. No historical priority is claimed.

