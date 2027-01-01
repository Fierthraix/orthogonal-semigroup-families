# The leading constant for primes congruent to 3 modulo 4

**Formalized in Lean.** The complete bounds are [fixed_deletion](Leading.lean), [sharp](Leading.lean) and [log_lower](Leading.lean). This account gives their mathematical argument. The [proof guide](README.md) also explains a shorter formal route to the limit.

Let $p\ge7$ be prime with $p\equiv3\bmod4$, $n=p(p-1)$ and $k=(p+1)/2$. We obtain
$$M(p^4)\ \ge\ 3n\frac{k}{(k+1)^{1+1/k}}\ \ge\ 3p^2-6p\log p-9p.$$

A second bound, valid for every integer $0\le m\le n$, is
$$M(p^4)\binom{n}{m}\ \ge\ 3n\left[\binom{n-1}{m}-\binom{n-1-k}{m}\right].$$
Here $\binom{a}{b}=0$ if $b>a$. The logarithm is natural.

## The mixed test

Use the four-dimensional space $V=M_2(\mathbb F_p)$, with $Q(x)=\det x$ and symmetric pairing $\beta(x,y)=\operatorname{tr}(\operatorname{adj}(x)y)/2$. View $V$ as the space of linear forms on the input space. An ordered direct sum $(T,B,C)$, of dimensions $2,1,1$, specifies a law by applying each of its forms to the first input, second input, or sum respectively. The output is uniquely determined by these values, and associativity follows coordinatewise. We also use cyclic rotations of the three slots. Write $D=\langle B,C\rangle$, using $B,C$ also for chosen representatives.

For a pair of such decompositions, the stacked output matrix has independent rows precisely when corresponding slots are disjoint and the three sums of corresponding slots have zero common intersection. Indeed a dependence has slot sums $X,Y,Z$ with $X+Z=Y+Z=0$. Simultaneous rotation of slots therefore preserves the test. In an aligned pair, disjointness of both $D$ planes and both $T$ planes suffices.

For a mixed pair $(T_i,B_i,C_i)$ and $(B_j,C_j,T_j)$ use a possibly asymmetric bilinear form $F$ satisfying
$$T_i=\{y:F(D_i,y)=0\},\qquad T_j=\{x:F(x,D_j)=0\},\qquad F(x,x)=Q(x).$$
Require $F(C_i,B_i)=F(C_j,B_j)=0$, opposite nonzero square classes for $Q(B_i),Q(C_j)$, and $B_j\notin T_i$, $C_i\notin T_j$. Write $a,b,c,d$ rowwise for the cross matrix against $(B_i,C_i)$ and $(B_j,C_j)$, and $e=ad-bc$. Corresponding slots are disjoint. A common vector $Z=\alpha B_i+\gamma C_j$ must belong to $T_i+B_j$ and $C_i+T_j$. This gives, for some $s,t$,
$$\alpha Q(B_i)+\gamma b=sa,\qquad \gamma d=sc,\qquad
\alpha a=tc,\qquad \alpha b+\gamma Q(C_j)=td.$$
Eliminating $s,t$ gives
$$c Q(B_i)\alpha-e\gamma=0,\qquad e\alpha-c Q(C_j)\gamma=0.$$
Thus $e^2-c^2 Q(B_i) Q(C_j)=0$ would require $e=c=0$, contradicting the two excluded incidences. This proves the mixed test.

## Three matrices

Take $z^2+w^2=-1$. Both entries are nonzero since $-1$ is a nonsquare. Set $D_0=1+4z^2\ne0$, $t=-2z^2/D_0$, $d=1+2t=1/D_0$. Then
$$2td=-(2z/D_0)^2,\qquad (1+t)^2-d^2=-(2zw/D_0)^2$$
are nonsquares. Take $x,y$ satisfying $x^2+2t(1+y)y=-2t$. Such a pair exists since the possible values of $x^2$ and $-2t-2t(1+y)y$ each form a subset of size $(p+1)/2$. These steps are in [AsymParameters.lean](AsymParameters.lean).

Choose traceless matrices
$$a=\begin{pmatrix}0&-2t\\1&0\end{pmatrix},\qquad
b=\begin{pmatrix}x&2t(1+y)\\y&-x\end{pmatrix},\qquad c=-a-b.$$
Under $\langle a,b\rangle=\operatorname{tr}(ab)/2$ all three have norm $\lambda=-2t$ and pairwise inner product $t$. They are distinct since $3t\ne0$.

Write $A=I+a$, $B=I+b$, $C=I+c$. All have determinant $d$ and trace 2. Since $\operatorname{tr}(AB)/2=1+t$, $E=\mathbb F_p[AB]$ is a quadratic field. With $K=AB-I$,
$$ KA=BK=-dc,\quad KAC=CBK,\quad \det K=2td,\quad \operatorname{tr}(AK)=\operatorname{tr}(BK)=0.$$
Indeed $ABA=\operatorname{tr}(AB)A-d\operatorname{adj}B$ by Cayley–Hamilton and similarly for $BAB$. We have $\det K=2td$ nonsquare. These identities hold under cyclic permutation.

## The three systems of planes

For the family indexed by $(A,B,C)$ take all planes $D=Ev$, $v\in GL_2(\mathbb F_p)$, with $T=(BD)^\perp$ for $\beta$. The nonzero parts of these planes are right cosets of $E^\times$, so they partition the invertible matrices. Their number is $(p^2-1)(p^2-p)/(p^2-1)=n$. Also $BE=\operatorname{adj}(A)E$ since $\operatorname{adj}(A)AB=dB$ and both sides are translates of the field. Hence $T$ is both the right perpendicular to $D$ for $F_B$ and the left perpendicular for $F_A$, where $F_R(x,y)=\beta(Rx,y)$. Each of these forms agrees with $Q$ on the diagonal since $\beta(Rx,x)=\frac12\operatorname{tr}(R)\det x$. Also $\beta(Rx,y)=\beta(x,\operatorname{adj}(R)y)$. Under an identification of $E$ with the multiplication maps of the quadratic field, $E^\perp$ consists of the conjugate-linear maps. Indeed $\mathbb F_p^2$ is a one-dimensional $E$-space. In a basis $1,\omega$ with $\omega^2$ nonsquare in the base field, conjugation $J$ is diagonal with entries $1,-1$. Every map in $EJ$ has trace zero, and so does its product on the left by the adjugate of any element of $E$. This proves $E^\perp=EJ$ by dimension. Its nonzero maps are invertible. Since $T=B E^\perp v$, the family of $T$ planes is exactly the family of right translates of $\mathbb F_p[BA]$ by invertible matrices, since $B E B^{-1}=\mathbb F_p[BA]$ and left or right multiplication by an invertible matrix scales $\beta$ by its determinant. These planes are also pairwise disjoint outside zero.

Choose in each $D$ an invertible projective point $u$ of square determinant. Use $B_D=u,\ C_D=Ku$. The vectors form a basis of $D$ because $K$ is nonscalar. Their determinant signs are opposite. In addition $F_R(C_D,B_D)=\frac12\operatorname{tr}(RK)\det u=0$ for $R=A,B$. Since the restriction of $F_B$ to $D$ is triangular with nonzero diagonal, $D\cap T=0$. Rotate $(T,B_D,C_D)$ zero, one or two places to the left for $(A,B,C),(B,C,A),(C,A,B)$ respectively. Successive families meet the mixed test using $F_B,F_C,F_A$, once the excluded incidences are secured.

## Coupling the three systems

For the family $(A,B,C)$ the preceding and following heavy planes are the translates of $E_-=\mathbb F_p[AC]$ and $E_+=\mathbb F_p[CB]$, respectively. Since $KAC=CBK$, left multiplication by $K$ is a bijection between these two systems. The fields $E$ and $E_-$ are distinct. The traceless parts of $AB,AC$ have equal inner product $\lambda+t=-t\ne0$ with $a$ by $a^2=\lambda I$. If proportional they would coincide, contradicting $b\ne c$.

Thus the $k$ square-determinant projective points on each $D$ (half the $p+1$ points by the surjectivity of the quadratic norm) lie in $k$ distinct preceding heavy planes, since distinct quadratic subfields intersect in the scalars. More explicitly, if $x,y$ lie in both planes and are nonzero then $xy^{-1}\in E\cap E_-=\mathbb F_p I$. Multiplication by $K$ already exchanges determinant signs on $D$, so half of its projective points have square determinant.

Index the three systems by $0,1,2$ in the order given above. Put
$$K_0=AB-I,\qquad K_1=BC-I,\qquad K_2=CA-I.$$
Left multiplication sends heavy planes along the cycle $2\xrightarrow{K_0}1\xrightarrow{K_2}0\xrightarrow{K_1}2$. The composition $K_1K_2K_0$ commutes with $AC$ by the three intertwining identities. It belongs to $E_-^\times$, since any endomorphism commuting with $AC$ is linear on a one-dimensional $E_-$-space. Thus it fixes every heavy plane of system 2 setwise. This partitions the $3n$ heavy planes, with their system labels, into $n$ triples.

For a label $D$ let its own triple contain its heavy plane $T$. Each of its $k$ candidate points $u$ gives a blocking triple containing the preceding heavy plane through $u$ and the following one through $Ku$. These triples are distinct. **None is the label's own triple.** In system 0 the preceding plane of its own triple is
$$K_1T=K_1BE^\perp v=-d a E^\perp v.$$
If this met $D=Ev$ nontrivially, we would have $a\in E^\perp$, since any invertible element of $E^\perp=EJ$ also has inverse in $EJ$. Yet $\beta(a,AB)=-\operatorname{tr}(aAB)/2=t\ne0$. The other systems follow by cyclic permutation.

## Deletion and bounds

Delete some triples, retaining an individual label if its own triple remains and at least one blocking triple was deleted. Use any candidate from a deleted blocking triple. The required excluded incidences now hold for every consecutive pair. Two labels in the same system use skew $D$ and $T$ planes, and two in different systems pass the mixed test. Thus this is a family on $p^4$ points. The labels give distinct laws since equality of two laws would make their paired outputs diagonal.

If each triple is independently kept with probability $x$, a label survives with probability $x(1-x^k)$. Taking $x=(k+1)^{-1/k}$ and using the expectation gives the first bound. In particular
$$x(1-x^k)=\exp(-\log(k+1)/k)\,\frac{k}{k+1}\ge 1-\frac{\log(k+1)}{k}-\frac1{k+1}.$$
Since $3n/k<6p$ and $k+1\le p$, the loss from $3p^2$ is at most $6p\log p+9p$.

Alternatively a label survives exactly $\binom{n-1}{m}-\binom{n-1-k}{m}$ of the $\binom n m$ choices of $m$ deleted triples. Averaging proves the second bound. The formalization first proves this fixed-size count, then averages the inequalities via the binomial theorem. This produces the same expression as independent deletion.

[Check.py](Check.py) independently constructs the three systems at $p=7,11,19$, tests the triple permutations and candidate incidences, makes a greedy selection and checks row ranks. See [Check.txt](Check.txt) for the precise extent of the finite checks. These tests serve as diagnostics only.
