# At most seven nonrectangular operations at order 625

**Written argument.** This supplements the [exact maximum](README.md). The maximum and the parameter inequalities are verified in Lean. The following additional bound on the number of exceptional multiplications has been reviewed mathematically and is outside that Lean audit.

Use the coordinate notation of the main note. For each operation $f$ and fixed $u$ partition $X$ by equality of $f(u,y)$ as $y$ varies. Each block has size $a_f$. A pair of distinct elements belongs to such a block for at most one operation, even when the fixed arguments differ, by the reversed version of [Orth.same_row](OrthTight.lean). Indeed, given $f(s,y)=f(s,z)$ and $g(t,y)=g(t,z)$, use orthogonality to find $u,v$ with $f(u,v)=s$, $g(u,v)=t$. Then $v$ belongs to the principal left ideals of $s$ and $t$ respectively. Associativity transports both equalities to $v$.

For each $y$, let $L_f(y)$ be the union of its blocks over all fixed arguments. Thus $\sum_f(|L_f(y)|-1)\le624$. By the [parameter constraints](Profile625.lean), $\sum_f(a_f-1)$ is 608 or 624. Hence
$$\sum_f(|L_f(y)|-a_f)\le16.$$

**Large blocks.** Suppose $a_f=25$ and consider two blocks $C,C'$ through $y$ for this operation. Their union has size at most 41, so their intersection has size at least nine. Choose one partition for each of 18 other operations with parameter 25. Each has 25 blocks of size 25. Both $C$ and $C'$ meet each block of any chosen partition in at most one point, hence exactly one. If $z\in C\setminus C'$, its block in each chosen partition hits $C'$ outside $C$. The resulting 18 points are distinct, since otherwise a pair involving $z$ is repeated. This bounds $|C\cap C'|$ by seven, a contradiction.

Consequently the partition of the second input is independent of the first. This implies $xey=xy$ for every idempotent $e$, by transporting $e(ey)=ey$ from the first argument $e$ to $x$. It gives a rectangular group chart as in the main note. Apply the reversed argument when $b_f=25$. Thus only profile $(5,5,25)$ can be nonrectangular.

**Small blocks.** In a nonrectangular operation of that profile consider its Rees matrix. Two columns $i,i'$ are equivalent if $P(j,i')^{-1}P(j,i)$ is independent of $j$. This is an equivalence relation by multiplication and inversion. If all columns were equivalent, $P(j,i)=U(j)V(i)$, and replacing the group coordinate $g$ of $(i,g,j)$ by $V(i)gU(j)$ would give a rectangular group. So partition the equivalence classes into two nonempty parts. The corresponding split of the five column labels has sizes $1,4$ or $2,3$.

Fix $y$ of label $i$. For any other label $i'$, equality of $f(u,y)$ and $f(u,z)$ forces the last label of $z$ to equal that of $y$, and its group label to be $P(j,i')^{-1}P(j,i)C(y)$ with $j=B(u)$. All such $j$ occur. Each label opposite $i$ in the split therefore gives at least two possible partners rather than the one already counted in the block. Thus $|L_f(y)|-5$ is at least the size of that opposite part.

**Moment argument.** Suppose eight such operations exist and choose eight. Let $t$ splits have type $1,4$ and $u=8-t$ have type $2,3$. For uniform $y$, let $X,Y$ count the small parts containing its label in the two types. Then
$$t+2u+3X+Y\le16.$$
The column labels $A_f(y)$ are uniform and pairwise independent because orthogonal outputs on independent uniform inputs are independent uniform points and their first labels depend only on the first input. Thus
$$
E X=t/5,\quad E Y=2u/5,\quad
E[X(X-1)]=t(t-1)/25,\quad E[XY]=2tu/25.
$$
For $u\ge5$ the expectation of the left side exceeds 16. For $u=3,4$ the inequality forces $X\le1$, contradicting the positive second factorial moment. For $u=0,1,2$ one has $X\le2$, so $E[X(X-1)]\le EX$, giving $t\le6$. Only $t=6,u=2$ remains. Equality in this expectation forces $X\in\{0,2\}$, and at $X=2$ the pointwise budget forces $Y=0$. This contradicts $E[XY]>0$. Hence there are at most seven.

