# At most 470 representations by balanced additive complements

For $A,B\subseteq\mathbb N_0$ write $r(n)$ for the number of ordered pairs $(a,b)\in A\times B$ with $a+b=n$.

**Theorem.** There are infinite sets $A,B\subseteq\mathbb N_0$ with increasing enumerations $(a_i),(b_i)$ starting at index zero such that

$$
1\le r(n)\le470\quad(n\ge0),\qquad
|a_i-b_i|^2\le25\min(a_i,b_i)\quad(i\ge0).
$$

In particular $a_i/b_i\to1$. Adding one to every member of both sets gives positive integers and covers every sum from two on.

[Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00758v1) answered [Erdős and Sárközy's question](https://www.erdosproblems.com/1145) negatively. Their Theorem 1.1 gives the uniform bound 47,005 and their Corollary 7.1 treats coverage at every integer. We retain their nested scales and the idea of preserving lightly occupied residue classes. The changes are a matching of old occurrences to forbidden positions, a common index for the two grids, and a count that combines two scales in 40 bands per column.

## 1. The grids

Start both sets with the same 50 numbers

$$
F=\{0,\ldots,26\}\ \cup\ \{27i:1\le i\le23\}.
$$

For $k=3,4,\ldots$ take $q=3^k$, let $p$ be the least power of two above $q$, and write $P=pq$. Letters without indices refer to the current stage. We have $27\le q<p<2q$ and $p\ge32$. The next value of $p$ is $2p$ or $4p$ since it is strictly between $3p/2$ and $6p$. Two steps later it is at least $8p$, since it exceeds $9q>4p$. Thus

$$
6P_k\le P_{k+1}\le12P_k,\qquad P_{k+2}\ge72P_k .
$$

Use offsets

$$
U=3P/4+2(p-q)+(k\bmod2),\qquad V=3P/4+(k\bmod3).
$$

There are three choices for an $A$ slot and two for a $B$ slot,

$$
a(x,s)=U+px+2qs,\quad 0\le x<35q,\quad s=0,1,2,
$$

$$
b(y,t)=V+qy+3pt,\quad 0\le y<35p,\quad t=0,1 .
$$

The choice with shift zero is called preferred. All candidates are in $[3P/4,36P)$. Indeed $U+4q\le 3P/4+2p+2q+1<P$ and $V+3p\le 3P/4+3p+2<P$ by the lower bounds on $p,q$. Within each side all candidates at one stage are distinct. Equality for two $A$ candidates implies $p\mid2(s-s')$, and equality on side $B$ implies $q\mid3(t-t')$. The shifts are too small to allow nonzero differences.

Every $A$ candidate has parity $k\bmod2$. Every $B$ candidate is $k\bmod3$ modulo three. Consecutive stages are therefore disjoint on each side. More distant stages are disjoint by the growth of $P$. Even the first stage starts at 648, beyond $\max F=621$.

## 2. Assigning the exclusions

Before the stage, maintain the following invariant. Each class modulo $q$ contains at most 35 old $A$ values and each class modulo $p$ contains at most 35 old $B$ values. It holds for $F$. In fact its first maximum is 24, and no class modulo 32 has more than two points.

Work separately in one of these classes, called a parent. On side $A$ there are 35 slots $x$ in the parent, since $p$ is a unit modulo $q$ and the slot interval has length $35q$. Every slot supplies one candidate in each of the three children modulo $3q$, since adding $2q$ cycles through the children. The preferred candidates visit each child at most 12 times. Indeed consecutive slot indices in this parent differ by $q$ and $p$ is a unit modulo three.

On side $B$ there are likewise 35 slots $y$. Each supplies both children modulo $2p$ since the step is $3p$. The preferred candidate visits either child at most 18 times, since $q$ is odd.

Let $b$ be 12 or 18 respectively. A child is **heavy** if more than $35-b$ old values lie in it. There is at most one heavy child in a parent. Match the old values injectively into the 35 slots with this rule. An old value may use any slot, except that if its child is light it may not use a slot whose preferred candidate belongs to that child.

Hall's condition holds. A subset with a value in a heavy child can use all slots in its union of choices. A subset meeting two distinct children can also use all slots in that union, because a slot prefers just one child. A nonempty subset in one light child has size at most $35-b$ and can use at least that many slots.

Each matched old value forbids the candidate in its own child at its assigned slot. At most one candidate per slot is forbidden. Every preferred candidate in a light child is still available. If a child had $h$ old values, exactly $h$ of its 35 candidates have been forbidden. Even taking all the remaining ones in that child gives at most 35 values including the old ones. This proves the next invariant, since the next moduli are $3q$ and a multiple of $2p$.

## 3. Matching the grids

Take one available $B$ candidate per $y$, preferring zero shift. Assign this $y$ to

$$
x=\left\lfloor qy/p\right\rfloor .
$$

Every $x$ has one or two preimages, because the corresponding half-open interval for $y$ has length $p/q$ strictly between one and two and is contained in $[0,35p)$. At each $x$ select as many distinct available candidates as there are preimages, again taking the preferred one if available. There are at least two choices. Pair them with the corresponding $B$ values. This makes a bijection from $A$ to $B$ together with the identity on $F$.

For every matched pair the inequalities $0\le qy-px<p$ and the shift bounds give

$$
|a-b|\le2p+2q+2.
$$

Since $(p-q)(2q-p)\ge0$, we have $p^2+2q^2\le3pq$. Also $32(p+q)+16\le3pq$ for $p,q\ge27$. It follows that

$$
4(2p+2q+2)^2\le75pq,\qquad |a-b|^2\le25\min(a,b).
$$

The inequality survives sorting. The partners of $b_0,\ldots,b_i$ are distinct members of $A$ at most $b_i+5\sqrt{b_i}$. Thus $a_i$ is at most this bound. Exchanging the roles gives the other inequality. In particular for $i>0$ the ratio differs from one by at most $5/\sqrt{b_i}$.

## 4. Coverage

We first cover the interval

$$
U+V+4P\le n < U+V+66P.
$$

Put $m=n-U-V$. Choose $x_0\in[0,q)$ with $px_0\equiv m\bmod q$ and set $y_0=(m-px_0)/q$. Then $3p\le y_0<66p$. If $y_0<35p$ take $j=0$, otherwise take $j=\lfloor y_0/p\rfloor-34$, between 1 and 31. With $x=x_0+jq$ and $y=y_0-jp$, all four pairs

$$
(x+iq,y-ip),\qquad i=0,1,2,3
$$

are in the grids and solve $pX+qY=m$.

The four preferred $A$ values are in a common parent. Their child advances by $p$ modulo three. At most one residue of $i$ modulo three can therefore be unavailable. The four preferred $B$ values share a parent and alternate children. At least one parity of $i$ has both its preferred $B$ values available. Its two indices differ by two and hence cannot both fail on side $A$. Both surviving preferred values were included at selection, giving a representation.

The next left endpoint is at most $66P+8p+3<67P$, strictly below the current right endpoint, and the endpoints tend to infinity. Coverage therefore begins at 4763. To see coverage below that point, $F+F$ contains $0,\ldots,647$ by division by 27. At $k=3$, no $B$ child is heavy and the preferred $B$ progression starts at 648 with step 27. Adding $0,\ldots,26$ fills the rest of the initial interval.

## 5. Counting all representations

If $n<1296$, at least one member of each pair must belong to $F$, giving at most $2|F|=100$ possibilities. For larger $n$ there are no pairs from $F\times F$. Classify a pair by the latest stage $k$ of either summand.

**Mixed pairs.** The other summand is from an earlier stage or from $F$. It is less than $6P$ because the preceding product is at most $P/6$ and $621<6P_3$. Thus

$$
3P/4\le n<42P .
$$

At most two consecutive stages satisfy these inequalities, since $3\cdot72/4>42$. If the later term is in $A$, fixing $s$ fixes the old $B$ residue modulo $p$ and allows at most 35 values of the old term. Each determines its partner. The other direction has two shifts and at most 35 old $A$ values per shift. In total there are at most $2(3+2)35=350$ mixed pairs.

**Same-stage pairs.** Here $3P/2\le n<72P$, again allowing at most two consecutive stages. For a fixed stage and a fixed $s$, put $i=\lfloor y/p\rfloor$. Then $0\le i<35$ and

$$
(i+3/2)P\le n<(i+38)P.
$$

Indeed $3P/4+qy\le b<P+qy$ and $a\in[3P/4,36P)$. The index $i$ determines the pair. Reducing $n$ modulo $p$ determines $qy$ and hence $y$ modulo $p$. Together with $i$ this determines $y$, at which exactly one $B$ candidate was selected.

If two stages occur, number the lower stage's bands $i+5$ and the upper stage's bands $i$. A collision would give lower index $i$ and upper index $i+5$, whence

$$
n<(i+38)P_k,\qquad n\ge (i+5+3/2)P_{k+1}\ge(6i+39)P_k,
$$

a contradiction. Thus 40 bands suffice across both stages for each $s$, giving at most $3\cdot40=120$ pairs. Adding the two counts proves $r(n)\le350+120=470$.
