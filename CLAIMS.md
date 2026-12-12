# Statement map and proof guide

All names are in `Near`. The [generated transcript](verification/statements.txt) is the authoritative list of definitions and public theorem types. The table identifies the mathematical claims made here, including specializations. Proof sketches below unpack their Lean proofs. The historical assertions in [PRIORITY.md](PRIORITY.md) are bibliographic comparisons.

## From the definitions to the target

For $n>0$, `IsSigma n s` enumerates every natural divisor exactly once and sums the list to $s$. Zero cannot divide such an $n$. A prime is at least two and satisfies Euclid's product property. `OmegaLE n k` covers all prime divisors by a list of length at most $k$. Extra entries or repetitions cannot lower the minimum length. `OmegaEq` sets that minimum equal to $k$. See [Basic](Near/Basic.lean), [Arithmetic](Near/Arithmetic.lean) and [Near](Near.lean).

In particular `sigma_exists`, `IsSigma.unique`, `sigma_mul_power`, `factor` and `sigma_good` derive existence, uniqueness and the product formula from divisor enumeration. The input never has to supply an unverified factorization. `Witness n d` includes $0<d<n$, $d\mid n$ and the divisor sum $2n+d$. [`witness_ratio`](Near/Reduction.lean) proves the cross-multiplied ratio, $D\ge2$ and $D\mid n$ for $D=n/d$.

For a fixed $k$, `RenChen k` asserts a common natural-number bound on $n$ for **every** $n,d$ with `Witness n d` and `OmegaEq n k`. This encodes finiteness over the natural numbers. The library proves a reduction of this proposition, with the original range $k\ge3$.

## Research claims

| Scope and conclusion | Lean source |
|---|---|
| For all natural $k,B$, every witness with $\omega(n)\le k$ above $C(k,B)$ has $D>B$, a two-power divisor above $B$, and no odd prime divisor at most $B$. | [`escape`](Near/Reduction.lean), [`cap`](Near/Bounds.lean) |
| Under the same prime-count bound, $U\le B$, $D\le B$, or an odd prime divisor $\le B$ each suffice for $n\le C(k,B)$. If $v_2(n)\le A$, use $B=2^A$. For odd $n$ use $B=1$. | [`twoPart_bound`, `quotient_bound`, `odd_prime_bound`, `bounded_exponent` and `odd_bound`](Near.lean) |
| With $n=Um$ and $m$ odd, $m>1$. Its least prime $p$ exists. For $r\ge\omega(m)$, $(2U-1)D\le(D+U)p<rU(2D+1)$ and $\min(D,U)\le p<r\min(2D+1,2U)$. Equality in the first lower bound holds iff $m=p$. | [`odd_part_nontrivial`, `least_exists`, `scale_bounds`, `scale_interval`, `lower_equality`](Near/Scale.lean). Here the source variable `k` bounds $\omega(m)$. |
| Any divisor $p>1$ of $m$ satisfies the first lower bound. If $D\le U$, each odd prime of $n$ is at least $D$, and $D$ is a two-power or $D=m=U-1$ is prime with $d=U$. | [`odd_divisor_bound`, `short_prime`, `short_classification`](Near/Quotient.lean). No bound on $\omega$. |
| For any witness with $D\le U$, if $n$ and $2D+1$ share a prime, $2D+1$ must itself be prime and divide $n$. Sharing a prime is equivalent in this range to $D=2$, $n=400u$, $d=200u$, $961\sigma(u)=1000u$ for some $u>0$. | [`overlap_prime`, `overlap_iff`](Near/Quotient.lean) |
| For any prime $q=2^h+1$, $h\ge2$, and any $n>0$, the conjunction $q\mid n$ and $I(n)=2q/(q-1)$ is equivalent to $q=5$, $n=400u$, $I(u)=1000/961$ for some $u>0$. Equivalently, with a specified redundant divisor and $(q-1)d=2n$, include $d=200u$ on the right. | [`fermat_ratio_iff`, `fermat_near_iff`](Near/Local.lean). The latter has $q\mid n$ on the left too. |
| Every positive $u$ of that index has no divisor from 2 to 24. With $31^e$ exactly dividing $u$, $e\ge6$ and none of $2,3,5,11$ divides $e+1$. | [`residual_constraints`](Near/Local.lean) |
| Fix $k\ge3$ and $B\ge2$. Every witness of exact count $k$ above the cutoff lies in `Region`. Finiteness at this $k$ is equivalent to boundedness in that region. | [`remaining` and `reduction`](Near.lean). Both alternatives are specified in the [README](README.md). |

## Why the finite cutoff works

Write $V(L)$ and $S(L)$ for the product of the prime powers in a list $L$ and the product of their divisor sums. Also put $P(L)=\prod p$ and $Q(L)=\prod(p-1)$ over its bases. Their Lean names are `val`, `sig`, `top` and `bot`.

**An empty interval.** Record $D$ and both $p$ and $p^e$ for every prime power. There are at most $2k+1$ entries. Starting at $B+2$, let $y$ follow $x$ by the recurrence in the README. [`hole`](Near/Bounds.lean) finds an interval $(x,y]$ containing no recorded entry with $x\le x_{2k+1}$. An occupied interval consumes at least one entry. [`group_factors`](Near/Bounds.lean) permutes the factor list into $F,T,R$ according as the full power is at most $x$, the base alone is at most $x$, or the base exceeds $y$.

**Exact rounding.** Keep the true factors of $F$, replace the abundancy factors of $T$ by $p/(p-1)$, and those of $R$ by 1. Keep $2+1/D$ for $D\le x$ and use 2 otherwise. Put $M=(k+1)x^k(2x+1)+k+2$. The errors are controlled multiplicatively. For a tall factor the ratio between approximation and truth is $p^{e+1}/(p^{e+1}-1)$. For a far factor the ratio between truth and approximation is at most $p/(p-1)$. Each is at most $1+1/(2M)$, as is the large-$D$ correction. [`close_step`](Near/Rounding.lean) keeps the product of $j$ corrections between 1 and $1+j/M$. The proofs use only integer comparisons.

After cross multiplication, the right integer is at most $x^k(2x+1)$ by `bound_product` and `bound_bot`. The corrections on either side cannot move one integer past its neighbor. [`rounding` and `freeze`](Near/Rounding.lean) give the exact identities

$$\frac{S(F)}{V(F)}\frac{P(T)}{Q(T)}
=\begin{cases}2+1/D & D\le x, \\ 2 & D>y.\end{cases}$$

**Parity and the largest base.** If $2$ is absent from $T$, it is also absent from $R$. Cancel the $F$ factors using the original equation. For $D>y$ the two sides have opposite parity. For $D\le x$ one gets $S(T)S(R)Q(T)=V(T)V(R)P(T)$. Thus $T$ is empty and $S(R)=V(R)$ forces $R$ empty. This is [`odd_case`](Near/Parity.lean). In this case $n\le x^k$.

If $2$ belongs to $T$ and $D>y$, the factor 2 exhausts the right side. [`vanish`](Near/Reduction.lean) forces $F$ and the rest of $T$ empty. This gives the three conclusions of `escape`. If $D\le x$, remove the two-power from $T$. Parity forces a remaining base. Its largest base $q$ divides $2D+1$, since it divides neither $V(F)$ nor any remaining predecessor $p-1$. But $2q/(q-1)\le2+1/D$ forces $q\ge2D+1$. Equality leaves just that base and no $F$. Now $D\mid n$ and every odd prime of $n$ exceeds $D$, so $D$ is a power of two. See [`extreme`](Near/Extreme.lean). The local obstruction below forces $2^a=16$, contradicting $2^a>y\ge32$. [`exclude_fixed` and `analyze`](Near/Reduction.lean) complete this step.

## The local obstruction

Suppose $q=2^h+1$ is prime, $h\ge2$, $q\mid n$ and $I(n)=2q/(q-1)$. Extract $n=2^a q^b u$ with $u$ coprime to $2q$ and $b>0$. Write $A=2^{a+1}-1$ and $G=\sigma(q^b)$. One obtains

$$AG(q-1)\sigma(u)=(A+1)((q-1)G+1)u.$$

In [Local](Near/Local.lean) parity gives $a+1\ge h$. At equality $A=q-2<G$. Cancelling $2^h$ gives $u=AGw$ and $\sigma(u)=u+Gw+w$, incompatible with the distinct divisors $u,Gw,Aw$.

For $a\ge h$, [`fermat_obstruction`](Near/Fermat.lean) starts with this cross-multiplied equation, even without the coprimality hypothesis on $u$. The ratio excludes $3\mid u$ and hence $3\mid AG$. If $q\mid A$, then $4\mid a+1$ and $3\mid A$. If $G$ is even, pairing consecutive terms forces $(q+1)/2\mid G$, hence $3\mid G$. Also $q\nmid G$. Thus $AG\mid u$. If $A\ne G$, putting $u=AGw$ gives four distinct divisors $w,Aw,Gw,AGw$ whose sum already exceeds the prescribed $\sigma(u)$.

In the remaining collision $A=G$, [`collision`](Near/Collision.lean) forces $q=5$ and $31\mid G$ by modular arithmetic. The divisor 31 gives too large an index if $G\ge62$. Thus $A=G=31$, $a=4$, $b=2$ and $31^2\mid u$. Substitution gives the residual equation. Conversely that equation excludes both 2 and 5 from $u$ by the divisor bound, allowing multiplication by $400$. For the exponent restrictions, extracting $31^e$ shows that divisors $2,3,5,11$ of $e+1$ would force respectively $32,3,11,23$ to divide $\sigma(31^e)$. The residual equation and the absence of small divisors exclude these possibilities.

## The least prime and the quotient

For a divisor $p>1$ of $m$, the contributions of $m$ and $m/p$ give $p\sigma(m)\ge(p+1)m$. Equality leaves no other divisors, forcing $m=p$. For the least prime $p$, [`union_bound`](Near/Scale.lean) proves $p(\sigma(m)-m)<r\sigma(m)$ by induction on the prime powers of $m$. Substitution of $I(m)=U(2D+1)/(D(2U-1))$ gives the two inequalities.

When $D\le U$, any odd prime dividing $D$ must be at least $D$, hence equal to $D$. The lower bound with this prime yields $U\le D+1$. Since $D$ is odd in this case, $U=D+1$ and the equality case gives $m=D$. Any prime common to $n$ and $2D+1$ is also at least $D$. Its odd cofactor in $2D+1$ must be 1. The case $m=D$ cannot have this common factor, so $D$ is a power of two. Apply the local result with $q=2D+1$. This proves [`overlap_iff`](Near/Quotient.lean).

Finally $k\ge3$ excludes the prime odd part in the exceptional case of `short_classification`. The common-factor case has $D=2$, which fails $D>B$ when $B\ge2$. This proves the region restriction. A bound $N$ there gives the global bound $\max(N,C(k,B))$ by [`reduction`](Near.lean). The missing step is precisely such a bound on that region.
