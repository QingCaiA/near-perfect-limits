# Effective bounds for near-perfect numbers

[中文摘要](RESULTS.zh-CN.md) · [Proof and claim map](CLAIMS.md) · [Prior work and search record](PRIORITY.md) · [Lean statements](verification/statements.txt)

**Partial resolution of [Ren and Chen, Conjecture 1.3](https://doi.org/10.1017/S0004972713000178) (2013).** For each fixed $k\ge3$, are there only finitely many near-perfect numbers with exactly $k$ distinct prime factors? We give a computable bound on three overlapping parts of the problem and a reduction for the remaining integers. The unrestricted conjecture remains open in this work.

A positive integer $n$ is near-perfect if a proper divisor $d$ satisfies $\sigma(n)=2n+d$, where $\sigma$ sums all positive divisors. Write

$$n=U m,\quad U=2^a,\quad m\text{ odd},\qquad D=n/d,\qquad I(n)=\sigma(n)/n.$$

Thus $I(n)=2+1/D$. Write $\omega(n)$ for the number of **distinct** prime divisors.

## One bound for three conditions

Fix natural numbers $k,B$. Suppose $\omega(n)\le k$. **Any one** of the following conditions gives $n\le C(k,B)$.

- $U\le B$.
- Some odd prime divisor of $n$ is at most $B$.
- $D\le B$.

To compute $C$, start at $x_0=B+2$. For $i=0,\ldots,2k$ set

$$x_{i+1}=2\big((k+1)x_i^k(2x_i+1)+k+2\big)+x_i+32,\qquad C(k,B)=x_{2k+1}^k.$$

The bound is large. Its purpose is to make finiteness uniform in all unrestricted prime bases and exponents. See [`escape`](Near/Reduction.lean) and [the individual bounds](Near.lean). For example, fixing a bound $A$ on the exponent of 2 gives the same cutoff $C(k,2^A)$ for odd and even solutions together.

## What remains to prove

Fix $k\ge3$ and any cutoff $B\ge2$. It suffices, and is necessary, to establish boundedness for the near-perfect numbers with $\omega(n)=k$ satisfying **all** of the following.

1. $D>B$, $U>B$, and every odd prime factor of $n$ exceeds $B$.
2. Either $D>U$, or $D\le U$ with $D$ a power of two and $\gcd(n,2D+1)=1$.

[`remaining` and `reduction`](Near.lean) give the cutoff for the complement and the exact equivalence. Neither branch is asserted to contain an infinite family. The quantifier over $B$ is important. The bound on the complement depends on $B$.

## Structure without a fixed prime count

Let $p$ be the least prime factor of $m$ and let $r\ge\omega(m)$. Then

$$(2U-1)D\le (D+U)p < rU(2D+1).$$

The lower equality holds exactly when $m=p$. In particular $\min(D,U)\le p<r\min(2D+1,2U)$. These estimates are proved in [Scale](Near/Scale.lean).

When $D\le U$, [Quotient](Near/Quotient.lean) proves that $D$ is a power of two or $D=m=U-1$ is prime and $d=U$. The latter family was already known. In this whole range,

$$\gcd(n,2D+1)>1\quad\Longleftrightarrow\quad D=2,\quad n=400u,\quad d=200u,\quad 961\sigma(u)=1000u$$

for some positive integer $u$. We do **not** know whether this last equation has a positive solution. [Local](Near/Local.lean) proves the precise connection to indices $2q/(q-1)$ at primes $q=2^h+1$, $h\ge2$, and restrictions on the exponent of 31 in $u$.

## Reproduce

Use [Lean 4.36.0](lean-toolchain), its bundled Std and Lake, and Python 3.12 with its standard library. There are [no third-party Lean packages](lake-manifest.json).

```sh
python verify.py
```

The driver hashes LF-normalized inputs, builds in an empty temporary directory, prints definitions, theorem signatures and axioms, checks every local declaration against an allowlist, then replays the library with a fresh kernel. Use `--record` to regenerate the checked-in logs. The underlying commands are

```sh
lean --version
lake --version
lake build
lake env lean Statements.lean
lake env lean Audit.lean
lake env leanchecker --fresh --verbose Near
```

[Build](verification/build.txt) · [26 definitions and 73 public theorem reports](verification/statements.txt) · [14 modules and 472 declarations](verification/axioms.txt) · [Fresh replay](verification/replay.txt) · [SHA-256](verification/sha256.txt)

All checks passed. The only permitted dependencies on axioms are `propext`, `Classical.choice` and `Quot.sound`. The 445 theorem declarations in the module audit include private and compiler-generated declarations. They do not represent 445 research results.

## Scope and priority

Odd fixed-count finiteness was announced by Adajar. Fixed rational abundancy has a classical theory due to Kanold and Pomerance. Almeida and Cardoso obtained the key restrictions at 5 and exclusions for three further Fermat primes. Fujita and Le proved a stronger theorem on the geometric-sum equation. See [the itemized comparison](PRIORITY.md) before attributing novelty. This is a machine-checked research contribution with no claim of peer review, worldwide priority, or first formalization.
