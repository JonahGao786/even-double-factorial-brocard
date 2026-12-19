# Proof of the even double factorial Brocard theorem

**Mingze Gao**

Write $D_n=(2n)!!$. All logarithms are natural. Every terminating decimal denotes an exact rational number in Lean. The upstream tactic `beal_num` constructs kernel-checked proofs of bounds on transcendental functions.

## 1. Consecutive factors

[Mathlib’s double factorial](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/Factorial/DoubleFactorial.lean) satisfies $D_n=2^n n!$. If $n\ge2$ and $D_n+1=m^2$, then $m$ is odd. Set $m=2a+1$ and $b=a+1$. It follows that

$$
a>0,\qquad \gcd(a,b)=1,\qquad u=ab=2^{n-2}n!.
$$

See `to_neighbors` in [Reduction.lean](Brocard/Reduction.lean). For $n<4$, the four values of $D_n+1$ are $2,3,9,49$, respectively. The lemma `small` settles these cases.

## 2. The sextic cyclic cover

The lemma `spectral_input` in [Large.lean](Brocard/Large.lean) proves the inequality defined in [Global.lean](OAI/NumberTheory/Beal/Cyclic/Global.lean). It combines [global_of_spectral](OAI/NumberTheory/Beal/Cyclic/Bridge.lean), [Spectral.inequality](OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) and [localBridge](OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean).

For the orders $(a,b)$ and $(b,a)$, use the signed pairs $(X,Y)=(a,b)$ and $(-b,-a)$ respectively. Both satisfy $Y-X=1$. Choose $x^2=X$ and $y^2=Y$ and set

$$
z=\frac{y+x}{y-x},\qquad (y+x)(y-x)=1.
$$

[Geometry.lean](Brocard/Geometry.lean) uses the two-point set $\{z,z^{-1}\}$ and the archimedean estimates from [DegreeSixBound.lean](OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean). The numerator and denominator are units at every finite place. Use the hexagonal parameters with $q=13/4$, $\mathrm{cap}=0$ and

$$
A=\log 2+\tfrac13\log\max(a,b)+9.
$$

This gives the required lower bound $A\ge9$. For the hexagonal parameters in [Cover.lean](OAI/NumberTheory/Beal/Cyclic/Cover.lean), $\delta=\log\sqrt{3}$ and $R$ has cardinality two. Write

$$
\mathrm{budget}(q)=2\log q+2\left(\frac{q}{q-1}\log q-\log(q-1)\right)-4.83.
$$

For each order the cost satisfies

$$
\log 2+\delta+\max(0,\log 3+\mathrm{budget}(13/4))\le1.652.
$$

The two costs therefore sum to at most $3.304$. Each order also retains the constant $9$ in $A$.

### Local contributions

Estimate $z-1$ for $s=+$ and $z+1$ for $s=-$. Set

$$
r_+=0.6569,\quad r_-=0.2857,\qquad e_+=0.419,\quad e_-=0.241.
$$

For a prime $p$, let $k$ be its multiplicity in the relevant factor. Define

$$
C_s(k)=
\begin{cases}
0& k=0,\\
-1/2& k=1,\\
r_s(k/2-1)& 2\le k<4,\\
r_s k/2-e_s& k\ge4.
\end{cases}
$$

For the order $(a,b)$ the total contribution at $p$ is $g_{a,b}(p)=C_+(v_p(a))+C_-(v_p(b))-3\mathbf{1}_{p=3}$.
$g_{a,b}(p)=C_+(v_p(a))+C_-(v_p(b))-3\mathbf{1}_{p=3}$。

In [Jets.lean](OAI/NumberTheory/Beal/Jets.lean), `JBound w c d` means that the valuation of $w$ is at least $c$ and that of $D(w)$ is at least $d$ for every admissible approximate derivation $D$. The identities $z-1=2x/(y-x)$ and $z+1=2y/(y-x)$ give the required bounds $k/2$ and $k/2-1$. The factor of two in the numerator compensates for the loss of $v_p(2)$ in taking square roots. When both multiplicities vanish, a stronger estimate ensures that primes other than 3 contribute no loss.

[Local.lean](Brocard/Local.lean) uses `Local.light` when $p\ne3$ and $k=1$, and a scaled score bound for $k=2,3$. For $k\ge4$, put $t=k/2-2$ and increase the parameters from $(c,1)$ to $(c+t,1+t)$, where $c_+=2$ and $c_-=1.375$. Let $S_s$ denote the [upstream score](OAI/NumberTheory/Beal/Cyclic/Local.lean) for $q,s$. With $\sigma_+=\frac14\log(4/3)$ and $\sigma_-=\frac14\log 12$, we have

$$
S_s(c,d)=\frac{2}{q-1}\left(e^{-\sigma_s/2}\sqrt q\,\sqrt{d(2c-d)}-c\right).
$$

For $c\ge1$, we have $\sqrt{2c-1}\le c$. Squaring both sides verifies the following inequality.

$$
\sqrt{2c-1}+t\le\sqrt{(1+t)(2(c+t)-(1+t))}
$$

Substitution gives $S_s(c+t,1+t)\ge S_s(c,1)+tS_s(1,1)$. Lean verifies $S_s(1,1)\ge r_s$ and $S_s(c_s,1)\ge 2r_s-e_s$. At $p=3$, use the smaller scale $k/2-2.5$ for $k\ge5$ and the approximate derivation bound for units otherwise. A deduction of $3\log 3$ per order covers all cases at this prime.

### Combining the two orders

For $k=0$, $k=1$, $2\le k\le3$ and $k\ge4$, define $\lambda(k)$ to be $0$, $1.4713$, $0.9426$ and $0.66$, respectively. [Charges.lean](Brocard/Charges.lean) proves

$$
C_+(k)+C_-(k)=0.4713k-\lambda(k).
$$

Set $L(u)=\sum_p\lambda(v_p(u))\log p$. By coprimality, [Mass.lean](Brocard/Mass.lean) combines the two left sides into $0.4713\log u-L(u)-6\log 3$. Each right side is at most $\tfrac13\log b+10.652$, where $b=a+1$ is the larger factor. Since $b\le2a$, we have $2\log b\le\log u+\log 2$. Using $0.4713-1/3>0.1379$, $\log u\ge0$ and $2\cdot10.652+6\log3+(\log2)/3<29$, [Height.lean](Brocard/Height.lean) obtains

$$
\boxed{0.1379\log u\le L(u)+29.}
$$

## 3. Bounding the loss with six factorials

[Factorial.lean](Brocard/Factorial.lean) uses the denominators $J=\{1,2,3,6,7,43\}$ with coefficients in the same order

$$
(\alpha_d)_{d\in J}=(1.4713,-2,-1.2252,0.2826,-0.66,-0.66).
$$

Define $f(k)=\sum_{d\in J}\alpha_d\lfloor k/d\rfloor$. We claim $f(k)\ge\lambda(k)\ge0$ for every natural number $k$. Check $k<4$ directly. For $k\ge4$, write $k_d=\lfloor k/d\rfloor$ and expand

$$
f(k)=0.5287(k-2k_2)+0.2826(k-k_2-2k_3+k_6)
       +0.66(k-k_2-k_3-k_7-k_{43}).
$$

The first two parentheses are nonnegative. The last is an integer at least 1 since $1/2+1/3+1/7+1/43=1-1/1806$. Lean proves the integer inequalities with `omega`.

For each $p\le n$, we have $v_p(u)\ge\lfloor n/p\rfloor\ge1$. Since $\lambda$ is nonincreasing on the positive integers,

$$
\lambda(v_p(u))\le f(\lfloor n/p\rfloor)
\le \sum_{i\ge1} f(\lfloor n/p^i\rfloor)
=\sum_{d\in J}\alpha_d v_p(\lfloor n/d\rfloor!).
$$

The last equality follows from Legendre’s formula. For $p>n$ both sides vanish because $n\ge2$. Multiply by $\log p$ and sum over primes to get

$$
L(u)\le T(n):=\sum_{d\in J}\alpha_d\log(\lfloor n/d\rfloor!).
$$

## 4. An explicit cutoff

[Growth.lean](Brocard/Growth.lean) uses Mathlib’s bounds on the Stirling sequence. Put $F(x)=x(\log x-1)$. For $j\ge1$ we have $F(j)\le\log(j!)\le F(j)+\frac12\log j+1$.
$F(j)\le\log(j!)\le F(j)+\frac12\log j+1$。
For $x,y>0$, the inequality $\log(y/x)\le y/x-1$ implies $F(x)-F(y)\ge(x-y)\log y$. Applying it in both directions controls the rounding error. For $1\le d\le n$ this gives

$$
F(n/d)-\log n \le \log(\lfloor n/d\rfloor!)
  \le F(n/d)+\tfrac12\log n+1.
$$

Assume $n\ge18000$. Our coefficients satisfy $\sum_{d\in J}\alpha_d/d=0.66/1806<0.00037$ and $-\sum_{d\in J}(\alpha_d/d)\log d\le1.299$. Use the upper factorial bound for positive coefficients and the lower bound for negative ones to obtain

$$
T(n)\le 0.00037 F(n)+1.299 n+5.5\log n+2.
$$

We also have $\log u\ge F(n)+(n-2)\log 2$. Using $\log 2\ge0.693$ and $\log n\ge9.798$, Lean verifies

$$
(0.13753n-5.5)(\log n-9.798)\ge0
$$

This controls the $n\log n$ term in the following expansion.

$$
\begin{aligned}
0.1379\log u-L(u)-29
&\ge (0.13753n-5.5)\log n\\
&\quad -(0.13753+1.299)n+0.1379\cdot0.693(n-2)-31\\
&\ge (0.13753\cdot 8.798+0.1379\cdot0.693-1.299)n\\
&\quad -5.5\cdot9.798-2\cdot0.1379\cdot0.693-31\\
&>0 .
\end{aligned}
$$

The last lower bound simplifies to $0.00655364n-85.0801294$. It equals $32.8853906$ at $n=18000$ and increases thereafter. Thus $L(u)+29<0.1379\log u$, contradicting Section 2. [Large.lean](Brocard/Large.lean) therefore excludes every $n\ge18000$ unconditionally.

## 5. The finite certificate and conclusion

The lemma `sound_test` in [Sieve.lean](Brocard/Sieve.lean) proves that if $p=2AB+1$ is prime and $x$ is a square modulo $p$, then
$((x\bmod p)^A\bmod p)^B\bmod p$ is either 0 or 1. Indeed, if $x\equiv m^2\pmod p$, this expression is congruent to $m^{2AB}=m^{p-1}$. It vanishes when $p\mid m$ and equals 1 by Fermat’s little theorem otherwise.

[Finite.lean](Brocard/Finite.lean) uses the following ten primes in order.

```text
18803  21701  20149  23041  21019  18427  23909  19699  20353  18097
```

Let $M$ be their product. Starting at $z_4=D_4=384$, iterate

$$
z_{n+1}=2(n+1)z_n\bmod M.
$$

The invariant `State M n z` asserts both $z\equiv D_n\bmod M$ and the exclusion of every $4\le i<n$. At each step the induction in `advance` requires a prime for which the test on $z_i+1$ returns at least 2. Each block ends by checking the starting residue of the next block. The 36 blocks cover all 17,996 indices in $[4,18000)$. Lean checks primality with `norm_num` and the divisibility and Boolean tests with `decide +kernel`. The search program plays no role in the proof.

[Brocard.lean](Brocard.lean) combines the three ranges and verifies $4!!+1=9$ and $6!!+1=49$ directly. The only natural-number solutions are $(n,m)=(2,3)$ and $(3,7)$.
