# 偶双阶乘 Brocard 方程的证明

记 $D_n=(2n)!!$，所有对数均为自然对数。下文的小数都是有限小数，Lean 中按精确有理数解释。各处实数超越函数的数值界使用上游的 `beal_num` 生成证明项，由 Lean 内核检查。

## 1. 两个连续因子

[Mathlib 的双阶乘定义](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Nat/Factorial/DoubleFactorial.lean) 给出 $D_n=2^n n!$。若 $n\ge2$ 且 $D_n+1=m^2$，则 $m$ 为奇数。写 $m=2a+1$，$b=a+1$，就有

$$
a>0,\qquad \gcd(a,b)=1,\qquad u=ab=2^{n-2}n!.
$$

见 [Reduction.lean](Brocard/Reduction.lean) 中的 `to_neighbors`。小范围 $n<4$ 由 `small` 处理。这时 $D_n+1$ 的四个可能值依次是 $2,3,9,49$。

## 2. 六次循环覆盖

谱输入的证明入口是 [Large.lean](Brocard/Large.lean) 中的 `spectral_input`。[Global.lean](OAI/NumberTheory/Beal/Cyclic/Global.lean) 定义了不等式接口。它的证明由 [Bridge.lean](OAI/NumberTheory/Beal/Cyclic/Bridge.lean) 的 `global_of_spectral`、[Inequality.lean](OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) 的 `Spectral.inequality` 和 [LocalEstimate.lean](OAI/NumberTheory/Beal/Cyclic/LocalEstimate.lean) 的 `localBridge` 合成。

对有序对 $(a,b)$ 及 $(b,a)$，分别取有符号整数对 $(X,Y)=(a,b)$ 与 $(-b,-a)$。均有 $Y-X=1$。取 $x^2=X,\ y^2=Y$，考察

$$
z=\frac{y+x}{y-x},\qquad (y+x)(y-x)=1.
$$

[Geometry.lean](Brocard/Geometry.lean) 复用 [DegreeSixBound.lean](OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean) 的二点集合 $\{z,z^{-1}\}$ 与无穷处估计。分子和分母在各有限处均为单位。取六边形参数、$q=13/4$、上界函数 $\mathrm{cap}=0$，并令

$$
A=\log 2+\tfrac13\log\max(a,b)+9.
$$

这样自动满足全局估计中的下限 $9\le A$。在 [Cover.lean](OAI/NumberTheory/Beal/Cyclic/Cover.lean) 的六边形参数下，$\delta=\log\sqrt{3}$，而 $R$ 的基数是 2。记

$$
\mathrm{budget}(q)=2\log q+2\left(\frac{q}{q-1}\log q-\log(q-1)\right)-4.83.
$$

单向费用满足

$$
\log 2+\delta+\max(0,\log 3+\mathrm{budget}(13/4))\le1.652.
$$

因此两个方向在这一项上合计至多 $3.304$。此外，每个方向在 $A$ 中保留了常数 $9$。

### 局部收益

对 $s=+$ 估计 $z-1$，对 $s=-$ 估计 $z+1$。记

$$
r_+=0.6569,\quad r_-=0.2857,\qquad e_+=0.419,\quad e_-=0.241.
$$

对素数 $p$，令 $k$ 为它在相应因子中的重数。取

$$
C_s(k)=
\begin{cases}
0& k=0,\\
-1/2& k=1,\\
r_s(k/2-1)& 2\le k<4,\\
r_s k/2-e_s& k\ge4.
\end{cases}
$$

对有序对 $(a,b)$，素数 $p$ 的总收益是
$g_{a,b}(p)=C_+(v_p(a))+C_-(v_p(b))-3\mathbf{1}_{p=3}$。

在 [Jets.lean](OAI/NumberTheory/Beal/Jets.lean) 中，`JBound w c d` 表示 $w$ 的赋值至少为 $c$，且对每个允许的近似导子 $D$，$D(w)$ 的赋值至少为 $d$。由 $z-1=2x/(y-x)$ 与 $z+1=2y/(y-x)$，得到局部条件所需的两个界 $k/2$ 和 $k/2-1$。开平方时损失的 $v_p(2)$ 在分子乘以 2 后得到补偿。当两个重数均为 0 时，另证更强的界，保证除 3 以外未出现的素数不产生损失。

在 [Local.lean](Brocard/Local.lean) 中，$p\ne3$ 且 $k=1$ 使用 `Local.light`。对于 $k=2,3$ 使用缩放的评分界。对于 $k\ge4$，取 $t=k/2-2$，将两项参数由 $(c,1)$ 增加到 $(c+t,1+t)$，其中 $c_+=2,\ c_-=1.375$。记 $S_s$ 为 [上游 Local.lean](OAI/NumberTheory/Beal/Cyclic/Local.lean) 中这个 $q,s$ 对应的 `score`。取 $\sigma_+=\frac14\log(4/3)$，$\sigma_-=\frac14\log 12$，有

$$
S_s(c,d)=\frac{2}{q-1}\left(e^{-\sigma_s/2}\sqrt q\,\sqrt{d(2c-d)}-c\right).
$$

对 $c\ge1$ 有 $\sqrt{2c-1}\le c$，平方比较可得

$$
\sqrt{2c-1}+t\le\sqrt{(1+t)(2(c+t)-(1+t))}
$$

将它代入评分公式，得到 $S_s(c+t,1+t)\ge S_s(c,1)+tS_s(1,1)$。Lean 验证 $S_s(1,1)\ge r_s$ 以及 $S_s(c_s,1)\ge 2r_s-e_s$。对 $p=3$，当 $k\ge5$ 时将缩放参数降至 $k/2-2.5$，其余情形用单位的近似导子估计，单向统一扣除 $3\log 3$。

### 合并两方向

当 $k=0$、$k=1$、$2\le k\le3$ 和 $k\ge4$ 时，令 $\lambda(k)$ 分别为 $0$、$1.4713$、$0.9426$ 和 $0.66$。由 [Charges.lean](Brocard/Charges.lean)，

$$
C_+(k)+C_-(k)=0.4713k-\lambda(k).
$$

置 $L(u)=\sum_p\lambda(v_p(u))\log p$。[Mass.lean](Brocard/Mass.lean) 用互素性把两方向的左端合为 $0.4713\log u-L(u)-6\log 3$。每个方向的右端至多为 $\tfrac13\log b+10.652$，其中 $b=a+1$ 是较大者。由 $b\le2a$，有 $2\log b\le\log u+\log 2$。再用 $0.4713-1/3>0.1379$、$\log u\ge0$ 及 $2\cdot10.652+6\log3+(\log2)/3<29$，[Height.lean](Brocard/Height.lean) 得到

$$
\boxed{0.1379\log u\le L(u)+29.}
$$

## 3. 用阶乘的线性组合控制损失

[Factorial.lean](Brocard/Factorial.lean) 采用分母集合 $J=\{1,2,3,6,7,43\}$，按此顺序取系数

$$
(\alpha_d)_{d\in J}=(1.4713,-2,-1.2252,0.2826,-0.66,-0.66).
$$

写 $f(k)=\sum_{d\in J}\alpha_d\lfloor k/d\rfloor$。对所有自然数 $k$，有 $f(k)\ge\lambda(k)\ge0$。证明时，$k<4$ 直接计算。对 $k\ge4$，写 $k_d=\lfloor k/d\rfloor$，则

$$
f(k)=0.5287(k-2k_2)+0.2826(k-k_2-2k_3+k_6)
       +0.66(k-k_2-k_3-k_7-k_{43}).
$$

前两个括号非负，最后一个括号至少为 1，因为 $1/2+1/3+1/7+1/43=1-1/1806$。这些整数不等式由 Lean 的 `omega` 证明。

对每个 $p\le n$ 有 $v_p(u)\ge\lfloor n/p\rfloor\ge1$，且 $\lambda$ 在正整数上不增。于是

$$
\lambda(v_p(u))\le f(\lfloor n/p\rfloor)
\le \sum_{i\ge1} f(\lfloor n/p^i\rfloor)
=\sum_{d\in J}\alpha_d v_p(\lfloor n/d\rfloor!).
$$

最后一步是勒让德公式。对 $p>n$，因 $n\ge2$，两边都为零。乘 $\log p$ 后对素数求和得到

$$
L(u)\le T(n):=\sum_{d\in J}\alpha_d\log(\lfloor n/d\rfloor!).
$$

## 4. 有效截断

[Growth.lean](Brocard/Growth.lean) 使用 Mathlib 的 Stirling 序列估计。令 $F(x)=x(\log x-1)$，对 $j\ge1$ 有
$F(j)\le\log(j!)\le F(j)+\frac12\log j+1$。
对 $x,y>0$，由 $\log(y/x)\le y/x-1$ 推得 $F(x)-F(y)\ge(x-y)\log y$。正反应用可控制取整误差。当 $1\le d\le n$ 时，

$$
F(n/d)-\log n \le \log(\lfloor n/d\rfloor!)
  \le F(n/d)+\tfrac12\log n+1.
$$

取 $n\ge18000$。这些系数满足 $\sum_{d\in J}\alpha_d/d=0.66/1806<0.00037$ 以及 $-\sum_{d\in J}(\alpha_d/d)\log d\le1.299$。对正系数使用阶乘上界，对负系数使用下界，得到

$$
T(n)\le 0.00037 F(n)+1.299 n+5.5\log n+2.
$$

另一方面，$\log u\ge F(n)+(n-2)\log 2$。利用 $\log 2\ge0.693$、$\log n\ge9.798$，Lean 验证

$$
(0.13753n-5.5)(\log n-9.798)\ge0
$$

这就控制了展开差值时的 $n\log n$ 项。具体地，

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

右端化为 $0.00655364n-85.0801294$，当 $n=18000$ 时已达 $32.8853906$，此后严格递增。因此 $L(u)+29<0.1379\log u$，与第二节的界矛盾。[Large.lean](Brocard/Large.lean) 由此无条件排除全部 $n\ge18000$。

## 5. 有限证书与结论

[Sieve.lean](Brocard/Sieve.lean) 的 `sound_test` 证明，若 $p=2AB+1$ 是素数，且 $x$ 模 $p$ 为平方，那么
$((x\bmod p)^A\bmod p)^B\bmod p$ 只能是 0 或 1。具体地，若 $x\equiv m^2\pmod p$，上述幂同余于 $m^{2AB}=m^{p-1}$。当 $p\mid m$ 时余数为 0，当 $p\nmid m$ 时由费马小定理得余数为 1。

[Finite.lean](Brocard/Finite.lean) 选用的 10 个素数依次为

```text
18803  21701  20149  23041  21019  18427  23909  19699  20353  18097
```

把它们的积记为 $M$。从 $z_4=D_4=384$ 开始，逐次执行

$$
z_{n+1}=2(n+1)z_n\bmod M.
$$

`State M n z` 同时断言 $z\equiv D_n\bmod M$，且所有 $4\le i<n$ 都已排除。`advance` 的归纳证明要求每一步都找到一个素数，使 $z_i+1$ 的上述幂余数至少为 2，并在块末核对下一块的初始余数。36 块覆盖 $[4,18000)$ 的 17,996 项。素性使用 `norm_num`，整除关系与各块的布尔等式使用 `decide +kernel`。搜索程序不参与 Lean 证明。

[Brocard.lean](Brocard.lean) 合并三个范围，再直接验证 $4!!+1=9$ 和 $6!!+1=49$。最终自然数解为 $(n,m)=(2,3)$ 和 $(3,7)$。
