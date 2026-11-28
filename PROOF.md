# Real zeros of Σ aₙ/(t² + n²): a solution to Bober's problem

> **Status.** An independent AI referee checked the proof step by step and found it correct.
> It has **not** yet been reviewed by a human expert. A complete Lean 4 proof of the main theorem is in `Bober.lean` (checked by Lean's kernel; see the README).

## The problem

Let $a_n \in \{\pm 1\}$ for $n \ge 1$ and

$$
s(t) = \sum_{n=1}^{\infty} \frac{a_n}{t^2 + n^2}.
$$

Problem 59 of the AIM workshop list *AI and Number Theory* (May 2026),
posed by Jonathan Bober and filed under "Unsurprising if AI can do in near future", asks to show that the number
of zeros of $s(t)$ with $|t| < X$ is $o(X)$.

The count concerns **real** zeros. With every $a_n = 1$, the function
$s(iy) = \sum 1/(n^2 - y^2)$ runs from $-\infty$ to $+\infty$ on each interval $(n, n+1)$.
Each such interval and its reflection supply an imaginary-axis zero, already giving a count of order $X$.

## Main result

**Theorem.** Let $a_n \in \mathbb{C}$ with $|a_n| \le 1$, not all zero. The zeros $t_k$ of $s$ with
$\operatorname{Re} t > 0$, counted with multiplicity, satisfy a Blaschke condition. In particular, for every
$\tau > 0$ with $s(\tau) \ne 0$, the positive real zeros satisfy

$$
\sum_{t_k > \tau} \frac{1}{t_k} \;\le\; \frac{1}{\tau}\Big(A + \tfrac16\log(1+\tau) + \log\frac{1}{|\Lambda(\tau)|}\Big) \;<\; \infty,
$$

where $A = \log 72 + \tfrac16\log(3\sqrt2) \approx 4.52$ and $\Lambda(\tau) = (1 - e^{-2\pi\tau})\,\tau\, s(\tau)$.

**Corollary (Bober's problem).** For $a_n \in \{\pm1\}$, the number of $t \in (-X, X)$ with $s(t) = 0$ is $o(X)$.

The same corollary holds under the theorem's boundedness and nonvanishing hypotheses.

## Proof

The proof turns $s$ into an entire function that grows only logarithmically on the right half-plane;
such a function cannot have many zeros there.

Assume $|a_n| \le 1$. Write $P = \{\pm in : n \ge 1\}$ and $F(t) = t\,s(t) = \sum a_n\, t/(t^2+n^2)$.
The terms are $O(1/n^2)$ locally uniformly off $P$, so $F$ is meromorphic on $\mathbb{C}$, odd, with at most simple
poles at $\pm in$, each with residue $a_n/2$.

**Step 1 (growth away from the poles).** If $\operatorname{dist}(t, P) \ge 1/4$, then

$$
|F(t)| \le 12 + 2\log(2|t| + 2).
$$

Take $y = \operatorname{Im} t \ge 0$ (for $y < 0$ swap the roles of $t - in$ and $t + in$).
For $n \ge 1$, $|t + in| \ge \max(|t|, n)$ and $|t - in| \ge \max(1/4, |y - n|)$, so the $n$-th term is at most
$|t| / \big(\max(1/4, |y-n|)\,\max(|t|, n)\big)$.

- For $n \le 2|t|$ the term is at most $1/\max(1/4, |y-n|)$. This range is empty when $2|t|<1$.
  Otherwise at most two $n$ have $|y-n|<1$, giving at most 8. Each band $j\le |y-n|<j+1$, $j\ge1$,
  contains at most two integers. Here $|y-n|\le 2|t|$, so the remaining terms total at most $2(1+\log(2|t|))$.
- For $n > 2|t|$ we have $|t - in| > n/2$, so the term is at most $2|t|/n^2$.
  With $m=\lfloor 2|t|\rfloor+1$, the integral test gives $\sum_{n\ge m} n^{-2}\le m^{-2}+m^{-1}$.
  Multiplying by $2|t|<m$ bounds the tail by $1+1/m\le2$.

**Step 2 (an entire function).** Let $\Lambda(t) = (1 - e^{-2\pi t})\,F(t)$. The factor has simple zeros exactly on
$i\mathbb{Z}$, which cancel every pole, so $\Lambda$ is entire, with $\Lambda(ik) = \pi a_{|k|}$ for $k \ne 0$.
On $\operatorname{Re} t \ge -1/4$ the factor has modulus below $1 + e^{\pi/2} < 6$. Step 1, plus the maximum modulus
principle on the circle of radius $1/4$ around each pole (where $|t'| \le |t| + 1/2$), gives for $\operatorname{Re} t \ge 0$

$$
|\Lambda(t)| \le 6\,\big(12 + 2\log(2|t| + 3)\big).
$$

**Step 3 (a harmonic majorant).** For $\operatorname{Re} t \ge 0$, $2|t| + 3 \le 3\sqrt2\,|t+1|$ and $\log(1+x) \le x$, so

$$
\log^+|\Lambda(t)| \;\le\; U(t) := A + \tfrac16\log|t+1|, \qquad A = \log 72 + \tfrac16\log(3\sqrt2) \approx 4.52 .
$$

$U$ is harmonic on $\operatorname{Re} t > -1$ and at least $A$ on the right half-plane, so $\Lambda$ has bounded type there.

**Step 4 (the Blaschke bound).** Fix $\tau > 0$ with $\Lambda(\tau) \ne 0$; one exists because
$\Lambda(in) = \pi a_n \ne 0$ for some $n$, so $\Lambda$ is not identically zero. The map
$\varphi(w) = \tau(1+w)/(1-w)$ sends the unit disk onto the right half-plane with $\varphi(0) = \tau$.
Jensen's formula for $\Lambda\circ\varphi$ on the circle $|w| = r$, with $\log|\Lambda\circ\varphi| \le U\circ\varphi$, gives

$$
\sum_{|w_k|<r} \log\frac{r}{|w_k|} \;\le\; \frac{1}{2\pi}\int_0^{2\pi} U\big(\varphi(re^{i\theta})\big)\,d\theta \;-\; \log|\Lambda(\tau)| \;=\; U(\tau) - \log|\Lambda(\tau)|,
$$

where $w_k = (t_k - \tau)/(t_k + \tau)$ runs over the zeros of $\Lambda$ in the half-plane. The circle average of
$U\circ\varphi$ equals $U(\tau)$ because
$U\circ\varphi(w) = A + \tfrac16\big(\log|(\tau+1) + (\tau-1)w| - \log|1-w|\big)$, and neither linear factor vanishes in
$|w| < 1$. Letting $r \to 1$ bounds the sum over all zeros by $U(\tau) - \log|\Lambda(\tau)|$.
Indeed, one can take radii avoiding zeros and use monotone convergence. Since
$1-|w_k|^2=4\tau\operatorname{Re}t_k/|t_k+\tau|^2\le 2\log(1/|w_k|)$ and
$|t_k+\tau|^2\le 2\max(1,\tau^2)(1+|t_k|^2)$, this gives the usual half-plane
condition $\sum_k \operatorname{Re}t_k/(1+|t_k|^2)<\infty$.

**Step 5 (conclusion).** In the half-plane $\Lambda = (1 - e^{-2\pi t})\,t\,s(t)$ with a zero-free prefactor, so the
zeros of $s$ there are exactly the zeros of $\Lambda$, with multiplicity. For a real zero $t_k > \tau$ we have
$w_k \in (0,1)$ and

$$
\log\frac{1}{w_k} \;\ge\; 1 - w_k \;=\; \frac{2\tau}{t_k + \tau} \;\ge\; \frac{\tau}{t_k}.
$$

Summing gives the theorem's bound. The entire, nonzero function $\Lambda$ has finitely many zeros on the
compact interval $[0,\tau]$, so the remaining positive zeros contribute a finite sum as well.
For $Z(X) = \#\{\text{zeros in } (0, X]\}$ and any $Y \le X$, $Z(X) \le Z(Y) + X\sum_{t_k > Y} 1/t_k$, so $Z(X)/X \to 0$.
As $s$ is even, the zeros in $(-X, X)$ number at most $2Z(X) + m_0$, where $m_0$ is the multiplicity of a zero at 0, if any. ∎

## Remarks

- **Zeros in sectors.** In $|\arg t|\le\pi/2-\delta$ with $0<\delta<\pi/2$ and $|t|\ge1$,
  the weight $\operatorname{Re}t/(1+|t|^2)$ is at least $\sin(\delta)/(2|t|)$. Step 4 and the
  finitely many zeros in the unit disk therefore give $\sum 1/|t_k|<\infty$ in that sector.
  Near the imaginary axis the weight can be much smaller than $1/|t|$.
- **Generality.** For $|a_n|=O(n^{1-\delta})$ with $\delta>0$, put $p=\max(0,1-\delta)<1$.
  The first range in Step 1 gains at most a factor $O((1+|t|)^p)$, and for $|t|\ge1$ the tail is
  $O(|t|\sum_{n>2|t|}n^{p-2})=O(|t|^p)$. Step 2 therefore gives polynomial growth, and
  $C+(p+1)\log|1+t|$ is a harmonic majorant of $\log^+|\Lambda|$ for sufficiently large $C$.
  This proves the qualitative summability conclusion for nonzero sequences in this range.

## Numerical checks

The scripts in `numerics/` use finite coefficient arrays. Opposite signs on a grid bracket a zero of
the finite sum when the computed signs are correct. The reciprocal-sum check uses the right endpoint
of each bracket to give a lower estimate. Grids can miss zeros, and an infinite tail can move them.

| Check | Test set | Result |
| --- | --- | --- |
| Pole cancellation | Both signs of $ik$ for $k=1,\ldots,40$, 7 sequences | Exact-pole values agree to floating-point precision. Largest error at horizontal offset $10^{-7}$ was $2.61\times10^{-6}$. |
| Growth bound of Step 2 | 20,896 right-half-plane samples per sequence, including points near poles | Largest ratio to the bound was 0.107. |
| Reciprocal-zero bound at $\tau=10$ | 7 sequences on $[10,300]$ | For $\operatorname{sign}\cos(3\log n)$ the three brackets gave 0.0976 against a bound of 0.771. |
| Jensen sum in Step 4 | 17 finite polynomials, four choices of $\tau$, 60-digit arithmetic | Smallest observed difference between the bound and the sum was 4.266. |
| Baseline sign changes | 8 sequences, $0.5\le t\le 300$ | 0 to 3 detected per sequence. |
| Adversarial sign changes | $T=8,16,32,64,128$, three restarts of 120,000 steps each | Fine-grid counts of 2, 3, 2, 2 and 2 respectively. |

## References

- AIM workshop *AI and Number Theory*, May 2026, Problem 59 (J. Bober). [Problem list (PDF)](https://www.aimath.org/pastworkshops/aint26problemlist.pdf) · [Workshop archive](https://www.aimath.org/workshops/aint26/) · [Problem 59 transcription](https://github.com/Robertboy18/aint26-lean-solutions/blob/5d39e3d4d212dbeb39babd145046fe2f79bafb12/Problems/Problem59/Informal/STATEMENT.md) · [Real-series Lean statement](https://github.com/Robertboy18/aint26-lean-solutions/blob/5d39e3d4d212dbeb39babd145046fe2f79bafb12/Problems/Problem59/Formal/Statement.lean).
- An earlier proof, found with GPT-5.6 Pro, uses the Fourier–Laplace transform and the half-plane Hardy space. Its Lean proof is conditional on the Hardy–Blaschke step. [AINT Lean Solutions, Problem 59](https://github.com/Robertboy18/aint26-lean-solutions/blob/5d39e3d4d212dbeb39babd145046fe2f79bafb12/Problems/Problem59/Informal/PROOF.md).
- [Mathlib, `JensenFormula.lean`](https://github.com/leanprover-community/mathlib4/blob/14d32ecef4abe0099411353a190e98df56173621/Mathlib/Analysis/Complex/JensenFormula.lean): Jensen's formula as used in the Lean proof.
- Standard background: J. B. Garnett, *Bounded Analytic Functions* (Blaschke condition for the Nevanlinna class);
  B. Ya. Levin, *Lectures on Entire Functions*.
