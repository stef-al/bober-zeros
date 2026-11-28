# Real zeros of Σ aₙ/(t² + n²): a solution to Bober's problem

> **Status.** An independent AI referee checked the proof step by step and found it correct.
> It has **not** yet been reviewed by a human expert. A complete Lean 4 proof of the main theorem is in `Bober.lean` (checked by Lean's kernel; see the README).

## The problem

Let $a_n \in \{\pm 1\}$ for $n \ge 1$ and

$$
s(t) = \sum_{n=1}^{\infty} \frac{a_n}{t^2 + n^2}.
$$

Problem 59 of the [AIM workshop list "AI and Number Theory" (May 2026)](https://www.aimath.org/pastworkshops/aint26problemlist.pdf),
posed by Jonathan Bober and filed under "Unsurprising if AI can do in near future", asks to show that the number
of zeros of $s(t)$ with $|t| < X$ is $o(X)$.

"Zeros" must mean **real** zeros. For complex zeros the statement is false: with every $a_n = 1$,
$s(iy) = \sum 1/(n^2 - y^2)$ runs from $-\infty$ to $+\infty$ on each interval $(n, n+1)$, so there are about $2X$
zeros with $|t| < X$.

## Main result

**Theorem.** Let $a_n \in \mathbb{C}$ with $|a_n| \le 1$, not all zero. The zeros $t_k$ of $s$ with
$\operatorname{Re} t > 0$, counted with multiplicity, satisfy a Blaschke condition. In particular, for every
$\tau > 0$ with $s(\tau) \ne 0$, the positive real zeros satisfy

$$
\sum_{t_k > \tau} \frac{1}{t_k} \;\le\; \frac{1}{\tau}\Big(A + \tfrac16\log(1+\tau) + \log\frac{1}{|\Lambda(\tau)|}\Big) \;<\; \infty,
$$

where $A = \log 72 + \tfrac16\log(3\sqrt2) \approx 4.52$ and $\Lambda(\tau) = (1 - e^{-2\pi\tau})\,\tau\, s(\tau)$.

**Corollary (Bober's problem).** For $a_n \in \{\pm1\}$, the number of $t \in (-X, X)$ with $s(t) = 0$ is $o(X)$.

The $\pm1$ condition is never used; $|a_n| \le 1$ is enough. $\sum 1/t_k < \infty$ is stronger than $o(X)$.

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

- For $n \le 2|t|$ the term is at most $1/\max(1/4, |y-n|)$. At most two $n$ have $|y - n| < 1$, giving at most 8.
  For each $j \ge 1$ at most two $n$ have $|y - n| \in [j, j+1)$, so the others give at most $2(1 + \log 2|t|)$.
- For $n > 2|t|$ we have $|t - in| > n/2$, so the term is at most $2|t|/n^2$, and these terms sum to at most 2.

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

**Step 5 (conclusion).** In the half-plane $\Lambda = (1 - e^{-2\pi t})\,t\,s(t)$ with a zero-free prefactor, so the
zeros of $s$ there are exactly the zeros of $\Lambda$, with multiplicity. For a real zero $t_k > \tau$ we have
$w_k \in (0,1)$ and

$$
\log\frac{1}{w_k} \;\ge\; 1 - w_k \;=\; \frac{2\tau}{t_k + \tau} \;\ge\; \frac{\tau}{t_k}.
$$

Summing gives the bound in the theorem, and only finitely many zeros lie in $(0, \tau]$, so $\sum 1/t_k < \infty$.
For $Z(X) = \#\{\text{zeros in } (0, X]\}$ and any $Y \le X$, $Z(X) \le Z(Y) + X\sum_{t_k > Y} 1/t_k$, so $Z(X)/X \to 0$.
As $s$ is even, the zeros in $(-X, X)$ number at most $2Z(X) + m_0$, where $m_0$ is the multiplicity of a zero at 0, if any. ∎

## Remarks

- **Zeros in sectors.** Step 4 bounds $\sum \log(1/|w_k|)$ over complex zeros too, so in any sector
  $|\arg t| \le \pi/2 - \delta$ the zeros satisfy $\sum 1/|t_k| < \infty$. Zeros near the imaginary axis are not
  controlled, and that is where the complex reading of the problem fails.
- **Generality.** Only $|a_n| \le 1$ is used. The same argument runs for $|a_n| = O(n^{1-\delta})$.
- **Not claimed.** No rate beyond $\sum 1/t_k < \infty$ is proved. Numerically the zeros are far sparser:
  no test sequence had more than 3 real zeros below $t = 300$.

## Numerical checks

Scripts are in `numerics/`; `numerics/referee/` holds the independent referee's own checks.

| Check | Test set | Result |
| --- | --- | --- |
| Pole cancellation, $\Lambda(ik) = \pi a_k$ | $k = 1..40$, 7 sequences | max error $2.7\times10^{-6}$ (from the $10^{-7}$ evaluation offset) |
| Growth bound of Step 2 | 20,896 points, $\operatorname{Re} t \ge 0$, $-150 \le \operatorname{Im} t \le 150$, incl. next to poles | worst ratio to the bound 0.11 |
| Theorem's bound on $\sum 1/t_k$, $\tau = 10$ | 7 sequences, zeros on $[10, 300]$ | all hold; tightest 0.098 against 0.771 |
| Zero counts | 8 sequences, $t \le 300$ | 0 to 3 zeros each |
| Adversarial search | windows $[T, 2T]$, $T = 8..128$ | at most 3 zeros per window |

## References

- [AIM workshop "AI and Number Theory", problem list, May 2026](https://www.aimath.org/pastworkshops/aint26problemlist.pdf), problem 59 (J. Bober).
- [Mathlib, `JensenFormula.lean`](https://github.com/leanprover-community/mathlib4/blob/14d32ecef4abe0099411353a190e98df56173621/Mathlib/Analysis/Complex/JensenFormula.lean): Jensen's formula as used in the Lean proof.
- Standard background: J. B. Garnett, *Bounded Analytic Functions* (Blaschke condition for the Nevanlinna class);
  B. Ya. Levin, *Lectures on Entire Functions*.
