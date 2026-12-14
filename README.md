# Squares in arithmetic progressions

[Three-page proof draft](paper/Squares.pdf) · [LaTeX source](paper/Squares.tex) · [Lean statements](Squares/RootBounds.lean) · [Verification script](Audit.lean)

How many squares can occur in an arithmetic progression of length $N$? Write $Q(N;q,a)$ for the number of squares among $a+qn$ with $0\le n<N$. We allow every integer $a$, take $q>0$, and count zero as a square.

[Bombieri, Granville and Pintz (1992, Section I)](https://dms.umontreal.ca/~andrew/PDF/SquaresinAPs.pdf) proposed that for every sufficiently large $N$,

$$\max_{q,a} Q(N;q,a) = Q(N;24,1).$$

The paper gives a proof draft for this eventual equality and describes all ties. The stronger assertion for **every** $N\ge 6$ in [González-Jiménez and Xarles](https://arxiv.org/abs/1301.5122) is outside its scope.

## What Lean proves

The central unconditional result is [`Squares.polynomial_steps`](Squares/RootBounds.lean). For each fixed integer $d\ge1$, the formula and the classification of ties hold for all sufficiently large $N$ **simultaneously for every $1\le q\le N^d$ and $a\in\mathbb Z$**. The threshold may depend on $d$. In particular, choosing $d$ after $N$ would change the quantifiers.

The square positions in $1+24n$ are $h_0,h_1,\ldots=0,1,2,5,7,12,15,\ldots$. If $h_k<N\le h_{k+1}$, the count is $k+1$. The maximizing pairs in the indicated range are exactly

$$ (q,a)=z^2(24,1+24r),\qquad z\ge1,\quad r\in\mathbb Z,$$

where $h_k-N+1\le r\le0$, or $r=1$ and $N=h_{k+1}$. For example, within the step-24 family at length seven the shift by one loses the square $1$ and gains $169$.

| File | Main result |
| --- | --- |
| [Positions](Squares/Positions.lean) and [Windows](Squares/Windows.lean) | The square positions and all optimal shifts within the step-24 family for every $N\ge3$ |
| [Counting](Squares/Counting.lean) and [Descent](Squares/Descent.lean) | A bound by residue classes and a reduction for nonprimitive pairs |
| [Local](Squares/Local.lean) and [RootBounds](Squares/RootBounds.lean) | Prime-power root bounds, the gap outside the optimal class, and the polynomial range theorem |
| [Reduction](Squares/Reduction.lean) | The precise definitions of `BGP` and `ExactOn`, and the passage from estimates to exact maxima |
| [Height](Squares/Height.lean) | The five-term interpolation identity, the exponent calculation, and the implication from the required estimates |

## What remains to formalize

The unrestricted result [`Squares.bgp_of_height`](Squares/RootBounds.lean) has type `HeightBound → BGP`. The input says that for absolute constants $C,L$, a primitive progression with more than $L$ squares has $q\le C N^{107}$. The paper proves a bound on $\max(|a|,q)$ in Section 2.

The paper uses the [sharp higher abc theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) as an external result. [Sutherland’s verification report](https://math.mit.edu/~drew/abc/#SharpHigherABC) concerns that theorem. This project does not import it. The rational specialization, avoidance of the exceptional polynomial, and the gcd and radical estimates that provide `FiveNodeBounds` still require formal proofs. The unrestricted application has not been independently refereed.

## Reproduce the checks

Lean and mathlib are pinned to v4.24.0. From the repository root, with Lean installed through elan, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the definitions and axiom dependencies. Explicit hypotheses are part of theorem types, so an axiom check alone cannot show that a theorem has no hypotheses.
