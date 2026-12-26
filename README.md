# Sharp time scales for gradient growth in logarithmically enhanced planar Euler equations

**Jianuo Xu** · [Hexagon 2612.08266v1](https://hexagonmath.org/2612.08266v1) · [Paper](output/pdf/log-euler-growth.pdf) · [TeX archive](output/log-euler-growth-tex.zip) · [Theorem index](THEOREMS.md) · [Verification](VERIFICATION.md)

We study smooth inviscid transport on the plane with the Euler velocity symbol
multiplied by a positive power p of log(1+r²) or log(1+log(1+r²)).
For compact odd-odd data with quadrant sign and unit amplitude in a fixed
square, passage from initial slope M to M^a for fixed a > 1 takes at least
order (log M)^(-p) or (log log M)^(-p), respectively. Both orders are
attained along families with unbounded M. For p = 1 in the first family
and variable compact support, every sufficiently large slope M admits a
two-sided exponential growth curve on any prescribed finite interval, at
a rate comparable to (log M)². Also for this law, one smooth solution
per prescribed finite number of scales fills initially empty squares,
sharpens transitions and yields a quadratic lower bound for their contribution
to strain. We prove estimates for signed supply by transported material
and conditional continuation criteria. The formalization includes heat
representations, a limitation of single strips, local existence and uniqueness,
conservation, stability, lifespan estimates and global smooth solutions
for the second family at 0 ≤ p ≤ 1. Finite-time breakdown from one smooth
datum for the single logarithm remains open here.

## What the statements say

For a real Schwartz scalar on the plane the transport velocity has Fourier
symbol $i J\xi\, m(|\xi|)/|\xi|^2$, with $J(x,y)=(-y,x)$ and the symbol
set to zero at zero frequency. The evolution is
$\partial_t\theta+u\cdot\nabla\theta=0$. There is no forcing, dissipation
or boundary. Fourier radii are Euclidean. The spatial metric for the slope
is the maximum norm, so the slope is the supremum of the sum of the two
absolute partial derivatives. A closed slab includes both endpoints,
uniform spatial Schwartz bounds for the scalar, joint smoothness with
one-sided endpoint derivatives, and the pointwise inverse Fourier law.

* On fixed support, `UnitDatum` requires a smooth field in the square
  $[-2,2]^2$, odd in both coordinates with $xyf(x,y)\ge0$, $|f|\le1$
  and $f(1,1)=1$. The formal upper passage estimate for fixed $a>1$
  gives first attainment with strict inequality before that time for
  arbitrarily large $M$. The universal lower estimate applies when $M>e$.
  A record by a given time only needs a smooth solution up to the observation.
* For `single_curve`, the support may depend on $M,S,\varepsilon$. For each
  sufficiently large real $M$ a rate $d$ is fixed before the horizon $S>0$
  and tolerance $\varepsilon>0$. One datum then gives slopes between
  $M e^{(d-\varepsilon)t}$ and $M e^{(d+\varepsilon)t}$ for every
  $0\le t\le S$, with central compression within $\varepsilon$ of $d$.
  The auxiliary bounded equilibria use the physical convolution law.
* For `single_filling`, given a positive integer $r$, one smooth solution
  works on $[0,c/r]$. During the second half, $r$ consecutive dyadic
  squares are identically one. They were initially inside a vacant strip.
  Nearby horizontal zero-to-one transitions have length at most
  $2^{-(D+1)r}$, while the initial slope is comparable to $2^{Dr}$.
  Their squares contribute at least a fixed multiple of $r^2$ to
  $-\partial_1u_1(t,0)$. The constants are independent of $r$.
* The time-integrated control assumptions for continuation and the
  terminal-label conditions in the supply estimates matter. The first
  passage arguments do not establish an infinite sequence of events.
  The alternative involving breakdown does not select that branch.

[Section 13 of the paper](paper/08-formal.tex) specifies all 35 statements,
their hypotheses, notation and scope. The fixed-support interpolation to
each sufficiently large prescribed slope, the asymptotic coefficient
$1/(2\pi)$ for the variable-support construction, and the additional
results on successive intervals and depth transfer in Sections 10 and 11
are analytic refinements outside these targets. The [index](THEOREMS.md)
links each formal target to its proof.

## Reproduce

Use elan with the checked-in Lean toolchain and Mathlib lock. From this
directory run

```sh
lake exe cache get
lake build
lake env lean Acceptance.lean
lake build Challenge
```

For the sandboxed comparison, run `lake comparator --config comparator.json`
as an ordinary user in a separate clean Linux checkout with bubblewrap and
no existing `.lake` directory. See [local checks](VERIFICATION.md)
for the comparison on macOS. To rebuild both article artifacts, run
`scripts/paper` with Python 3 and pdfLaTeX on the path.
The archive also builds separately with three passes of pdfLaTeX on
`main.tex`. The submission uses exactly the TeX files in the archive.
The archive additionally includes a licence and build instructions.

[Solution.lean](Solution.lean) imports the proof library. The separate
[Challenge.lean](Challenge.lean) imports only Mathlib and specifies
the same mathematical statements for comparison. Its 35 theorem holes
are confined to that specification. Only `propext`, `Classical.choice`
and `Quot.sound` are allowed for the proofs.
[Acceptance.lean](Acceptance.lean) imports the solution and contains
37 direct applications covering all 35 targets, with an axiom check for each.

## Sources and responsibility

[The introduction](paper/01-introduction.tex) and
[references](paper/references.tex) distinguish the earlier whole-plane
regularity theorem of Chae, Constantin and Wu, the disk growth mechanism
of Kiselev and Šverák, and the periodic SQG and generalized SQG works of
Silvestre and Xu. Those periodic formalizations were references. The
present proofs use Lean and Mathlib directly. The passage estimates,
prescribed curves and filling constructions are developed here. No claim
of priority rests on formal verification. The companion study of rough
data concerns a different regularity question.

Jianuo Xu specified the problems and directed the project. OpenAI Codex
and its subagents developed the arguments, surveyed the literature,
wrote the manuscript and Lean code and ran the checks. No independent
human verification of the new mathematics or formal proofs is claimed.
See [formalization.yaml](formalization.yaml) for the production record.

Copyright 2026 Jianuo Xu. The original paper and proofs are licensed
under [CC BY 4.0](LICENSE). Third-party software retains its own licences.
