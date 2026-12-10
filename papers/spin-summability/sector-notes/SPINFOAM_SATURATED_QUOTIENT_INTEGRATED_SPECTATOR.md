# Integrating the spectator direction above the two-thirds scale

In the normalized Lorentzian EPRL split patch with bounded old spectators, let one slow apex spin have scale \(M\) and the nine other labels be comparable to \(k\). At any positive four-point quotient, independently vary the selected wall slacks over small fixed normalized widths and keep the other triangle margins strict. The absolute geometrically integrated spin sum converges throughout
\[
                       M=O(k^\eta),\qquad 0\le\eta\le 7369/10000.
\]
There is no Gram or relative/common boost cutoff. The [active-star estimate](SPINFOAM_SATURATED_QUOTIENT_STAR_GAIN.md) stopped below about \(0.67279\). The new power comes from integrating the direction of the inactive spectator before taking a worst-case angular bound.

## Spectator angular integral in the direct all-long sector

Fix the group at an active root. Write \(r_i,\nu_i\) for the three nonroot active distances and directions, and \(q,\omega\) for the spectator distance and direction. Let \(p_i\) be the spectator-to-active distances, let \(\beta_i=\angle(\omega,\nu_i)\), and set \(z_i=\sin^2(\beta_i/2)\). The hyperbolic distance law and reverse triangle inequalities give
\[
 p_i\ge r_i+q+\log z_i-O(1),\qquad
 p_i\ge r_i-q,\qquad p_i\ge q-r_i.
\]
The first inequality permits \(\log z_i=-\infty\) and is uniform in the bounded-\(q\) remainder. Order the angles from smallest to largest. On the \(a-d\) part of each incident radial weight, use the first bound for the two largest angles and the second for the smallest. On the remaining \(d\) part use the third bound for all three. With \(a=99/100\), \(d=1/50\), this yields
\[
 a(q+\textstyle\sum p_i)\ge
 (a-2d)\sum r_i+(2a+2d)q+
 (a-d)\log(z_{(2)}z_{(3)})-O(1).
\]
Instead of replacing both angular factors by a worst value, keep the second-smallest-angle factor \(z_{(2)}^{-(a-d)}\) inside the spherical integral. Its integral is bounded uniformly in the three directions by the sum of three single-center integrals. In unit-normalized spherical measure \(z_i\) has uniform distribution on \([0,1]\), and hence each integral is \(1/(1-a+d)\), finite since \(a-d<1\). The radial spectator integral independently converges because \(2a+2d>2\). These variables appear only in the radial majorants, so their integration is independent of the active angular and spin gates. The spin-uniform radial input is the same as in the earlier estimates. [Kamiński, EPRL radial integrability](https://arxiv.org/abs/1010.5384).

If a rooted triangle has a near-straight angle, two active directions are uniformly separated, and \(z_{(3)}\) is bounded below by a constant for every spectator direction. **No spectator angular power is lost.** In the all-small case, apply the active angular lower bound to the largest-angle factor only, at cost \((a-d)(1-h)\) for a root of rate \(h\), where the previous bound paid twice that cost. The radial gap in each active leaf remains \(48/25\). No active radial mass or tree angular window is spent a second time.

## Direct and tree alternatives

For the two saturated fast-triple rates \(x,y\) of a mixed daughter, let \(m=\min(x,y)\), \(h=\max(x,y)\), \(e=(\eta-1/2)_+\), and \(g=\max(r_i,r_j)/2\) be the slow azimuth power. In the near-straight case root at its near-straight vertex. In the direct regime below one always has \(h\ge237/500>2e\). Thus at least one fast-triple angle has sine larger by a fixed power than the widths at the fast–fast–slow nodes, and the nearly straight vertex cannot be one of the pair nodes. The triangle angle-sum comparison from the [star proof](SPINFOAM_SATURATED_QUOTIENT_STAR_GAIN.md#the-near-straight-triangle-chooses-the-larger-rate) puts that root at the larger rate \(h\). Its three directions occupy two opposite caps, so only one active opposite-edge cosine bound loses \(a(1-h)\). The other two are bounded uniformly, and the spectator integral just proved loses no angular power. Combining the conditional rotations and the shifted lower radial endpoints from the [sine-law estimates](SPINFOAM_SATURATED_QUOTIENT_SQUARE_ROOT.md#sharper-angular-bands-and-radial-alternatives) gives the lower inverse power
\[
                      6+(121/50)m-(99/100)(1-h)-(96/25)e+g.
\]
In the all-small case, use the extra lower bound on \(d(C,D)\) and root at \(h\). With the new spectator loss the power is at least \(6+182/100+(106/100)h-(46/100)m-(96/25)e+g\). It is no smaller than the near-straight expression because their difference is \(281/100+(7/100)h-(288/100)m\ge0\). Therefore the one direct affine alternative covers both configurations. Short and compact mixed estimates and all wholly fast estimates are unchanged.

Use the direct estimate on the open region \(m>237/500\), or \(m>3/10\) and \(h>12/25\). Else use the earlier pure-star tree bound \(11/2-3(x+y)/16-e/2+g\), taking the weaker value on a switching boundary for the closed-cell audit. Every use of the direct bound has \(h\ge237/500\) even at a limiting boundary, and \(2e\le2369/5000\). Their strict difference permits arbitrarily small fixed cutoff losses. This partition improves the rate bound without needing to assume the smaller copy of a slack is comparable to the larger. The slow-angle versus tuple-count trade is the same as before, so the reduced audit uses \(g=\eta/2\) at the worst polar-rate endpoint.

## Exact shell audit

Use the unchanged count on fixed label differences and representative quotient wall intervals, and reuse the ordered chamber audit with interior cuts \(1/20,3/10,237/500,12/25\), in addition to the moving duplicate cut and the slow-rate split at \(1/2\). Every chamber upper bound is convex with the specified tree/direct choice. At \(H=7369/10000\) the maximum exponent over all masks and vertices is exactly \(-61/40000\). The limiting arithmetic pattern uses all four selected faces, the three duplicate pairs at \(237/500,12/25\), and the unpaired face at rate one. This is a boundary of the certificate and not a claim that this pattern is attained by the geometry. Containment proves convergence for all allowed smaller slow rates; the small uniform margin absorbs sufficiently small fixed losses and logarithms.

The integrated-spectator Julia test checks the directional pole, both radial gaps, the separation of the long-angle rates from the switch and the exact shell margin. This establishes another part of the fixed-patch convergence problem, not the unrestricted spin sum. Faster one-edge rates where a pair node can have a near-straight angle in the direct regime, multiple collapsing labels, consistent refinement and low-energy GR remain unresolved.
