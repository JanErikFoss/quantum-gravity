# Einstein Four-Wave Scattering from Incoming Quantum States in Lorentzian EPRL Spin Foams

*A conditional interaction limit under refinement and composition*

Jan Erik Sola Foss · 22 December 2026 · Draft for mathematical review

**[Read the manuscript](einstein-four-wave-scattering-from-incoming-quantum-states-in-lorentzian-eprl-spin-foams.pdf)** · [Review guide](supplement/review.md) · [Reproduce the checks](supplement/README.md) · [LaTeX](supplement/latex/einstein-four-wave-scattering-from-incoming-quantum-states-in-lorentzian-eprl-spin-foams.tex)

Can two excitations in the incident state give the Einstein four-wave interaction when every final record is summed over? Does the same response survive if the amplitude is built by joining separately weighted layers?

The first theorem gives a conditional affirmative answer for one simultaneous refinement, large-spin and spin-weight schedule. The second extends the limit to most cuts in two specified bands, including cuts between preparation and detection. The argument retains the common final displacement and estimates its contribution. The state still uses a free radiation density and a chosen preparation.

Section 9 gives a separate measurement result. Under additional assumptions, two incident tags and two weighted sums of pointer positions measured at eleven positive strengths determine the same limiting coefficient. Theorem 9 gives a test for whether the raw measurements themselves agree. Proposition 10 shows that a nonzero response puts a lower bound on recovery error at one or more settings, even if the decoder has the classical outcomes. The bound requires uniform moment and Gram estimates and tends to zero with refinement.

The [earlier paper, version 2](https://www.alphaxiv.org/abs/2612.lorentzian-eprl-einstein-four-wave-interactionv2) studies different insertions, a different spin cost and a fixed-mean or calibrated reading. Its original freely summed measurement remains open. The new draft gives a connected response at tree order. The joint realization of Inputs 1–5 on one explicit family remains open. Input 6 is needed for composition and Input 7 for the position protocol. Deriving a physical scattering matrix remains open.

## Rebuild the PDF

With Tectonic 0.15.0 available, run the following from this folder. The first run may download TeX resources.

~~~sh
cd supplement/latex
tectonic --outdir ../.. einstein-four-wave-scattering-from-incoming-quantum-states-in-lorentzian-eprl-spin-foams.tex
~~~

The author used GPT-6.3 extensively through OpenAI Codex in the research, checks and drafting. Independent specialist review is pending.
