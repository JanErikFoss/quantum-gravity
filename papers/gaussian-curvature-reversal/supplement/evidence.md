# Gaussian curvature reversal in a partially summed EPRL saddle

[Manuscript](../README.md) · [Supplement](README.md)

These excerpts preserve original notation and historical cross-references. Commands and paths inside them refer to the originating workspace. SHA-256 covers the cited lines joined by LF without a final newline.

## finite_spinfoam_area_response.tex lines 12-94

Source file · manuscript/finite_spinfoam_area_response.tex

SHA-256 · 933275f931e4347b88f9b9488a4890c09e2d4f47cdccb15a24647f20a96c69b8

````text
\begin{document}
\maketitle
\vspace{-1.3em}
\begin{abstract}
We reconstruct the four-source curvature of a local stationary-phase contribution on a curved Lorentzian EPRL complex with fixed boundary data and a fixed pivot face. All four remaining bulk spins are summed over their finite admissible domain before solving for the microscopic saddle. On two geometries, the real leading curvature is numerically nonnegative and the Gaussian-corrected curvature has one negative and three positive directions. Withheld source directions and independently solved stationary branches test both reconstructions. The weight of the selected saddle in the physical integration cycle remains open.
\end{abstract}

\section{Local observable}
The Lorentzian EPRL model \cite{eprl} admits complex saddles near curved Regge geometries on fixed triangulations \cite{han2022,han2023}. Recent work tests the leading effective action at fixed perturbed lengths on the double-$\Delta_3$ complex and other triangulations \cite{qu2026}. Here we study how the Gaussian term changes the response to independent bulk-area sources at one finite summed saddle.

Let \(x\) denote the gauge-fixed microscopic coordinates, \(n=2j\) the integer spin labels on faces \((13,29,19,25)\), and \(t\in\mathbb R^4\) the source. The boundary and the spin on face \(28\) are fixed. The summed action \(S(x,t)\) uses source insertion \(\exp(t^{\mathrm T}(n-n_0)/L)\), where \(L=524288/\gamma\) and \(\gamma=2\times10^{-7}\). The sum includes the finite tetrahedral admissibility conditions and spin weights. The main data use the workspace geometry \(v=0.002\), with \(237\) microscopic coordinates and \(n_{28}=567898563180\).

Write \(x_\ast(t)\) for the analytic stationary branch and \(H(t)=S_{xx}(x_\ast(t),t)\). The leading and Gaussian contributions to the logarithm of its local coefficient are
\[
  S_\ast(t)=S(x_\ast(t),t),\qquad
  G(t)=\log\mu(x_\ast(t))-\tfrac12\log\det H(t).
\]
Here \(\mu\) is the native measure density. The logarithms are tracked relative to the zero-source anchor, and a constant phase convention in the Gaussian factor cancels in source derivatives. The response matrices are \(C=\partial_t^2 S_\ast(0)\) and \(P=\partial_t^2G(0)\), with
\[
  C=S_{tt}-S_{tx}H^{-1}S_{xt},\qquad M=C+P.
\]
The Schur complement is evaluated at the anchor. We report \(\Rea M\), the real curvature of the logarithm of the magnitude of the local coefficient for real \(t\).

\section{Reconstruction and numerical checks}
For each pair \(i<j\) we sample \(t=h(e_i\pm e_j)/\sqrt2\) and its negative, with \(h=0.005\). A quadratic predictor for the stationary branch uses the inverse anchor Hessian and the even part of the force along the linear predictor. A symmetric difference estimates \(d^{\mathrm T}M d\) along each unit direction \(d\). The twelve directions give a redundant fit with condition number \(\sqrt3\) in a Frobenius-orthonormal basis of symmetric matrices. Separate four-point Newton solves at nonzero source supply independent checks.

The approximate fitted real matrix in the original face coordinates is
\[
10^{12}\Rea M \simeq
\begin{pmatrix}
 -81.8973 & -75.3530 & -1.03334 & -4.82190\\
 -75.3530 & -69.1075 & -1.26251 & -4.10441\\
 -1.03334 & -1.26251 & 0.478215 & -0.541031\\
 -4.82190 & -4.10441 & -0.541031 & 0.229036
\end{pmatrix}.
\]
Its eigenvalues before rounding the matrix are
\[
  -1.51408\times10^{-10},\quad
  4.07465\times10^{-15},\quad
  2.36483\times10^{-14},\quad
  1.08270\times10^{-12}.
\]
The smallest real leading eigenvalue is \(7.74\times10^{-24}\) numerically. The other leading eigenvalues range from \(7.26\times10^{-15}\) to \(1.01\times10^{-12}\).

\begin{center}
\small
\begin{tabular}{@{}lr@{}}
\toprule
Check & Discrepancy \\
\midrule
Twelfth probe forecast before the last measurement & \(4.20\times10^{-25}\) absolute \\
Independent orthogonal source solve & \(3.12\times10^{-15}\) relative \\
Reconstructed leading matrix versus the Schur complement & \(7.15\times10^{-20}\) relative \\
\bottomrule
\end{tabular}
\end{center}

A separate four-point solve in the direction \((e_1+e_2)/\sqrt2\) gives real leading curvature \(+1.29339\times10^{-14}\) and real Gaussian curvature \(-1.50868\times10^{-10}\). The Gaussian curvature changes by \(4.28\times10^{-23}\) between the two centered steps used in that solve. Two disjoint pair partitions give the same trace and predict the sum of the last two pair responses. The eleventh measurement then fixes the forecast for the twelfth.

A further four-point solve along \(d=(0.283989,-0.323313,0.902673,0)\) gives positive combined real curvature \(6.05315\times10^{-13}\), in agreement with the prediction from the three-face fit.

\clearpage
\section{Second geometry and scope}
At \(v=0.005\), we reconstruct the same four-source matrix from ten independent directions using centered four-point solves at nonzero source. The design condition number is 3.99. The fitted action response agrees with the direct Schur complement to \(3.86\times10^{-16}\) relative, and the sampled step sensitivity propagated to the Gaussian matrix is \(5.94\times10^{-24}\) in Frobenius norm. The combined real eigenvalues are
\[
  -5.94690\times10^{-11},\quad
  3.88171\times10^{-15},\quad
  2.07566\times10^{-14},\quad
  9.52215\times10^{-13}.
\]
The leading real eigenvalues range numerically from \(3.69\times10^{-24}\) to \(9.05\times10^{-13}\). The combined signature agrees with the first geometry. In the common ordered face coordinates, the negative eigenvectors differ by \(0.588^\circ\) after choosing the same sign. An independently solved mixture of source directions agrees with the prediction to \(1.14\times10^{-27}\) absolute and \(7.56\times10^{-17}\) relative. A separate forecast along \((e_1+e_2)/\sqrt2\) gives real combined curvature \(-5.92665\times10^{-11}\). Its full complex response agrees with a subsequent stationary solve to \(9.77\times10^{-27}\) absolute.

The same orthogonal source gives real leading curvature \(1.13787\times10^{-13}\) at \(v=0.002\) and \(1.01344\times10^{-13}\) at \(v=0.005\). After the Gaussian correction, the real values are \(-8.22414\times10^{-11}\) and \(-3.25495\times10^{-11}\). A quadratic change of one coordinate at the latter saddle shifts the real determinant and measure curvatures by approximately \(+314.967\) and \(-314.967\). Their complex sum changes by \(6.40\times10^{-27}\). The decomposition into determinant and measure contributions uses a specified chart.

The physical integration cycle may assign the saddle a zero coefficient or combine it with other saddles. At \(v=0.002\), the discrete and continuous shooting orientations differ. A transported graph bound supports the positive orientation along the sampled continuous Jacobian interpolant from a finite launch cutoff. The microscopic interpolation error and the physical integration cycle still require separate control. A uniform remainder bound for the Gaussian approximation and stability across triangulations are still open. A negative direction in \(\Rea M\) alone carries no inference about the physical spectrum.

\paragraph{Reproduction.}
The benchmark for individual sources is
\path{audit_overlap_endpoint_real_spin_benchmark.jl}.
The two data sets use
\path{endpoint_balanced_source_predictor.jl} and
\path{endpoint_full_saddle_area_source.jl}.
````
