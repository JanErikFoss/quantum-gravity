import GrowingCutRayCap

/-! The physical invariant projector is supported on zero
total magnetic charge. This yields the magnetic support-window
bound used when a ray configuration violates vector closure. -/
namespace SpinSummability.GrowingCut
open MeasureTheory
open scoped Matrix

noncomputable def polarPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem polarPhase_add (s t : ℝ) : polarPhase (s+t) = polarPhase s * polarPhase t := by
  simp [polarPhase, add_mul, Complex.exp_add]

theorem polarPhase_conj (t : ℝ) : (starRingEnd ℂ) (polarPhase t) = polarPhase (-t) := by
  unfold polarPhase
  rw [← Complex.exp_conj]
  simp [neg_mul, mul_neg]

theorem polarPhase_pow (t : ℝ) (m : ℕ) : polarPhase t ^ m = polarPhase (m*t) := by
  simp only [polarPhase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

noncomputable def magneticPolarRotation (t : ℝ) : SpinRotation :=
  spinRotationOf (polarPhase t) 0 (by
    have h : ‖polarPhase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    norm_num [← Complex.sq_norm, h])

theorem magneticPolarRotation_spinor (t : ℝ) (z : Spinor) :
    spinRotate (magneticPolarRotation t) z = (polarPhase t * z.1, polarPhase (-t) * z.2) := by
  rw [spinRotate_eq]
  change (polarPhase t * z.1 + 0*z.2, -(starRingEnd ℂ) 0 * z.1 + (starRingEnd ℂ) (polarPhase t) * z.2) = _
  simp [polarPhase_conj]

noncomputable def magneticCharge (n : ℕ) (i : Fin (n+1)) : ℝ :=
  2 * (i.val : ℝ) - (n : ℝ)

theorem magneticKet_polarRotation (n : ℕ) (t : ℝ) (z : Spinor) (i : Fin (n+1)) :
    magneticKet n (spinRotate (magneticPolarRotation t) z) i =
      polarPhase (magneticCharge n i * t) * magneticKet n z i := by
  have hi : i.val ≤ n := by omega
  rw [magneticPolarRotation_spinor]
  simp only [magneticKet, coherentComponents, spinorMonomial, mul_pow, polarPhase_pow]
  have hphase : polarPhase ((i.val : ℝ)*t) * polarPhase (((n-i.val : ℕ) : ℝ)*(-t)) =
      polarPhase (magneticCharge n i * t) := by
    rw [← polarPhase_add, magneticCharge, Nat.cast_sub hi]
    congr 1
    ring
  calc
    _ = (polarPhase ((i.val : ℝ)*t) * polarPhase (((n-i.val : ℕ) : ℝ)*(-t))) *
        ((↑(Real.sqrt (n.choose i.val)) : ℂ) * (z.1^i.val * z.2^(n-i.val))) := by ring
    _ = _ := by rw [hphase]

theorem physicalSpinAction_polarRotation (n : ℕ) (t : ℝ) :
    physicalSpinAction n (magneticPolarRotation t) =
      Matrix.diagonal (fun i => polarPhase (magneticCharge n i * t)) := by
  apply magneticMatrix_ext_of_kets n
  intro z
  funext i
  change (physicalSpinMatrix n (magneticPolarRotation t) *ᵥ magneticKet n z) i =
    (Matrix.diagonal (fun i => polarPhase (magneticCharge n i * t)) *ᵥ magneticKet n z) i
  rw [physicalSpinMatrix_action, Matrix.mulVec_diagonal, magneticKet_polarRotation]

theorem spinHaarAverage_right_invariant {J : Type*} [Fintype J] [DecidableEq J]
    (D : SpinRotation →* Matrix J J ℂ) (hD : ∀ i j, Continuous (fun g => D g i j))
    (g : SpinRotation) : spinHaarAverage D * D g = spinHaarAverage D := by
  ext i j
  calc
    _ = ∫ k, (D k * D g) i j ∂spinRotationHaar := by
      simp only [Matrix.mul_apply, spinHaarAverage]
      rw [integral_finset_sum _ (fun l _ => ((hD i l).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _)]
      simp_rw [integral_mul_const]
    _ = _ := by
      simp only [← map_mul, spinHaarAverage]
      exact integral_mul_right_eq_self (fun k => D k i j) g

section Tensor
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

noncomputable def totalMagneticCharge (a : CoherentMagneticTuple n) : ℝ :=
  ∑ i, magneticCharge (n i) (a i)

omit [DecidableEq ι] in
theorem polarPhase_sum (s : ι → ℝ) :
    (∏ i, polarPhase (s i)) = polarPhase (∑ i, s i) := by
  unfold polarPhase
  rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]

theorem physicalTensorAction_polarRotation (t : ℝ) :
    compactTensorAction n (fun i => physicalSpinAction (n i)) (magneticPolarRotation t) =
      Matrix.diagonal (fun a => polarPhase (totalMagneticCharge n a * t)) := by
  classical
  ext a b
  change (∏ i, physicalSpinAction (n i) (magneticPolarRotation t) (a i) (b i)) = _
  simp_rw [physicalSpinAction_polarRotation]
  by_cases h : a = b
  · subst b
    simp only [Matrix.diagonal_apply_eq, polarPhase_sum, totalMagneticCharge, Finset.sum_mul]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem physicalInvariantProjector_support (v : CoherentMagneticTuple n → ℂ)
    (a : CoherentMagneticTuple n) (ha : totalMagneticCharge n a ≠ 0) :
    (physicalInvariantProjector n *ᵥ v) a = 0 := by
  let w := totalMagneticCharge n a
  let t := Real.pi / w
  let D := compactTensorAction n (fun i => physicalSpinAction (n i))
  let P := physicalInvariantProjector n
  have hD := compactTensorAction_continuous n (fun i => physicalSpinAction (n i))
    (fun i => physicalSpinAction_continuous (n i))
  have hf : D (magneticPolarRotation t) *ᵥ (P *ᵥ v) = P *ᵥ v := by
    rw [Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ v) (spinHaarAverage_invariant D hD (magneticPolarRotation t))
  have hh := congrFun hf a
  change (compactTensorAction n (fun i => physicalSpinAction (n i))
    (magneticPolarRotation t) *ᵥ (P *ᵥ v)) a = _ at hh
  rw [physicalTensorAction_polarRotation, Matrix.mulVec_diagonal] at hh
  have he : totalMagneticCharge n a * t = Real.pi := by
    change w * (Real.pi / w) = Real.pi
    field_simp [w,ha]
  rw [he, polarPhase, Complex.exp_pi_mul_I, neg_one_mul] at hh
  exact neg_eq_self.mp hh

noncomputable def magneticTensorNorm (u : CoherentMagneticTuple n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖u i‖^2)

private noncomputable def magneticTensorPair (u v : CoherentMagneticTuple n → ℂ) : ℂ :=
  ∑ i, star (u i) * v i

private theorem magneticTensorPair_adjoint
    (M : Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ)
    (u v : CoherentMagneticTuple n → ℂ) :
    magneticTensorPair n u (Mᴴ *ᵥ v) = magneticTensorPair n (M *ᵥ u) v := by
  simp only [magneticTensorPair, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.mul_sum, star_sum, StarMul.star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem magneticTensorPair_re_self (u : CoherentMagneticTuple n → ℂ) :
    (magneticTensorPair n u u).re = (magneticTensorNorm n u)^2 := by
  unfold magneticTensorPair magneticTensorNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem physicalInvariantProjector_norm_sq_le_window
    (v : CoherentMagneticTuple n → ℂ) (W : Finset (CoherentMagneticTuple n))
    (hW : ∀ i, totalMagneticCharge n i = 0 → i ∈ W) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ v))^2 ≤ ∑ i ∈ W, ‖v i‖^2 := by
  let D := compactTensorAction n (fun i => physicalSpinAction (n i))
  let P := physicalInvariantProjector n
  let u := P *ᵥ v
  let M := magneticTensorNorm n u
  let N := Real.sqrt (∑ i ∈ W, ‖v i‖^2)
  have hSelf : Pᴴ = P := spinHaarAverage_selfAdjoint D (compactTensorAction_inv n _ (fun i => physicalSpinAction_inv (n i)))
  have hId : P * P = P := spinHaarAverage_idempotent D
    (compactTensorAction_continuous n _ (fun i => physicalSpinAction_continuous (n i)))
  have huv : magneticTensorPair n u v = magneticTensorPair n u u := by
    have he := magneticTensorPair_adjoint n P u v
    rw [hSelf, show P *ᵥ v = u from rfl,
      show P *ᵥ u = u by dsimp only [u]; rw [Matrix.mulVec_mulVec, hId]] at he
    exact he.symm
  have hzero (i : CoherentMagneticTuple n) (hi : i ∉ W) : u i = 0 :=
    physicalInvariantProjector_support n v i (fun h => hi (hW i h))
  have hp : magneticTensorPair n u v = ∑ i ∈ W, star (u i) * v i := by
    unfold magneticTensorPair
    symm
    refine Finset.sum_subset (Finset.subset_univ W) ?_
    intro i _ hi
    rw [hzero i hi, star_zero, zero_mul]
  have hWnorm : (∑ i ∈ W, ‖u i‖^2) ≤ ∑ i, ‖u i‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) (fun _ _ _ => sq_nonneg _)
  have hMN : M^2 ≤ M*N := calc
    _ = (magneticTensorPair n u v).re := by rw [huv, magneticTensorPair_re_self]
    _ ≤ ‖magneticTensorPair n u v‖ := Complex.re_le_norm _
    _ ≤ ∑ i ∈ W, ‖u i‖ * ‖v i‖ := by
      rw [hp]
      simpa only [norm_mul, norm_star] using norm_sum_le W (fun i => star (u i) * v i)
    _ ≤ Real.sqrt (∑ i ∈ W, ‖u i‖^2) * N := Real.sum_mul_le_sqrt_mul_sqrt W _ _
    _ ≤ M*N := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hWnorm) (Real.sqrt_nonneg _)
  have hn : 0 ≤ N := Real.sqrt_nonneg _
  have hm : M ≤ N := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (hn.trans_lt hh)]
  change M^2 ≤ _
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2).trans_eq ?_
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem magneticCharge_abs_le (m : ℕ) (i : Fin (m+1)) :
    |magneticCharge m i| ≤ (m : ℝ) := by
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast (show i.val ≤ m by omega)
  have hj : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  unfold magneticCharge
  constructor <;> linarith

/-- On the tensor invariant subspace, the magnetic charge of
any selected legs is confined by the sum of the omitted doubled
spins. For three legs of a tetrahedron, the omitted spin is the
fixed boundary spin. -/
theorem physicalInvariantProjector_norm_sq_le_partial_band
    (v : CoherentMagneticTuple n → ℂ) (s : Finset ι) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ v))^2 ≤
      ∑ a ∈ Finset.univ.filter (fun a : CoherentMagneticTuple n =>
        |∑ i ∈ s, magneticCharge (n i) (a i)| ≤ ∑ i ∈ Finset.univ \ s, (n i : ℝ)), ‖v a‖^2 := by
  classical
  apply physicalInvariantProjector_norm_sq_le_window
  intro a ha
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _,?_⟩
  have hz := Finset.sum_sdiff (f := fun i => magneticCharge (n i) (a i)) (Finset.subset_univ s)
  rw [← totalMagneticCharge, ha] at hz
  have he : (∑ i ∈ s, magneticCharge (n i) (a i)) =
      -(∑ i ∈ Finset.univ \ s, magneticCharge (n i) (a i)) := by linarith
  rw [he, abs_neg]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => magneticCharge_abs_le (n i) (a i))


theorem physicalInvariantProjector_coherent_rotate (z : ι → Spinor) (g : SpinRotation) :
    physicalInvariantProjector n *ᵥ tensorLegKet n (fun i => magneticKet (n i) (spinRotate g (z i))) =
      physicalInvariantProjector n *ᵥ tensorLegKet n (fun i => magneticKet (n i) (z i)) := by
  let D (i : ι) := physicalSpinAction (n i)
  have h (i : ι) : magneticKet (n i) (spinRotate g (z i)) =
      D i g *ᵥ magneticKet (n i) (z i) := (physicalSpinMatrix_action _ _ _).symm
  simp_rw [h]
  rw [← compactTensorAction_mulVec n D, Matrix.mulVec_mulVec]
  have he : physicalInvariantProjector n * compactTensorAction n D g = physicalInvariantProjector n :=
    spinHaarAverage_right_invariant _ (compactTensorAction_continuous n D
      (fun i => physicalSpinAction_continuous (n i))) g
  rw [he]

omit [DecidableEq ι] in
theorem tensorCoherentKet_norm_sq (z : ι → Spinor) (hz : ∀ i, spinorSize (z i) = 1)
    (a : CoherentMagneticTuple n) :
    ‖tensorLegKet n (fun i => magneticKet (n i) (z i)) a‖^2 =
      ∏ i, poleMass (n i) (a i) (‖(z i).1‖^2) := by
  simp only [tensorLegKet, norm_prod, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => coherentComponents_weights _ _ _ (hz i)

/-- At any compactly rotated axis, the norm squared of the
projected coherent tensor is bounded by the exact finite
product-binomial mass of the permitted partial magnetic band. -/
theorem physicalInvariantProjector_coherent_binomial_band (z : ι → Spinor)
    (hz : ∀ i, spinorSize (z i) = 1) (g : SpinRotation) (s : Finset ι) :
    (magneticTensorNorm n (physicalInvariantProjector n *ᵥ
      tensorLegKet n (fun i => magneticKet (n i) (z i))))^2 ≤
      ∑ a ∈ Finset.univ.filter (fun a : CoherentMagneticTuple n =>
        |∑ i ∈ s, magneticCharge (n i) (a i)| ≤ ∑ i ∈ Finset.univ \ s, (n i : ℝ)),
          ∏ i, poleMass (n i) (a i) (‖(spinRotate g (z i)).1‖^2) := by
  rw [← physicalInvariantProjector_coherent_rotate n z g]
  refine (physicalInvariantProjector_norm_sq_le_partial_band n _ s).trans_eq ?_
  apply Finset.sum_congr rfl
  intro a _
  exact tensorCoherentKet_norm_sq n (fun i => spinRotate g (z i))
    (fun i => (spinRotate_size g (z i)).trans (hz i)) a


end Tensor
end SpinSummability.GrowingCut
