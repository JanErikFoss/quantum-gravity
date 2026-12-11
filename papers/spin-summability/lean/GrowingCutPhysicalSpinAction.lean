import GrowingCutHaarProjector

/-! The compact spin-n/2 action in the physical magnetic basis.
Construct its matrix via the coherent resolution and verify the
action on every coherent ket using the binomial reproducing kernel. -/
namespace SpinSummability.GrowingCut
open MeasureTheory Set
open scoped Matrix

abbrev MagneticVector (n : ℕ) := Fin (n+1) → ℂ

noncomputable def magneticKet (n : ℕ) (z : Spinor) : MagneticVector n :=
  fun i => coherentComponents n z i

noncomputable def magneticPair {n : ℕ} (u v : MagneticVector n) : ℂ :=
  ∑ i, star (u i) * v i

noncomputable def spinorHermitian (u v : Spinor) : ℂ :=
  star u.1 * v.1 + star u.2 * v.2

theorem magneticPair_coherent (n : ℕ) (u v : Spinor) :
    magneticPair (magneticKet n u) (magneticKet n v) = spinorHermitian u v ^ n := by
  unfold magneticPair magneticKet
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => star (coherentComponents n u i) * coherentComponents n v i)]
  rw [spinorHermitian, add_pow]
  apply Finset.sum_congr rfl
  intro i _
  unfold coherentComponents spinorMonomial
  simp only [StarMul.star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
  have h : (↑(Real.sqrt (n.choose i)) : ℂ) * (↑(Real.sqrt (n.choose i)) : ℂ) =
      (n.choose i : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  rw [mul_pow, mul_pow, ← h]
  ring

theorem spinorHermitian_rotate (g : SpinRotation) (u v : Spinor) :
    spinorHermitian (spinRotate g u) (spinRotate g v) = spinorHermitian u v := by
  let a := g.val 0 0
  let b := g.val 0 1
  have hnorm : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
    change (↑(Complex.normSq (g.val 0 0) + Complex.normSq (g.val 0 1)) : ℂ) = 1
    rw [spinRotation_unit g, Complex.ofReal_one]
  unfold spinorHermitian
  rw [spinRotate_eq, spinRotate_eq]
  change star (a*u.1+b*u.2) * (a*v.1+b*v.2) +
      star (-(starRingEnd ℂ) b*u.1+(starRingEnd ℂ) a*u.2) *
        (-(starRingEnd ℂ) b*v.1+(starRingEnd ℂ) a*v.2) = _
  simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_conj]
  calc
    _ = (a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b) *
        ((starRingEnd ℂ) u.1 * v.1 + (starRingEnd ℂ) u.2 * v.2) := by ring
    _ = _ := by rw [hnorm, one_mul]

theorem magneticPair_coherent_rotate (n : ℕ) (g : SpinRotation) (u v : Spinor) :
    magneticPair (magneticKet n (spinRotate g u)) (magneticKet n (spinRotate g v)) =
      magneticPair (magneticKet n u) (magneticKet n v) := by
  rw [magneticPair_coherent, magneticPair_coherent, spinorHermitian_rotate]

theorem magneticSpinRotate_mul (g h : SpinRotation) (z : Spinor) :
    spinRotate (g*h) z = spinRotate g (spinRotate h z) := by
  change (g.val * h.val) • z = _
  exact mul_smul _ _ _

theorem magneticSpinRotate_one (z : Spinor) : spinRotate 1 z = z := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) • z = z
  exact one_smul _ _

theorem magneticSpinRotate_inv (g : SpinRotation) (z : Spinor) :
    spinRotate g (spinRotate g⁻¹ z) = z := by
  rw [← magneticSpinRotate_mul, mul_inv_cancel, magneticSpinRotate_one]

private theorem magneticKet_continuous (n : ℕ) (i : Fin (n+1)) :
    Continuous (fun z : Spinor => magneticKet n z i) := by
  unfold magneticKet coherentComponents spinorMonomial
  fun_prop

private theorem magneticSpinRotate_joint_continuous :
    Continuous (fun p : SpinRotation × Spinor => spinRotate p.1 p.2) := by
  have hentry (i j : Fin 2) : Continuous (fun g : SpinRotation => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  simp_rw [spinRotate_eq]
  have ha := (hentry 0 0).comp (continuous_fst (X := SpinRotation) (Y := Spinor))
  have hb := (hentry 0 1).comp (continuous_fst (X := SpinRotation) (Y := Spinor))
  have hc := continuous_fst.comp (continuous_snd (X := SpinRotation) (Y := Spinor))
  have hd := continuous_snd.comp (continuous_snd (X := SpinRotation) (Y := Spinor))
  exact ((ha.mul hc).add (hb.mul hd)).prodMk
    (((Complex.continuous_conj.comp hb).neg.mul hc).add ((Complex.continuous_conj.comp ha).mul hd))

private theorem magneticSpinRotate_continuous (g : SpinRotation) : Continuous (spinRotate g) :=
  magneticSpinRotate_joint_continuous.comp (continuous_const.prodMk continuous_id)

/-- Resolution of a general magnetic vector, not just of a ket
already in coherent form. -/
theorem magneticKet_reproduces (n : ℕ) (v : MagneticVector n) (i : Fin (n+1)) :
    (∫ z, (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRayUnitSection z) i *
      magneticPair (magneticKet n (spinRayUnitSection z)) v ∂spinRayProb) = v i := by
  unfold magneticPair
  simp_rw [Finset.mul_sum]
  have hi (j : Fin (n+1)) : Integrable (fun z =>
      (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRayUnitSection z) i *
        (star (magneticKet n (spinRayUnitSection z) j) * v j)) spinRayProb := by
    have h := (coherentResolutionEntry_integrable n j i).mul_const (v j)
    refine h.congr (ae_of_all _ fun z => ?_)
    unfold coherentResolutionEntry magneticKet
    ring
  rw [integral_finset_sum _ (fun j _ => hi j)]
  have he (j : Fin (n+1)) :
      (∫ z, (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRayUnitSection z) i *
        (star (magneticKet n (spinRayUnitSection z) j) * v j) ∂spinRayProb) =
          (if j = i then 1 else 0) * v j := by
    calc
      _ = ∫ z, coherentResolutionEntry n j i z * v j ∂spinRayProb := by
        apply integral_congr_ae
        exact ae_of_all _ fun _ => by unfold coherentResolutionEntry magneticKet; ring
      _ = _ := by rw [integral_mul_const, coherentResolution_one_leg]
  simp_rw [he]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem magneticKet_pair_separates (n : ℕ) (v w : MagneticVector n)
    (h : ∀ z, magneticPair (magneticKet n z) v = magneticPair (magneticKet n z) w) : v = w := by
  funext i
  rw [← magneticKet_reproduces n v i, ← magneticKet_reproduces n w i]
  simp_rw [h]

private theorem magneticPair_star_comm {n : ℕ} (v w : MagneticVector n) :
    star (magneticPair v w) = magneticPair w v := by
  simp only [magneticPair, star_sum, StarMul.star_mul, star_star]

theorem magneticMatrix_ext_of_kets (n : ℕ) (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : ∀ z, A *ᵥ magneticKet n z = B *ᵥ magneticKet n z) : A = B := by
  ext i j
  let a (k : Fin (n+1)) := star (A i k)
  let b (k : Fin (n+1)) := star (B i k)
  have hab : a = b := by
    apply magneticKet_pair_separates n
    intro z
    rw [← magneticPair_star_comm, ← magneticPair_star_comm]
    have h' := congrFun (h z) i
    change (∑ k, A i k * magneticKet n z k) = ∑ k, B i k * magneticKet n z k at h'
    simp only [magneticPair, a, b, ← StarMul.star_mul, ← star_sum, h']
    rw [star_star]
  have h' := congrArg (fun f : MagneticVector n => star (f j)) hab
  simpa only [a,b,star_star] using h'

noncomputable def physicalSpinMatrix (n : ℕ) (g : SpinRotation) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => ∫ z, (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRotate g (spinRayUnitSection z)) i *
    star (magneticKet n (spinRayUnitSection z) j) ∂spinRayProb

private theorem physicalSpinMatrix_entry_integrable (n : ℕ) (g : SpinRotation)
    (i j : Fin (n+1)) :
    Integrable (fun z => (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRotate g (spinRayUnitSection z)) i *
      star (magneticKet n (spinRayUnitSection z) j)) spinRayProb :=
  coherentChart_integrable _ ((continuous_const.mul
    ((magneticKet_continuous n i).comp (magneticSpinRotate_continuous g))).mul
      (Complex.continuous_conj.comp (magneticKet_continuous n j)))

theorem physicalSpinMatrix_mulVec_integral (n : ℕ) (g : SpinRotation) (v : MagneticVector n)
    (i : Fin (n+1)) :
    (physicalSpinMatrix n g *ᵥ v) i =
      ∫ z, (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRotate g (spinRayUnitSection z)) i *
        magneticPair (magneticKet n (spinRayUnitSection z)) v ∂spinRayProb := by
  unfold Matrix.mulVec dotProduct physicalSpinMatrix magneticPair
  simp_rw [Finset.mul_sum]
  have hi (j : Fin (n+1)) : Integrable (fun z =>
      (↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRotate g (spinRayUnitSection z)) i *
        (star (magneticKet n (spinRayUnitSection z) j) * v j)) spinRayProb := by
    simpa only [mul_assoc] using (physicalSpinMatrix_entry_integrable n g i j).mul_const (v j)
  rw [integral_finset_sum _ (fun j _ => hi j)]
  simp_rw [← mul_assoc, integral_mul_const]

theorem physicalSpinMatrix_pair (n : ℕ) (g : SpinRotation) (v : MagneticVector n) (w : Spinor) :
    magneticPair (magneticKet n w) (physicalSpinMatrix n g *ᵥ v) =
      magneticPair (magneticKet n (spinRotate g⁻¹ w)) v := by
  have hp (z : Spinor) : magneticPair (magneticKet n w) (magneticKet n (spinRotate g z)) =
      magneticPair (magneticKet n (spinRotate g⁻¹ w)) (magneticKet n z) := by
    rw [← magneticPair_coherent_rotate n g (spinRotate g⁻¹ w) z, magneticSpinRotate_inv]
  let F (g : SpinRotation) (w : Spinor) (z : SpinRay) :=
    (↑(n+1 : ℕ) : ℂ) * magneticPair (magneticKet n w) (magneticKet n (spinRotate g (spinRayUnitSection z))) *
      magneticPair (magneticKet n (spinRayUnitSection z)) v
  have hsum (g : SpinRotation) (w : Spinor) :
      magneticPair (magneticKet n w) (physicalSpinMatrix n g *ᵥ v) =
        ∫ z, F g w z ∂spinRayProb := by
    unfold magneticPair
    simp_rw [physicalSpinMatrix_mulVec_integral n g v, ← integral_const_mul]
    rw [← integral_finset_sum]
    · apply integral_congr_ae
      exact ae_of_all _ fun z => by
        unfold F magneticPair
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    · intro i _
      let G (z : Spinor) := star (magneticKet n w i) *
        ((↑(n+1 : ℕ) : ℂ) * magneticKet n (spinRotate g z) i * magneticPair (magneticKet n z) v)
      have hPair : Continuous (fun z => magneticPair (magneticKet n z) v) :=
        continuous_finset_sum _ fun j _ =>
          (Complex.continuous_conj.comp (magneticKet_continuous n j)).mul continuous_const
      have hG : Continuous G := continuous_const.mul
        ((continuous_const.mul ((magneticKet_continuous n i).comp (magneticSpinRotate_continuous g))).mul hPair)
      exact coherentChart_integrable G hG
  rw [hsum]
  have he : (∫ z, F g w z ∂spinRayProb) = ∫ z, F 1 (spinRotate g⁻¹ w) z ∂spinRayProb := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by simp only [F, hp, magneticSpinRotate_one]
  rw [he, ← hsum]
  have hOne : physicalSpinMatrix n 1 *ᵥ v = v := by
    funext i
    rw [physicalSpinMatrix_mulVec_integral]
    simpa only [magneticSpinRotate_one] using magneticKet_reproduces n v i
  rw [hOne]

theorem physicalSpinMatrix_action (n : ℕ) (g : SpinRotation) (z : Spinor) :
    physicalSpinMatrix n g *ᵥ magneticKet n z = magneticKet n (spinRotate g z) := by
  apply magneticKet_pair_separates n
  intro w
  rw [physicalSpinMatrix_pair, ← magneticPair_coherent_rotate n g (spinRotate g⁻¹ w) z,
    magneticSpinRotate_inv]

noncomputable def physicalSpinAction (n : ℕ) :
    SpinRotation →* Matrix (Fin (n+1)) (Fin (n+1)) ℂ where
  toFun := physicalSpinMatrix n
  map_one' := by
    apply magneticMatrix_ext_of_kets n
    intro z
    rw [physicalSpinMatrix_action, magneticSpinRotate_one, Matrix.one_mulVec]
  map_mul' g h := by
    apply magneticMatrix_ext_of_kets n
    intro z
    rw [← Matrix.mulVec_mulVec, physicalSpinMatrix_action, physicalSpinMatrix_action,
      physicalSpinMatrix_action, magneticSpinRotate_mul]


private theorem magneticPair_adjoint {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (v w : MagneticVector n) : magneticPair v (Mᴴ *ᵥ w) = magneticPair (M *ᵥ v) w := by
  simp only [magneticPair, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Finset.mul_sum, star_sum, StarMul.star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physicalSpinAction_inv (n : ℕ) (g : SpinRotation) :
    physicalSpinAction n g⁻¹ = (physicalSpinAction n g)ᴴ := by
  apply magneticMatrix_ext_of_kets n
  intro z
  change physicalSpinMatrix n g⁻¹ *ᵥ magneticKet n z =
    (physicalSpinMatrix n g)ᴴ *ᵥ magneticKet n z
  rw [physicalSpinMatrix_action]
  apply magneticKet_pair_separates n
  intro w
  rw [magneticPair_adjoint, physicalSpinMatrix_action,
    ← magneticPair_coherent_rotate n g w (spinRotate g⁻¹ z), magneticSpinRotate_inv]

set_option maxHeartbeats 600000 in
theorem physicalSpinAction_continuous (n : ℕ) (i j : Fin (n+1)) :
    Continuous (fun g => physicalSpinAction n g i j) := by
  let Q (g : SpinRotation) (z : Spinor) := (↑(n+1 : ℕ) : ℂ) *
    magneticKet n (spinRotate g z) i * star (magneticKet n z j)
  let F (g : SpinRotation) (p : ℝ × ℝ) := Q g (chartSpinor p.1 p.2)
  have hC : Continuous (fun p : ℝ × ℝ => chartSpinor p.1 p.2) := by
    unfold chartSpinor
    fun_prop
  have hQ (g : SpinRotation) : Continuous (Q g) :=
    ((continuous_const.mul ((magneticKet_continuous n i).comp (magneticSpinRotate_continuous g))).mul
      (Complex.continuous_conj.comp (magneticKet_continuous n j)))
  have hJoint : Continuous (Function.uncurry F) := by
    have hh : Continuous (fun p : SpinRotation × (ℝ × ℝ) => (p.1, chartSpinor p.2.1 p.2.2)) :=
      continuous_fst.prodMk (hC.comp continuous_snd)
    have hg := (magneticKet_continuous n i).comp (magneticSpinRotate_joint_continuous.comp hh)
    have hs : Continuous (fun p : SpinRotation × (ℝ × ℝ) => chartSpinor p.2.1 p.2.2) :=
      hC.comp continuous_snd
    have hz := Complex.continuous_conj.comp ((magneticKet_continuous n j).comp hs)
    exact (continuous_const.mul hg).mul hz
  have he (g : SpinRotation) : physicalSpinAction n g i j =
      ∫ p in (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), F g p := by
    change (∫ z, Q g (spinRayUnitSection z) ∂spinRayProb) = _
    rw [coherentChart_integral (Q g) (hQ g)]
    unfold poleChartMeasure
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.prod_restrict, ← Measure.volume_eq_prod]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hJoint (isCompact_Icc.prod isCompact_Icc)

/-- The physical invariant projector on the tensor of the actual
spin-n/2 magnetic spaces, not an abstract choice of leg action. -/
noncomputable def physicalInvariantProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) : Matrix (CoherentMagneticTuple n) (CoherentMagneticTuple n) ℂ :=
  spinHaarAverage (compactTensorAction n (fun i => physicalSpinAction (n i)))

theorem physicalInvariantProjector_coherent_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (a b : CoherentMagneticTuple n) :
    (∫ z, projectedCoherentEntry n (physicalInvariantProjector n) a b z
      ∂coherentTensorRayMeasure (ι := ι)) = physicalInvariantProjector n a b :=
  compactTensorAction_coherent_resolution n
    (fun i => physicalSpinAction (n i)) (fun i => physicalSpinAction_continuous (n i))
    (fun i => physicalSpinAction_inv (n i)) a b

/-- Physical coherent ket input at each leg of the compact incidence. -/
theorem physicalInvariantProjector_coherent_incidence_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (ℓ : (i : ι) → Fin (n i+1) → ℂ) (z : ι → Spinor) :
    ‖∫ g, ∏ i, ∑ a, ℓ i a * magneticKet (n i) (spinRotate g (z i)) a ∂spinRotationHaar‖ ≤
      (∏ i, Real.sqrt (∑ a, ‖ℓ i a‖ ^ 2)) *
        Real.sqrt (∑ a, ‖(physicalInvariantProjector n *ᵥ tensorLegKet n (fun i => magneticKet (n i) (z i))) a‖ ^ 2) := by
  have h (g : SpinRotation) (i : ι) :
      physicalSpinAction (n i) g *ᵥ magneticKet (n i) (z i) =
        magneticKet (n i) (spinRotate g (z i)) := physicalSpinMatrix_action _ _ _
  simp_rw [← h]
  exact compactTensorAction_incidence_le n (fun i => physicalSpinAction (n i))
    (fun i => physicalSpinAction_continuous (n i)) ℓ (fun i => magneticKet (n i) (z i))


noncomputable def magneticVectorNorm {n : ℕ} (u : MagneticVector n) : ℝ :=
  Real.sqrt (∑ i, ‖u i‖ ^ 2)

theorem magneticVectorNorm_nonneg {n : ℕ} (u : MagneticVector n) :
    0 ≤ magneticVectorNorm u := Real.sqrt_nonneg _

private theorem magneticPair_self_re {n : ℕ} (u : MagneticVector n) :
    (magneticPair u u).re = ∑ i, ‖u i‖ ^ 2 := by
  unfold magneticPair
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

theorem physicalSpinAction_pair_preserving (n : ℕ) (g : SpinRotation) (u v : MagneticVector n) :
    magneticPair (physicalSpinAction n g *ᵥ u) (physicalSpinAction n g *ᵥ v) = magneticPair u v := by
  rw [← magneticPair_adjoint, Matrix.mulVec_mulVec, ← physicalSpinAction_inv, ← map_mul,
    inv_mul_cancel, map_one, Matrix.one_mulVec]

theorem physicalSpinAction_norm_preserving (n : ℕ) (g : SpinRotation) (u : MagneticVector n) :
    magneticVectorNorm (physicalSpinAction n g *ᵥ u) = magneticVectorNorm u := by
  unfold magneticVectorNorm
  rw [← magneticPair_self_re, ← magneticPair_self_re, physicalSpinAction_pair_preserving]

noncomputable def physicalAxisMagneticPair (n : ℕ) (ρ r : ℝ) (u v : MagneticVector n) : ℂ :=
  ∑ i, star (u i) * chartBoostDiagonal n i ρ r * v i

theorem physicalAxisMagneticPair_coherent (n : ℕ) (ρ r : ℝ) (u v : Spinor) :
    physicalAxisMagneticPair n ρ r (magneticKet n u) (magneticKet n v) =
      coherentLorentzWedge n ρ (spinBoost r) u v := by
  rw [coherentLorentzWedge_axis]
  unfold physicalAxisMagneticPair magneticKet coherentAxisWedge magneticPairing
  exact Fin.sum_univ_eq_sum_range (fun i : ℕ => star (coherentComponents n u i) *
    chartBoostDiagonal n i ρ r * coherentComponents n v i) (n+1)

private theorem chartBoostDiagonal_physical_radial (n t : ℕ) (ht : t ≤ n) (ρ : ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) :
    ‖chartBoostDiagonal n t ρ r‖ ≤ physicalWedgeRadialConstant a * Real.exp (-a*r) := by
  let C := physicalWedgeRadialConstant a
  by_cases hr : Real.log 24 ≤ r
  · let m := min t (n-t)
    have hm : 2*m ≤ n := by
      dsimp only [m]
      omega
    have hd : ‖chartBoostDiagonal n t ρ r‖ ≤
        ((4/(1-a))*Real.exp (-a*r))*(12*Real.exp (-r))^m := by
      by_cases h : t ≤ n-t
      · rw [show m = t from min_eq_left h]
        exact chartBoostDiagonal_long_le n t (by omega) ρ ha ha' hr
      · rw [show m = n-t from min_eq_right (by omega)]
        refine (chartBoostDiagonal_le_gammaZero n t ht ρ r).trans ?_
        rw [← chartBoostDiagonal_pole_exchange n t ht,
          chartBoostDiagonal_gammaZero_inverse n (n-t) (Nat.sub_le _ _) r]
        exact chartBoostDiagonal_long_le n (n-t) (by omega) 0 ha ha' hr
    have hb := longDamping_mem r hr
    have hq := pow_le_one₀ hb.1 (hb.2.trans (by norm_num : (1 : ℝ)/2 ≤ 1)) (n := m)
    have hc : 0 ≤ 4/(1-a) := div_nonneg (by norm_num) (sub_nonneg.mpr ha'.le)
    calc
      _ ≤ ((4/(1-a))*Real.exp (-a*r))*(12*Real.exp (-r))^m := hd
      _ ≤ (4/(1-a))*Real.exp (-a*r) := mul_le_of_le_one_right
        (mul_nonneg hc (Real.exp_pos _).le) hq
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) (sub_nonneg.mpr ha'.le)).trans
          (le_max_right _ _)) (Real.exp_pos _).le
  · refine (chartBoostDiagonal_norm_le_one n t ht ρ r).trans ?_
    calc
      1 ≤ Real.exp (a*Real.log 24) * Real.exp (-a*r) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        have h := mul_le_mul_of_nonneg_left (le_of_not_ge hr) ha
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem physicalAxisMagneticPair_radial (n : ℕ) (ρ : ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (u v : MagneticVector n) :
    ‖physicalAxisMagneticPair n ρ r u v‖ ≤
      physicalWedgeRadialConstant a * Real.exp (-a*r) * (magneticVectorNorm u * magneticVectorNorm v) := by
  let C := physicalWedgeRadialConstant a * Real.exp (-a*r)
  have hC : 0 ≤ C := mul_nonneg ((Real.exp_pos _).le.trans (le_max_left _ _)) (Real.exp_pos _).le
  unfold physicalAxisMagneticPair
  calc
    _ ≤ ∑ i : Fin (n+1), ‖star (u i) * chartBoostDiagonal n i ρ r * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (n+1), C * (‖u i‖ * ‖v i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_mul, norm_star, ← mul_assoc, mul_comm C ‖u i‖]
      gcongr
      exact chartBoostDiagonal_physical_radial n i (by omega) ρ ha ha'
    _ ≤ C * (magneticVectorNorm u * magneticVectorNorm v) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)

/-- In Cartan frames the physical wedge extends from coherent
endpoints to arbitrary magnetic vectors, with the same radial
operator constant. -/
theorem coherentLorentzWedge_magnetic_extension (n : ℕ) (ρ : ℝ) (g : LorentzSpin)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    ∃ W : MagneticVector n → MagneticVector n → ℂ,
      (∀ u v, W (magneticKet n u) (magneticKet n v) = coherentLorentzWedge n ρ g u v) ∧
      (∀ u v, ‖W u v‖ ≤ physicalWedgeRadialConstant a * Real.exp (-a*lorentzRapidity g) *
        (magneticVectorNorm u * magneticVectorNorm v)) := by
  obtain ⟨k,l,h⟩ := coherentLorentzWedge_reduce_to_boost n ρ g
  let b := spinRotationTranspose l⁻¹
  let c := spinRotationTranspose k
  refine ⟨fun u v => physicalAxisMagneticPair n ρ (lorentzRapidity g)
    (physicalSpinAction n b *ᵥ u) (physicalSpinAction n c *ᵥ v), ?_, ?_⟩
  · intro u v
    change physicalAxisMagneticPair n ρ (lorentzRapidity g)
      (physicalSpinMatrix n b *ᵥ magneticKet n u) (physicalSpinMatrix n c *ᵥ magneticKet n v) = _
    rw [physicalSpinMatrix_action, physicalSpinMatrix_action, physicalAxisMagneticPair_coherent]
    exact (h u v).symm
  · intro u v
    simpa only [physicalSpinAction_norm_preserving] using physicalAxisMagneticPair_radial n ρ ha ha'
      (physicalSpinAction n b *ᵥ u) (physicalSpinAction n c *ᵥ v)

end SpinSummability.GrowingCut
