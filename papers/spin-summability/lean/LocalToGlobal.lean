import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! The compact space of normalized spin directions in Sections 2 and 3. -/
namespace SpinSummability

open Set
open scoped BigOperators

abbrev Vertices := Fin 5
abbrev Direction := Vertices × Vertices → ℝ

def normalizedDirections : Set Direction :=
  {d | (∀ e, d e ∈ Icc 0 1) ∧
    (∀ i, d (i, i) = 0) ∧
    (∀ i j, d (i, j) = d (j, i)) ∧
    (∀ i j k, d (i, k) ≤ d (i, j) + d (j, k)) ∧
    ∃ e, d e = 1}

theorem isCompact_normalizedDirections : IsCompact normalizedDirections := by
  let cube : Set Direction := univ.pi (fun _ => Icc 0 1)
  let relations : Set Direction :=
    (⋂ i : Vertices, {d : Direction | d (i,i) = 0}) ∩
    (⋂ i : Vertices, ⋂ j : Vertices, {d : Direction | d (i,j) = d (j,i)}) ∩
    (⋂ i : Vertices, ⋂ j : Vertices, ⋂ k : Vertices,
      {d : Direction | d (i,k) ≤ d (i,j) + d (j,k)}) ∩
    (⋃ e : Vertices × Vertices, {d : Direction | d e = 1})
  have hc : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hr : IsClosed relations := by
    unfold relations
    exact (((isClosed_iInter fun i => isClosed_eq (continuous_apply (i,i)) continuous_const).inter
      (isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (continuous_apply (i,j)) (continuous_apply (j,i)))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_le (continuous_apply (i,k)) ((continuous_apply (i,j)).add
          (continuous_apply (j,k))))).inter
      (isClosed_iUnion_of_finite fun e => isClosed_eq (continuous_apply e) continuous_const)
  have he : normalizedDirections = cube ∩ relations := by
    ext d
    simp only [normalizedDirections, cube, relations, mem_setOf_eq, mem_inter_iff, mem_univ_pi,
      mem_iInter, mem_iUnion]
    tauto
  rw [he]
  exact hc.inter_right hr

/-- Adding the triangle error to every off-diagonal entry before
renormalizing repairs all triangle inequalities at once. -/
theorem repair_direction (x : Direction) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcube : ∀ e, x e ∈ Icc 0 1) (hdiag : ∀ i, x (i,i) = 0)
    (hsym : ∀ i j, x (i,j) = x (j,i))
    (htri : ∀ i j k, x (i,k) ≤ x (i,j) + x (j,k) + δ)
    (hmax : ∃ e, x e = 1) :
    ∃ d ∈ normalizedDirections, dist x d ≤ δ := by
  let d : Direction := fun e => if e.1 = e.2 then 0 else (x e + δ) / (1 + δ)
  have hpos : 0 < 1 + δ := by linarith
  have hnonneg (i j : Vertices) : 0 ≤ d (i,j) := by
    by_cases h : i = j
    · simp [d, h]
    · simpa [d, h] using div_nonneg (add_nonneg (hcube (i,j)).1 hδ) hpos.le
  refine ⟨d, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨i,j⟩
    refine ⟨hnonneg i j, ?_⟩
    by_cases h : i = j
    · simp [d, h]
    · simp only [d, if_neg h]
      apply (div_le_iff₀ hpos).mpr
      linarith [(hcube (i,j)).2]
  · intro i
    simp [d]
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp [d, h, Ne.symm h, hsym i j]
  · intro i j k
    by_cases hij : i = j
    · subst j
      simp [d]
    by_cases hjk : j = k
    · subst k
      simp [d]
    by_cases hik : i = k
    · subst k
      simpa [d] using add_nonneg (hnonneg i j) (hnonneg j i)
    · simp only [d, if_neg hij, if_neg hjk, if_neg hik, ← add_div]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      linarith [htri i j k]
  · obtain ⟨⟨i,j⟩, h⟩ := hmax
    have hne : i ≠ j := by
      intro e
      subst j
      have := hdiag i
      linarith
    exact ⟨(i,j), by simp [d, hne, h, hpos.ne']⟩
  · apply (dist_pi_le_iff hδ).mpr
    rintro ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simpa [d, hdiag] using hδ
    · rw [Real.dist_eq, abs_le]
      simp only [d, if_neg h]
      have hx0 := (hcube (i,j)).1
      have hx1 := (hcube (i,j)).2
      constructor
      · have h : (x (i,j) + δ) / (1+δ) ≤ x (i,j) + δ :=
          (div_le_iff₀ hpos).mpr (by nlinarith [mul_nonneg hδ hx0, sq_nonneg δ])
        linarith
      · have h : x (i,j) ≤ (x (i,j) + δ) / (1+δ) :=
          (le_div_iff₀ hpos).mpr (by nlinarith [mul_nonneg hδ (sub_nonneg.mpr hx1)])
        linarith

/-- Shells may contain points outside the limiting set. Uniform approach to it
still places all sufficiently late shells in a finite family of ambient opens. -/
theorem finite_cover_of_approaching_shells {X I : Type*} [PseudoMetricSpace X]
    (D : Set X) (hD : IsCompact D) (regions : I → Set X)
    (hopen : ∀ i, IsOpen (regions i)) (hcover : D ⊆ ⋃ i, regions i)
    (shell : ℕ → Set X)
    (approach : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ shell m,
      ∃ d ∈ D, dist x d < ε) :
    ∃ S : Finset I, ∃ N : ℕ, ∀ m ≥ N, shell m ⊆ ⋃ i ∈ S, regions i := by
  classical
  obtain ⟨S, hS⟩ := hD.elim_finite_subcover regions hopen hcover
  have hU : IsOpen (⋃ i ∈ S, regions i) := isOpen_iUnion fun i =>
    isOpen_iUnion fun _ => hopen i
  obtain ⟨ε, hε, hin⟩ := hD.exists_thickening_subset_open hU hS
  obtain ⟨N, hN⟩ := approach ε hε
  exact ⟨S, N, fun m hm x hx => hin (Metric.mem_thickening_iff.mpr (hN m hm x hx))⟩

noncomputable def regionalMass {X : Type*} {Spin : ℕ → Type*}
    [∀ m, Fintype (Spin m)] (direction : ∀ m, Spin m → X)
    (mass : ∀ m, Spin m → ℝ) (U : Set X) (m : ℕ) : ℝ := by
  classical
  exact ∑ a : Spin m, if direction m a ∈ U then mass m a else 0

/-- A fixed finite sum of local bounds dominates each sufficiently late shell. -/
theorem finite_shell_majorant {X I : Type*} [PseudoMetricSpace X]
    {Spin : ℕ → Type*} [∀ m, Fintype (Spin m)]
    (D : Set X) (hD : IsCompact D) (regions : I → Set X)
    (hopen : ∀ i, IsOpen (regions i)) (hcover : D ⊆ ⋃ i, regions i)
    (direction : ∀ m, Spin m → X) (mass : ∀ m, Spin m → ℝ)
    (hnonneg : ∀ m a, 0 ≤ mass m a)
    (approach : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ a : Spin m,
      ∃ d ∈ D, dist (direction m a) d < ε)
    (majorant : I → ℕ → ℝ)
    (hlocal : ∀ i, ∃ N : ℕ, ∀ m ≥ N,
      regionalMass direction mass (regions i) m ≤ majorant i m) :
    ∃ S : Finset I, ∃ cutoff : ℕ, ∀ m ≥ cutoff,
      (∑ a : Spin m, mass m a) ≤ ∑ i ∈ S, majorant i m := by
  classical
  obtain ⟨S, N, hN⟩ := finite_cover_of_approaching_shells D hD regions hopen hcover
    (fun m => range (direction m)) (fun ε hε => by
      obtain ⟨N, hN⟩ := approach ε hε
      refine ⟨N, fun m hm x hx => ?_⟩
      obtain ⟨a, ha⟩ := hx
      rw [← ha]
      exact hN m hm a)
  choose T hT using hlocal
  let cutoff := max N (S.sup T)
  refine ⟨S, cutoff, fun m hcutoff => ?_⟩
  have hb :
      (∑ a : Spin m, mass m a) ≤ ∑ i ∈ S, majorant i m := by
    have hpoint (a : Spin m) :
        mass m a ≤ ∑ i ∈ S, if direction m a ∈ regions i then mass m a else 0 := by
      have hmem := hN m ((le_max_left _ _).trans hcutoff)
        (mem_range_self a)
      simp only [mem_iUnion] at hmem
      obtain ⟨i, hi, hai⟩ := hmem
      calc
        mass m a = (if direction m a ∈ regions i then mass m a else 0) := by simp [hai]
        _ ≤ ∑ i ∈ S, if direction m a ∈ regions i then mass m a else 0 :=
          Finset.single_le_sum (f := fun k => if direction m a ∈ regions k then mass m a else 0)
            (fun k _ => by
              change 0 ≤ if direction m a ∈ regions k then mass m a else 0
              exact ite_nonneg (hnonneg m a) le_rfl) hi
    calc
      _ ≤ ∑ a : Spin m, ∑ i ∈ S, if direction m a ∈ regions i then mass m a else 0 :=
        Finset.sum_le_sum (fun a _ => hpoint a)
      _ = ∑ i ∈ S, regionalMass direction mass (regions i) m := by
        unfold regionalMass
        exact Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun i hi =>
        hT i m ((Finset.le_sup hi).trans ((le_max_right _ _).trans hcutoff)))
  exact hb

/-- Summability of all coefficients follows from eventually summable local
majorants on an ambient open cover of the compact limit set. -/
theorem summable_of_local_shell_majorants {X I : Type*} [PseudoMetricSpace X]
    {Spin : ℕ → Type*} [∀ m, Fintype (Spin m)]
    (D : Set X) (hD : IsCompact D) (regions : I → Set X)
    (hopen : ∀ i, IsOpen (regions i)) (hcover : D ⊆ ⋃ i, regions i)
    (direction : ∀ m, Spin m → X) (mass : ∀ m, Spin m → ℝ)
    (hnonneg : ∀ m a, 0 ≤ mass m a)
    (approach : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ a : Spin m,
      ∃ d ∈ D, dist (direction m a) d < ε)
    (majorant : I → ℕ → ℝ) (hmajorant : ∀ i, Summable (majorant i))
    (hlocal : ∀ i, ∃ N : ℕ, ∀ m ≥ N,
      regionalMass direction mass (regions i) m ≤ majorant i m) :
    Summable (fun a : Σ m, Spin m => mass a.1 a.2) := by
  classical
  obtain ⟨S, cutoff, hcutoff⟩ :=
    finite_shell_majorant D hD regions hopen hcover direction mass hnonneg approach majorant hlocal
  refine (summable_sigma_of_nonneg (fun a => hnonneg a.1 a.2)).mpr
    ⟨fun _ => Summable.of_finite, ?_⟩
  simp only [tsum_fintype]
  apply (summable_nat_add_iff cutoff).mp
  refine Summable.of_nonneg_of_le (g := fun j => ∑ a, mass (j + cutoff) a)
    (f := fun j => ∑ i ∈ S, majorant i (j + cutoff))
    (fun _ => Finset.sum_nonneg (fun _ _ => hnonneg _ _))
    (fun j => hcutoff (j + cutoff) (by omega)) ?_
  have sumMajorants (s : Finset I) : Summable (fun m : ℕ => ∑ i ∈ s, majorant i m) := by
      induction s using Finset.induction_on with
      | empty => simpa using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
      | insert a s ha ih =>
        simpa only [Finset.sum_insert ha] using (hmajorant a).add ih
  exact (summable_nat_add_iff (f := fun m : ℕ => ∑ i ∈ S, majorant i m) cutoff).mpr
    (sumMajorants S)

def ApproximateDirection (δ : ℝ) (x : Direction) : Prop :=
  (∀ e, x e ∈ Icc 0 1) ∧
  (∀ i, x (i,i) = 0) ∧
  (∀ i j, x (i,j) = x (j,i)) ∧
  (∀ i j k, x (i,k) ≤ x (i,j) + x (j,k) + δ) ∧
  ∃ e, x e = 1

theorem normalized_labels_are_approximate
    (n : Vertices × Vertices → ℕ) (k B : ℕ) (hk : 0 < k)
    (hbound : ∀ e, n e ≤ k) (hmax : ∃ e, n e = k)
    (hdiag : ∀ i, n (i,i) = 0) (hsym : ∀ i j, n (i,j) = n (j,i))
    (htri : ∀ i j l, n (i,l) ≤ n (i,j) + n (j,l) + B) :
    ApproximateDirection ((B : ℝ) / k) (fun e => (n e : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact ⟨by positivity, (div_le_one hk').mpr (by exact_mod_cast hbound e)⟩
  · intro i
    simp [hdiag]
  · intro i j
    dsimp only
    rw [hsym i j]
  · intro i j l
    rw [← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hk').mpr
    exact_mod_cast htri i j l
  · obtain ⟨e, he⟩ := hmax
    exact ⟨e, by simp [he, hk'.ne']⟩

/-- The local-to-global criterion for the normalized five-vertex label
space. Triangle errors may be positive at every finite shell. -/
theorem summable_normalized_spin_shells {I : Type*} {Spin : ℕ → Type*}
    [∀ m, Fintype (Spin m)]
    (regions : I → Set Direction) (hopen : ∀ i, IsOpen (regions i))
    (hcover : normalizedDirections ⊆ ⋃ i, regions i)
    (direction : ∀ m, Spin m → Direction) (defect : ℕ → ℝ)
    (hdefect : ∀ m, 0 ≤ defect m)
    (small : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, defect m < ε)
    (hdir : ∀ m a, ApproximateDirection (defect m) (direction m a))
    (mass : ∀ m, Spin m → ℝ) (hnonneg : ∀ m a, 0 ≤ mass m a)
    (majorant : I → ℕ → ℝ) (hs : ∀ i, Summable (majorant i))
    (hlocal : ∀ i, ∃ N : ℕ, ∀ m ≥ N,
      regionalMass direction mass (regions i) m ≤ majorant i m) :
    Summable (fun a : Σ m, Spin m => mass a.1 a.2) := by
  refine summable_of_local_shell_majorants normalizedDirections isCompact_normalizedDirections
    regions hopen hcover direction mass hnonneg ?_ majorant hs hlocal
  intro ε hε
  obtain ⟨N, hN⟩ := small ε hε
  refine ⟨N, fun m hm a => ?_⟩
  obtain ⟨hc, hd, hsym, htri, hmax⟩ := hdir m a
  obtain ⟨d, hd, hdist⟩ := repair_direction (direction m a) (defect m) (hdefect m)
    hc hd hsym htri hmax
  exact ⟨d, hd, hdist.trans_lt (hN m hm)⟩

/-- The defect inherited from a fixed spectator bound vanishes uniformly
throughout the dyadic shell, including spins at the lower endpoint. -/
theorem dyadic_defect_eventually_small (B : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, (B : ℝ) / (2 : ℝ)^m < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / ε)
  refine ⟨N, fun m hm => ?_⟩
  have hden : (0 : ℝ) < 2^m := by positivity
  have hlarge : (B : ℝ) / ε < (2 : ℝ)^m := calc
    _ < (N : ℝ) := hN
    _ ≤ (m : ℝ) := by exact_mod_cast hm
    _ < _ := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  apply (div_lt_iff₀ hden).mpr
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hlarge

/-- A shell from the paper, with any choice of admissible subset of the
finite integer label box and a finite, nonnegative coefficient per label. -/
theorem summable_dyadic_spin_shells {I : Type*} {Spin : ℕ → Type*}
    [∀ m, Fintype (Spin m)]
    (regions : I → Set Direction) (hopen : ∀ i, IsOpen (regions i))
    (hcover : normalizedDirections ⊆ ⋃ i, regions i)
    (labels : ∀ m, Spin m → Vertices × Vertices → ℕ)
    (top : ∀ m, Spin m → ℕ) (B : ℕ)
    (hscale : ∀ m a, 2^m ≤ top m a)
    (hbound : ∀ m a e, labels m a e ≤ top m a)
    (hmax : ∀ m a, ∃ e, labels m a e = top m a)
    (hdiag : ∀ m a i, labels m a (i,i) = 0)
    (hsym : ∀ m a i j, labels m a (i,j) = labels m a (j,i))
    (htri : ∀ m a i j k, labels m a (i,k) ≤ labels m a (i,j) + labels m a (j,k) + B)
    (mass : ∀ m, Spin m → ℝ) (hnonneg : ∀ m a, 0 ≤ mass m a)
    (majorant : I → ℕ → ℝ) (hs : ∀ i, Summable (majorant i))
    (hlocal : ∀ i, ∃ N : ℕ, ∀ m ≥ N,
      regionalMass (fun m a e => (labels m a e : ℝ) / top m a) mass (regions i) m ≤ majorant i m) :
    Summable (fun a : Σ m, Spin m => mass a.1 a.2) := by
  refine summable_normalized_spin_shells regions hopen hcover
    (fun m a e => (labels m a e : ℝ) / top m a) (fun m => (B : ℝ) / 2^m)
    (fun _ => by positivity) (dyadic_defect_eventually_small B) ?_ mass hnonneg majorant hs hlocal
  intro m a
  have hpow : (0 : ℕ) < 2^m := by positivity
  have hk := hpow.trans_le (hscale m a)
  obtain ⟨hc, hd, hsy, ht, hm⟩ := normalized_labels_are_approximate
    (labels m a) (top m a) B hk (hbound m a) (hmax m a) (hdiag m a) (hsym m a) (htri m a)
  refine ⟨hc, hd, hsy, ?_, hm⟩
  intro i j k
  have hb : (B : ℝ) / (top m a : ℝ) ≤ (B : ℝ) / (2 : ℝ)^m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hscale m a)
  exact (ht i j k).trans (add_le_add_right hb _)

def polynomialGeometric (p : ℕ) (r : ℝ) (m : ℕ) : ℝ := (1 + (m : ℝ))^p * r^m

theorem summable_polynomialGeometric (p : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Summable (polynomialGeometric p r) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr₁
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^p * r^n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p hn)
  convert hs.mul_right r⁻¹ using 1
  funext n
  unfold polynomialGeometric
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  rw [add_comm (1 : ℝ) n]
  field_simp [hr.ne']

theorem polynomialGeometric_add_le (p : ℕ) {r : ℝ} (hr : 0 ≤ r) (K j : ℕ) :
    polynomialGeometric p r (j + K) ≤
      polynomialGeometric p r K * polynomialGeometric p r j := by
  unfold polynomialGeometric
  rw [Nat.cast_add, pow_add]
  rw [mul_mul_mul_comm, ← mul_pow]
  rw [mul_comm (r^K) (r^j)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) (Nat.cast_nonneg j)]

/-- A polynomial times geometric shell envelope gives a tail with the
same polynomial degree and geometric decay rate. -/
theorem polynomialGeometric_shell_tail {F : ℕ → ℝ} {p cutoff : ℕ} {r C : ℝ}
    (hF : ∀ m, 0 ≤ F m) (hr : 0 < r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (hbound : ∀ m ≥ cutoff, F m ≤ C * polynomialGeometric p r m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K ≥ cutoff,
      (∑' j, F (j + K)) ≤ A * polynomialGeometric p r K := by
  have hs := summable_polynomialGeometric p hr hr₁
  let total := ∑' m, polynomialGeometric p r m
  refine ⟨C * total, mul_nonneg hC (tsum_nonneg (fun m => by
    unfold polynomialGeometric; positivity)), ?_⟩
  intro K hK
  have hcmp (j : ℕ) : F (j + K) ≤
      (C * polynomialGeometric p r K) * polynomialGeometric p r j := by
    calc
      _ ≤ C * polynomialGeometric p r (j + K) := hbound _ (by omega)
      _ ≤ C * (polynomialGeometric p r K * polynomialGeometric p r j) :=
        mul_le_mul_of_nonneg_left (polynomialGeometric_add_le p hr.le K j) hC
      _ = _ := (mul_assoc _ _ _).symm
  have hsum := hs.mul_left (C * polynomialGeometric p r K)
  calc
    _ ≤ ∑' j, (C * polynomialGeometric p r K) * polynomialGeometric p r j :=
      (hsum.of_nonneg_of_le (fun j => hF (j + K)) hcmp).tsum_le_tsum hcmp hsum
    _ = (C * polynomialGeometric p r K) * total := hs.tsum_mul_left _
    _ = _ := by ring

theorem polynomialGeometric_mono {p q m : ℕ} {r s : ℝ}
    (hp : p ≤ q) (hr : 0 ≤ r) (hrs : r ≤ s) :
    polynomialGeometric p r m ≤ polynomialGeometric q s m := by
  unfold polynomialGeometric
  apply mul_le_mul
  · exact pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg m)) hp
  · exact pow_le_pow_left₀ hr hrs m
  · positivity
  · positivity

/-- Finite sums preserve a polynomial times geometric envelope. -/
theorem finite_polynomialGeometric_majorant {I : Type*} (S : Finset I)
    (C : I → ℝ) (hC : ∀ i, 0 ≤ C i) (p : I → ℕ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ q : ℕ, ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ m : ℕ, (∑ i ∈ S, C i * polynomialGeometric (p i) (r i) m) ≤
        A * polynomialGeometric q s m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, 0, 1/2, by norm_num, by norm_num, fun _ => by simp⟩
  | insert a S ha ih =>
    obtain ⟨A, hA, q, s, hs, hs₁, hb⟩ := ih
    let q' := max (p a) q
    let s' := max (r a) s
    refine ⟨C a + A, add_nonneg (hC a) hA, q', s',
      (hr a).trans_le (le_max_left _ _), max_lt (hr₁ a) hs₁, ?_⟩
    intro m
    rw [Finset.sum_insert ha, add_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (polynomialGeometric_mono (le_max_left _ _) (hr a).le (le_max_left _ _)) (hC a)
    · exact (hb m).trans (mul_le_mul_of_nonneg_left
        (polynomialGeometric_mono (le_max_right _ _) hs.le (le_max_right _ _)) hA)

/-- Quantitative form of the local-to-global criterion in dyadic shell
index. A geometric ratio r corresponds to exponent -log₂(r) in the cutoff. -/
theorem quantitative_local_shell_tail {X I : Type*} [PseudoMetricSpace X]
    {Spin : ℕ → Type*} [∀ m, Fintype (Spin m)]
    (D : Set X) (hD : IsCompact D) (regions : I → Set X)
    (hopen : ∀ i, IsOpen (regions i)) (hcover : D ⊆ ⋃ i, regions i)
    (direction : ∀ m, Spin m → X) (mass : ∀ m, Spin m → ℝ)
    (hnonneg : ∀ m a, 0 ≤ mass m a)
    (approach : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ a : Spin m,
      ∃ d ∈ D, dist (direction m a) d < ε)
    (C : I → ℝ) (hC : ∀ i, 0 ≤ C i) (p : I → ℕ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1)
    (hlocal : ∀ i, ∃ N : ℕ, ∀ m ≥ N,
      regionalMass direction mass (regions i) m ≤ C i * polynomialGeometric (p i) (r i) m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ q K₀ : ℕ, ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ K ≥ K₀,
      (∑' j, ∑ a : Spin (j + K), mass (j + K) a) ≤ A * polynomialGeometric q s K := by
  obtain ⟨S, K₀, hS⟩ := finite_shell_majorant
    D hD regions hopen hcover direction mass hnonneg approach _ hlocal
  obtain ⟨A, hA, q, s, hs, hs₁, hb⟩ := finite_polynomialGeometric_majorant S C hC p r hr hr₁
  have hF : ∀ m, 0 ≤ ∑ a : Spin m, mass m a :=
    fun m => Finset.sum_nonneg (fun a _ => hnonneg m a)
  obtain ⟨C', hC', htail⟩ := polynomialGeometric_shell_tail hF hs hs₁ hA
    (fun m hm => (hS m hm).trans (hb m))
  exact ⟨C', hC', q, K₀, s, hs, hs₁, htail⟩

end SpinSummability
