import Mathlib
import Target

open NathansonRestrictedRealization Matrix Set
open scoped Topology

private theorem sizesMono (h k : ℕ) : Monotone (sizesAt h k) := by
  intro N M hNM
  apply Finset.image_subset_image
  apply Finset.powersetCard_mono
  apply Finset.image_subset_image
  exact Finset.range_mono (Nat.succ_le_succ hNM)

private theorem realizationOfMembership {h k N t : ℕ} (ht : t ∈ sizesAt h k N) :
    ∃ A : Finset ℤ, A.card = k ∧ (restrictedSumset h A).card = t := by
  unfold sizesAt at ht
  obtain ⟨A, hA, hcard⟩ := Finset.mem_image.mp ht
  exact ⟨A, (Finset.mem_powersetCard.mp hA).2, hcard⟩

-- Before the least complete interval, the filter keeps exactly the smaller endpoints.
private theorem candidateLeastOfCutoff (h k : ℕ)
    (hcut : ∀ t : ℕ, (∃ A : Finset ℤ, A.card = k ∧ (restrictedSumset h A).card = t) →
      t ∈ sizesAt h k (k - 1).factorial) :
    ∀ N : ℕ, (∀ t : ℕ, (∃ A : Finset ℤ, A.card = k ∧ (restrictedSumset h A).card = t) →
      t ∈ sizesAt h k N) ↔ candidate h k ≤ N := by
  classical
  let cutoff := (k - 1).factorial
  have hall (N : ℕ) : sizesAt h k N ⊆ sizesAt h k cutoff :=
    fun t ht => hcut t (realizationOfMembership ht)
  let witness : ∃ N, sizesAt h k N = sizesAt h k cutoff := ⟨cutoff, rfl⟩
  let least := Nat.find witness
  have hleast : sizesAt h k least = sizesAt h k cutoff := Nat.find_spec witness
  have hbound : least ≤ cutoff := Nat.find_min' witness rfl
  have heq (N : ℕ) : sizesAt h k N = sizesAt h k cutoff ↔ least ≤ N := by
    constructor
    · exact Nat.find_min' witness
    · intro hN
      apply Finset.Subset.antisymm (hall N)
      rw [← hleast]
      exact sizesMono h k hN
  have hcount : candidate h k = least := by
    unfold candidate
    change ((Finset.range cutoff).filter fun N => sizesAt h k N ≠ sizesAt h k cutoff).card = _
    suffices hset : (Finset.range cutoff).filter
        (fun N => sizesAt h k N ≠ sizesAt h k cutoff) = Finset.range least by
      rw [hset, Finset.card_range]
    ext N
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    change N < cutoff ∧ ¬ (sizesAt h k N = sizesAt h k cutoff) ↔ N < least
    rw [not_congr (heq N), not_le]
    omega
  intro N
  rw [hcount, ← heq N]
  constructor
  · intro hN
    apply Finset.Subset.antisymm (hall N)
    exact fun t ht => hN t (realizationOfMembership ht)
  · intro hN t ht
    rw [hN]
    exact hcut t ht

private def feasible {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (b : ι → ℝ) :
    Set (κ → ℝ) := {x | ∀ i, b i ≤ A i ⬝ᵥ x}

-- A nonzero direction annihilating every tight row would give a feasible open segment.
private theorem noTightDirection {ι κ : Type} [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (b : ι → ℝ) {x : κ → ℝ}
    (hx : x ∈ (feasible A b).extremePoints ℝ) (v : κ → ℝ)
    (hv : ∀ i, b i = A i ⬝ᵥ x → A i ⬝ᵥ v = 0) : v = 0 := by
  have localFeasible : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ feasible A b := by
    change ∀ᶠ t : ℝ in 𝓝 0, ∀ i, b i ≤ A i ⬝ᵥ (x + t • v)
    rw [Filter.eventually_all]
    intro i
    have ht (t : ℝ) : A i ⬝ᵥ (x + t • v) = A i ⬝ᵥ x + t * (A i ⬝ᵥ v) := by
      simp [dotProduct_add, dotProduct_smul]
    simp only [ht]
    rcases lt_or_eq_of_le (hx.1 i) with hlt | heq
    · have hopen : IsOpen {t : ℝ | b i < A i ⬝ᵥ x + t * (A i ⬝ᵥ v)} :=
        isOpen_lt continuous_const (by fun_prop)
      have hmem : (0 : ℝ) ∈ {t : ℝ | b i < A i ⬝ᵥ x + t * (A i ⬝ᵥ v)} := by
        simpa only [Set.mem_ofPred_eq, zero_mul, add_zero] using hlt
      have hev : ∀ᶠ t : ℝ in 𝓝 0, b i < A i ⬝ᵥ x + t * (A i ⬝ᵥ v) :=
        hopen.mem_nhds hmem
      exact hev.mono fun _ h => h.le
    · exact Filter.Eventually.of_forall fun t => by simp [hv i heq, heq]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp localFeasible
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by dsimp [t]; linarith
  have hplus : x + t • v ∈ feasible A b := hball (by
    simpa [Real.dist_eq, abs_of_pos ht] using htε)
  have hminus : x - t • v ∈ feasible A b := by
    simpa only [neg_smul, sub_eq_add_neg] using hball (y := -t) (by
      simpa [Real.dist_eq, abs_of_pos ht] using htε)
  have hmid : x ∈ openSegment ℝ (x + t • v) (x - t • v) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := hx.2 hplus hminus hmid
  have hzero : t • v = 0 := by
    calc
      _ = (x + t • v) - x := by abel
      _ = 0 := by rw [heq, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (ne_of_gt ht)

private theorem det_small {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ d.factorial := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d), (1 : ℤ) := Finset.sum_le_sum fun σ _ => by
      change |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ i, A (σ i) i| ≤ 1
      rw [abs_mul, Finset.abs_prod]
      have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hA _ _)
    _ = _ := by simp [Fintype.card_perm]

private theorem dual_dot {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ (fun i => f (Pi.single i 1)) = f u := by
  classical
  conv_rhs => rw [pi_eq_sum_univ u]
  simp only [dotProduct, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  funext j
  by_cases h : i = j <;> simp [h, eq_comm]

private theorem tightRowsSpan {ι : Type} [Finite ι] {d : ℕ}
    (A : Matrix ι (Fin d) ℝ) (b : ι → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ (feasible A b).extremePoints ℝ) :
    Submodule.span ℝ (Set.range fun i : {i // b i = A i ⬝ᵥ x} => A i.1) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  let v : Fin d → ℝ := fun i => f (Pi.single i 1)
  have hv : v = 0 := noTightDirection A b hx v fun i hi => by
    change A i ⬝ᵥ (fun j => f (Pi.single j 1)) = 0
    rw [dual_dot]
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  apply LinearMap.ext
  intro u
  have hz := dual_dot f u
  change u ⬝ᵥ v = f u at hz
  simpa [hv] using hz.symm

private theorem tightIndependent {ι : Type} [Finite ι] {d : ℕ}
    (A : Matrix ι (Fin d) ℝ) (b : ι → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ (feasible A b).extremePoints ℝ) :
    ∃ sel : Fin d → ι, (∀ i, b (sel i) = A (sel i) ⬝ᵥ x) ∧
      LinearIndependent ℝ (fun i => A (sel i)) := by
  classical
  let S := Set.range (fun i : {i // b i = A i ⬝ᵥ x} => A i.1)
  have hS : Submodule.span ℝ S = ⊤ := tightRowsSpan A b hx
  have hdim : Module.finrank ℝ (Submodule.span ℝ S) = d := by
    rw [hS, finrank_top]
    simp
  obtain ⟨v, hv, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have mem (i) : ∃ j : {i // b i = A i ⬝ᵥ x}, A j.1 = v i := hv i
  choose j hj using mem
  let e : Fin d ≃ Fin (Module.finrank ℝ (Submodule.span ℝ S)) := finCongr hdim.symm
  refine ⟨fun i => (j (e i)).1, fun i => (j (e i)).2, ?_⟩
  simp only [hj]
  exact hind.comp _ e.injective

-- Choose independent tight rows and clear the denominator using their determinant.
private theorem scaledIntegerPoint {ι : Type} [Finite ι] {d : ℕ}
    (A : Matrix ι (Fin d) ℤ) (rhs : ι → ℤ)
    {x : Fin d → ℝ}
    (hx : x ∈ (feasible (A.map ((↑) : ℤ → ℝ)) (fun i => (rhs i : ℝ))).extremePoints ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∃ D : ℕ, 0 < D ∧ D ≤ d.factorial ∧ ∃ y : Fin d → ℤ, ∀ j, (y j : ℝ) = D * x j := by
  obtain ⟨sel, ht, hind⟩ := tightIndependent _ _ hx
  let M : Matrix (Fin d) (Fin d) ℤ := A.submatrix sel id
  let b : Fin d → ℤ := rhs ∘ sel
  let Mr : Matrix (Fin d) (Fin d) ℝ := M.map ((↑) : ℤ → ℝ)
  have hMr : IsUnit Mr := Matrix.linearIndependent_row_iff_isUnit.mp hind
  have hMrDet : Mr.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Mr).mp hMr)
  have hCast : (M.det : ℝ) = Mr.det := (Int.castRingHom ℝ).map_det M
  have hM : M.det ≠ 0 := by exact_mod_cast (hCast ▸ hMrDet)
  have hr : Mr *ᵥ x = fun i => (b i : ℝ) := by
    funext i
    exact (ht i).symm
  let D := M.det.natAbs
  have hD : 0 < D := Int.natAbs_pos.mpr hM
  have hDle : D ≤ d.factorial := by
    have h := det_small M (fun i j => hA (sel i) j)
    exact_mod_cast (show (D : ℤ) ≤ d.factorial from by simpa only [D, Int.natCast_natAbs] using h)
  refine ⟨D, hD, hDle, fun j => M.det.sign * Matrix.cramer M b j, ?_⟩
  have hcramer :
      Matrix.cramer Mr (fun i => (b i : ℝ)) = Mr.det • x := by
    rw [← hr, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  intro j
  have hc : (Matrix.cramer M b j : ℝ) = Matrix.cramer Mr (fun i => (b i : ℝ)) j := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    change (Int.castRingHom ℝ) (M.updateCol j b).det =
      ((M.map (Int.castRingHom ℝ)).updateCol j ((Int.castRingHom ℝ) ∘ b)).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_updateCol]
  rw [Int.cast_mul, hc, hcramer, Pi.smul_apply, smul_eq_mul, ← hCast, ← mul_assoc,
    ← Int.cast_mul, Int.sign_mul_self_eq_natAbs]
  rfl

private theorem extremeAtMaximum {d : ℕ} (S : Set (Fin d → ℝ))
    (hs : IsCompact S) (j : Fin d) {x : Fin d → ℝ} (hx : x ∈ S) :
    ∃ z ∈ S.extremePoints ℝ, x j ≤ z j := by
  let l : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let face := {y ∈ S | ∀ w ∈ S, l w ≤ l y}
  have exposed : IsExposed ℝ S face := fun _ => ⟨l, rfl⟩
  obtain ⟨y, hy, himax⟩ := hs.exists_isMaxOn ⟨x, hx⟩ l.continuous.continuousOn
  obtain ⟨z, hz⟩ := (exposed.isCompact hs).extremePoints_nonempty ⟨y, hy, himax⟩
  exact ⟨z, exposed.isExtreme.extremePoints_subset_extremePoints hz, hz.1.2 _ hx⟩

private abbrev OrderingRow (d : ℕ) :=
  Option (Finset (Fin (d + 2)) × Finset (Fin (d + 2)))

private def subsetCoeff {d : ℕ} (S : Finset (Fin (d + 2))) (j : Fin (d + 1)) : ℤ :=
  if j ≠ Fin.last d ∧ j.succ ∈ S then 1 else 0

private def subsetOffset {d : ℕ} (S : Finset (Fin (d + 2))) : ℤ :=
  if Fin.last (d + 1) ∈ S then 1 else 0

private def subsetValue {d : ℕ} (v : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 2))) : ℝ :=
  subsetOffset S + ∑ j, (subsetCoeff S j : ℝ) * v j

private theorem valueAtZero {d : ℕ} (v : Fin (d + 1) → ℝ) :
    subsetValue v {0} = 0 := by
  simp [subsetValue, subsetOffset, subsetCoeff, Fin.succ_ne_zero]

private theorem valueAtSucc {d : ℕ} (v : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    subsetValue v {j.succ} = if j = Fin.last d then 1 else v j := by
  classical
  by_cases hj : j = Fin.last d
  · subst j
    simp [subsetValue, subsetCoeff, subsetOffset, Fin.succ_last]
  have hlast : Fin.last (d + 1) ≠ j.succ := by
    rw [← Fin.succ_last d]
    intro h
    exact hj (Fin.succ_injective _ h.symm)
  have hcoeff (i : Fin (d + 1)) : (subsetCoeff {j.succ} i : ℝ) =
      if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst i
      simp [subsetCoeff, hj]
    · simp [subsetCoeff, h]
  simp [subsetValue, hcoeff, subsetOffset, hj, hlast]

private theorem subsetValue_sum {d : ℕ} (v : Fin (d + 1) → ℝ) (S : Finset (Fin (d + 2))) :
    (∑ i ∈ S, subsetValue v {i}) = subsetValue v S := by
  classical
  have hoff : (∑ i ∈ S, (subsetOffset {i} : ℝ)) = subsetOffset S := by
    simp [subsetOffset, Finset.sum_ite_eq]
  have hcoeff (j : Fin (d + 1)) : (∑ i ∈ S, (subsetCoeff {i} j : ℝ)) = subsetCoeff S j := by
    by_cases hj : j = Fin.last d
    · simp [subsetCoeff, hj]
    · simp [subsetCoeff, hj, Finset.sum_ite_eq]
  simp only [subsetValue, Finset.sum_add_distrib, hoff]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hcoeff]

private def originalSum {d : ℕ} (w : Fin (d + 2) → ℤ) (S : Finset (Fin (d + 2))) : ℤ :=
  ∑ i ∈ S, (w i - w 0)

private def orderingMatrix {d : ℕ} (w : Fin (d + 2) → ℤ) :
    Matrix (OrderingRow d) (Fin (d + 1)) ℤ
  | none, j => if j = Fin.last d then 1 else 0
  | some (S, T), j =>
      if originalSum w S ≤ originalSum w T then
        subsetCoeff T j - subsetCoeff S j -
          if j = Fin.last d ∧ originalSum w S < originalSum w T then 1 else 0
      else 0

private def orderingRhs {d : ℕ} (w : Fin (d + 2) → ℤ) : OrderingRow d → ℤ
  | none => 0
  | some (S, T) =>
      if originalSum w S ≤ originalSum w T then subsetOffset S - subsetOffset T else 0

private theorem orderingMatrix_small {d : ℕ} (w : Fin (d + 2) → ℤ) (r : OrderingRow d)
    (j : Fin (d + 1)) : |orderingMatrix w r j| ≤ 1 := by
  rcases r with _ | ⟨S, T⟩
  · by_cases hj : j = Fin.last d <;> simp [orderingMatrix, hj]
  · by_cases hj : j = Fin.last d
    · simp only [orderingMatrix, subsetCoeff, hj, ne_eq, not_true_eq_false, false_and,
        ite_false, sub_self, true_and]
      split_ifs <;> norm_num
    · simp only [orderingMatrix, subsetCoeff, hj, ne_eq, not_false_eq_true, true_and,
        false_and, ite_false, sub_zero]
      split_ifs <;> norm_num

private theorem orderingFeasible {d : ℕ} (w : Fin (d + 2) → ℤ) (v : Fin (d + 1) → ℝ) :
    v ∈ feasible ((orderingMatrix w).map ((↑) : ℤ → ℝ)) (fun i => (orderingRhs w i : ℝ)) ↔
    0 ≤ v (Fin.last d) ∧
    ∀ S T, originalSum w S ≤ originalSum w T →
      subsetValue v S + (if originalSum w S < originalSum w T then v (Fin.last d) else 0) ≤
        subsetValue v T := by
  classical
  have hnone :
      ((orderingMatrix w).map ((↑) : ℤ → ℝ)) none ⬝ᵥ v = v (Fin.last d) := by
    simp [dotProduct, orderingMatrix, ite_mul]
  have hsome (S T : Finset (Fin (d + 2))) (h : originalSum w S ≤ originalSum w T) :
      (orderingRhs w (some (S, T)) : ℝ) ≤ ((orderingMatrix w).map ((↑) : ℤ → ℝ))
        (some (S, T)) ⬝ᵥ v ↔
        subsetValue v S + (if originalSum w S < originalSum w T then v (Fin.last d) else 0) ≤
          subsetValue v T := by
    unfold subsetValue
    simp only [orderingRhs, orderingMatrix, ite_eq_left h, Matrix.map_apply, Int.cast_sub, dotProduct,
      sub_mul, Finset.sum_sub_distrib]
    by_cases ht : originalSum w S < originalSum w T
    · simp [ht, ite_mul]
      constructor <;> intro hval <;> linarith only [hval]
    · simp [ht]
      constructor <;> intro hval <;> linarith only [hval]
  constructor
  · intro hv
    refine ⟨?_, fun S T h => (hsome S T h).mp (hv (some (S, T)))⟩
    have hh := hv none
    simpa only [orderingRhs, Int.cast_zero, hnone] using hh
  · rintro ⟨hn, h⟩ r
    rcases r with _ | ⟨S, T⟩
    · simpa only [orderingRhs, Int.cast_zero, hnone] using hn
    · by_cases ht : originalSum w S ≤ originalSum w T
      · exact (hsome S T ht).mpr (h S T ht)
      · simp [orderingRhs, orderingMatrix, ht, dotProduct]

private theorem lastOriginalPos {d : ℕ} {w : Fin (d + 2) → ℤ} (hw : StrictMono w) :
    0 < w (Fin.last (d+1)) - w 0 := by
  have hlt : (0 : Fin (d+2)) < Fin.last (d+1) := by apply Fin.lt_def.mpr; simp
  exact sub_pos.mpr (hw hlt)

-- The normalized endpoint coordinates and singleton comparisons bound the variables.
private theorem orderingCompact {d : ℕ} (w : Fin (d + 2) → ℤ) (hw : StrictMono w) :
    IsCompact (feasible ((orderingMatrix w).map ((↑) : ℤ → ℝ))
      (fun i => (orderingRhs w i : ℝ))) := by
  let A := (orderingMatrix w).map ((↑) : ℤ → ℝ)
  let b := fun i => (orderingRhs w i : ℝ)
  have hclosed : IsClosed (feasible A b) := by
    have hset : feasible A b = ⋂ i, {v : Fin (d+1) → ℝ | b i ≤ A i ⬝ᵥ v} := by
      ext v
      simp [feasible]
    rw [hset]
    apply isClosed_iInter
    intro i
    exact isClosed_le continuous_const (by unfold dotProduct; fun_prop)
  apply (isCompact_Icc (a := (0 : Fin (d+1) → ℝ)) (b := 1)).of_isClosed_subset hclosed
  intro v hv
  obtain ⟨hno, hyes⟩ := (orderingFeasible w v).mp hv
  have hmargin (i j : Fin (d+2)) (hij : i < j) :
      subsetValue v {i} + v (Fin.last d) ≤ subsetValue v {j} := by
    have hlt : originalSum w {i} < originalSum w {j} := by
      simpa only [originalSum, Finset.sum_singleton, sub_lt_sub_iff_right] using hw hij
    simpa only [ite_eq_left hlt] using hyes {i} {j} hlt.le
  constructor
  · intro j
    change 0 ≤ v j
    by_cases hj : j = Fin.last d
    · simpa only [hj] using hno
    · have h := hmargin 0 j.succ (Fin.succ_pos j)
      rw [valueAtZero, valueAtSucc, ite_eq_right hj] at h
      linarith
  · intro j
    change v j ≤ 1
    by_cases hj : j = Fin.last d
    · have h := hmargin 0 (Fin.last d).succ (Fin.succ_pos _)
      rw [valueAtZero, valueAtSucc, ite_eq_left rfl] at h
      simpa only [hj, zero_add] using h
    · have hlt : j.succ < (Fin.last d).succ :=
        Fin.succ_lt_succ_iff.mpr (Fin.lt_last_iff_ne_last.mpr hj)
      have h := hmargin j.succ (Fin.last d).succ hlt
      rw [valueAtSucc, ite_eq_right hj, valueAtSucc, ite_eq_left rfl] at h
      linarith

private theorem initialOrderingPoint {d : ℕ} (w : Fin (d + 2) → ℤ) (hw : StrictMono w) :
    ∃ v ∈ feasible ((orderingMatrix w).map ((↑) : ℤ → ℝ)) (fun i => (orderingRhs w i : ℝ)),
      0 < v (Fin.last d) := by
  let L : ℝ := (w (Fin.last (d+1)) - w 0 : ℤ)
  have hL : 0 < L := by
    change (0 : ℝ) < ((w (Fin.last (d+1)) - w 0 : ℤ) : ℝ)
    exact_mod_cast lastOriginalPos hw
  let v (i : Fin (d+1)) : ℝ :=
    if i = Fin.last d then 1 / L else (w i.succ - w 0 : ℤ) / L
  have vLast : v (Fin.last d) = 1 / L := by simp [v]
  have value (i : Fin (d+2)) : subsetValue v {i} = (w i - w 0 : ℤ) / L := by
    induction i using Fin.cases with
    | zero => simp [valueAtZero]
    | succ j =>
      rw [valueAtSucc]
      by_cases hj : j = Fin.last d
      · subst j
        rw [ite_eq_left rfl, Fin.succ_last]
        exact (div_self (ne_of_gt hL)).symm
      · simp [hj, v]
  have sumValue (S : Finset (Fin (d+2))) : subsetValue v S = (originalSum w S : ℝ) / L := by
    rw [← subsetValue_sum, originalSum, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => value i
  refine ⟨v, (orderingFeasible w v).mpr ⟨by rw [vLast]; positivity, ?_⟩, by rw [vLast]; positivity⟩
  intro S T h
  rw [sumValue, sumValue, vLast]
  by_cases hh : originalSum w S < originalSum w T
  · rw [ite_eq_left hh, ← add_div]
    exact (div_le_div_iff_of_pos_right hL).2 (by exact_mod_cast (show originalSum w S + 1 ≤ originalSum w T by omega))
  · rw [ite_eq_right hh, add_zero]
    exact (div_le_div_iff_of_pos_right hL).2 (by exact_mod_cast h)

-- A positive common margin preserves every strict comparison of subset sums.
private theorem compressOrdering {d : ℕ} (w : Fin (d+2) → ℤ) (hw : StrictMono w) :
    ∃ z : Fin (d+2) → ℤ, StrictMono z ∧ (∀ i, 0 ≤ z i ∧ z i ≤ ((d+1).factorial : ℤ)) ∧
      ∀ S T : Finset (Fin (d+2)), originalSum w S ≤ originalSum w T ↔
        (∑ i ∈ S, z i) ≤ ∑ i ∈ T, z i := by
  let A := orderingMatrix w
  let b := orderingRhs w
  let F := feasible (A.map ((↑) : ℤ → ℝ)) (fun r => (b r : ℝ))
  obtain ⟨_, hini, hI⟩ := initialOrderingPoint w hw
  obtain ⟨v, hv, hvpos⟩ := extremeAtMaximum F (orderingCompact w hw) (Fin.last d) hini
  obtain ⟨D, hD, hDle, y, hy⟩ := scaledIntegerPoint A b hv (orderingMatrix_small w)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hnonzero : 0 < v (Fin.last d) := hI.trans_le hvpos
  have hcomp := ((orderingFeasible w v).mp hv.1).2
  have hle (S T : Finset (Fin (d+2))) (h : originalSum w S ≤ originalSum w T) :
      subsetValue v S ≤ subsetValue v T := by
    have hh := hcomp S T h
    split_ifs at hh <;> linarith
  have hlt (S T : Finset (Fin (d+2))) (h : originalSum w S < originalSum w T) :
      subsetValue v S < subsetValue v T := by
    have hh := hcomp S T h.le
    rw [ite_eq_left h] at hh
    linarith
  let z (i : Fin (d+2)) : ℤ :=
    (D : ℤ) * subsetOffset {i} + ∑ j, subsetCoeff {i} j * y j
  have hzi (i : Fin (d+2)) : (z i : ℝ) = (D : ℝ) * subsetValue v {i} := by
    simp only [z, subsetValue, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hy,
      mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum (S : Finset (Fin (d+2))) :
      ((∑ i ∈ S, z i : ℤ) : ℝ) = (D : ℝ) * subsetValue v S := by
    simp only [Int.cast_sum, hzi, ← Finset.mul_sum, subsetValue_sum]
  have order (S T : Finset (Fin (d+2))) : originalSum w S ≤ originalSum w T ↔
      (∑ i ∈ S, z i) ≤ ∑ i ∈ T, z i := by
    constructor
    · intro h
      have g := mul_le_mul_of_nonneg_left (hle S T h) hDr.le
      rw [← hsum S, ← hsum T] at g
      exact_mod_cast g
    · intro h
      by_contra! hh
      have g := mul_lt_mul_of_pos_left (hlt T S hh) hDr
      rw [← hsum S, ← hsum T] at g
      exact (not_lt_of_ge h) (by exact_mod_cast g)
  have hs : StrictMono z := by
    intro i j hij
    have hh := hw hij
    rw [lt_iff_not_ge, ← Finset.sum_singleton (f := z) j,
      ← Finset.sum_singleton (f := z) i, ← order]
    simpa [originalSum] using hh
  have hzero : z 0 = 0 := by
    have hh := hzi 0
    rw [valueAtZero, mul_zero] at hh
    exact_mod_cast hh
  have hlast : z (Fin.last (d+1)) = (D : ℤ) := by
    have hh := hzi (Fin.last (d+1))
    rw [← Fin.succ_last d, valueAtSucc, ite_eq_left rfl, mul_one] at hh
    rw [Fin.succ_last] at hh
    exact_mod_cast hh
  refine ⟨z, hs, fun i => ⟨?_, ?_⟩, order⟩
  · simpa only [hzero] using hs.monotone (Fin.zero_le i)
  · have hh := hs.monotone (Fin.le_last i)
    rw [hlast] at hh
    exact hh.trans (by exact_mod_cast hDle)

private theorem card_of_same_fibers {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (heq : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  let pre (v : β) (hv : v ∈ s.image f) : α := (Finset.mem_image.mp hv).choose
  have hp (v : β) (hv : v ∈ s.image f) : pre v hv ∈ s ∧ f (pre v hv) = v :=
    (Finset.mem_image.mp hv).choose_spec
  refine Finset.card_bij (fun v hv => g (pre v hv)) (fun v hv => Finset.mem_image_of_mem _ (hp v hv).1)
    ?_ ?_
  · intro a ha b hb h
    have he := (heq _ (hp a ha).1 _ (hp b hb).1).mpr h
    simpa only [(hp a ha).2, (hp b hb).2] using he
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    let hfx := Finset.mem_image_of_mem f hx
    refine ⟨f x, hfx, (heq _ (hp _ hfx).1 _ hx).mp (hp _ hfx).2⟩

private theorem indexedSumset {k : ℕ} (h : ℕ) (w : Fin k ↪ ℤ) :
    restrictedSumset h (Finset.univ.map w) =
      (Finset.univ.powersetCard h).image (fun S => ∑ i ∈ S, w i) := by
  unfold restrictedSumset
  rw [Finset.powersetCard_map, Finset.map_eq_image, Finset.image_image]
  simp [Finset.sum_map, Function.comp_def]

private theorem compressedFinset {k : ℕ} (hk : 0 < k) (h : ℕ) (A : Finset ℤ) (hA : A.card = k) :
    ∃ B : Finset ℤ, B.card = k ∧
      (∀ x ∈ B, 0 ≤ x ∧ x ≤ ((k - 1).factorial : ℤ)) ∧ (restrictedSumset h B).card = (restrictedSumset h A).card := by
  classical
  let w := A.orderEmbOfFin hA
  let pieces : Finset (Finset (Fin k)) := Finset.univ.powersetCard h
  suffices hz : ∃ z : Fin k → ℤ, StrictMono z ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ ((k - 1).factorial : ℤ)) ∧
      (∀ S ∈ pieces, ∀ T ∈ pieces,
        (∑ i ∈ S, w i) = (∑ i ∈ T, w i) ↔ (∑ i ∈ S, z i) = ∑ i ∈ T, z i) by
    obtain ⟨z, hzmono, hbounds, hfib⟩ := hz
    let zEmb : Fin k ↪ ℤ := ⟨z, hzmono.injective⟩
    refine ⟨Finset.univ.map zEmb, by simp, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact hbounds i
    · rw [← A.map_orderEmbOfFin_univ hA, indexedSumset, indexedSumset]
      exact (card_of_same_fibers pieces (fun S => ∑ i ∈ S, w i) (fun S => ∑ i ∈ S, z i) hfib).symm
  rcases eq_or_ne k 1 with rfl | hk1
  · refine ⟨fun _ => 0, ?_, by intro i; norm_num, ?_⟩
    · intro i j hij
      exact (hij.ne (Subsingleton.elim i j)).elim
    · intro S hS T hT
      have hcS := (Finset.mem_powersetCard.mp hS).2
      have hcT := (Finset.mem_powersetCard.mp hT).2
      have hST : S = T := by
        apply Finset.eq_of_subset_of_card_le _ (by omega)
        intro i hi
        by_contra hni
        have hT0 : T = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro j
          rw [Subsingleton.elim j i]
          exact hni
        rw [hT0, Finset.card_empty] at hcT
        exact (Finset.card_pos.mpr ⟨i, hi⟩).ne' (by omega)
      simp [hST]
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k-2, by omega⟩
    obtain ⟨z, hstrict, hb, hcompare⟩ := compressOrdering w w.strictMono
    refine ⟨z, hstrict, ?_, ?_⟩
    · simpa only [show d + 2 - 1 = d + 1 by omega] using hb
    · intro S hS T hT
      have hcardS := (Finset.mem_powersetCard.mp hS).2
      have hcardT := (Finset.mem_powersetCard.mp hT).2
      have hh : originalSum w S = originalSum w T ↔ (∑ i ∈ S, z i) = ∑ i ∈ T, z i := by
        rw [le_antisymm_iff, hcompare S T, hcompare T S, le_antisymm_iff]
      rw [← hh]
      simp [originalSum, Finset.sum_sub_distrib, Finset.sum_const, hcardS, hcardT]

theorem wishpool_solution : wishpool_target_prop := by
  intro h k _hh hk
  apply candidateLeastOfCutoff
  intro t ht
  rcases ht with ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hBounds, hSumset⟩ := compressedFinset hk h A hA
  unfold sizesAt
  refine Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨?_, hB⟩, hSumset⟩
  intro x hx
  obtain ⟨h0, hle⟩ := hBounds x hx
  have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  refine Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr ?_, hcast⟩
  exact Nat.lt_succ_of_le (by exact_mod_cast (show (x.toNat : ℤ) ≤ (k-1).factorial by rwa [hcast]))
