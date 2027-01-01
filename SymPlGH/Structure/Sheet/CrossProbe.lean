module

public import SymPlGH.Structure.Sheet.CrossGroup
public import SymPlGH.Structure.Sheet.CrossCone
public import SymPlGH.Structure.Edge

/-!
# The cross probe of a reduced presentation of a sorted edge

Section 40, sorted mode. For a reduced presentation
of a zero-free sorted edge `B` with fibres of one size on each shore, the
closure of the actual cross cone contains the positive rational table
`2^{-dist(x, y)}`, where `dist(x, y)` vanishes exactly when the column word is
the row word translated by one fixed word `b`.

As in ordinary mode (`exists_wordProbe`), the cone closure contains `D`, its
adjoint, `W = D D^* D` and `V = D^{P-1} ⊙ W`; one character `χ` of the entry
group, nonzero at every `κ_j^P h_j`, specializes `V` to the separated table
`Λ ∏_j τ_j(s_j, u_j)` (`τ_j = 2^{α_j}` at equal bits, `2^{β_j}` at different
bits, `α_j ≠ β_j`). Dividing by its maximum `Λ ∏_j 2^{max(α_j, β_j)}` gives
`∏_j 2^{-|β_j - α_j| [u_j ≠ s_j ⊕ b_j]}` with `b_j = [α_j < β_j]`: this is
the table `N / max N` of Lemma 25.4, whose unit level is the cross mask
`[u = s + b*]`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Bridge (qbarComplexEmbedding)
open SymPlGH.Assembly (EdgeProblem)

/-- One axis of the separated table divided by its maximum. -/
theorem axisFactor_div_max (α β : ℤ) (s u : Bool) :
    axisFactor α β s u / (2 : ℚ) ^ max α β =
      (2⁻¹ : ℚ) ^ (if u = xor s (decide (α < β)) then 0 else (β - α).natAbs) := by
  have power (a b : ℤ) (h : a ≤ b) : (2 : ℚ) ^ a / 2 ^ b = (2⁻¹ : ℚ) ^ (b - a).natAbs := by
    rw [← zpow_sub₀ two_ne_zero, inv_pow, ← zpow_natCast, Int.natAbs_of_nonneg (by omega),
      ← zpow_neg, neg_sub]
  unfold axisFactor
  by_cases lt : α < β
  · rw [max_eq_right lt.le]
    cases s <;> cases u <;> simp [lt, power α β lt.le] <;> exact zpow_ne_zero _ (by norm_num)
  · rw [max_eq_left (not_lt.mp lt)]
    have h := power β α (not_lt.mp lt)
    rw [show (α - β).natAbs = (β - α).natAbs by omega] at h
    cases s <;> cases u <;> simp [lt, h] <;> exact zpow_ne_zero _ (by norm_num)

variable {l r : ℕ}

local notation "Dom" => crossDomains l r

/-- **(Lemma 25.3) mode.** For a reduced presentation
of a sorted edge with fibres of one size on each shore, the closure of the
actual cross cone contains `2^{-dist}`, where `dist(x, y) = 0` exactly when
the column word of `y` is the row word of `x` translated by `b`. -/
theorem exists_crossProbe (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    (readA : ∀ x y, A x y = qbarComplexEmbedding (F.intoQbar (B x y))) (reduced : G.Reduced)
    (inhabited : 0 < l) (tL tR : ℕ)
    (left_fibre : ∀ a s, (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = tL)
    (rightFibre : ∀ b u,
      (Finset.univ.filter fun y => G.rightCore y = b ∧ G.rightWord y = u).card = tR)
    (tLpos : tL ≠ 0) (tRpos : tR ≠ 0) :
    ∃ (b : G.Axis → Bool) (dist : Fin l → Fin r → ℕ),
      (∀ x y, dist x y = 0 ↔ G.rightWord y = fun j => xor (G.leftWord x j) (b j)) ∧
      (fun p : Dom 0 × Dom 1 => (((2⁻¹ : ℚ) ^ dist ((leftDomainEquiv l r).symm p.1)
          ((rightDomainEquiv l r).symm p.2) : ℚ) : Qbar)) ∈
        polynomialClosure ((trivialTwinData F B).actualBinaryCone 0 1) := by
  classical
  let D := trivialTwinData F B
  let ε := qbarComplexEmbedding
  let L := (leftDomainEquiv l r).symm
  let R := (rightDomainEquiv l r).symm
  let x0 : Fin l := ⟨0, inhabited⟩
  have : Nonempty G.Core := ⟨G.leftCore x0⟩
  let K0value : ℂ := (Fintype.card G.Core : ℂ) * tL * tR * Complex.normSq G.scale
  have K0ne : K0value ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
      (by exact_mod_cast tLpos)) (by exact_mod_cast tRpos)) ?_
    exact_mod_cast (Complex.normSq_pos.mpr G.scale_ne_zero).ne'
  let K0 : ℂˣ := Units.mk0 K0value K0ne
  let Γ := crossGroup G K0
  let read := crossGroup.read G K0
  -- The path of length three in the cone closure.
  let W (x : Fin l) (y : Fin r) : ℂ := ∑ y', ∑ x', A x y' * conj (A x' y') * A x' y
  have cubic (x : Fin l) (y : Fin r) : W x y = A x y * read (crossGroup.quotient G K0 x y) := by
    rw [show read (crossGroup.quotient G K0 x y) = _ from crossGroup.read_quotient G K0 x y]
    have := cubic_entry G tL tR left_fibre rightFibre x y
    simp only [W, this]
    simp only [K0, K0value, Units.val_mk0]
    ring
  let nat (p : Dom 0 × Dom 1) : Qbar := F.intoQbar (D.nativeTable p.1.val p.2.val)
  have natRead (p : Dom 0 × Dom 1) : nat p = F.intoQbar (B (L p.1) (R p.2)) := by
    have h := trivialTwinData_native F B (L p.1) (R p.2)
    simp only [L, R, Equiv.apply_symm_apply] at h
    simp only [nat, D, h]
    rfl
  have natMem : nat ∈ polynomialClosure (D.actualBinaryCone 0 1) :=
    subset_polynomialClosure _ (D.nativeTable_mem_actualBinaryCone (by decide))
  let M : Matrix (Dom 0) (Dom 1) Qbar := fun x y => nat (x, y)
  have adjMem := D.polynomialClosure_actualBinaryCone_adjoint (A := M) natMem
  let Wq := shoreSeries (shoreSeries nat (fun p : Dom 1 × Dom 0 => exactCrossAdjoint M p.1 p.2)) nat
  have Wmem : Wq ∈ polynomialClosure (D.actualBinaryCone 0 1) :=
    D.polynomialClosure_actualBinaryCone_series
      (D.polynomialClosure_actualBinaryCone_series natMem adjMem) natMem
  have Wread (p : Dom 0 × Dom 1) : ε (Wq p) = W (L p.1) (R p.2) := by
    have adjRead (w : Dom 1) (z : Dom 0) :
        exactCrossAdjoint M w z = SymPlGH.Statement.qbarConj (nat (z, w)) := rfl
    simp only [Wq, shoreSeries, adjRead, map_sum, map_mul, natRead, W, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv R _ _ fun w => Fintype.sum_equiv L _ _ fun z => by
      simp only [readA, ε, SymPlGH.Statement.qbarConj_embed]; rfl
  -- The power and the character.
  let κ (j : G.Axis) : Γ := crossGroup.parameter G K0 j
  let h (j : G.Axis) : Γ := crossGroup.differentFactor G K0 j * (crossGroup.equalFactor G K0 j)⁻¹
  have good : ∀ j, IsOfFinOrder (κ j) → ¬ IsOfFinOrder (h j) := by
    intro j torsion ht
    have axisTorsion : IsOfFinOrder (G.axis j) := read.isOfFinOrder torsion
    have ratio := read.isOfFinOrder ht
    have value : read (h j) = (3 + (G.axis j ^ 2)⁻¹) / (3 + G.axis j ^ 2) := by
      rw [← threeRatio_of_torsion axisTorsion]
      simp only [h, map_mul, map_inv, div_eq_mul_inv]
      rfl
    rw [value] at ratio
    refine not_isOfFinOrder_threeRatio axisTorsion.pow ?_ ?_ ratio
    · intro one
      have : (G.axis j - 1) * (G.axis j + 1) = 0 := by linear_combination one
      rcases mul_eq_zero.mp this with e | e
      · exact G.axis_ne_one j (sub_eq_zero.mp e)
      · exact G.axis_ne_neg_one j (eq_neg_of_add_eq_zero_left e)
    · intro minus
      have : (G.axis j - Complex.I) * (G.axis j + Complex.I) = 0 := by
        linear_combination minus - Complex.I_sq
      rcases mul_eq_zero.mp this with e | e
      · exact (reduced j).1 (sub_eq_zero.mp e)
      · exact (reduced j).2 (eq_neg_of_add_eq_zero_left e)
  obtain ⟨Pw, Ppos, free⟩ := exists_power_not_isOfFinOrder κ h good
  obtain ⟨χ, hχ⟩ := exists_integerCharacter_of_finset
    (Finset.univ.image fun j => κ j ^ Pw * h j) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact free j)
  let two : ℚˣ := Units.mk0 2 two_ne_zero
  let value : Γ →* ℚ := (Units.coeHom ℚ).comp ((zpowersHom ℚˣ two).comp χ)
  let ψ (g : Γ) : ℤ := Multiplicative.toAdd (χ g)
  have valueRead (g : Γ) : value g = (2 : ℚ) ^ ψ g := by
    simp only [value, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply,
      Units.val_zpow_eq_zpow_val, two, Units.val_mk0, ψ]
  have valueTorsion {g : Γ} (hg : IsOfFinOrder g) : value g = 1 := by
    simp only [value, MonoidHom.comp_apply, character_eq_one_of_isOfFinOrder χ hg, map_one]
  let α (j : G.Axis) : ℤ := ψ (crossGroup.equalFactor G K0 j)
  let β (j : G.Axis) : ℤ := ψ (κ j ^ Pw * crossGroup.differentFactor G K0 j)
  have separated (j : G.Axis) : α j ≠ β j := by
    intro e
    apply hχ (κ j ^ Pw * h j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have : κ j ^ Pw * h j = (κ j ^ Pw * crossGroup.differentFactor G K0 j) *
        (crossGroup.equalFactor G K0 j)⁻¹ := by simp only [h]; group
    rw [this, map_mul, map_inv]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv]
    change β j + -α j = 0
    rw [e]; ring
  let V (x : Fin l) (y : Fin r) : Γ := crossGroup.entry G K0 x y ^ Pw * crossGroup.quotient G K0 x y
  let Λ : ℚ := value (crossGroup.scale G K0) ^ Pw * value (crossGroup.constant G K0)
  have Λne : Λ ≠ 0 := by
    simp only [Λ, valueRead]
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ two_ne_zero)) (zpow_ne_zero _ two_ne_zero)
  have separatedRead (x : Fin l) (y : Fin r) : value (V x y) =
      Λ * ∏ j, axisFactor (α j) (β j) (G.leftWord x j) (G.rightWord y j) := by
    have gauge (g : CrossGenerator G) (hg : IsOfFinOrder (crossGenerator G K0 g : ℂ)) :
        value (crossGroup.gen G K0 g) = 1 :=
      valueTorsion ((crossGroup.read_injective G K0).isOfFinOrder_iff.mp hg)
    have left := gauge (.inl x) (G.leftPhase_torsion x)
    have right := gauge (.inr (.inl y)) (G.rightPhase_torsion y)
    have core := gauge (.inr (.inr (.inl (G.leftCore x, G.rightCore y))))
      (G.core_torsion (G.leftCore x) (G.rightCore y))
    simp only [V, crossGroup.entry, crossGroup.quotient, map_mul, map_pow, map_prod,
      apply_ite value, map_one]
    rw [left, right, core, mul_one, mul_one, mul_one, mul_pow,
      ← Finset.prod_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold axisFactor
    split_ifs
    · rw [one_pow, one_mul, valueRead]
    · rw [← map_pow, ← map_mul, valueRead]
  -- The table `V` in the cone closure and its specialization.
  have powers (k : ℕ) : nat ^ k * Wq ∈ polynomialClosure (D.actualBinaryCone 0 1) := by
    induction k with
    | zero => rw [pow_zero, one_mul]; exact Wmem
    | succ k ih =>
        rw [pow_succ, mul_comm (nat ^ k) nat, mul_assoc]
        exact D.polynomialClosure_actualBinaryCone_parallel natMem ih
  let Vq := nat ^ (Pw - 1) * Wq
  have Vread (p : Dom 0 × Dom 1) : ε (Vq p) = read (V (L p.1) (R p.2)) := by
    simp only [Vq, V, Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, Wread, cubic]
    rw [show read (crossGroup.entry G K0 (L p.1) (R p.2)) = A (L p.1) (R p.2) from
      crossGroup.read_entry G K0 _ _, natRead, ← readA]
    obtain ⟨k, hk⟩ : ∃ k, Pw = k + 1 := ⟨Pw - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  let φ : Qbarˣ →* ℂˣ := Units.map ε.toMonoidHom
  let Γ' := Subgroup.comap φ Γ
  have unitRead (p : Dom 0 × Dom 1) (ne : Vq p ≠ 0) :
      φ (Units.mk0 (Vq p) ne) = (V (L p.1) (R p.2) : ℂˣ) := by
    apply Units.ext
    change ε (Vq p) = _
    rw [Vread]
    rfl
  have Vne (p : Dom 0 × Dom 1) : Vq p ≠ 0 := by
    intro zero
    have h := Vread p
    rw [zero, map_zero] at h
    exact (V (L p.1) (R p.2) : ℂˣ).ne_zero (h.symm)
  let v (p : Dom 0 × Dom 1) : Γ' := ⟨Units.mk0 (Vq p) (Vne p), by
    change φ (Units.mk0 (Vq p) (Vne p)) ∈ Γ
    rw [unitRead]
    exact (V (L p.1) (R p.2)).2⟩
  let ι : Γ' →* Qbar := (Units.coeHom Qbar).comp Γ'.subtype
  have ιinj : Function.Injective ι := fun _ _ e => Subtype.ext (Units.ext e)
  let f : Γ' →* Qbar :=
    (Rat.castHom Qbar).toMonoidHom.comp (value.comp (φ.subgroupComap Γ))
  have special := mem_crossConeClosure_of_groupHom D v ι f ιinj (by
    change (fun p => Vq p) ∈ _
    exact powers (Pw - 1))
  have fread (p : Dom 0 × Dom 1) : f (v p) =
      ((Λ * ∏ j, axisFactor (α j) (β j) (G.leftWord (L p.1) j) (G.rightWord (R p.2) j) : ℚ) :
        Qbar) := by
    have restrict : φ.subgroupComap Γ (v p) = V (L p.1) (R p.2) :=
      Subtype.ext (unitRead p (Vne p))
    simp only [f, MonoidHom.comp_apply, restrict, separatedRead]
    rfl
  -- Normalization by the maximum.
  let b (j : G.Axis) : Bool := decide (α j < β j)
  let g (j : G.Axis) : ℕ := (β j - α j).natAbs
  let dist (x : Fin l) (y : Fin r) : ℕ :=
    ∑ j, if G.rightWord y j = xor (G.leftWord x j) (b j) then 0 else g j
  let top : ℚ := Λ * ∏ j, (2 : ℚ) ^ max (α j) (β j)
  have topne : top ≠ 0 :=
    mul_ne_zero Λne (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ two_ne_zero)
  refine ⟨b, dist, fun x y => ?_, ?_⟩
  · have gpos (j : G.Axis) : 0 < g j := Int.natAbs_pos.mpr (sub_ne_zero.mpr (separated j).symm)
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro hz
      funext j
      have := hz j (Finset.mem_univ j)
      split_ifs at this with e
      · exact e
      · exact absurd this (gpos j).ne'
    · intro e j _
      rw [e]
      simp
  · have scaled := D.polynomialClosure_actualBinaryCone_scale special ((top⁻¹ : ℚ) : Qbar)
    convert scaled using 1
    funext p
    rw [fread, ← Rat.cast_mul]
    congr 1
    simp only [top, dist]
    rw [mul_inv, mul_comm Λ⁻¹, mul_assoc, ← mul_assoc Λ⁻¹, inv_mul_cancel₀ Λne, one_mul,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_comm, ← div_eq_mul_inv, axisFactor_div_max]

end SymPlGH.Structure
