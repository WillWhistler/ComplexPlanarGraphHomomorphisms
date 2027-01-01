module

public import SymPlGH.Evaluation.Odd.Record.Routing
public import SymPlGH.Evaluation.Odd.Record.Placement
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTensor

/-!
# Placed three-cycle states

See Section 15.

* `gradedRoute_append`: a routing acting separately on the two parts of a word is the Kronecker
  product of the two routings (no pair across the parts is reversed); `gradedRoute_conjTranspose`: the
  adjoint of a routing is the routing of the inverse map.
* `NMor.ω_unitWord_eq`: the unit state of a word is the coordinate vector of the identity.
* `NMor.ω_threeCycle_eq`: the three-cycle state `F₃` is the coordinate vector of the graded routing
  `cycFun` of three positions.
* `routeMor_exists`: the routing map of a valid list of distinct positions exists.
* `placedCycle`: for a three-cycle `g` of the positions of a word moving only equal letters, a
  structural state whose fibre image is the coordinate vector of `V.permOp U g`.

The states and their readings hold at every member of the phase calculation over an abstract action
(`PhaseComp.placedCycle`, …), with `PhaseComp.ω_wordProd`: on a word of read pieces the word product of two states
reads as the product of their operators.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Routings on concatenations and adjoints -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The piece index at position `p` of a split index of `A ++ B` is read in `A` below its length and
in `B` above. -/
theorem idxAt_append : ∀ (A B : List (Fin V.pieces)) (y₁ : WordIdx V.spin A) (y₂ : WordIdx V.spin B)
    (p : ℕ), idxAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p =
      if p < A.length then idxAt y₁ p else idxAt y₂ (p - A.length)
  | [], _, _, _, p => by simp; rfl
  | _ :: A, B, y₁, y₂, 0 => by simp; rfl
  | _ :: A, B, y₁, y₂, p + 1 => by
    have := idxAt_append A B y₁.2 y₂ p
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    exact this

/-- The degree at position `p` of a split index of `A ++ B` is read in `A` below its length and in
`B` above. -/
theorem degAt_append : ∀ (A B : List (Fin V.pieces)) (y₁ : WordIdx V.spin A) (y₂ : WordIdx V.spin B)
    (p : ℕ), degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p =
      if p < A.length then degAt y₁ p else degAt y₂ (p - A.length)
  | [], _, _, _, p => by simp; rfl
  | _ :: A, B, y₁, y₂, 0 => by simp; rfl
  | _ :: A, B, y₁, y₂, p + 1 => by
    have := degAt_append A B y₁.2 y₂ p
    simp only [List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    exact this

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The routing acting by `f` on the first part of a word and by `g` on the second. -/
def appendFun (m : ℕ) (f g : ℕ → ℕ) (p : ℕ) : ℕ := if p < m then f p else m + g (p - m)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (appendFun iteFalse iteTrue route_cocycle)

/-- The route exponent of a split index of `A ++ B` is the sum of the route exponents of its parts.
-/
theorem routeExp_append (A B : List (Fin V.pieces)) {f g : ℕ → ℕ} (hf : RouteValid A A f)
    (y₁ : WordIdx V.spin A) (y₂ : WordIdx V.spin B) :
    routeExp (A ++ B) (appendFun A.length f g) ((appendEquiv V.spin A B).symm (y₁, y₂)) =
      routeExp A f y₁ + routeExp B g y₂ := by
  unfold routeExp
  rw [List.length_append, Finset.sum_range_add]
  have e1 : ∀ p ∈ Finset.range A.length,
      (∑ p' ∈ Finset.range (A.length + B.length),
        if p < p' ∧ appendFun A.length f g p' < appendFun A.length f g p then
          degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p *
            degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p' else 0) =
      ∑ p' ∈ Finset.range A.length, if p < p' ∧ f p' < f p then degAt y₁ p * degAt y₁ p' else 0 := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range B.length,
        (if p < A.length + x ∧ appendFun A.length f g (A.length + x) < appendFun A.length f g p then
          degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p *
            degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) (A.length + x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have := hf.lt p hp
      rw [iteFalse]
      simp only [appendFun, hp, ite_true, show ¬ (A.length + x < A.length) by omega, ite_false]
      omega
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun p' hp' => ?_
    rw [Finset.mem_range] at hp'
    simp only [appendFun, hp, hp', ite_true, degAt_append]
  have e2 : ∀ x ∈ Finset.range B.length,
      (∑ p' ∈ Finset.range (A.length + B.length),
        if A.length + x < p' ∧ appendFun A.length f g p' < appendFun A.length f g (A.length + x) then
          degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) (A.length + x) *
            degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p' else 0) =
      ∑ x' ∈ Finset.range B.length, if x < x' ∧ g x' < g x then degAt y₂ x * degAt y₂ x' else 0 := by
    intro x _
    rw [Finset.sum_range_add]
    have hz : ∑ p' ∈ Finset.range A.length,
        (if A.length + x < p' ∧ appendFun A.length f g p' < appendFun A.length f g (A.length + x) then
          degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) (A.length + x) *
            degAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p' else 0) = 0 := by
      refine Finset.sum_eq_zero fun p' hp' => ?_
      rw [Finset.mem_range] at hp'
      rw [iteFalse]
      omega
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [appendFun, show ¬ (A.length + x < A.length) by omega,
      show ¬ (A.length + x' < A.length) by omega, ite_false, degAt_append, Nat.add_sub_cancel_left,
      Nat.add_lt_add_iff_left]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]

/-- **A routing acting separately on two parts is the Kronecker product of the two routings.** -/
theorem gradedRoute_append (A B : List (Fin V.pieces)) {f g : ℕ → ℕ} (hf : RouteValid A A f) :
    gradedRoute (A ++ B) (A ++ B) (appendFun A.length f g) =
      (Matrix.kroneckerMap (· * ·) (gradedRoute A A f) (gradedRoute B B g)).submatrix
        (appendEquiv V.spin A B) (appendEquiv V.spin A B) := by
  ext y x
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (appendEquiv V.spin A B).symm.surjective y
  obtain ⟨⟨x₁, x₂⟩, rfl⟩ := (appendEquiv V.spin A B).symm.surjective x
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    gradedRoute_apply, routeExp_append A B hf y₁ y₂, sgn_add]
  have hcond : (∀ p < (A ++ B).length, idxAt ((appendEquiv V.spin A B).symm (y₁, y₂)) p =
      idxAt ((appendEquiv V.spin A B).symm (x₁, x₂)) (appendFun A.length f g p)) ↔
      (∀ p < A.length, idxAt y₁ p = idxAt x₁ (f p)) ∧ (∀ p < B.length, idxAt y₂ p = idxAt x₂ (g p)) := by
    constructor
    · intro h
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have := h p (by simp; omega)
        simpa [idxAt_append, appendFun, hp, hf.lt p hp] using this
      · have := h (A.length + p) (by simp; omega)
        simpa [idxAt_append, appendFun] using this
    · rintro ⟨h₁, h₂⟩ p hp
      simp only [List.length_append] at hp
      by_cases hpA : p < A.length
      · simp [idxAt_append, appendFun, hpA, hf.lt p hpA, h₁ p hpA]
      · simp only [idxAt_append, appendFun, hpA, ite_false, show ¬ (A.length + g (p - A.length) < A.length)
          by omega, Nat.add_sub_cancel_left]
        exact h₂ _ (by omega)
  simp only [hcond]
  by_cases h₁ : ∀ p < A.length, idxAt y₁ p = idxAt x₁ (f p) <;>
    by_cases h₂ : ∀ p < B.length, idxAt y₂ p = idxAt x₂ (g p) <;> split_ifs <;> simp_all

/-- **The adjoint of a routing is the routing of the inverse map.** -/
theorem gradedRoute_conjTranspose {W U : List (Fin V.pieces)} {f g : ℕ → ℕ} (hf : RouteValid W U f)
    (hg : RouteValid U W g) (hgf : ∀ p < U.length, g (f p) = p) (hfg : ∀ q < W.length, f (g q) = q) :
    (gradedRoute W U f)ᴴ = gradedRoute U W g := by
  ext x y
  rw [Matrix.conjTranspose_apply, gradedRoute_apply, gradedRoute_apply]
  have hcond : (∀ p < U.length, idxAt y p = idxAt x (f p)) ↔ (∀ q < W.length, idxAt x q = idxAt y (g q)) := by
    constructor
    · intro h q hq
      rw [h _ (hg.lt q hq), hfg q hq]
    · intro h p hp
      rw [h _ (hf.lt p hp), hgf p hp]
  by_cases H : ∀ p < U.length, idxAt y p = idxAt x (f p)
  · rw [iteTrue _ _ H, iteTrue _ _ (hcond.mp H)]
    have hc := route_cocycle W.length U.length hg.len f g (degAt x) (degAt y)
      (fun q hq => hf.len ▸ hg.lt q hq) hg.inj (fun q hq q' hq' => hf.inj q (hf.len ▸ hq) q' (hf.len ▸ hq'))
      (fun q hq => by
        rw [degAt_eq y _ (hg.lt q hq), degAt_eq x q hq, H _ (hg.lt q hq), hfg q hq]
        congr 1
        exact hg.get q hq)
    have hz : (∑ p ∈ Finset.range W.length, ∑ p' ∈ Finset.range W.length,
        if p < p' ∧ f (g p') < f (g p) then degAt x p * degAt x p' else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun p' hp' => ?_
      rw [Finset.mem_range] at hp hp'
      rw [hfg p hp, hfg p' hp', iteFalse]
      omega
    rw [hz] at hc
    have he : routeExp W g x = routeExp U f y := by
      have h2 : ∀ t : ZMod 2, -t = t := fun t => ZMod.neg_eq_self_mod_two t
      unfold routeExp
      rw [← h2 (∑ p ∈ Finset.range U.length, _), ← eq_neg_of_add_eq_zero_left hc]
    rw [he]
    simp only [sgn]
    split_ifs <;> simp
  · rw [iteFalse _ _ H, iteFalse _ _ (fun h => H (hcond.mpr h)), star_zero]

/-! ## The unit state and the three-cycle state -/

/-- The diagonal indicator of a site index is the condition that its row and column agree, with even
parity. -/
theorem diagInd_eq : ∀ {U : List (Fin V.pieces)} (y : Overlap.WordSiteIdx (pieceSites V.spin V.parity) U),
    diagInd y = sgn ℂ (spinorDensity.signExp y) *
        (if spinorDensity.rowOf (spin := V.spin) y = spinorDensity.colOf y then 1 else 0) ∧
      (spinorDensity.rowOf (spin := V.spin) y = spinorDensity.colOf y →
        Overlap.wordParity (pieceSites V.spin V.parity) y = 0)
  | [], _ => by simp [diagInd, spinorDensity.signExp, sgn, Overlap.wordParity]
  | _ :: _, ⟨y₁, yr⟩ => by
    obtain ⟨ih₁, ih₂⟩ := diagInd_eq yr
    have hpp : ∀ t : ZMod 2, t + t = 0 := by decide
    simp only [diagInd, spinorDensity.signExp, spinorDensity.rowOf, spinorDensity.colOf,
      Overlap.wordParity, Overlap.siteParity, Prod.mk.injEq]
    by_cases h₁ : y₁.1 = y₁.2
    · by_cases h₂ : spinorDensity.rowOf (spin := V.spin) yr = spinorDensity.colOf yr
      · rw [ih₁, ih₂ h₂, h₁]
        simp [h₂, hpp]
      · rw [ih₁]
        simp [h₁, h₂]
    · simp [h₁]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The routing of the three-cycle state: `y₀ = x₂`, `y₁ = x₀`, `y₂ = x₁`. -/
def cycFun : ℕ → ℕ
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | p + 3 => p + 3

/-! ## Structural states -/

/-! ## Existence of routing maps -/

/-- Reading the list with position `q` erased at the renumbered index of `r ≠ q` gives the entry at
`r`. -/
theorem getElem?_eraseIdx_renum {α : Type} (W : List α) (q r : ℕ) (hr : r ≠ q) :
    (W.take q ++ W.drop (q + 1))[if r < q then r else r - 1]? = W[r]? := by
  by_cases hrq : r < q
  · rw [iteTrue _ _ hrq]
    by_cases hW : r < W.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hrq]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
  · rw [iteFalse _ _ hrq]
    by_cases hq : q < W.length
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp
      omega
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-! ## The placed three-cycle -/

/-- Any two triples of distinct elements of `Fin n` are related by a permutation. -/
theorem exists_perm_three {n : ℕ} (a₀ a₁ a₂ b₀ b₁ b₂ : Fin n) (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂)
    (h12 : a₁ ≠ a₂) (k01 : b₀ ≠ b₁) (k02 : b₀ ≠ b₂) (k12 : b₁ ≠ b₂) :
    ∃ π : Equiv.Perm (Fin n), π a₀ = b₀ ∧ π a₁ = b₁ ∧ π a₂ = b₂ := by
  let π₁ : Equiv.Perm (Fin n) := Equiv.swap a₀ b₀
  have e₁ : π₁ a₀ = b₀ := Equiv.swap_apply_left _ _
  let m := π₁⁻¹ b₁
  have hm : π₁ m = b₁ := by simp [m]
  have hm0 : a₀ ≠ m := fun h => k01 (by rw [← e₁, h, hm])
  let π₂ := π₁ * Equiv.swap a₁ m
  have e₂0 : π₂ a₀ = b₀ := by
    simp only [π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hm0, e₁]
  have e₂1 : π₂ a₁ = b₁ := by simp only [π₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hm]
  let m' := π₂⁻¹ b₂
  have hm' : π₂ m' = b₂ := by simp [m']
  have hm'0 : a₀ ≠ m' := fun h => k02 (by rw [← e₂0, h, hm'])
  have hm'1 : a₁ ≠ m' := fun h => k12 (by rw [← e₂1, h, hm'])
  refine ⟨π₂ * Equiv.swap a₂ m', ?_, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 hm'0, e₂0]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 hm'1, e₂1]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hm']

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cycFun)

/-- The cyclic route of three occurrences of a piece is valid. -/
theorem routeValid_cycFun (a : Fin V.pieces) : RouteValid [a, a, a] [a, a, a] cycFun where
  len := rfl
  lt p hp := by
    simp only [List.length_cons, List.length_nil] at hp ⊢
    rcases p with _ | _ | _ | p <;> simp only [cycFun] <;> omega
  inj p hp p' hp' h := by
    simp only [List.length_cons, List.length_nil] at hp hp'
    rcases p with _ | _ | _ | p <;> rcases p' with _ | _ | _ | p' <;> simp only [cycFun] at h <;> omega
  letter p hp := by
    rcases p with _ | _ | _ | p <;> simp [cycFun] at hp ⊢

end VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (getElem?_eraseIdx_renum appendFun cycFun exists_perm_three iteFalse iteTrue)
open VerShared (RouteValid degAt diagInd_eq gradedRoute gradedRoute_append gradedRoute_apply gradedRoute_congr
  gradedRoute_conjTranspose gradedRoute_id gradedRoute_mul idxAt opCoords permOp permOp_eq_gradedRoute routeExp
  routeValid_cycFun siteKron_opCoords)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The unit state of a word of live pieces is the coordinate vector of the identity.** -/
theorem NMor.ω_unitWord_eq (U : List (Fin V.pieces)) (hU : C.LiveWord U) :
    (NMor.unitWord C U).ω = opCoords U 1 := by
  ext y u
  rw [NMor.ω_unitWord U hU, (diagInd_eq y).1]
  simp only [opCoords, Matrix.of_apply, Matrix.one_apply]

/-- **The three-cycle state is the coordinate vector of the graded cyclic routing** (Lemma 15.24). -/
theorem NMor.ω_threeCycle_eq (a : Fin V.pieces) (ha : C.Live a) :
    (NMor.threeCycle C a).ω = opCoords [a, a, a] (gradedRoute [a, a, a] [a, a, a] cycFun) := by
  ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩, ⟨z₁, z₂⟩, ⟨⟩⟩ u
  rw [NMor.ω_threeCycle a ha]
  simp only [opCoords, Matrix.of_apply, gradedRoute_apply]
  have hcond : (∀ p < [a, a, a].length,
      idxAt (V := V) (U := [a, a, a]) (spinorDensity.rowOf (spin := V.spin) (parity := V.parity)
        (U := [a, a, a]) ((x₁, x₂), (y₁, y₂), (z₁, z₂), ())) p =
      idxAt (V := V) (U := [a, a, a]) (spinorDensity.colOf (spin := V.spin) (parity := V.parity)
        (U := [a, a, a]) ((x₁, x₂), (y₁, y₂), (z₁, z₂), ())) (cycFun p)) ↔
      (x₂ = y₁ ∧ y₂ = z₁ ∧ z₂ = x₁) := by
    constructor
    · intro h
      exact ⟨Fin.ext (h 1 (by simp)).symm, Fin.ext (h 2 (by simp)).symm, Fin.ext (h 0 (by simp)).symm⟩
    · rintro ⟨rfl, rfl, rfl⟩ p hp
      rcases p with _ | _ | _ | p
      · rfl
      · rfl
      · rfl
      · exact absurd hp (by simp)
  by_cases h : x₂ = y₁ ∧ y₂ = z₁ ∧ z₂ = x₁
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [iteTrue _ _ ⟨rfl, rfl, rfl⟩]
    simp only [hcond, and_self, ite_true]
    simp only [routeExp, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, cycFun, degAt, spinorDensity.signExp, spinorDensity.rowOf, Overlap.wordParity,
      Overlap.siteParity]
    norm_num
    rw [← sgn_add]
    congr 1
    generalize V.parity a x₂.val = B
    generalize V.parity a y₂.val = C'
    generalize V.parity a z₂.val = A
    revert A B C'
    decide
  · rw [iteFalse _ _ h]
    have h' : ¬ (x₂ = y₁ ∧ y₂ = z₁ ∧ z₂ = x₁) := h
    simp only [hcond, h', ite_false, mul_zero]

/-- The unit of the product on every word is structural. -/
theorem isStructural_unitWord : ∀ U : List (Fin V.pieces), C.IsStructural (NMor.unitWord C U)
  | [] => IsStructural.id _
  | a :: U => IsStructural.tensor (IsStructural.unit a) (isStructural_unitWord U)

/-- The product of the neutral algebra of every word is structural. -/
theorem isStructural_wordMul : ∀ U : List (Fin V.pieces), C.IsStructural (NMor.wordMul C U)
  | [] => IsStructural.id _
  | a :: U => IsStructural.comp (IsStructural.tensor (IsStructural.mul a) (isStructural_wordMul U))
      (IsStructural.tensor (IsStructural.id _) (moveLeft_spec a U U).2.2)

/-- The unit of the product on a word whose pieces satisfy `P` is structural in `P`. -/
theorem isStructuralIn_unitWord {P : Fin V.pieces → Prop} :
    ∀ U : List (Fin V.pieces), (∀ p ∈ U, P p) → C.IsStructuralIn P (NMor.unitWord C U)
  | [], _ => IsStructuralIn.id _ fun p hp => absurd hp (by simp)
  | a :: U, hU => IsStructuralIn.tensor (IsStructuralIn.unit a (hU a (by simp)))
      (isStructuralIn_unitWord U fun p hp => hU p (List.mem_cons_of_mem _ hp))

/-- The product of the neutral algebra of a word whose pieces satisfy `P` is structural in `P`. -/
theorem isStructuralIn_wordMul {P : Fin V.pieces → Prop} :
    ∀ U : List (Fin V.pieces), (∀ p ∈ U, P p) → C.IsStructuralIn P (NMor.wordMul C U)
  | [], _ => IsStructuralIn.id _ fun p hp => absurd hp (by simp)
  | a :: U, hU => by
    have ha : P a := hU a (by simp)
    have hU' : ∀ p ∈ U, P p := fun p hp => hU p (List.mem_cons_of_mem _ hp)
    exact IsStructuralIn.comp (IsStructuralIn.tensor (IsStructuralIn.mul a ha) (isStructuralIn_wordMul U hU'))
      (IsStructuralIn.tensor (IsStructuralIn.id _ fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [hp]
        exact ha)
        (isStructuralIn_moveLeft a U U fun p hp => by
          simp only [List.mem_append, List.mem_cons] at hp
          rcases hp with hp | rfl | hp
          · exact hU' p hp
          · exact ha
          · exact hU' p hp))

/-- The three-cycle state of a piece satisfying `P` is structural in `P`. -/
theorem isStructuralIn_threeCycle {P : Fin V.pieces → Prop} (a : Fin V.pieces) (ha : P a) :
    C.IsStructuralIn P (NMor.threeCycle C a) := by
  have hid : ∀ U : List (Fin V.pieces), (∀ p ∈ U, p = a) → C.IsStructuralIn P (NMor.id C U) :=
    fun U hU => IsStructuralIn.id U fun p hp => hU p hp ▸ ha
  have hcomul : C.IsStructuralIn P (NMor.comul C a) := IsStructuralIn.adj (IsStructuralIn.mul a ha)
  have hcoev : C.IsStructuralIn P (NMor.coev C a) := IsStructuralIn.comp hcomul (IsStructuralIn.unit a ha)
  have hev : C.IsStructuralIn P (NMor.ev C a) :=
    IsStructuralIn.comp (IsStructuralIn.adj (IsStructuralIn.unit a ha)) (IsStructuralIn.mul a ha)
  have hcurl : C.IsStructuralIn P (NMor.curl C a) :=
    IsStructuralIn.comp (IsStructuralIn.comp (IsStructuralIn.tensor (hid _ (by simp)) hev)
      (IsStructuralIn.tensor (IsStructuralIn.symm a a ha ha) (hid _ (by simp))))
      (IsStructuralIn.tensor (hid _ (by simp)) hcoev)
  exact IsStructuralIn.comp
    (IsStructuralIn.tensor (hid _ (by simp)) (IsStructuralIn.tensor hcurl (hid _ (by simp))))
    (IsStructuralIn.comp (IsStructuralIn.tensor hcomul (hid _ (by simp))) hcoev)

/-- The word product of two states structural in `P` is structural in `P`. -/
theorem isStructuralIn_wordProd {P : Fin V.pieces → Prop} {U : List (Fin V.pieces)} (hU : ∀ p ∈ U, P p)
    {p q : C.NMor [] U} (hp : C.IsStructuralIn P p) (hq : C.IsStructuralIn P q) :
    C.IsStructuralIn P (wordProd p q) :=
  IsStructuralIn.comp (isStructuralIn_wordMul U hU) (IsStructuralIn.tensor hp hq)

/-- The word product of states in the fibre at a word of read pieces: the product of operators. -/
theorem ω_wordProd {U : List (Fin V.pieces)} (hU : C.LiveWord U) {p q : C.NMor [] U}
    {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X)
    (hq : q.ω = opCoords U Y) : (wordProd p q).ω = opCoords U (X * Y) := by
  rw [wordProd, NMor.ω_comp, NMor.ω_tensor, hp, hq, opCoords_mul U hU]


/-- **The routing map of a valid list of distinct positions exists.** -/
theorem routeMor_exists : ∀ (U W : List (Fin V.pieces)) (ord : List ℕ), ord.Nodup →
    ord.length = U.length → RouteValid W U (fun p => ord.getD p 0) →
      ∃ φ, routeMor C W U ord = some φ
  | [], W, [], _, _, hv => by
    have hW : W = [] := List.eq_nil_of_length_eq_zero hv.len
    subst hW
    exact ⟨NMor.castSrc C rfl (NMor.id C []), by simp [routeMor]⟩
  | [], _, _ :: _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, hl, _ => by simp at hl
  | u :: U, W, q :: ord, hnd, hl, hv => by
    have hq1 : q < W.length := by simpa using hv.lt 0 (by simp)
    have hq2 : W[q]? = some u := by simpa using hv.letter 0 (by simp)
    have hq_nmem : q ∉ ord := (List.nodup_cons.mp hnd).1
    have hl' : ord.length = U.length := by simpa using hl
    have hnd' : (ord.map fun r => if r < q then r else r - 1).Nodup := by
      refine (List.nodup_cons.mp hnd).2.map_on fun x hx y hy hxy => ?_
      have hxq : x ≠ q := fun e => hq_nmem (e ▸ hx)
      have hyq : y ≠ q := fun e => hq_nmem (e ▸ hy)
      split_ifs at hxy <;> omega
    have hget : ∀ p (hp : p < ord.length), (ord.map fun r => if r < q then r else r - 1).getD p 0 =
        if ord[p] < q then ord[p] else ord[p] - 1 := by
      intro p hp
      rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map]
    have hentry : ∀ p (hp : p < ord.length), (q :: ord).getD (p + 1) 0 = ord[p] := by
      intro p hp
      rw [List.getD_cons_succ, List.getD_eq_getElem ord 0 hp]
    have hne : ∀ p (hp : p < ord.length), ord[p] ≠ q := fun p hp e =>
      hq_nmem (e ▸ List.getElem_mem hp)
    have hv' : RouteValid (W.take q ++ W.drop (q + 1)) U
        (fun p => (ord.map fun r => if r < q then r else r - 1).getD p 0) := {
      len := by
        have := hv.len
        simp at this ⊢
        omega
      lt := fun p hp => by
        have hp' : p < ord.length := hl' ▸ hp
        have h1 := hv.lt (p + 1) (by simp; omega)
        rw [hentry p hp'] at h1
        have := hne p hp'
        rw [hget p hp']
        simp
        split_ifs <;> omega
      inj := fun p hp p' hp' h => by
        have hp₁ : p < ord.length := hl' ▸ hp
        have hp₂ : p' < ord.length := hl' ▸ hp'
        rw [hget p hp₁, hget p' hp₂] at h
        have h1 := hne p hp₁
        have h2 := hne p' hp₂
        have heq : ord[p] = ord[p'] := by split_ifs at h <;> omega
        exact (List.Nodup.getElem_inj_iff (List.nodup_cons.mp hnd).2).mp heq
      letter := fun p hp => by
        have hp' : p < ord.length := hl' ▸ hp
        have h1 := hv.letter (p + 1) (by simp; omega)
        rw [hentry p hp'] at h1
        rw [hget p hp', getElem?_eraseIdx_renum W q _ (hne p hp'), h1]
        simp }
    obtain ⟨φ', hφ'⟩ := routeMor_exists U _ _ hnd' (by simp [hl']) hv'
    simp only [routeMor, hq1, hq2, and_self, ↓reduceDIte, hφ', Option.map_some, Option.some.injEq,
      exists_eq']

/-- **The placed three-cycle** (Section 15): for a three-cycle `g` of the positions of a word of live pieces
moving only equal letters, the structural state `φ ∘ (F₃ ⊗ η)` (the three-cycle state on the three
moved positions, units elsewhere, carried by the routing map `φ` of a placement) has fibre image the
coordinate vector of the graded place permutation `V.permOp U g`. -/
theorem placedCycle (U : List (Fin V.pieces)) (hU : C.LiveWord U) (g : Equiv.Perm (Fin U.length))
    (hg : g.IsThreeCycle)
    (hlet : ∀ i, g i ≠ i → U.get (g i) = U.get i) :
    ∃ D : C.NMor [] U, C.IsStructuralIn (· ∈ U) D ∧ D.ω = opCoords U (V.permOp U g) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra h
    exact hg.ne_one (Equiv.ext fun x => by
      by_contra hx
      exact h ⟨x, hx⟩)
  have h3 : ∀ x, g (g (g x)) = x := by
    intro x
    have h1 := pow_orderOf_eq_one g
    rw [hg.orderOf] at h1
    have h2 := congrArg (fun σ : Equiv.Perm (Fin U.length) => σ x) h1
    simpa [pow_succ, Equiv.Perm.mul_apply] using h2
  have hij : i ≠ g i := fun h => hi h.symm
  have hjk : g i ≠ g (g i) := fun h => hij (g.injective h)
  have hik : i ≠ g (g i) := by
    intro h
    have := h3 i
    rw [← h] at this
    exact hi this
  have hsupp : ∀ x, x ≠ i → x ≠ g i → x ≠ g (g i) → g x = x := by
    intro x hxi hxj hxk
    by_contra hx
    have hsub : ({x, i, g i, g (g i)} : Finset (Fin U.length)) ⊆ g.supportFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rw [Equiv.Perm.mem_supportFinset_iff]
      rcases hy with rfl | rfl | rfl | rfl
      · exact hx
      · exact hi
      · exact fun h => hij (g.injective h).symm
      · rw [h3]
        exact hik
    have hcard := Finset.card_le_card hsub
    rw [hg.card_supportFinset, Finset.card_insert_of_notMem (by simp [hxi, hxj, hxk]),
      Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk] at hcard
    omega
  have hja : U.get (g i) = U.get i := hlet i hi
  have hka : U.get (g (g i)) = U.get i := (hlet (g i) (fun h => hjk h.symm)).trans hja
  have hn : 3 ≤ U.length := by
    have := Finset.card_le_univ ({i, g i, g (g i)} : Finset (Fin U.length))
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk,
      Fintype.card_fin] at this
    omega
  let z₀ : Fin U.length := ⟨0, by omega⟩
  let z₁ : Fin U.length := ⟨1, by omega⟩
  let z₂ : Fin U.length := ⟨2, by omega⟩
  obtain ⟨π, hπ₀, hπ₁, hπ₂⟩ := exists_perm_three z₀ z₁ z₂ i (g i) (g (g i))
    (by simp [z₀, z₁, Fin.ext_iff]) (by simp [z₀, z₂, Fin.ext_iff]) (by simp [z₁, z₂, Fin.ext_iff])
    hij hik hjk
  set a := U.get i with ha
  set rest := (List.ofFn fun p : Fin U.length => U.get (π p)).drop 3 with hrest
  have hW : [a, a, a] ++ rest = List.ofFn fun p : Fin U.length => U.get (π p) := by
    apply List.ext_getElem
    · simp [hrest]
      omega
    · intro m h₁ h₂
      rw [List.getElem_ofFn]
      rcases m with _ | _ | _ | m
      · simp only [List.cons_append, List.getElem_cons_zero]
        rw [show (⟨0, _⟩ : Fin U.length) = z₀ from rfl, hπ₀]
      · simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [show (⟨1, _⟩ : Fin U.length) = z₁ from rfl, hπ₁, hja]
      · simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [show (⟨2, _⟩ : Fin U.length) = z₂ from rfl, hπ₂, hka]
      · simp only [List.cons_append, List.getElem_cons_succ, List.nil_append, hrest,
          List.getElem_drop, List.getElem_ofFn]
        congr 3
        omega
  let ord : List ℕ := List.ofFn fun p : Fin U.length => (π⁻¹ p).val
  have hord : ∀ p (hp : p < U.length), ord.getD p 0 = (π⁻¹ ⟨p, hp⟩).val := by
    intro p hp
    rw [List.getD_eq_getElem _ _ (by simp [ord]; exact hp)]
    simp [ord]
  have hnd : ord.Nodup := List.nodup_ofFn.mpr fun p q h => π⁻¹.injective (Fin.ext h)
  have hlen : ord.length = U.length := List.length_ofFn
  have hWlen : ([a, a, a] ++ rest).length = U.length := by rw [hW, List.length_ofFn]
  have hWget : ∀ q (hq : q < U.length), ([a, a, a] ++ rest)[q]? = some (U.get (π ⟨q, hq⟩)) := by
    intro q hq
    rw [hW, List.getElem?_ofFn]
    simp [hq]
  have hv : RouteValid ([a, a, a] ++ rest) U (fun p => ord.getD p 0) := {
    len := hWlen
    lt := fun p hp => by rw [hord p hp, hWlen]; exact (π⁻¹ _).isLt
    inj := fun p hp p' hp' h => by
      rw [hord p hp, hord p' hp'] at h
      exact congrArg Fin.val (π⁻¹.injective (Fin.ext h))
    letter := fun p hp => by
      rw [hord p hp, hWget _ (π⁻¹ _).isLt, List.getElem?_eq_getElem hp]
      simp }
  let finv : ℕ → ℕ := fun q => if h : q < U.length then (π ⟨q, h⟩).val else q
  have hvinv : RouteValid U ([a, a, a] ++ rest) finv := {
    len := hWlen.symm
    lt := fun q hq => by
      rw [hWlen] at hq
      simp only [finv, hq, ↓reduceDIte]
      exact (π _).isLt
    inj := fun q hq q' hq' h => by
      rw [hWlen] at hq hq'
      simp only [finv, hq, hq', ↓reduceDIte] at h
      exact congrArg Fin.val (π.injective (Fin.ext h))
    letter := fun q hq => by
      rw [hWlen] at hq
      simp only [finv, hq, ↓reduceDIte]
      rw [List.getElem?_eq_getElem (π _).isLt, hWget q hq]
      rfl }
  have hgf : ∀ p < U.length, finv (ord.getD p 0) = p := by
    intro p hp
    rw [hord p hp]
    simp only [finv, (π⁻¹ ⟨p, hp⟩).isLt, ↓reduceDIte]
    simp
  have hfg : ∀ q < ([a, a, a] ++ rest).length, ord.getD (finv q) 0 = q := by
    intro q hq
    rw [hWlen] at hq
    simp only [finv, hq, ↓reduceDIte]
    rw [hord _ (π _).isLt]
    simp
  obtain ⟨φ, hφ⟩ := routeMor_exists U ([a, a, a] ++ rest) ord hnd hlen hv
  obtain ⟨-, -, hc, -⟩ := routeMor_spec U _ ord φ hnd hφ
  have hinU : ∀ p ∈ [a, a, a] ++ rest, p ∈ U := by
    rw [hW]
    intro q hq
    simp only [List.mem_ofFn] at hq
    obtain ⟨p, rfl⟩ := hq
    exact List.get_mem _ _
  have hlive : C.LiveWord ([a, a, a] ++ rest) := fun p hp => hU p (hinU p hp)
  have hla : C.Live a := hlive a (by simp)
  have hlrest : C.LiveWord rest := LiveWord.right hlive
  have hsIn : C.IsStructuralIn (· ∈ U) φ := isStructuralIn_routeMor U _ ord φ hφ hinU
  refine ⟨φ.comp ((NMor.threeCycle C a).tensor (NMor.unitWord C rest)),
    IsStructuralIn.comp hsIn (IsStructuralIn.tensor (isStructuralIn_threeCycle a (hinU a (by simp)))
      (isStructuralIn_unitWord rest fun p hp => hinU p (List.mem_append_right _ hp))), ?_⟩
  have hXv : RouteValid ([a, a, a] ++ rest) ([a, a, a] ++ rest) cycFun := {
    len := rfl
    lt := fun p hp => by
      have h3 : 3 ≤ ([a, a, a] ++ rest).length := by simp
      rcases p with _ | _ | _ | p <;> simp only [cycFun] <;> omega
    inj := fun p hp p' hp' h => by
      rcases p with _ | _ | _ | p <;> rcases p' with _ | _ | _ | p' <;> simp only [cycFun] at h <;> omega
    letter := fun p hp => by
      rcases p with _ | _ | _ | p <;> simp [cycFun] }
  have hX : ((NMor.threeCycle C a).tensor (NMor.unitWord C rest)).ω =
      opCoords ([a, a, a] ++ rest) (gradedRoute ([a, a, a] ++ rest) ([a, a, a] ++ rest) cycFun) := by
    rw [NMor.ω_tensor, NMor.ω_threeCycle_eq a hla, NMor.ω_unitWord_eq rest hlrest, siteKron_opCoords]
    · rw [← gradedRoute_id rest (f := fun p => p) (fun _ _ => rfl),
        ← gradedRoute_append [a, a, a] rest (routeValid_cycFun a)]
      congr 1
      apply gradedRoute_congr
      intro p _
      rcases p with _ | _ | _ | p <;> simp only [appendFun, cycFun, List.length_cons, List.length_nil] <;>
        split_ifs <;> omega
    · intro r c h
      by_cases hrc : r = c
      · rw [hrc]
      · rw [Matrix.one_apply_ne hrc] at h
        exact absurd rfl h
  rw [NMor.ω_comp, hX, hc hlive]
  congr 1
  rw [gradedRoute_conjTranspose hv hvinv hgf hfg, gradedRoute_mul hXv hv, gradedRoute_mul hvinv (hXv.comp hv)]
  have hletg : ∀ x, U.get (g⁻¹ x) = U.get x := by
    intro x
    by_cases hx : g (g⁻¹ x) = g⁻¹ x
    · have h2 : g (g⁻¹ x) = x := by simp
      rw [hx] at h2
      rw [h2]
    · have := hlet (g⁻¹ x) hx
      simpa using this.symm
  rw [permOp_eq_gradedRoute U g hletg]
  apply gradedRoute_congr
  intro p hp
  have hcl : ∀ q : Fin U.length, cycFun q.val < U.length := by
    intro q
    rcases q with ⟨_ | _ | _ | m, hm⟩ <;> simp [cycFun] <;> omega
  have key : ∀ q : Fin U.length, g (π ⟨cycFun q.val, hcl q⟩) = π q := by
    intro q
    rcases q with ⟨_ | _ | _ | m, hm⟩
    · rw [show (⟨cycFun 0, hcl ⟨0, hm⟩⟩ : Fin U.length) = z₂ from rfl, hπ₂, h3,
        show (⟨0, hm⟩ : Fin U.length) = z₀ from rfl, hπ₀]
    · rw [show (⟨cycFun 1, hcl ⟨1, hm⟩⟩ : Fin U.length) = z₀ from rfl, hπ₀,
        show (⟨1, hm⟩ : Fin U.length) = z₁ from rfl, hπ₁]
    · rw [show (⟨cycFun 2, hcl ⟨2, hm⟩⟩ : Fin U.length) = z₁ from rfl, hπ₁,
        show (⟨2, hm⟩ : Fin U.length) = z₂ from rfl, hπ₂]
    · have hq : (⟨cycFun (m + 3), hcl ⟨m + 3, hm⟩⟩ : Fin U.length) = ⟨m + 3, hm⟩ := rfl
      rw [hq]
      apply hsupp
      · rw [← hπ₀]; exact fun h => absurd (congrArg Fin.val (π.injective h)) (by simp [z₀])
      · rw [← hπ₁]; exact fun h => absurd (congrArg Fin.val (π.injective h)) (by simp [z₁])
      · rw [← hπ₂]; exact fun h => absurd (congrArg Fin.val (π.injective h)) (by simp [z₂])
  have hq := key (π⁻¹ ⟨p, hp⟩)
  rw [show π (π⁻¹ ⟨p, hp⟩) = ⟨p, hp⟩ by simp] at hq
  have hinv : g⁻¹ ⟨p, hp⟩ = π ⟨cycFun (π⁻¹ ⟨p, hp⟩).val, hcl _⟩ := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact hq.symm
  simp only [hord p hp, finv, hcl, hp, ↓reduceDIte, hinv]

end PhaseComp

namespace VerificationData
open VerShared (RouteValid gradedRoute opCoords permOp)

variable {V : VerificationData R laws}

/-! ## The verification data as one member -/

/-- **The unit state of a word of live pieces is the coordinate vector of the identity.** -/
theorem NMor.ω_unitWord_eq (U : List (Fin V.pieces)) (hU : V.LiveWord U) :
    (NMor.unitWord V U).ω = opCoords U 1 := by
  rw [← NMor.unitWord_eq]
  exact PhaseComp.NMor.ω_unitWord_eq (C := V.phaseComp) U hU

/-- **The three-cycle state is the coordinate vector of the graded cyclic routing** (Lemma 15.24). -/
theorem NMor.ω_threeCycle_eq (a : Fin V.pieces) (ha : V.Live a) :
    (NMor.threeCycle V a).ω = opCoords [a, a, a] (gradedRoute [a, a, a] [a, a, a] cycFun) :=
  PhaseComp.NMor.ω_threeCycle_eq (C := V.phaseComp) a ha

/-- The unit of the product on every word is structural. -/
theorem isStructural_unitWord (U : List (Fin V.pieces)) : V.IsStructural (NMor.unitWord V U) := by
  rw [← NMor.unitWord_eq]
  exact isStructural_of_phaseComp (PhaseComp.isStructural_unitWord (C := V.phaseComp) U)

/-- The product of the neutral algebra of every word is structural. -/
theorem isStructural_wordMul (U : List (Fin V.pieces)) : V.IsStructural (NMor.wordMul V U) := by
  rw [← NMor.wordMul_eq]
  exact isStructural_of_phaseComp (PhaseComp.isStructural_wordMul (C := V.phaseComp) U)

/-- The unit of the product on a word whose pieces satisfy `P` is structural in `P`. -/
theorem isStructuralIn_unitWord {P : Fin V.pieces → Prop} (U : List (Fin V.pieces)) (hU : ∀ p ∈ U, P p) :
    V.IsStructuralIn P (NMor.unitWord V U) := by
  rw [← NMor.unitWord_eq]
  exact isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_unitWord (C := V.phaseComp) U hU)

/-- The product of the neutral algebra of a word whose pieces satisfy `P` is structural in `P`. -/
theorem isStructuralIn_wordMul {P : Fin V.pieces → Prop} (U : List (Fin V.pieces)) (hU : ∀ p ∈ U, P p) :
    V.IsStructuralIn P (NMor.wordMul V U) := by
  rw [← NMor.wordMul_eq]
  exact isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_wordMul (C := V.phaseComp) U hU)

/-- The three-cycle state of a piece satisfying `P` is structural in `P`. -/
theorem isStructuralIn_threeCycle {P : Fin V.pieces → Prop} (a : Fin V.pieces) (ha : P a) :
    V.IsStructuralIn P (NMor.threeCycle V a) :=
  isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_threeCycle (C := V.phaseComp) a ha)

/-- The word product of two states structural in `P` is structural in `P`. -/
theorem isStructuralIn_wordProd {P : Fin V.pieces → Prop} {U : List (Fin V.pieces)} (hU : ∀ p ∈ U, P p)
    {p q : V.NMor [] U} (hp : V.IsStructuralIn P p) (hq : V.IsStructuralIn P q) :
    V.IsStructuralIn P (V.wordProd p q) := by
  rw [← wordProd_eq]
  exact isStructuralIn_of_phaseComp (PhaseComp.isStructuralIn_wordProd hU (phaseComp_isStructuralIn hp)
    (phaseComp_isStructuralIn hq))

/-- The word product of states in the fibre: the product of operators (at a word with a dead piece both sides
vanish). -/
theorem ω_wordProd {U : List (Fin V.pieces)} {p q : V.NMor [] U}
    {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hp : p.ω = opCoords U X)
    (hq : q.ω = opCoords U Y) : (V.wordProd p q).ω = opCoords U (X * Y) := by
  by_cases hU : V.LiveWord U
  · rw [← wordProd_eq]
    exact PhaseComp.ω_wordProd (C := V.phaseComp) hU hp hq
  · have hX : X = 0 := V.eq_zero_of_opCoords_eq_zero (hp.symm.trans (p.ω_eq_zero_of_not_liveWord_tgt hU))
    rw [(V.wordProd p q).ω_eq_zero_of_not_liveWord_tgt hU, hX, Matrix.zero_mul]
    ext y u
    simp [opCoords]

/-- **The routing map of a valid list of distinct positions exists.** -/
theorem routeMor_exists (U W : List (Fin V.pieces)) (ord : List ℕ) (hnd : ord.Nodup) (hl : ord.length = U.length)
    (hv : RouteValid W U (fun p => ord.getD p 0)) : ∃ φ, routeMor V W U ord = some φ := by
  obtain ⟨φ, h⟩ := PhaseComp.routeMor_exists (C := V.phaseComp) U W ord hnd hl hv
  exact ⟨φ, (routeMor_eq W U ord).symm.trans h⟩

/-- **The placed three-cycle** (Section 15) at the verification data (`PhaseComp.placedCycle`). -/
theorem placedCycle (U : List (Fin V.pieces)) (hU : V.LiveWord U) (g : Equiv.Perm (Fin U.length))
    (hg : g.IsThreeCycle) (hlet : ∀ i, g i ≠ i → U.get (g i) = U.get i) :
    ∃ D : V.NMor [] U, V.IsStructuralIn (· ∈ U) D ∧ D.ω = opCoords U (V.permOp U g) := by
  obtain ⟨D, h1, h2⟩ := PhaseComp.placedCycle (C := V.phaseComp) U hU g hg hlet
  exact ⟨D, isStructuralIn_of_phaseComp h1, h2⟩

end VerificationData

end SymPlGH.Evaluation.Odd.Record
