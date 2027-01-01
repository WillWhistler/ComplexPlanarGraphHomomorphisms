module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalStep

/-!
# The positions of the nodes of a cap system

See Section 15. In the codes of the labels of a cap system the node before the `j`-th cap
occupies seven positions from `spineOffset c j`: the comp label, the five labels of the cap layer (the cap coupon
carrying one) and the top label of the rest (`spineWidth_capSystem`, `spineOffset_capSystem_succ`); all are
labels of slot permutations (`kindIdx_capSystem`). The structural statements on the node (all codes `1`, the next
comp label `1`) are statements on these positions (`nodeOnes_iff`, `nextTopOne_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- Every expression has at least one coupon. -/
theorem arity_pos : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), 1 ≤ Expr.arity e
  | _, _, .coupon _ => le_rfl
  | _, _, .id _ => le_rfl
  | _, _, .read _ => by simp [Expr.arity]
  | _, _, .comp _ _ => by simp only [Expr.arity]; omega
  | _, _, .tensor _ _ => by simp only [Expr.arity]; omega

/-- A cast coupon has kind indices `[0]`. -/
theorem kindIdx_cast_coupon (k : Fin R.signature.coupons) :
    ∀ (v : List (Fin R.letters)) (h : R.signature.output k = v),
      Expr.kindIdx (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) = [0] := by
  intro v h
  subst h
  rfl

/-- The first kind index of an expression is `0`. -/
theorem kindIdx_head : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    (Expr.kindIdx e)[0]? = some 0
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp _ _ => rfl
  | _, _, .tensor _ _ => rfl

/-- The spine offset at step `0` is `0`. -/
theorem spineOffset_zero : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), R.spineOffset e 0 = 0
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp _ _ => rfl
  | _, _, .tensor _ _ => rfl

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The positions of the nodes of a cap system.** -/
theorem capSystem_positions {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c,
      R.spineWidth c j = 7 ∧ R.spineOffset c (j + 1) = R.spineOffset c j + 6 ∧
      R.spineOffset c j + 7 ≤ Expr.arity c ∧
      (∀ i < 7, (Expr.kindIdx c)[R.spineOffset c j + i]? = some 0) := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest hrest ih =>
    have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
      (R.labels_cast_coupon k [] hk).2
    have hKX := R.kindIdx_cast_coupon k [] hk
    have hLa : Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) = 5 := by
      simp only [Expr.arity, hX]
    intro j hj
    cases j with
    | zero =>
      refine ⟨by simp only [spineWidth, hLa], ?_, ?_, ?_⟩
      · simp only [spineOffset, hLa, R.spineOffset_zero]
      · have := R.arity_pos rest
        simp only [spineOffset, Expr.arity, hX] at this ⊢
        omega
      · intro i hi
        have h0 := R.kindIdx_head rest
        simp only [spineOffset, Expr.kindIdx, hKX, zero_add]
        interval_cases i <;> simp [h0]
    | succ j =>
      have hj' : j < R.capCount rest := by simpa [capCount] using hj
      obtain ⟨h1, h2, h3, h4⟩ := ih j hj'
      have hk5 : (Expr.kindIdx (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r))).length = 5 := by
        rw [Expr.length_kindIdx, hLa]
      refine ⟨by simp only [spineWidth]; exact h1, ?_, ?_, ?_⟩
      · simp only [spineOffset, hLa]; omega
      · simp only [spineOffset, Expr.arity, hX] at h3 ⊢
        omega
      · intro i hi
        simp only [spineOffset, hLa, Expr.kindIdx, hKX]
        rw [show 1 + 5 + R.spineOffset rest j + i = (R.spineOffset rest j + i) + 6 by omega]
        simpa using h4 i hi

/-- **The codes of a cap system past a cap layer** are those of the rest. -/
theorem encode_capLayer_getD {l r : List (Fin R.letters)} (k : Fin R.signature.coupons)
    (hk : R.signature.output k = []) (rest : Expr R.signature (l ++ [] ++ r) [])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)) (p : ℕ) :
    (Expr.encode code hr _ ℓ).getD (6 + p) (code 1) = (Expr.encode code hr rest ℓ.2.2).getD p (code 1) := by
  have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
    (R.labels_cast_coupon k [] hk).2
  have hl := Expr.length_encode code hr (Expr.tensor (Expr.tensor (Expr.id l)
    (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) ℓ.2.1
  simp only [Expr.arity, hX] at hl
  rw [show 6 + p = (5 + p) + 1 by omega, R.encode_comp_getD_succ code hr,
    List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]

/-- **All codes of a node `1`, in positions.** -/
theorem nodeOnes_iff {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ ℓ : Expr.Labels R.Perms R.readerCount c,
      R.nodeOnes code hr c ℓ j ↔ ∀ i < 7, (Expr.encode code hr c ℓ).getD (R.spineOffset c j + i) (code 1) = code 1 := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest hrest ih =>
    have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
      (R.labels_cast_coupon k [] hk).2
    intro j hj ℓ
    cases j with
    | zero =>
      simp only [nodeOnes, spineOffset, zero_add]
      constructor
      · intro h i hi
        exact h ⟨i, by simp only [Expr.arity, hX]; omega⟩
      · intro h i
        exact h i.val (by have := i.isLt; simp only [Expr.arity, hX] at this; omega)
    | succ j =>
      simp only [nodeOnes, spineOffset]
      rw [ih j (by simpa [capCount] using hj) ℓ.2.2]
      have hLa : Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) = 5 := by
        simp only [Expr.arity, hX]
      rw [hLa]
      refine forall_congr' fun i => forall_congr' fun _ => ?_
      rw [show 1 + 5 + R.spineOffset rest j + i = 6 + (R.spineOffset rest j + i) by omega,
        R.encode_capLayer_getD code hr k hk rest ℓ]

/-- **The next comp label `1`, in positions.** -/
theorem nextTopOne_iff {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ j < R.capCount c, ∀ ℓ : Expr.Labels R.Perms R.readerCount c,
      R.nextTopOne c ℓ j ↔ (Expr.encode code hr c ℓ).getD (R.spineOffset c j + 6) (code 1) = code 1 := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest hrest ih =>
    have hX : Expr.arity (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []) = 1 :=
      (R.labels_cast_coupon k [] hk).2
    intro j hj ℓ
    cases j with
    | zero =>
      simp only [nextTopOne, spineOffset, zero_add]
      have h6 := R.layerCodes_capLayer code hr _ hX rest ℓ 6 (by simp only [Expr.arity, hX]; omega)
      unfold layerCodes at h6
      simp only at h6
      rw [h6]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨fun h => by rw [h], fun h => code.injective h⟩
    | succ j =>
      simp only [nextTopOne, spineOffset]
      rw [ih j (by simpa [capCount] using hj) ℓ.2.2]
      have hLa : Expr.arity (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) = 5 := by
        simp only [Expr.arity, hX]
      rw [hLa, show 1 + 5 + R.spineOffset rest j + 6 = 6 + (R.spineOffset rest j + 6) by omega,
        R.encode_capLayer_getD code hr k hk rest ℓ]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
