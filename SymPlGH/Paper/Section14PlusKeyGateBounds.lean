module

public import SymPlGH.Paper.Section14WrapCrossReadSplit

/-! # Bounds on labels obtained by reading a layer -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue

variable (C : GateData T S) (hpos : ∀ b, 0 < C.readers b)


private theorem bound_append {f : ℕ → ℕ} (A B : List (Fin n)) (d : ℕ) (hd : A.length = d)
    (ha : ∀ i (hi : i < A.length), f i < C.readers (A[i]))
    (hb : ∀ i (hi : i < B.length), f (i+d) < C.readers (B[i])) :
    ∀ i (hi : i < (A ++ B).length), f i < C.readers ((A ++ B)[i]) := by
  subst d
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < A.length
  · rw [List.getElem_append_left h]
    exact ha i h
  · rw [List.getElem_append_right (by omega)]
    simpa only [Nat.sub_add_cancel (by omega : A.length ≤ i)] using hb (i-A.length) (by omega)

/-- A successful read forces a valid index at every position, even for a labelling
    where the labels of the non-read nodes are unrestricted. -/
theorem gate_read_bounds : ∀ {f : ℕ → ℕ} {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms C.readers e), LayerReads f e ℓ →
    ∀ i (hi : i < (readLettersOf e).length), f i < C.readers ((readLettersOf e)[i])
  | _, _, _, .coupon _, _, _, i, hi => by simp [readLettersOf] at hi
  | _, _, _, .id _, _, _, i, hi => by simp [readLettersOf] at hi
  | f, _, _, .read a, ℓ, hr, i, hi => by
      have hz : i = 0 := by simp [readLettersOf] at hi; omega
      subst i
      change f 0 < C.readers a
      rw [← (layerReads_read_iff C a ℓ).mp hr]
      exact ℓ.2.isLt
  | f, _, _, .comp a b, ℓ, hr, i, hi => by
      obtain ⟨h₁,h₂⟩ := (layerReads_comp a b ℓ).mp hr
      exact bound_append C (readLettersOf a) (readLettersOf b) _ (length_readLettersOf a)
        (gate_read_bounds a _ h₁) (gate_read_bounds b _ h₂) i hi
  | f, _, _, .tensor a b, ℓ, hr, i, hi => by
      obtain ⟨h₁,h₂⟩ := (layerReads_tensor a b ℓ).mp hr
      exact bound_append C (readLettersOf a) (readLettersOf b) _ (length_readLettersOf a)
        (gate_read_bounds a _ h₁) (gate_read_bounds b _ h₂) i hi

end GateValue
end SymPlGH.Paper.StepsDiscs
