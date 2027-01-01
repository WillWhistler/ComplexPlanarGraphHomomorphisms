module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# The runs of a juxtaposition

The runs of an expression read from the first leaf `o` are its runs from `0`, moved (`linkedAt_offset`). The
letters of `f ⊗ g` are those of `f` and those of `g`, moved by the leaves of `f`; two of them lie on one run exactly
when both are letters of `f` on one run of `f`, or both of `g` on one run of `g` (`tensor_linked_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- A letter moved back by `o` leaves. -/
def unshiftL (o : ℕ) (u : ℕ × ℕ) : ℕ × ℕ := (u.1 - o, u.2)

theorem linkedAt_unshift (c : CExpr S) (o : ℕ) {a b : ℕ × ℕ} (h : LinkedAt ws c o a b) :
    LinkedAt ws c 0 (unshiftL o a) (unshiftL o b) := by
  induction h with
  | rel a b h =>
    obtain ⟨φ, h⟩ := h
    obtain ⟨⟨ha, -⟩, ⟨hb, -⟩⟩ := joinsAt_range (ws := ws) c o ⟨φ, h⟩
    rw [← shiftL_sub ha, ← shiftL_sub hb, runJoins_offset] at h
    exact Relation.EqvGen.rel _ _ ⟨φ, h⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm'
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans' ih₂

/-- **The runs of an expression read from the first leaf `o`** are its runs from `0`, moved by `o`. -/
theorem linkedAt_offset (c : CExpr S) (o : ℕ) (u v : ℕ × ℕ) :
    LinkedAt ws c o (shiftL o u) (shiftL o v) ↔ LinkedAt ws c 0 u v := by
  constructor
  · intro h
    have := linkedAt_unshift ws c o h
    simpa [unshiftL, shiftL] using this
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨φ, h⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨φ, (runJoins_offset ws c o a b φ).mpr h⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm'
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans' ih₂

/-- **Two letters of a juxtaposition on one run** are both letters of the first factor on one of its runs, or both
of the second on one of its runs. -/
theorem tensor_linked_iff (f g : CExpr S) {u v : ℕ × ℕ} (huv : u ≠ v) :
    LinkedAt ws (.tensor f g) 0 u v ↔
      (u.1 < leafCount f ∧ v.1 < leafCount f ∧ LinkedAt ws f 0 u v) ∨
      (leafCount f ≤ u.1 ∧ leafCount f ≤ v.1 ∧ LinkedAt ws g 0 (unshiftL (leafCount f) u) (unshiftL (leafCount f) v)) := by
  constructor
  · intro h
    have key : ∀ a b, LinkedAt ws (.tensor f g) 0 a b → a = b ∨
        (a.1 < leafCount f ∧ b.1 < leafCount f ∧ LinkedAt ws f 0 a b) ∨
        (leafCount f ≤ a.1 ∧ leafCount f ≤ b.1 ∧
          LinkedAt ws g 0 (unshiftL (leafCount f) a) (unshiftL (leafCount f) b)) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        obtain ⟨φ, h⟩ := h
        rcases h with h | h
        · obtain ⟨⟨-, ha⟩, ⟨-, hb⟩⟩ := joinsAt_range (ws := ws) f 0 ⟨φ, h⟩
          exact .inr (.inl ⟨by omega, by omega, Relation.EqvGen.rel _ _ ⟨φ, h⟩⟩)
        · obtain ⟨⟨ha, -⟩, ⟨hb, -⟩⟩ := joinsAt_range (ws := ws) g _ ⟨φ, h⟩
          exact .inr (.inr ⟨by omega, by omega,
            linkedAt_unshift ws g _ (Relation.EqvGen.rel _ _ ⟨φ, by simpa using h⟩)⟩)
      | refl => exact .inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact .inl rfl
        · exact .inr (.inl ⟨h2, h1, h3.symm'⟩)
        · exact .inr (.inr ⟨h2, h1, h3.symm'⟩)
      | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
          · exact .inr (.inl ⟨h1, h2, h3⟩)
          · exact .inr (.inl ⟨h1, h5, h3.trans' h6⟩)
          · omega
        · rcases ih₂ with rfl | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
          · exact .inr (.inr ⟨h1, h2, h3⟩)
          · omega
          · exact .inr (.inr ⟨h1, h5, h3.trans' h6⟩)
    rcases key u v h with e | h' | h'
    · exact absurd e huv
    · exact .inl h'
    · exact .inr h'
  · rintro (⟨-, -, h⟩ | ⟨h1, h2, h⟩)
    · exact h.tensor_left
    · refine LinkedAt.tensor_right ?_
      rw [← linkedAt_offset ws g (leafCount f)] at h
      simpa [shiftL, unshiftL, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] using h

end SymPlGH.Paper.Section14Record
