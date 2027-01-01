module

public import SymPlGH.Even.Direct.RecordCompressed

/-!
# The variables of the text

Lemma 14.34: the record has one variable for the
list `g_f` of every occurrence `f` of kind `F` and one for the position `x_τ` of every strand start.
For a compressed expression these are its `occ` and `read` nodes, in the order of the coordinates
returned by `CExpr.expandVars` (`CExpr.varKinds`, `length_varKinds`). A tuple of labels decodes to
an assignment of the text when every occurrence variable is the code of a slot list and every start
variable is a slot of its letter (`TextDecodes`, `textDecode`, `textEncode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n}

namespace CExpr

/-- The kind of every variable, in the order of the coordinates of `expandVars`: `none` for an
occurrence, `some a` for the start of a strand on the letter `a`. -/
def varKinds : CExpr S → List (Option (Fin n))
  | occ _ => [none]
  | read a => [some a]
  | table _ _ _ => []
  | identity _ => []
  | cup _ => []
  | cap _ => []
  | select ls => ls.map some
  | comp f g => varKinds f ++ varKinds g
  | tensor f g => varKinds f ++ varKinds g

/-- There is one variable kind per expanded position. -/
theorem length_varKinds (X : CompressedExpansion S) (ws : WordProgram) :
    ∀ (c : CExpr S) {E : Σ u v, SymPlGH.Evaluation.Odd.Record.Expr S u v} {ps : List ℕ},
      expandVars X ws c = some (E,ps) → (varKinds c).length = ps.length
  | occ k, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl
  | read a, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl
  | table l s t, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      rfl
  | identity w, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      rfl
  | cup w, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      rfl
  | cap w, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      rfl
  | select ls, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      simp [varKinds, length_readsSlots]
  | comp f g, E, ps, h => by
      simp only [expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        simp [varKinds, length_varKinds X ws f hf, length_varKinds X ws g hg]
      · exact absurd h (by simp)
  | tensor f g, E, ps, h => by
      simp only [expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_,rfl⟩ := h
        simp [varKinds, length_varKinds X ws f hf, length_varKinds X ws g hg]
      · exact absurd h (by simp)

end CExpr

section Text

variable {L : ExactFieldPresentation} (R : RecordDatum L) {d : ℕ} (code : R.Perms ↪ Fin d)

/-- The value of one variable of the text: a slot list at an occurrence, a slot of the letter at a
start. -/
def TextValue : Option (Fin R.letters) → Type
  | none => R.Perms
  | some a => Fin (R.readerCount a)

/-- **An assignment of the text** (Lemma 14.34): a value for every variable of `c`. -/
abbrev TextAssignment (c : CExpr R.signature) :=
  ∀ j : Fin (CExpr.varKinds c).length, TextValue R ((CExpr.varKinds c).get j)

/-- The label of one value. -/
def textLabel (hr : ∀ a, R.readerCount a ≤ d) : (k : Option (Fin R.letters)) → TextValue R k → Fin d
  | none, g => code g
  | some a, i => Fin.castLE (hr a) i

/-- A label decodes to a value of a given kind. -/
def LabelDecodes : Option (Fin R.letters) → Fin d → Prop
  | none, t => ∃ g, code g = t
  | some a, t => t.val < R.readerCount a

/-- The labels of an assignment. -/
def textEncode (hr : ∀ a, R.readerCount a ≤ d) (c : CExpr R.signature) (z : TextAssignment R c) :
    Fin (CExpr.varKinds c).length → Fin d :=
  fun j => textLabel R code hr _ (z j)

end Text

end SymPlGH.Record.Direct
