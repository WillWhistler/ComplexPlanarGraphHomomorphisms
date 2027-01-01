module

public import SymPlGH.Even.Direct.PassageTable

/-!
# Vacua standing alone and the owner form

Theorem 14.10 and Lemmas 14.20 and 14.23. The old part of a replay state consists of
packet words, owners and current vacua. An owner is `J (ω_B ⊗ ω_A)`, each factor a vacuum of its bank, the empty type
or the cup of a word: the owner `O_0 = J (ω_B ⊗ I_A)` of Theorem 14.10, whose `A` leg is a port of the drawing, is
`J (ω_B ⊗ cup_A)`, and the vacuum of that current stands alone in the drawing as a node of its own, natural for the
passage of the other strand.

* `ReplayTable.VacuumNode`, `ReplayTable.OpenFactor`, `ReplayTable.OwnerForm`.
* `ReplayTable.OwnerNormalForm.ownerForm`: the normal form Lemma 14.20 is an owner form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (ws : WordProgram)

/-- **A vacuum node** (for Lemma 14.34): the vacuum coupon of a current of the bank of a shore, standing alone in the
drawing; it is natural for the passage of the other strand (`vacuumNatural`). -/
def VacuumNode (v : MacroVertex) : Prop := ∃ s, ∃ l ∈ T.vacua s, v.1 = .inl l

/-- **An open factor of an owner** (for Lemma 14.34): a vacuum factor, or the cup of a word, the
factor of a current whose
vacuum stands alone in the drawing. -/
def OpenFactor (s : Bool) (e : Expr) : Prop := T.VacuumFactor ws s e ∨ ∃ w, e = .cup w

/-- **The owner form** (for Lemma 14.34): an owner node is `J (ω_B ⊗ ω_A)` with each factor a vacuum, the empty
type or a cup, and `J` natural for both strands (Lemma 14.20). -/
def OwnerForm (recipe : Expr) : Prop :=
  ∃ vb va J, recipe = .comp (.tensor vb va) J ∧ T.OpenFactor ws true vb ∧ T.OpenFactor ws false va ∧
    ∀ s, IsNaturalMap T.alphabet.dim T.q (T.pass s) (J.src ws) (J.tgt ws) (J.eval T.alphabet ws)

/-- An owner in the normal form Lemma 14.20 is in the owner form. -/
theorem OwnerNormalForm.ownerForm {T₀ : ReplayTable K} {ws₀ : WordProgram} {recipe : Expr}
    (h : T₀.OwnerNormalForm ws₀ recipe) : T₀.OwnerForm ws₀ recipe := by
  obtain ⟨vb,va,J,e,hb,ha,nat⟩ := h
  exact ⟨vb,va,J,e,Or.inl hb,Or.inl ha,nat⟩

end ReplayTable

end SymPlGH.Record.Direct
