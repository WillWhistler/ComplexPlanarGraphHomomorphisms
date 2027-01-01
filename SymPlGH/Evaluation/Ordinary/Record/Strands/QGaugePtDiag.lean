module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeTags

/-!
# The projectors of the tags off a typed `X` are diagonal

Lemma 17.27 (the tag projections are diagonal in the gauge).

The projector of a tag on a letter other than a typed `X` is a diagonal matrix (`gaugePt_of_ne`), so its nonzero
entries are diagonal (`gaugePt_diag`): the hypothesis `hPtA` of the collected blocks at the cut, on `A`; the
projectors of distinct tags on `A` are orthogonal idempotents when the tag indices are injective (`gaugePt_A_orth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section GaugeDiag

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {d : ℕ} {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι) {Gy : Option ι → Type} [∀ y, DecidableEq (Gy y)]
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)

/-- **The nonzero entries of the projector of a tag on a letter other than a typed `X` are diagonal.** -/
theorem gaugePt_diag {x : Fin T.letters} (hX : ∀ b, ρ.letter (.odd b) ≠ x) (v : Fin d)
    (s s' : Fin (pdim (P.gauge gg).fibre (someL σ') x)) (h : gaugePt ρ P gg σ' fam tagIx ptX x v s s' ≠ 0) :
    s = s' := by
  rw [gaugePt_of_ne ρ P gg σ' fam tagIx ptX hX v] at h
  by_contra hne
  exact h (Matrix.diagonal_apply_ne _ hne)

/-- **The nonzero entries of the projector of a tag on `A` are diagonal** (the hypothesis `hPtA`). -/
theorem gaugePt_A_diag (v : Fin d) (s s' : Fin (pdim (P.gauge gg).fibre (someL σ') (ρ.letter .even)))
    (h : gaugePt ρ P gg σ' fam tagIx ptX (ρ.letter .even) v s s' ≠ 0) : s = s' :=
  gaugePt_diag ρ P gg σ' fam tagIx ptX (letter_odd_ne_even ρ) v s s' h

end GaugeDiag

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
