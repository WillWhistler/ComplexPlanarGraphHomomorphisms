module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSecCut
public import SymPlGH.Evaluation.Ordinary.Record.QTFrameRangesA
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector of `A` at the cut on the first strand

See Lemma 17.27.

The sector `εSCut` of a strand coordinate of `A` is read on its first strand (`εSCut_even`): it is the sector
`εACut` of that strand, the sector `gaugeSgA` of the tag the strand encodes read off its code (`secReadCode`). The
inversion of the transitions keeps it (`εACut_jinv`), since it changes only the grade of an
encoded strand and the codes `crd`, `qEncA` are injective.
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

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}


namespace CutGaugeQ

variable (ρ σ') {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {sd : ℕ} [NeZero sd]
  (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd)

/-- **The sector of `A` read off a strand** at a pair of labels: the sector `gaugeSgA` of the tag it encodes, zero off
the codes of `A`. -/
def εACut (m l : J₀) : Fin sd → Fin 2 :=
  secReadCode crd (qEncA σ' P G' Blk B K (ρ.letter .even)) fun a => gaugeSgA ρ P σ' LB V famA m l a.2.1

/-- **The sector of a strand coordinate of `A` is the sector of its first strand** (the field `hεA` of the alphabet
data). -/
theorem εSCut_even (m l : J₀) (u : Fin (sd ^ sOf ρ (ρ.letter .even))) :
    εSCut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd (ρ.letter .even) m l u =
      εACut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd m l
        (finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ _⟩) := by
  unfold εSCut εACut secReadCode
  by_cases h : ∃ (g : Gq) (a : J₀ × G' × Fin B),
      finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ _⟩ = crd (g, qEncA σ' P G' Blk B K (ρ.letter .even) a)
  · rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, h⟩), dite_eq_left_of_eq_true (eq_true h)]
  · rw [dite_eq_right_of_eq_false (eq_false fun h' => h h'.2), dite_eq_right_of_eq_false (eq_false h)]

/-- **The inversion of the transitions keeps the sector of a strand** (the field `hεj` of the alphabet data). -/
theorem εACut_jinv (m l : J₀) (v : Fin sd) :
    εACut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd m l (jinv crd v) =
      εACut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd m l v :=
  secReadCode_jinv crd _ _ v

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
