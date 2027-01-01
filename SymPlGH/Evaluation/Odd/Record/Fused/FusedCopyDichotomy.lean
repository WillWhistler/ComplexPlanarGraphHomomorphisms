module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCopyDichotomy
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairHalfLaws
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Basic.Complex.Basic
/-!
# The fused pair actions at a copy act on a selected piece as the identity or as zero (Lemma 15.17)

Lemma 15.17 (the diagonal read at the common reference: `r_{B,S}(j_i ⊗ 1_S) = 1_S ⊗ ĵ_i`,
so `κ(j_i ⊗ x) = x p_i`; on an opened copy the matrix on centre points is a scalar magic matrix), Lemma 15.17.

At a vacuum `v`, the cut unit `rU ≫ rQ k` of the block `k` is a copy `c_k` lying in the block, so the block cut in
the fused pair action at it is absorbed: the left action is the action of `c_k`, on the left of the pair word, through
the whole contraction `fusedLactW` of the host after its projection (`RecordVacua.copy_fusedLact_eq`). On the right the
copy is first moved to the left of the pair word through the passages of its two letters (`RecordVacua.passPair`,
`RecordVacua.copy_fusedRact_eq`). Both actions are then of the form `λ⁻¹ ≫ (c_k ▷ Z) ≫ G` with `G` free of the block,
and a copy form of `c_k` with the two reading conditions of `comp_dichotomy_of_copyForm` gives the dichotomy
`P ≫ T_k ∈ {P, 0}` on a selected piece (`RecordVacua.fusedLact_dichotomy`, `RecordVacua.fusedRact_dichotomy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

/-- **The passage of a vacuum through a pair word**: through its first letter, then through its second. -/
def passPair (v : X.V) (x y : Fin R.letters) :
    X.rH v ⊗ (⟨[x]⟩ : WordCat laws) ⊗ (⟨[y]⟩ : WordCat laws) ⟶
      ((⟨[x]⟩ : WordCat laws) ⊗ (⟨[y]⟩ : WordCat laws)) ⊗ X.rH v :=
  (α_ (X.rH v) (⟨[x]⟩ : WordCat laws) (⟨[y]⟩ : WordCat laws)).inv ≫ (X.rP v x ▷ (⟨[y]⟩ : WordCat laws)) ≫
    (α_ (⟨[x]⟩ : WordCat laws) (X.rH v) (⟨[y]⟩ : WordCat laws)).hom ≫ ((⟨[x]⟩ : WordCat laws) ◁ X.rP v y) ≫
      (α_ (⟨[x]⟩ : WordCat laws) (⟨[y]⟩ : WordCat laws) (X.rH v)).inv

variable {X d hdd ξ}

/-! ### The actions at a copy through the whole contractions -/

/-! ### The block cut absorbed by the copy -/

section Copy

variable (hX : X.RecordLaws)
include hX

end Copy

/-! ### The dichotomy on a selected piece -/

section Dichotomy

variable (hX : X.RecordLaws)
include hX

end Dichotomy

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
