module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom

/-!
# An opened map whose value at the unit is a map of bimodules is an opened bimodule map
(Lemma 13.25 and Section 43)

Lemma 13.25 (an opened map `E F(u) → F(v)` is determined by its bimodule map `F(u) → F(v)`, its value
at the unit).

The converse of `RecordDatum.openedHom`: a left-linear opened map whose value at the unit, read in `ℂ`, commutes
with the left and the right actions of the reference is an opened bimodule map (`obimod_of_unitValC`), in particular
when that value is the matrix of a map of bimodules over the reference (`obimod_of_hom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix MulOpposite CategoryTheory
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Mapping matrices into `ℂ` along the complex embedding is injective. -/
theorem map_injective' {m n : Type} : Function.Injective fun A : Matrix m n L.K => A.map L.complexEmbedding := by
  intro A B h
  ext i j
  exact L.complexEmbedding.injective (congrFun (congrFun h i) j)

/-- **A left-linear opened map whose value at the unit commutes with both actions is an opened bimodule
map.** -/
theorem obimod_of_unitValC {u v : List (Fin R.letters)} (f : R.OMap u v) (hL : R.LeftLinear f)
    (hl : ∀ x : R.Reg → L.K, R.unitValC laws f *
        (R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) =
      (R.leftMulC x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) ℂ)) * R.unitValC laws f)
    (hr : ∀ x : R.Reg → L.K, R.unitValC laws f * R.openedRight laws u (R.leftMulC x) =
      R.openedRight laws v (R.leftMulC x) * R.unitValC laws f) :
    R.OBimod laws f := by
  refine ⟨hL, fun x => ?_, fun x => ?_⟩
  · have h := hl x
    rw [leftMulC, kron_one_map, kron_one_map, unitValC, ← Matrix.map_mul, ← Matrix.map_mul] at h
    exact (map_injective' h).symm
  · have h := hr x
    rw [openedRight_leftMulC, openedRight_leftMulC, unitValC, ← Matrix.map_mul, ← Matrix.map_mul] at h
    exact map_injective' h

/-- **A left-linear opened map whose value at the unit is a map of bimodules over the reference is an opened
bimodule map.** -/
theorem obimod_of_hom {u v : List (Fin R.letters)} (f : R.OMap u v) (hL : R.LeftLinear f)
    (g : R.openedObj laws u ⟶ R.openedObj laws v) (hg : Chains.BimCat.mat g = R.unitValC laws f) :
    R.OBimod laws f := by
  have hmem : ∀ x : R.Reg → L.K, R.leftMulC x ∈ R.refAlgebra laws := fun x =>
    Submodule.subset_span ⟨x, rfl⟩
  refine obimod_of_unitValC laws f hL (fun x => ?_) (fun x => ?_)
  · have h := g.left_comm ⟨R.leftMulC x, hmem x⟩
    rw [← hg]
    exact h
  · have h := g.right_comm (op ⟨R.leftMulC x, hmem x⟩)
    rw [← hg]
    exact h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
