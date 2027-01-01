module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionSuperWiring
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor

/-!
# The graded blocks of the read strand and their type

See Lemma 17.19.

A finite super star algebra with a coordinate has a graded block (`FinSuperStarAlgebra.EvenBlocks.r_pos`). So the
coordinate superalgebra of super points of the read strand with an even point has graded blocks of one type
`μ ∈ {1, 2}`, and when the type is queer some block has dimension `2 B²` with `B > 0`
(`SuperPoints.exists_typedBlocks_of_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

/-- **A finite super star algebra with a coordinate has a graded block.** -/
theorem EvenBlocks.r_pos {A : FinSuperStarAlgebra} (Zb : A.EvenBlocks) (hN : A.N ≠ 0) : 0 < Zb.r := by
  refine Nat.pos_of_ne_zero fun h => A.u_ne_zero hN ?_
  have : IsEmpty (Fin Zb.r) := by rw [h]; exact Fin.isEmpty'
  exact Zb.sum.symm.trans (Fintype.sum_empty _)

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

end SymPlGH.Evaluation.Ordinary.Palette
