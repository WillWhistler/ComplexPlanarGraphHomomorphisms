module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportSizes
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Evaluation.Odd.Record.VerLetterDim

/-!
# The sizes of the supports from their matrix readings

Lemma 15.17 (on every verifying component under its supports the algebra `H_Y` of a selected
piece `Y` is a matrix superalgebra `End(S_Y)` with `dim S_Y = d_B`; in the product chart the two factors
each have dimension `d_B` in the fibre, by transport of their vacuum blocks; in `ω` the graded-simple blocks `B_i` of
the vacuum `B = C_0` all have one dimension `d_B`).

A standard matrix reading `M_r` of an algebra object fixes its fibre dimension, `n = r²` (`MatrixReading.n_eq`).
For a letter algebra with loop `δ` and the closure law the fibre dimension is `δ²` (`letter_dim_of_closure`), for
matrix and queer letters alike. So two supports of fibre dimension `d_B` have equal loops and `δ_i δ_j = d_B`
(`VWord.loops_mul_of_dim`): the hypothesis `hdim` of `letterSupports_of_maps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **A standard matrix reading fixes the fibre dimension**: `n(X) = r²`. -/
theorem MatrixReading.n_eq {X : C} {m : X ⊗ X ⟶ X} {u : 𝟙_ C ⟶ X} {r : ℕ} {s : ℝ}
    (F : MatrixReading ω m u r s) : ω.n X = r * r := by
  have h := SymPlGH.Algebra.SuperStar.card_eq_of_unitary F.U F.unitary_right F.unitary_left
  simpa [Fintype.card_prod] using h

section Letters

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Idempotents SymPlGH.CompactOpening

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D}

end VWord

end Letters

end SymPlGH.Evaluation.Odd.Record
