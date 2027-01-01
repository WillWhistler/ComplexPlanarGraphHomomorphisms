module

public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Problem.TwoSorted.TwoSortedSignedTensorComparison
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct
public import Mathlib.Tactic

/-!
# Fixed-field scalar recovery for signed edge flags

Each original edge contributes one of two fixed field elements. The
product program follows the paid edge row and respects conjugation
under the chosen embedding.
-/

@[expose] public section

namespace SymPlGH.TwoSorted
open scoped BigOperators
open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured

noncomputable section

/-- The common normalization scalar, with one fixed coefficient for each
literal edge occurrence and its Boolean flag. -/
def FlaggedPlaneInput.scalarProduct {K : Type} [Monoid K]
    (input : FlaggedPlaneInput) (forward conjugate : K) : K :=
  (input.val.2.map fun flag => if flag then conjugate else forward).prod

private theorem ofFn_get_cast {A : Type} {n : ℕ}
    (xs : List A) (h : n = xs.length) :
    (List.ofFn fun i : Fin n => xs.get (Fin.cast h i)) = xs := by
  subst n
  exact List.ofFn_get xs

/-- The fixed presented field pays for a two-entry flag lookup and a
framed field-list product. -/
def flaggedScalarProductProgram
    (F : ExactFieldPresentation) (forward conjugate : F.K) :
    Program FlaggedPlaneInput F.K flaggedPlaneInputBits
      (valueBitEncoding F.toValueCodecPresentation) := by
  let V := valueBitEncoding F.toValueCodecPresentation
  let select := ofFiniteDomain boolBitEncoding V
    (fun b : Bool => if b then conjugate else forward)
  exact (bitizedFieldListProductProgram F.toValueCodecPresentation).comp
    ((mapFramedList select).comp flaggedFlagsProgram)

/-- The scalar product program computes the flagged scalar product. -/
@[simp] theorem flaggedScalarProductProgram_run
    (F : ExactFieldPresentation) (forward conjugate : F.K)
    (input : FlaggedPlaneInput) :
    (flaggedScalarProductProgram F forward conjugate).run input =
      input.scalarProduct forward conjugate := by
  simp only [flaggedScalarProductProgram, FlaggedPlaneInput.scalarProduct,
    Program.comp_run, bitizedFieldListProductProgram_run,
    mapFramedList_run, flaggedFlagsProgram_run]
  rfl

/-- A nonzero forward and conjugate coefficient gives a nonzero scalar,
including the zero-edge case. -/
theorem FlaggedPlaneInput.scalarProduct_ne_zero
    {K : Type} [Field K] (input : FlaggedPlaneInput)
    (forward conjugate : K)
    (hforward : forward ≠ 0) (hconjugate : conjugate ≠ 0) :
    input.scalarProduct forward conjugate ≠ 0 := by
  unfold FlaggedPlaneInput.scalarProduct
  apply List.prod_ne_zero
  intro hx
  obtain ⟨b, _, hb⟩ := List.mem_map.mp hx
  cases b <;> simp [hforward, hconjugate] at hb

end
end SymPlGH.TwoSorted
