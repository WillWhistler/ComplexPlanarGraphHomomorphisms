module

public import SymPlGH.Paper.Section15StepsLiftsPad

/-!
# Section 15.11, Lemma 15.43 (8b): the join of two padded strings

Two padded strings `T⁺ = V T Vᵛ` and `T'⁺ = V T' Vᵛ`, side by side, are joined into `(T T')⁺` by the cap of the
two letters `Vᵛ V` in the middle (15.padproduct): `padJoin T T'` concatenates the two strings with lists
adjoined, applies the cap of the leg to the middle letters, and cuts by the place.

* `padJoinCap T T'`: the cap of the middle letters, `V T Vᵛ V T' Vᵛ → V T T' Vᵛ`.
* `padJoin T T'`: the join `T⁺ ⊗ T'⁺ → (T T')⁺`, cut by the place on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The cap of the two middle letters** `Vᵛ V` of `V T Vᵛ V T' Vᵛ`, onto `V T T' Vᵛ`. -/
def padJoinCap (T T' : List Bool) : Matrix (strType q (padded (T ++ T'))) (strType q (padded T ++ padded T')) ℂ :=
  Matrix.of fun y x =>
    let a := paddedEquiv (T ++ T') y
    let u := strAppendEquiv (padded T) (padded T') x
    let b := paddedEquiv T u.1
    let c := paddedEquiv T' u.2
    let t := strAppendEquiv T T' a.2.1
    if a.1 = b.1 ∧ t.1 = b.2.1 ∧ b.2.2 = c.1 ∧ t.2 = c.2.1 ∧ a.2.2 = c.2.2 then 1 else 0

/-- **The join of two padded strings** `T⁺ ⊗ T'⁺ → (T T')⁺` (15.padproduct): the two strings with lists
adjoined are concatenated, the cap of the leg is applied to the two middle letters, and the result is cut
by the place; the sources are cut by the place as well. -/
def padJoin (pc : G → ℂ) (T T' : List Bool) :
    Matrix (G × strType q (padded (T ++ T')))
      ((G × strType q (padded T)) × (G × strType q (padded T'))) ℂ :=
  returning K sort pc (padded (T ++ T')) * ((1 : Matrix G G ℂ) ⊗ₖ padJoinCap (q := q) T T') *
    strConcat K sort (padded T) (padded T') *
    (returning K sort pc (padded T) ⊗ₖ returning K sort pc (padded T'))

end SymPlGH.Paper.Section15Steps
