module

public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSiteLedgerRead
public import SymPlGH.Problem.BlackFace.BlackFaceSignedDegree

/-!
# Place an original marked word at its charged checkerboard site

The input residue law turns the original mark grade into the
ordinary incidence degree. Two incidences pay each printed arm.
Sewing the marks to the input point uses every original label once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} (P : Presentation l r) (R : ResiduePalette P)
variable (input : SeededCheckerboardInput P)

abbrev Source_blackFaceOriginalMarkedSite := input.source
abbrev BlackFaceOriginalMarkedSite.Graph := (Source_blackFaceOriginalMarkedSite P input).graph
open BlackFaceOriginalMarkedSite
abbrev BlackFaceOriginalMarkedSite.Site := PublicExteriorSite (Graph P input)

abbrev degree_blackFaceOriginalMarkedSite (v : Site P input) :=
  v.elim (Graph P input).val.leftDegree (Graph P input).val.rightDegree

/-- The literal word, drawn from the original vertex on its actual shore. -/
def checkerboardOriginalMarkedWord (v : Site P input) : List (ShoreMark P (shoreSide v)) :=
  match v with
  | .inl i => input.source.leftMarks i
  | .inr i => input.source.rightMarks i

/-- All incidences of the original even-degree site are counted in
the charge of its printed arm word. -/
theorem checkerboardPrintedArmCount_twice_degree (v : Site P input)
    (even : Even (degree_blackFaceOriginalMarkedSite P input v)) :
    2 * (checkerboardArmWord (checkerboardPrintedSiteRow (Graph P input) v)).length =
      degree_blackFaceOriginalMarkedSite P input v := by
  rw [checkerboard_printed_arm_count (Graph P input) input.success v]
  change 2 * Fintype.card (CheckerboardSiteCorners (Graph P input) v (shoreSide v)) = _
  rw [checkerboardSiteCorners_card (Graph P input) input.success v (shoreSide v)]
  obtain ⟨m,h⟩ := even
  let degree_blackFaceOriginalMarkedSite := v.elim (Graph P input).val.leftDegree (Graph P input).val.rightDegree
  have twice : degree_blackFaceOriginalMarkedSite = m+m := h
  change 2*(degree_blackFaceOriginalMarkedSite/2) = degree_blackFaceOriginalMarkedSite
  rw [twice]
  omega

/-- The grade of an original marked site is its degree. -/
theorem checkerboardOriginalMarkedGrade_eq_degree (legal : R.Law input.source) (v : Site P input) :
    (EffectiveProduct.markGrade R (shoreSide v) (checkerboardOriginalMarkedWord P input v) :
      ZMod (R.shoreOrder (shoreSide v))) = (degree_blackFaceOriginalMarkedSite P input v : ℕ) := by
  cases v with
  | inl v => exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (legal.1 v)
  | inr v => exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (legal.2 v)

variable (v : Site P input) (grade : R.PortCurrent)
variable (perArm : shoreComponent R (shoreSide v) grade = -2)
variable (legal : R.Law input.source) (even : Even (degree_blackFaceOriginalMarkedSite P input v))
variable (n : ℕ) (count : (checkerboardArmWord (checkerboardPrintedSiteRow (Graph P input) v)).length = n+1)

private theorem native_work_component :
    shoreComponent R (shoreSide v) (checkerboardWorkCurrent grade n) =
      (n+1) • shoreComponent R (shoreSide v) grade := by
  rw [checkerboardWorkCurrent_eq]
  have addComp (side : Bool) (k : ℕ) :
      shoreComponent R side (k • grade) = k • shoreComponent R side grade := by
    cases side <;> rfl
  exact addComp _ _

include perArm legal even count in
/-- The actual source mark word can be sewn to the advertised
charged root, on the same shore and at the literal arm count. -/
theorem checkerboardOriginalPoint_charge :
    shoreComponent R (shoreSide v) (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R (shoreSide v) (checkerboardOriginalMarkedWord P input v) :
        ZMod (R.shoreOrder (shoreSide v))) := by
  have paid := checkerboardPrintedArmCount_twice_degree P input v even
  rw [count] at paid
  rw [native_work_component,perArm,checkerboardOriginalMarkedGrade_eq_degree P R input legal v,← paid,
    nsmul_eq_mul,Nat.cast_mul]
  ring

local notation "one[" a "]" => (fun _ : Fin 1 => a)
variable {target : Bool} {leaf : R.PortCurrent}
variable (site : MarkedRectangularOperator R one[shoreSide v] (checkerboardSiteShore (shoreSide v) target n)
  one[checkerboardWorkCurrent grade n] (checkerboardSiteCurrent grade leaf n))

variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (sigma : PublicBlockAssignment input.source.graph l r)

end SymPlGH.Record
