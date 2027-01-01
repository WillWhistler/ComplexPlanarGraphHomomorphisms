module

public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import Mathlib.Tactic

/-!
# Appending signatures to a fixed palette

Appending signatures leaves the old numeric labels unchanged. The exact
Holant value and the raw input word of an old instance are therefore
unchanged. This is the semantic and encoding core of hardness monotonicity.
-/

@[expose] public section

namespace SymPlGH.Statement

variable {K : Type} {d : ℕ}

/-- Add signatures after the existing labels on each side. -/
def Palette.extend (palette : Palette K d)
    (newLeft newRight : List (Signature K d)) : Palette K d where
  left := palette.left ++ newLeft
  right := palette.right ++ newRight

/-- Keep a fixed coefficient presentation while appending signatures. -/
def Presentation.extend (P : Presentation d)
    (newLeft newRight : List (Signature P.K d)) : Presentation d where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := P.palette.extend newLeft newRight

/-- A row valid for a palette side stays valid after signatures are appended. -/
theorem Row.valid_append {e : ℕ}
    (row : Row e) (side extra : List (Signature K d))
    (hvalid : row.Valid side) :
    row.Valid (side ++ extra) := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hlabel' : row.label < (side ++ extra).length := by
    simp
    omega
  refine ⟨hlabel', ?_⟩
  change row.ports.length = ((side ++ extra)[row.label]'hlabel').arity
  rw [List.getElem_append_left hlabel]
  exact harity

/-- A well-formed code stays well formed for an extended palette. -/
theorem RawCode.wellFormed_extend
    (palette : Palette K d) (code : RawCode)
    (newLeft newRight : List (Signature K d))
    (hwell : code.WellFormed palette) :
    code.WellFormed (palette.extend newLeft newRight) := by
  rcases hwell with ⟨hleft, hright, hleftEdge, hrightEdge⟩
  exact ⟨fun row hrow => row.valid_append _ _ (hleft row hrow),
    fun row hrow => row.valid_append _ _ (hright row hrow),
    hleftEdge, hrightEdge⟩

/-- Appending signatures to a palette side does not change the value of a valid row. -/
theorem rowValue_append {e : ℕ} [Zero K]
    (side extra : List (Signature K d))
    (assignment : Fin e → Fin d) (row : Row e)
    (hvalid : row.Valid side) :
    rowValue (side ++ extra) assignment row =
      rowValue side assignment row := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hlabel' : row.label < (side ++ extra).length := by
    simp
    omega
  have hlabelSum : row.label < side.length + extra.length := by
    simpa using hlabel'
  have hget : (side ++ extra).get ⟨row.label, hlabel'⟩ =
      side.get ⟨row.label, hlabel⟩ := by
    simpa only [List.get_eq_getElem] using
      (List.getElem_append_left hlabel :
        (side ++ extra)[row.label]'hlabel' = side[row.label]'hlabel)
  let value (sig : Signature K d) : K :=
    if h : row.ports.length = sig.arity then
      sig.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [h, i.isLt]⟩))
    else 0
  have heq := congrArg value hget
  simpa only [rowValue, List.length_append,
    dite_eq_left hlabelSum, dite_eq_left hlabel, value] using heq

/-- Extending the palette does not change the Holant value of a code. -/
theorem holant_extend [CommSemiring K]
    (palette : Palette K d) (code : RawCode)
    (newLeft newRight : List (Signature K d))
    (hwell : code.WellFormed palette) :
    holant (palette.extend newLeft newRight) code =
      holant palette code := by
  rcases hwell with ⟨hleft, hright, _, _⟩
  unfold holant Palette.extend
  apply Finset.sum_congr rfl
  intro assignment _
  have hl := List.map_congr_left (l := code.left)
    (fun row hrow => rowValue_append palette.left newLeft assignment row
      (hleft row hrow))
  have hr := List.map_congr_left (l := code.right)
    (fun row hrow => rowValue_append palette.right newRight assignment row
      (hright row hrow))
  rw [hl, hr]

namespace Presentation

/-- Old valid planar instances remain valid after appending signatures. -/
def extendPlaneInput (P : Presentation d)
    (newLeft newRight : List (Signature P.K d)) :
    PlaneInput P → PlaneInput (P.extend newLeft newRight) :=
  fun input => ⟨input.val,
    ⟨RawCode.wellFormed_extend P.palette input.val
      newLeft newRight input.property.1, input.property.2⟩⟩

/-- Extending a plane input keeps its code. -/
@[simp] theorem extendPlaneInput_val
    (P : Presentation d)
    (newLeft newRight : List (Signature P.K d))
    (input : PlaneInput P) :
    (P.extendPlaneInput newLeft newRight input).val = input.val :=
  rfl

/-- Extending a plane input keeps its encoding. -/
@[simp] theorem encodePlaneInput_extend
    (P : Presentation d)
    (newLeft newRight : List (Signature P.K d))
    (input : PlaneInput P) :
    encodePlaneInput (P.extend newLeft newRight)
      (P.extendPlaneInput newLeft newRight input) =
        encodePlaneInput P input :=
  rfl

/-- Extending a list of plane inputs keeps its encoding. -/
@[simp] theorem encodeList_extendPlaneInput
    (P : Presentation d)
    (newLeft newRight : List (Signature P.K d))
    (inputs : List (PlaneInput P)) :
    encodeList (encodePlaneInput (P.extend newLeft newRight))
      (inputs.map (P.extendPlaneInput newLeft newRight)) =
        encodeList (encodePlaneInput P) inputs := by
  simp [encodeList, List.flatMap_map]

/-- Extending a plane input keeps its Holant value. -/
@[simp] theorem holant_extendPlaneInput
    (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (input : PlaneInput P) :
    holant (P.extend newLeft newRight).palette
      (P.extendPlaneInput newLeft newRight input).val =
        holant P.palette input.val :=
  holant_extend P.palette input.val newLeft newRight input.property.1

end Presentation

end SymPlGH.Statement

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- A machine-certified planar reduction remains valid after signatures
are appended to the target palette. It reuses the exact query machine's
output bits, since the source labels and raw codes are unchanged. -/
def PlanarFiniteQuery.extend
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source) :
    PlanarFiniteQuery (P.extend newLeft newRight) source where
  toFiniteQuery := {
    queries := fun input =>
      (reduction.queries input).map
        (P.extendPlaneInput newLeft newRight)
    recover := reduction.recover
    correct := by
      intro input
      have hmap :
          ((reduction.queries input).map
            (P.extendPlaneInput newLeft newRight)).map
              (planarHolantTarget (P.extend newLeft newRight)) =
            (reduction.queries input).map (planarHolantTarget P) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro query _
        exact P.holant_extendPlaneInput newLeft newRight query
      rw [hmap]
      exact reduction.correct input
  }
  queriesPolynomialTime := by
    obtain ⟨machine⟩ := reduction.queriesPolynomialTime
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun := ?_
    }⟩
    intro input
    have hencode := P.encodeList_extendPlaneInput
      newLeft newRight (reduction.queries input)
    simpa only [hencode] using machine.outputsFun input
  recoveryPolynomialTime := by
    have hencoding : encodeRecoveryInput (P.extend newLeft newRight) =
        encodeRecoveryInput P := rfl
    rw [hencoding]
    exact reduction.recoveryPolynomialTime
  queryLengthBound := by
    obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
    exact ⟨bound, fun input => by
      simpa only [P.encodeList_extendPlaneInput] using hbound input⟩

end SymPlGH.Bridge
