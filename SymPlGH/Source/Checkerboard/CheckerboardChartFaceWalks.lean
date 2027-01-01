module

public import SymPlGH.Source.Checkerboard.CheckerboardChartFaceTurn

/-!
# White face walks and black corners of the chart carrier

The retained flags are partitioned by the old colour of their
face side. The white part doubles each step of an original face
walk and the black part has an independent four-step walk at
each original black corner.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {code : MapCode} {well : code.WellFormed}
variable (C : (code.componentPermutationSystem well).CheckerboardColouring)

abbrev CheckerboardChartFaceWalks.face := code.rotationPermutation well * code.pairingPermutation well
open CheckerboardChartFaceWalks
abbrev CheckerboardChartFaceWalks.W := FaceDartOfColour C.faceColour false
abbrev CheckerboardChartFaceWalks.B := FaceDartOfColour C.faceColour true

/-- Original white face turn on its restricted flags. -/
abbrev checkerboardWhiteFaceTurn : Perm (W C) :=
  colouredFaceTurn C.faceColour (face (well := well)) C.colourAtFace false

abbrev blackFaceTurn : Perm (B C) :=
  colouredFaceTurn C.faceColour (face (well := well)) C.colourAtFace true

def blackCorner (d : B C) (i : Fin 4) : CheckerboardChartDart C :=
  ![checkerboardChartVertexDart C d.val,checkerboardChartDualDart C d,
    checkerboardChartFaceDart C ((blackFaceTurn C).symm d),
    checkerboardChartPrimalDart C (code.pairing ((blackFaceTurn C).symm d).val)] i

def indexChartDart :
    CheckerboardChartDart C → (W C × Bool) ⊕ (Fin 4 × B C)
  | ⟨(.inl d,true),_⟩ =>
      if black : C.faceColour d = true then .inr (0,⟨d,black⟩)
      else .inl (⟨d,Bool.eq_false_of_not_eq_true black⟩,false)
  | ⟨(.inl d,false),_⟩ =>
      if black : C.faceColour (code.pairing d) = true then
        .inr (3,blackFaceTurn C ⟨code.pairing d,black⟩)
      else .inl (⟨code.pairing d,Bool.eq_false_of_not_eq_true black⟩,true)
  | ⟨(.inr d,true),kept⟩ => .inr (1,⟨d,kept⟩)
  | ⟨(.inr d,false),kept⟩ => .inr (2,blackFaceTurn C ⟨d,kept⟩)

def chartDartAt :
    (W C × Bool) ⊕ (Fin 4 × B C) → CheckerboardChartDart C
  | .inl (d,false) => checkerboardChartVertexDart C d.val
  | .inl (d,true) => checkerboardChartPrimalDart C (code.pairing d.val)
  | .inr (i,d) => blackCorner C d i

/-- The two white half-steps and four black quarter-steps cover
every retained flag exactly once. The original dart appears in
the label of every step. -/
def checkerboardChartDartEquiv :
    ((W C × Bool) ⊕ (Fin 4 × B C)) ≃ CheckerboardChartDart C where
  toFun := chartDartAt C
  invFun := indexChartDart C
  left_inv := by
    rintro (⟨d,b⟩ | ⟨i,d⟩)
    · cases b <;> simp [chartDartAt,indexChartDart,d.property,well.2.1 d.val]
    · fin_cases i
      · simp [chartDartAt,blackCorner,indexChartDart,d.property]
      · rfl
      · simp [chartDartAt,blackCorner,indexChartDart]
      · let previous := (blackFaceTurn C).symm d
        change (if black : C.faceColour (code.pairing (code.pairing previous.val)) = true then
          Sum.inr (3,blackFaceTurn C ⟨code.pairing (code.pairing previous.val),black⟩)
          else Sum.inl ((⟨code.pairing (code.pairing previous.val),Bool.eq_false_of_not_eq_true black⟩ : W C),true)) =
          Sum.inr (3,d)
        have black : C.faceColour (code.pairing (code.pairing previous.val)) = true := by
          rw [well.2.1]
          exact previous.property
        rw [dite_eq_left black]
        have reads : (⟨code.pairing (code.pairing previous.val),black⟩ : B C) = previous :=
          Subtype.ext (well.2.1 _)
        rw [reads,(blackFaceTurn C).apply_symm_apply]
  right_inv := by
    rintro ⟨⟨d,b⟩,kept⟩
    apply Subtype.ext
    rcases d with d | d <;> cases b
    · change (chartDartAt C (indexChartDart C (checkerboardChartPrimalDart C d))).val =
        checkerboardTrackPrimalDart d
      by_cases black : C.faceColour (code.pairing d) = true
      · simp [indexChartDart,chartDartAt,blackCorner,black,well.2.1 d]
      · simp [indexChartDart,chartDartAt,black,well.2.1 d]
    · change (chartDartAt C (indexChartDart C (checkerboardChartVertexDart C d))).val =
        checkerboardTrackVertexDart d
      by_cases black : C.faceColour d = true <;> simp [indexChartDart,chartDartAt,blackCorner,black]
    · change (chartDartAt C (indexChartDart C (checkerboardChartFaceDart C ⟨d,kept⟩))).val =
        checkerboardTrackFaceDart d
      simp [indexChartDart,chartDartAt,blackCorner]
    · rfl

/-- Double each white turn with a midpoint between consecutive
original vertex-side flags. -/
def checkerboardWhiteHalfTurn : Perm (W C × Bool) where
  toFun
    | (d,false) => (d,true)
    | (d,true) => (checkerboardWhiteFaceTurn C d,false)
  invFun
    | (d,false) => ((checkerboardWhiteFaceTurn C).symm d,true)
    | (d,true) => (d,false)
  left_inv := by
    rintro ⟨d,b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨d,b⟩
    cases b <;> simp

/-- The cyclic turn of the four corners of each black corner block. -/
abbrev checkerboardBlackCornerTurn : Perm (Fin 4 × B C) :=
  prodIdentity (β := B C) (finRotate 4)

/-- The chart dart equivalence intertwines the half and corner turns with the chart face turn. -/
theorem checkerboardChartDartEquiv_turn (a : (W C × Bool) ⊕ (Fin 4 × B C)) :
    checkerboardChartDartEquiv C
        ((Equiv.Perm.sumCongr (checkerboardWhiteHalfTurn C) (checkerboardBlackCornerTurn C)) a) =
      checkerboardChartFaceTurn C (checkerboardChartDartEquiv C a) := by
  rcases a with ⟨d,b⟩ | ⟨i,d⟩
  · cases b
    · exact (checkerboardChartFaceTurn_vertex_white C d).symm
    · exact (checkerboardChartFaceTurn_primal C (code.pairing d.val)).symm
  · fin_cases i
    · exact (checkerboardChartFaceTurn_vertex_black C d).symm
    · exact (checkerboardChartFaceTurn_dual C d).symm
    · exact (checkerboardChartFaceTurn_centre C ((blackFaceTurn C).symm d)).symm
    · exact ((checkerboardChartFaceTurn_primal C (code.pairing ((blackFaceTurn C).symm d).val)).trans
        (congrArg (fun x => checkerboardChartVertexDart C x)
          ((face (well := well)).apply_symm_apply d.val))).symm

end SymPlGH.Source.MapCode
