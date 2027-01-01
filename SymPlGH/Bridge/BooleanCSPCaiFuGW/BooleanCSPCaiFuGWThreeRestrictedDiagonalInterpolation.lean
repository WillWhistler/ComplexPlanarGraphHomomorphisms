module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWThreeCoverRecognizerPalette

/-!
# Preserve EQ₃ through paid diagonal elimination

The ordinary diagonal query carries the partition value. This wrapper also
records that each printed target keeps any host left-label condition which
admits the physical EQ₃ rows used by the inserted gadgets.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

/-- A one-diagonal paid query with physical EQ₃ label provenance. -/
structure GuoWilliamsDegreeThreeDiagonalInterpolation where
  query : GuoWilliamsPaidDiagonalInterpolationFamily P a b
  leftLabels : ∀ (accept : ℕ → Prop), accept 3 →
    ∀ (left : List (Statement.Signature P.K 2)) (u v : P.K),
      let target := (guoWilliamsGeneratorPresentation P a b).extend left []
      let source := guoWilliamsMarkedDiagonalPresentation target u v
      ∀ (input : PlaneInput source),
        (∀ row ∈ input.val.left, accept row.label) →
        ∀ output ∈ (query left u v).queries input,
          ∀ row ∈ output.val.left, accept row.label

abbrev BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation.base := guoWilliamsGeneratorPresentation P a b
open BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation

abbrev BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation.queryType (palette : Palette P.K 2) :=
  let Q := P.withPalette palette
  let B := base P a b
  StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding B)
    (valueBitEncoding B) (valueBitEncoding B) (planarHolantTarget Q) (planarHolantTarget B)

abbrev BooleanCSPCaiFuGWThreeRestrictedDiagonalInterpolation.queryTypeWithLeftLabels (accept : ℕ → Prop) (palette : Palette P.K 2) :=
  { reduction : queryType P a b palette //
    ∀ input, (∀ row ∈ input.val.left, accept row.label) →
      ∀ output ∈ reduction.queries input, ∀ row ∈ output.val.left, accept row.label }

/-- Eliminate every appended diagonal while retaining EQ₃ and the
previously admitted host labels in each literal planar oracle query. -/
def guoWilliamsDegreeThreeFiniteDiagonalInterpolation
    (hInterp : GuoWilliamsDegreeThreeDiagonalInterpolation P a b)
    (accept : ℕ → Prop) (eqThree : accept 3) (rows : List (P.K × P.K)) :
    queryTypeWithLeftLabels P a b accept (guoWilliamsDiagonalExtension P a b rows).palette := by
  let B := base P a b
  induction rows using List.reverseRecOn with
  | nil =>
    have same : (guoWilliamsDiagonalExtension P a b []).palette = B.palette := by
      simp [guoWilliamsDiagonalExtension, B, Presentation.extend, Palette.extend]
    rw [same]
    let identity : ProgramRecovery (planeInputBitEncoding B) (planeInputBitEncoding B)
      (valueBitEncoding B) (valueBitEncoding B) (planarHolantTarget B) (planarHolantTarget B) := {
      transformProgram := Program.identity (planeInputBitEncoding B)
      recoverProgram := projectSecond (planeInputBitEncoding B) (valueBitEncoding B)
      correct := fun _ => rfl }
    refine ⟨identity.toStructuredFiniteQuery 0, ?_⟩
    intro input host output member
    change output ∈ [input] at member
    exact List.mem_singleton.mp member ▸ host
  | append_singleton previous row ih =>
    let earlier := previous.map fun d => guoWilliamsMarkedDiagonalSignature d.1 d.2
    let stage := guoWilliamsMarkedDiagonalPresentation (guoWilliamsDiagonalExtension P a b previous)
      row.1 row.2
    have same : (guoWilliamsDiagonalExtension P a b (previous ++ [row])).palette =
        stage.palette := by
      simp [stage, guoWilliamsDiagonalExtension, guoWilliamsMarkedDiagonalPresentation,
        Presentation.extend, Palette.extend, List.append_assoc]
    rw [same]
    let last := hInterp.query earlier row.1 row.2
    refine ⟨ih.val.comp last, ?_⟩
    intro input host output member
    change output ∈ (last.queries input).flatMap ih.val.queries at member
    obtain ⟨middle, printed, final⟩ := List.mem_flatMap.mp member
    exact ih.property middle (hInterp.leftLabels accept eqThree earlier row.1 row.2 input host middle printed)
      output final

end

end SymPlGH.Bridge
