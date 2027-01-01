module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularThreeDiagonalInterpolation
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Eliminate a fixed list of diagonal recognizers

The arbitrary-extra-left-row interpolation resource composes in
reverse append order. Stage presentations retain every earlier
label and the original exact field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWFiniteDiagonalInterpolation.base := guoWilliamsGeneratorPresentation P a b
open BooleanCSPCaiFuGWFiniteDiagonalInterpolation

/-- The same generator and equality rows with the listed left
diagonals appended in the listed order. -/
def guoWilliamsDiagonalExtension (rows : List (P.K × P.K)) : Presentation 2 :=
  (base P a b).extend (rows.map fun row => guoWilliamsMarkedDiagonalSignature row.1 row.2) []

abbrev BooleanCSPCaiFuGWFiniteDiagonalInterpolation.queryType (palette : Palette P.K 2) :=
  let Q := P.withPalette palette
  let B := base P a b
  StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding B)
    (valueBitEncoding B) (valueBitEncoding B) (planarHolantTarget Q) (planarHolantTarget B)

/-- Any fixed finite collection of diagonal-extended planar queries
reduces to the original palette. -/
def guoWilliamsFiniteDiagonalInterpolation
    (hInterp : GuoWilliamsPaidDiagonalInterpolationFamily P a b) (rows : List (P.K × P.K)) :
    let Q := guoWilliamsDiagonalExtension P a b rows
    let B := base P a b
    StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding B)
      (valueBitEncoding B) (valueBitEncoding B) (planarHolantTarget Q) (planarHolantTarget B) := by
  let B := base P a b
  change queryType P a b (guoWilliamsDiagonalExtension P a b rows).palette
  induction rows using List.reverseRecOn with
  | nil =>
    have same : (guoWilliamsDiagonalExtension P a b []).palette = B.palette := by
      simp [guoWilliamsDiagonalExtension, B, Presentation.extend, Palette.extend]
    rw [same]
    exact ({
      transformProgram := Program.identity (planeInputBitEncoding B)
      recoverProgram := projectSecond (planeInputBitEncoding B) (valueBitEncoding B)
      correct := fun _ => rfl
    } : ProgramRecovery (planeInputBitEncoding B) (planeInputBitEncoding B)
      (valueBitEncoding B) (valueBitEncoding B)
      (planarHolantTarget B) (planarHolantTarget B)).toStructuredFiniteQuery 0
  | append_singleton previous row ih =>
    let earlier := previous.map fun d => guoWilliamsMarkedDiagonalSignature d.1 d.2
    let stage := guoWilliamsMarkedDiagonalPresentation (guoWilliamsDiagonalExtension P a b previous)
      row.1 row.2
    have same : (guoWilliamsDiagonalExtension P a b (previous ++ [row])).palette =
        stage.palette := by
      simp [stage, guoWilliamsDiagonalExtension, guoWilliamsMarkedDiagonalPresentation,
        Presentation.extend, Palette.extend, List.append_assoc]
    rw [same]
    exact ih.comp (hInterp earlier row.1 row.2)

abbrev BooleanCSPCaiFuGWFiniteDiagonalInterpolation.queryTypeWithLeftLabels (accept : ℕ → Prop) (palette : Palette P.K 2) :=
  { reduction : queryType P a b palette //
    ∀ input, (∀ row ∈ input.val.left, accept row.label) →
      ∀ output ∈ reduction.queries input, ∀ row ∈ output.val.left, accept row.label }

/-- Eliminate a fixed diagonal list while preserving the host's
accepted equality labels in every printed query. -/
def guoWilliamsDegreeFourFiniteDiagonalInterpolation
    (hInterp : GuoWilliamsDegreeFourDiagonalInterpolation P a b)
    (accept : ℕ → Prop) (eqFour : accept 4) (rows : List (P.K × P.K)) :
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
    exact ih.property middle (hInterp.leftLabels accept eqFour earlier row.1 row.2 input host middle printed)
      output final

end

end SymPlGH.Bridge
