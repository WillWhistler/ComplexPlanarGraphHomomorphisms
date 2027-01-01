module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFiniteDiagonalInterpolation
public import SymPlGH.Bridge.Palette.PaletteLabelTableAppend
public import SymPlGH.Bridge.Palette.PaletteLabelTableProgram

/-!
# Degree-three cover queries with only the needed recognizers

The cover palette contains EQ₃ and the appended diagonal signatures.
Its fixed label table places these at their exact positions in the
interpolation palette while retaining every ordered occurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable section

variable (P : Presentation 2) (a b : P.K)

abbrev BooleanCSPCaiFuGWThreeCoverRecognizerPalette.base := guoWilliamsGeneratorPresentation P a b
open BooleanCSPCaiFuGWThreeCoverRecognizerPalette

/-- The initial physical recognizers for a degree-three cover instance. -/
def guoWilliamsThreeCoverRecognizerPresentation (rows : List (P.K × P.K)) : Presentation 2 :=
  P.withPalette ⟨caiFuCopySignature 3 ::
    rows.map (fun row => guoWilliamsMarkedDiagonalSignature row.1 row.2), (base P a b).palette.right⟩

/-- Its left names in the interpolation palette are EQ₃ and the
fixed appended diagonal labels. -/
def GuoWilliamsThreeStageLeftLabel (label : ℕ) : Prop :=
  label = 3 ∨ (base P a b).palette.left.length ≤ label

/-- The degree-three cover recognizer palette contains the ternary equality. -/
theorem guoWilliamsThreeCoverRecognizer_eqThree (rows : List (P.K × P.K)) :
    (guoWilliamsThreeCoverRecognizerPresentation P a b rows).palette.left.get
      ⟨0, Nat.zero_lt_succ _⟩ = caiFuCopySignature 3 := rfl

/-- The degree-three cover recognizer palette contains the generator. -/
theorem guoWilliamsThreeCoverRecognizer_generator (rows : List (P.K × P.K)) :
    caiFuBinaryCoreSignature (fun p : Fin 2 → Fin 2 => guoWilliamsGenerator a b (p 0) (p 1)) ∈
      (guoWilliamsThreeCoverRecognizerPresentation P a b rows).palette.right := by
  change caiFuBinaryCoreSignature _ ∈ [_]
  exact List.mem_singleton.mpr rfl

/-- The degree-three cover recognizer palette contains the diagonal of each listed pair. -/
theorem guoWilliamsThreeCoverRecognizer_diagonal (rows : List (P.K × P.K)) (u v : P.K)
    (listed : (u, v) ∈ rows) :
    caiFuBinaryCoreSignature (fun p : Fin 2 → Fin 2 => guoWilliamsDiagonal u v (p 0) (p 1)) ∈
      (guoWilliamsThreeCoverRecognizerPresentation P a b rows).palette.left := by
  have table : guoWilliamsMarkedDiagonalSignature u v =
      caiFuBinaryCoreSignature (fun p : Fin 2 → Fin 2 => guoWilliamsDiagonal u v (p 0) (p 1)) := by
    apply congrArg (fun f => (⟨2, f⟩ : Statement.Signature P.K 2))
    funext bits
    exact guoWilliamsMarkedDiagonalSignature_table u v bits
  rw [← table]
  exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨(u, v), listed, rfl⟩))

def BooleanCSPCaiFuGWThreeCoverRecognizerPalette.coverLeftImages (rows : List (P.K × P.K)) : List ℕ :=
  3 :: List.ofFn fun i : Fin rows.length => (base P a b).palette.left.length + i.val

theorem BooleanCSPCaiFuGWThreeCoverRecognizerPalette.coverLeftImage_succ (rows : List (P.K × P.K)) (i : Fin rows.length) :
    numericImage (coverLeftImages P a b rows) i.succ.val =
      (base P a b).palette.left.length + i.val :=
  numericImage_suffixTable _ _ i

/-- The label table of the recognizer palette for the degree-three cover. -/
def guoWilliamsThreeCoverRecognizerLabelTable (rows : List (P.K × P.K)) :
    PaletteLabelTable (guoWilliamsThreeCoverRecognizerPresentation P a b rows).palette
      (guoWilliamsDiagonalExtension P a b rows).palette where
  leftImages := coverLeftImages P a b rows
  rightImages := [0]
  leftCorrect := by
    let choices := rows.map fun row => guoWilliamsMarkedDiagonalSignature row.1 row.2
    let original : List (Statement.Signature P.K 2) := (base P a b).palette.left
    have length : original.length = 6 := by
      simp [original, base, guoWilliamsGeneratorPresentation, guoWilliamsF2Palette, caiFuBoundedCopyPalette]
    intro i
    change Fin (choices.length + 1) at i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ∃ h : 3 < (original ++ choices).length,
        (original ++ choices).get ⟨3, h⟩ = caiFuCopySignature 3
      have inside : 3 < original.length := by omega
      refine ⟨by simp only [List.length_append, length]; omega, ?_⟩
      simp only [List.get_eq_getElem, List.getElem_append_left inside]
      simp [original, base, guoWilliamsGeneratorPresentation, guoWilliamsF2Palette,
        caiFuBoundedCopyPalette, List.getElem_map, List.getElem_range]
    · let jRows := Fin.cast (by simp [choices] : choices.length = rows.length) j
      have image : numericImage (coverLeftImages P a b rows) j.succ.val = original.length + j.val :=
        coverLeftImage_succ P a b rows jRows
      rw [image]
      change ∃ h : original.length + j.val < (original ++ choices).length,
        (original ++ choices).get ⟨original.length + j.val, h⟩ =
          (caiFuCopySignature 3 :: choices).get j.succ
      have atLeast : original.length ≤ original.length + j.val := by omega
      refine ⟨by simp [j.isLt], ?_⟩
      simp only [List.get_eq_getElem, List.getElem_append_right atLeast, Nat.add_sub_cancel_left,
        Fin.val_succ, List.getElem_cons_succ]
  rightCorrect := by
    intro i
    change Fin 1 at i
    have same : i = 0 := Fin.eq_zero _
    subst i
    refine ⟨?_, rfl⟩
    change 0 < (base P a b).palette.right.length
    simp [base, guoWilliamsGeneratorPresentation, guoWilliamsF2Palette, caiFuBoundedCopyPalette]

/-- The fixed recognizer inclusion is a standard-TM2 one-query
reduction with identity recovery in the original field. -/
def guoWilliamsThreeCoverRecognizerFiniteQuery (rows : List (P.K × P.K)) :
    let small := guoWilliamsThreeCoverRecognizerPresentation P a b rows
    let stage := guoWilliamsDiagonalExtension P a b rows
    StructuredFiniteQuery (planeInputBitEncoding small) (planeInputBitEncoding stage)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget small) (planarHolantTarget stage) := by
  let small := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  let stage := guoWilliamsDiagonalExtension P a b rows
  let labels := guoWilliamsThreeCoverRecognizerLabelTable P a b rows
  exact ({
    transformProgram := paletteLabelOfficialProgram small stage.palette labels
    recoverProgram := projectSecond (planeInputBitEncoding small) (valueBitEncoding P)
    correct := fun input => by
      change holant stage.palette ((paletteLabelOfficialProgram small stage.palette labels).run input).val =
        holant small.palette input.val
      exact (congrArg (fun output : PlaneInput (small.withPalette stage.palette) =>
        holant stage.palette output.val)
        (paletteLabelOfficialProgram_run small stage.palette labels input)).trans
        (labels.mapPlaneInput_value small stage.palette input)
  } : ProgramRecovery (planeInputBitEncoding small) (planeInputBitEncoding stage)
    (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget small) (planarHolantTarget stage)
  ).toStructuredFiniteQuery 0

/-- Every translated left row has its prescribed EQ₃ or diagonal name. -/
theorem guoWilliamsThreeCoverRecognizerFiniteQuery_leftLabels (rows : List (P.K × P.K))
    (input : PlaneInput (guoWilliamsThreeCoverRecognizerPresentation P a b rows))
    (output : PlaneInput (guoWilliamsDiagonalExtension P a b rows))
    (member : output ∈ (guoWilliamsThreeCoverRecognizerFiniteQuery P a b rows).queries input) :
    ∀ row ∈ output.val.left, GuoWilliamsThreeStageLeftLabel P a b row.label := by
  let small := guoWilliamsThreeCoverRecognizerPresentation P a b rows
  let stage := guoWilliamsDiagonalExtension P a b rows
  let labels := guoWilliamsThreeCoverRecognizerLabelTable P a b rows
  change output ∈ [(paletteLabelOfficialProgram small stage.palette labels).run input] at member
  have same : output = labels.mapPlaneInput small stage.palette input := (List.mem_singleton.mp member).trans
    (paletteLabelOfficialProgram_run small stage.palette labels input)
  subst output
  intro row occurs
  change row ∈ input.val.left.map (fun old => old.mapLabel
    (numericImage (coverLeftImages P a b rows))) at occurs
  obtain ⟨old, oldAppears, rfl⟩ := List.mem_map.mp occurs
  obtain ⟨bounded, _⟩ := input.property.1.1 old oldAppears
  have valid : old.label < rows.length + 1 := by
    simpa [guoWilliamsThreeCoverRecognizerPresentation, Presentation.withPalette] using bounded
  change GuoWilliamsThreeStageLeftLabel P a b (numericImage (coverLeftImages P a b rows) old.label)
  unfold GuoWilliamsThreeStageLeftLabel
  by_cases zero : old.label = 0
  · exact Or.inl (by simp [coverLeftImages, numericImage, zero])
  · apply Or.inr
    let j : Fin rows.length := ⟨old.label - 1, by omega⟩
    have index : j.succ.val = old.label := by
      change old.label - 1 + 1 = old.label
      omega
    rw [← index, coverLeftImage_succ]
    omega

end

end SymPlGH.Bridge
