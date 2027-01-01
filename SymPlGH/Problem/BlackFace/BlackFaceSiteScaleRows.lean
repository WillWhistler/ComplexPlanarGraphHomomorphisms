module

public import SymPlGH.Problem.BlackFace.BlackFacePublicSeed
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Pair each printed site row with its original public marks

The framed mark rows give the exact split between the two shores.
The site row at that address retains every original arm and leaf,
and the mark word retains its literal entries and repetitions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_blackFaceSiteScaleRows := natBitEncoding
/-- The bit encoding of lists encoded by `N`. -/
abbrev checkerboardMarkWordBits := listBitEncoding N_blackFaceSiteScaleRows
abbrev M_blackFaceSiteScaleRows := checkerboardMarkWordBits
abbrev Marks_blackFaceSiteScaleRows := listBitEncoding M_blackFaceSiteScaleRows
/-- The bit encoding of lists encoded by `exteriorSiteFlagBits`. -/
abbrev checkerboardSiteRowBits := listBitEncoding exteriorSiteFlagBits
abbrev BlackFaceSiteScaleRows.S := checkerboardSiteRowBits
open BlackFaceSiteScaleRows
abbrev BlackFaceSiteScaleRows.Sites := listBitEncoding S

/-- The physical site row and the original mark word at one address. -/
abbrev CheckerboardSiteControl := List ExteriorSiteFlag × List ℕ
/-- The bit encoding of `CheckerboardSiteControl`, as pairs of `S` and `M`. -/
abbrev checkerboardSiteControlBits : BitEncoding CheckerboardSiteControl := prodBitEncoding S M_blackFaceSiteScaleRows
abbrev C_blackFaceSiteScaleRows := listBitEncoding checkerboardSiteControlBits

def siteControls : Program (List (List ExteriorSiteFlag) × (MarkRows × MarkRows))
    (List CheckerboardSiteControl × List CheckerboardSiteControl)
    (prodBitEncoding Sites (prodBitEncoding Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows)) (prodBitEncoding C_blackFaceSiteScaleRows C_blackFaceSiteScaleRows) := by
  let marks := projectSecond Sites (prodBitEncoding Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows)
  let leftMarks := (projectFirst Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows).comp marks
  let rightMarks := (projectSecond Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows).comp marks
  let split := (splitAtFramedList S).comp
    (((lengthFramedList M_blackFaceSiteScaleRows).comp leftMarks).fanout (projectFirst Sites (prodBitEncoding Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows)))
  let left := (projectFirst Sites Sites).comp split
  let right := (projectSecond Sites Sites).comp split
  let zip := zipFramedListsWithDefault S M_blackFaceSiteScaleRows []
  exact (zip.comp (left.fanout leftMarks)).fanout (zip.comp (right.fanout rightMarks))

private theorem zip_of_functions {n : ℕ} (f : Fin n → List ExteriorSiteFlag) (g : Fin n → List ℕ) :
    (zipFramedListsWithDefault S M_blackFaceSiteScaleRows []).run (List.ofFn f,List.ofFn g) = List.ofFn (fun v => (f v,g v)) := by
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq S M_blackFaceSiteScaleRows [] _ _ (by simp)]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.zip_cons_cons]
    exact congrArg ((f 0,g 0) :: ·) (ih (f ∘ Fin.succ) (g ∘ Fin.succ))

private theorem siteControls_ofFn {l r : ℕ} (a : Fin l → List ExteriorSiteFlag) (b : Fin r → List ExteriorSiteFlag)
    (u : Fin l → List ℕ) (v : Fin r → List ℕ) :
    siteControls.run ((List.ofFn a ++ List.ofFn b),(List.ofFn u,List.ofFn v)) =
      (List.ofFn (fun k => (a k,u k)),List.ofFn (fun k => (b k,v k))) := by
  simp only [siteControls,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,lengthFramedList_run,
    splitAtFramedList_run]
  have same : (List.ofFn u).length = (List.ofFn a).length := by simp
  rw [same,List.take_left,List.drop_left]
  exact Prod.ext (zip_of_functions a u) (zip_of_functions b v)

private theorem writtenSiteRows_inShoreOrder {l r : ℕ} {P : Presentation l r} (source : FieldedInput P) :
    (fieldedExteriorSiteRowsProgram P).run source =
      List.ofFn (fun v : Fin source.graph.val.leftVertices => checkerboardPrintedSiteRow source.graph (.inl v)) ++
      List.ofFn (fun v : Fin source.graph.val.rightVertices => checkerboardPrintedSiteRow source.graph (.inr v)) := by
  let input := source.graph
  let map := publicBlockFaceMap input
  let data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables map)
  let rows (k : Fin input.toOrdinaryInput.val.vertices) :=
    (publicSiteDartRow input.toOrdinaryInput k).flatMap (fun d => checkerboardExteriorSiteFlagsAt data d.val)
  let left (v : Fin input.val.leftVertices) := checkerboardPrintedSiteRow input (.inl v)
  let right (v : Fin input.val.rightVertices) := checkerboardPrintedSiteRow input (.inr v)
  have written : (fieldedExteriorSiteRowsProgram P).run source = List.ofFn rows :=
    (fieldedExteriorSiteRowsProgram_exact P source).trans (publicExteriorSiteRowsProgram_exact input.toOrdinaryInput)
  have name (v : PublicExteriorSite input) : checkerboardPrintedSiteRow input v = rows (finSumFinEquiv v) :=
    checkerboardPrintedSiteRow_exact input v
  change _ = List.ofFn left ++ List.ofFn right
  rw [written,← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro v
    rw [Fin.append_left]
    exact (name (.inl v)).symm
  · intro v
    rw [Fin.append_right]
    exact (name (.inr v)).symm

/-- The exact two shore control rows paid by the marked input. -/
def fieldedCheckerboardSiteControls {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P) (List CheckerboardSiteControl × List CheckerboardSiteControl)
      (fieldedInputBits P) (prodBitEncoding C_blackFaceSiteScaleRows C_blackFaceSiteScaleRows) :=
  let marks := (projectSecond publicInputBits (prodBitEncoding Marks_blackFaceSiteScaleRows Marks_blackFaceSiteScaleRows)).comp (fieldedCanonicalRecordProgram P)
  siteControls.comp ((fieldedExteriorSiteRowsProgram P).fanout marks)

/-- The site controls program lists, for each left and then each right vertex, its printed site row
    and its marks. -/
theorem fieldedCheckerboardSiteControls_exact {l r : ℕ} {P : Presentation l r} (source : FieldedInput P) :
    (fieldedCheckerboardSiteControls P).run source =
      (List.ofFn (fun v => (checkerboardPrintedSiteRow source.graph (.inl v),(source.leftMarks v).map Fin.val)),
        List.ofFn (fun v => (checkerboardPrintedSiteRow source.graph (.inr v),(source.rightMarks v).map Fin.val))) := by
  change siteControls.run ((fieldedExteriorSiteRowsProgram P).run source,((fieldedCanonicalRecordProgram P).run source).2) = _
  rw [fieldedCanonicalRecordProgram_run,writtenSiteRows_inShoreOrder]
  exact siteControls_ofFn _ _ _ _

end SymPlGH.Record
