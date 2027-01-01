module

public import SymPlGH.Paper.Section44WithinBoundsTest
public import SymPlGH.Paper.Section44WithinBoundsNormComp
public import SymPlGH.Paper.Section44ShapesPrintedCompleteWithin

/-!
# Theorem 44.4: the finite list of the valid shapes within the bounds

Theorem 44.4 (shapes): "There is a finite list of shapes of certificates of the present case, computed from a code
of a bipartite twinned Hadamard matrix with candidate data whose weighted Hadamard matrix has a nonzero weight at an
odd degree, such that, if the matrix has finite type, some valid shape of the list has, completed, a true sentence.
The list consists of the valid shapes within the bounds of rows 13 to 26 of Table 45.bounds, in the sense of
Section 41.4, *Within the bounds*."

* `printedList c w`: the valid shapes within the bounds, for the code `c` and the candidate data `w`.
* `theorem_44_4_exists`: the list is computable, it consists of the valid shapes within the bounds, and at finite type
  some shape of the list has, completed, a true sentence.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### The list -/

open SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.Decision.RealTest

/-- The code type of a shape with its grading part. -/
abbrev sgT : SymPlGH.Algorithm.Language.Ty := .prod Prog.shapeT gPartT

/-- **The list of Theorem 44.4**: the valid shapes within the bounds, among the shapes of norm at most the bound
`withinBnd`, for the code `c` and the candidate data `w`. -/
def printedList (c : SheetCode) (w : PrimCert) : List (Shape × GPart) :=
  (tyEnum sgT (withinBnd c w)).filter fun y =>
    oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) && printedWithinB c (y.1, y.2, w)

theorem mem_printedList (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) :
    (s, g) ∈ printedList c w ↔ oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true ∧ PrintedWithin c (s, g, w) := by
  unfold printedList
  rw [List.mem_filter, Bool.and_eq_true, printedWithinB_iff]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_tyEnum sgT (s, g) _ (norm_le_withinBnd h.1 h.2.1 h.2.2.1), h⟩


theorem sgT_primcodable :
    sgT.primcodable = (inferInstance : Primcodable (Shape × GPart)) := by
  simp only [sgT, SymPlGH.Algorithm.Language.Ty.primcodable]

theorem valid_fill_computable :
    Computable₂ fun (c : SheetCode) (x : Shape × GPart × PrimCert) => oddSpecP.valid c (oddSpecP.fill x) := by
  have h1 := oddSpecP.valid_computable
  have h2 := oddSpecP.fill_computable
  have h : @Computable (SheetCode × (Shape × GPart × PrimCert)) Bool
      (@Primcodable.prod _ _ _ gCertT.primcodable) _ fun p => oddSpecP.valid p.1 (oddSpecP.fill p.2) :=
    h1.comp Computable.fst (h2.comp Computable.snd)
  rw [gCertT_primcodable] at h
  exact h

theorem printedList_computable_of (hB : Computable₂ withinBnd) : Computable₂ printedList := by
  have hE : Computable fun p : SheetCode × PrimCert => tyEnum sgT (withinBnd p.1 p.2) := by
    exact (tyEnum_computable sgT).comp hB
  have hq : Computable₂ fun (p : SheetCode × PrimCert) (y : Shape × GPart) =>
      oddSpecP.valid p.1 (oddSpecP.fill (y.1, y.2, p.2)) && printedWithinB p.1 (y.1, y.2, p.2) :=
    (Primrec.and.to_comp.comp (valid_fill_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp Computable.snd) (Computable.pair (Computable.snd.comp Computable.snd)
        (Computable.snd.comp Computable.fst))))
      ((printedWithinB_computable_of matsN0_computable slotSizeB_computable).comp
        (Computable.fst.comp Computable.fst) (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.pair (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst))))).to₂
  show Computable fun p : SheetCode × PrimCert => printedList p.1 p.2
  refine (comp_flatMap hE (Computable.cond hq (Computable.list_cons.comp Computable.snd (Computable.const []))
    (Computable.const [])).to₂).of_eq fun p => ?_
  unfold printedList
  induction tyEnum sgT (withinBnd p.1 p.2) with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases hc : (oddSpecP.valid p.1 (oddSpecP.fill (y.1, y.2, p.2)) && printedWithinB p.1 (y.1, y.2, p.2)) = true
    · simp only [hc, cond_true, if_true, List.singleton_append]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, cond_false, Bool.false_eq_true, if_false, List.nil_append]

/-- **Theorem 44.4 (shapes), at some candidate data**: the list of the valid shapes within the bounds of rows 13
to 26 of Table 45.bounds (Section 41.4, *Within the bounds*) is a finite list computed from the code and the
candidate data, and at a code of the sorted odd branch denoting a sheet of finite type some valid shape of the
list, for some candidate data passing the check of Lemma 45.1, has, completed, a true sentence. -/
theorem theorem_44_4_exists :
    Computable₂ printedList ∧
    (∀ c w s g, (s, g) ∈ printedList c w ↔
      oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true ∧ PrintedWithin c (s, g, w)) ∧
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .sortedOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L → ∃ (w : PrimCert), ∃ y ∈ printedList c w,
        (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) := by
  refine ⟨printedList_computable_of withinBnd_computable, mem_printedList, fun c S L hb hd hS hf hL => ?_⟩
  obtain ⟨x, hW, hv, hs⟩ := theorem44ShapesPrinted_complete_within c S L hb hd hS hf hL
  exact ⟨x.2.2, (x.1, x.2.1), (mem_printedList c x.2.2 x.1 x.2.1).2 ⟨hv, hW⟩, hs⟩

end SymPlGH.Paper.PrintedRows
