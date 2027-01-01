module

public import SymPlGH.Paper.Section44WithinBoundsList
public import SymPlGH.Paper.Section44AnyPeriodCertDims
public import SymPlGH.Paper.Section44AnyPeriodExtendBelow
public import SymPlGH.Paper.Section44AnyPeriodExtendBelowIds
public import SymPlGH.Paper.Section44AnyPeriodExtendVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsMatsComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsNorm
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsNormComp
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsTest
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1B
public import SymPlGH.Paper.Section44AnyPeriodWithinBoundsVB1Comp
public import SymPlGH.Paper.Section44AnyPeriodWithinVB1Conv
public import SymPlGH.Paper.Section44AnyPeriodWithinVB1Witness

/-!
# The list of Theorem 44.4 at candidate data of any period

The bounds of Table 45.bounds and of rules (VB1) to (VB5) of Section 41.4 for the sorted odd branch are computed from the order `n` and the period `2^t` of the weighted Hadamard matrix of the candidate data (Section 44.1). Here they are formed at the index `t` of the candidate data themselves: the integers `candIntsAny c w` have the tag period `2^(t+1)` of the candidate `w`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### The list -/

open SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.Decision.RealTest

/-- **The list of Theorem 44.4**: the valid shapes within the bounds, among the shapes of norm at most the bound
`withinBndAny`, for the code `c` and the candidate data `w`. -/
def printedListAny (c : SheetCode) (w : PrimCert) : List (Shape × GPart) :=
  (tyEnum sgT (withinBndAny c w)).filter fun y =>
    oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) && printedWithinBAny c (y.1, y.2, w)

theorem mem_printedListAny (c : SheetCode) (w : PrimCert) (s : Shape) (g : GPart) :
    (s, g) ∈ printedListAny c w ↔ oddSpecP.valid c (oddSpecP.fill (s, g, w)) = true ∧ PrintedWithinAny c (s, g, w) := by
  unfold printedListAny
  rw [List.mem_filter, Bool.and_eq_true, printedWithinB_iffAny]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_tyEnum sgT (s, g) _ (norm_le_withinBndAny h.1 h.2.1 h.2.2.1), h⟩

theorem printedList_computable_ofAny (hB : Computable₂ withinBndAny) : Computable₂ printedListAny := by
  have hE : Computable fun p : SheetCode × PrimCert => tyEnum sgT (withinBndAny p.1 p.2) := by
    exact (tyEnum_computable sgT).comp hB
  have hq : Computable₂ fun (p : SheetCode × PrimCert) (y : Shape × GPart) =>
      oddSpecP.valid p.1 (oddSpecP.fill (y.1, y.2, p.2)) && printedWithinBAny p.1 (y.1, y.2, p.2) :=
    (Primrec.and.to_comp.comp (valid_fill_computable.comp (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp Computable.snd) (Computable.pair (Computable.snd.comp Computable.snd)
        (Computable.snd.comp Computable.fst))))
      ((printedWithinB_computable_ofAny matsN0_computableAny slotSizeB_computableAny).comp
        (Computable.fst.comp Computable.fst) (Computable.pair (Computable.fst.comp Computable.snd)
          (Computable.pair (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst))))).to₂
  show Computable fun p : SheetCode × PrimCert => printedListAny p.1 p.2
  refine (comp_flatMap hE (Computable.cond hq (Computable.list_cons.comp Computable.snd (Computable.const []))
    (Computable.const [])).to₂).of_eq fun p => ?_
  unfold printedListAny
  induction tyEnum sgT (withinBndAny p.1 p.2) with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases hc : (oddSpecP.valid p.1 (oddSpecP.fill (y.1, y.2, p.2)) && printedWithinBAny p.1 (y.1, y.2, p.2)) = true
    · simp only [hc, cond_true, if_true, List.singleton_append]
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, cond_false, Bool.false_eq_true, if_false, List.nil_append]

end SymPlGH.Paper.PrintedRows

