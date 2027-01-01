module

public import SymPlGH.Paper.Section15Lemma1575Full
public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs
public import SymPlGH.Paper.Section15Lemma1575PrintedCells
public import SymPlGH.Paper.Section15SameKindClosures
public import SymPlGH.Paper.Section15T2eRightCloseReadFull

/-!
# Lemma 15.75 ((T2) transport along a string) as printed, with (T2e) in full

* `cellClosureLaws_roots`: the closure laws of (T2e) at every cell;
* `lemma_15_75_all_presentations_T2e`: **Lemma 15.75 as printed** for every cyclic presentation of finite type in the
  range of Part D.

Paper: Lemma 15.75; clause (AL4).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell


open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 2400000 in
/-- **The closure laws of (T2e) at every cell** over a two-power cyclic presentation of finite type with conjugation and
roots (`CellClosureLaws`): the closures of an operator of the kind along a path are of the same kind
(`sameKindClosures_of_path`), and the closure from the right is read as the partial trace (`rightCloseRead_all`). -/
theorem cellClosureLaws_roots :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      CellClosureLaws cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  exact ⟨sameKindClosures_of_path _ _ _ _ _ _ _ _ _ _ _ O, rightCloseRead_all _ _ _ _ _ _ _ _ _ _ _ O cell.hostDB⟩

open scoped Classical in
set_option maxHeartbeats 2400000 in
/-- **Lemma 15.75 as printed, for every cyclic presentation of finite type in the range of Part D**: at every cell,
place, numbering and opening of the presentation with conjugation and roots that represents it, the clauses of
`lemma_15_75_all_presentations` (`Lemma1575Full`) and, at the same readings, (T2e) in the signed coordinates as
printed (`Lemma1575FullPrinted`): every reading of the algebra of a string reads the adjoint element as the adjoint
matrix, and the closure of the last letters from the right is read as the partial trace over their factors. -/
theorem lemma_15_75_all_presentations_T2e {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
    {D : FramedProductData P Rp} {s : ℕ} (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s)
    (finite : C.HasFiniteRawType) :
    ∃ (P' : Presentation (q ^ 1) (q ^ 1)) (R' : ResiduePalette P') (D' : FramedProductData P' R')
      (C' : FramedCyclicPresentation D' (2 ^ s)) (finite' : C'.HasFiniteRawType) (_ : D'.ConjugationRoots),
      RootsPresentationOf D C D' C' ∧
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D' (2 ^ s))),
        haveI : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
        haveI : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
        ∀ (S : ChargedSupportInputs D' (2 ^ s) pair) (cell : RNatCell S C' finite')
          {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
          {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep
            cell.positive cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
          (O : OuterOpening (shoreFamily cell.M)),
          Lemma1575Full cell (two_lt_two_pow hs) hpc Rs O ∧ Lemma1575FullPrinted cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', roots, hf, hrep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact ⟨lemma_15_75_full C' hs hf roots pair S cell hpc Rs O,
    lemma_15_75_full_printed C' hs hf roots pair S cell hpc Rs O
      (cellClosureLaws_roots C' hs hf roots pair S cell hpc Rs O)⟩

end SymPlGH.Paper.Section15Steps
