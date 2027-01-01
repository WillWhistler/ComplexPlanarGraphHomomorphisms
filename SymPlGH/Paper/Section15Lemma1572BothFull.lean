module

public import SymPlGH.Paper.Section15Lemma1572Both
public import SymPlGH.Paper.Section15Lemma1575Full
public import SymPlGH.Paper.Section15PiecesInsertionAtRoots

/-!
# Lemma 15.72 (Step 9: transport) in full, (v) with (T2) and (T3) as stated in Lemmas 15.75 and 15.76

* `Lemma1572BothFull`: `Lemma1572Both` (the clauses (i) to (v), (i) and (ii) from the printed property of the closed
  diagrams of the lifts with the product, unit and adjoint of the lifted pair, and (T1) with the closures of an operator
  of a cut piece from the right and from the left both read as the trace of its matrix), (T2) in the form of
  `Lemma1575Full` (the inverse of the transport being the transport along the dual string) and (T3) in the form of
  `InsertionAtCell`;
* `lemma_15_72_printed_both_full`: **Lemma 15.72** at every cell over a presentation with conjugation and roots;
* `lemma_15_72_both_full_all_presentations`: the same for every cyclic presentation of finite type in the range of
  Part D.

Paper: Lemmas 15.72, 15.74, 15.75 and 15.76.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Assembly.OuterJoin
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Lemma 15.72 at a cell and a place**, in full: `Lemma1572Both`, with (T2) as in `Lemma1575Full` and (T3) as in
`InsertionAtCell`. -/
def Lemma1572BothFull {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite) (hper : 2 < period)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) : Prop :=
  Lemma1572Both Yc hper hpc Rs O ∧ Lemma1575Full Yc hper hpc Rs O ∧ InsertionAtCell Yc hper hpc Rs O

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.72 (Step 9: transport)**: at every cell of every support pair of a two-power cyclic presentation of
period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every place, at the
family of Lemma 15.67(a) with every numbering adjoined, `Lemma1572BothFull`. -/
theorem lemma_15_72_printed_both_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1572BothFull cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  exact ⟨lemma_15_72_printed_both C hs finite roots pair S cell hpc Rs O,
    lemma_15_75_full C hs finite roots pair S cell hpc Rs O,
    lemma_15_76_at_roots C hs finite roots pair S cell hpc Rs O⟩

open scoped Classical in
set_option maxHeartbeats 2400000 in
/-- **Lemma 15.72 for every cyclic presentation of finite type in the range of Part D**: at every cell, place,
numbering and opening of the presentation with conjugation and roots that represents it, `Lemma1572BothFull`. -/
theorem lemma_15_72_both_full_all_presentations {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
          Lemma1572BothFull cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', roots, hf, hrep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact lemma_15_72_printed_both_full C' hs hf roots pair S cell hpc Rs O

end SymPlGH.Paper.Section15Steps
