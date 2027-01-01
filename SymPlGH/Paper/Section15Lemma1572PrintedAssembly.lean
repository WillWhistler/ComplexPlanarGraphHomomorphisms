module

public import SymPlGH.Paper.Section15Lemma1572Printed
public import SymPlGH.Paper.Section15Lemma1572PrintedStubs
public import SymPlGH.Paper.Section15Lemma1572ClauseFiveAssembly
public import SymPlGH.Paper.Section15Lemma1572ClauseFourAtCells

/-!
# Lemma 15.72 (Step 9: transport) at the cells, as printed

At a cell of the odd route, at the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, over `ℂ`, for every
piece `Y` (the range of the projection `G = Θ_x` of a numbered label of `J`) with its end projections `sp′` and `sp`:
(i) from a left cut to a right cut, and back; (ii) the algebra of a cut piece; (iii) the cuts, clause (CU); (iv) the
minimal projections; (v) (T1), (T2) and (T3) for the cuts of `𝒞`.

* `lemma_15_72_printed`: **Lemma 15.72**.

Paper: Lemma 15.72.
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
open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **Lemma 15.72** (Step 9: transport), at a cell, at the family of Lemma 15.67(a) with one numbering adjoined:
(i) for a central projection `e ≤ sp′` as in Lemma 15.71 a central projection `ẽ ≤ sp` with `eG = Gẽ`, and the same
from the right end; (ii) the chart maps its domain bijectively onto the algebra of the cut piece, a multiple of an
isometry respecting products, adjoints and units, with the signed reading of the algebra at `e`; (iii) the
finite test, `𝒞` a commutative algebra closed under adjoints containing every realisable central projection and the
closed diagrams, the two actions of its elements agreeing on `𝒩 ⊗ X`, and the cuts under a minimal realisable
central projection; (iv) the minimal projections at the two ends of every piece and the classes they generate;
(v) (T1), (T2) and (T3) along every string of pieces running from a minimal realisable central projection. -/
theorem lemma_15_72_printed_core (Lc : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    type_of% (lemma_15_72_i_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O) ∧
    type_of% (lemma_15_72_i_mirror_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O) ∧
    type_of% (lemma_15_72_ii_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O) ∧
    type_of% (lemma_15_72_iii_printedFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs O) ∧
    type_of% (lemma_15_72_iv_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O) ∧
    type_of% (lemma_15_72_v_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O) :=
  ⟨lemma_15_72_i_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O, lemma_15_72_i_mirror_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O,
    lemma_15_72_ii_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O,
    lemma_15_72_iii_printedFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      Yc.lxfer hpc hper Rs O,
    lemma_15_72_iv_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O,
    lemma_15_72_v_printed Yc hper Hg Hz comp kc Dd Lc a hpc Rs O⟩

end SymPlGH.Paper.Section15Steps
