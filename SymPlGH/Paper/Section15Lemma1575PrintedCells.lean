module

public import SymPlGH.Paper.Section15Lemma1575Full
public import SymPlGH.Paper.Section15PiecesT3_1572T2eCells
public import SymPlGH.Paper.Section15T2eFullOfRuns

/-!
# Lemma 15.75 as printed at the cells

* `Lemma1575FullPrinted`: the clauses (T2a) to (T2e) at a cell and a place with (T2e) in the signed coordinates as
  printed (`T2eCoordsFull`), and the inverse of the transport as the transport along the dual string;
* `CellClosureLaws`: the closures of an operator of the kind of the same kind, and the closure from the right read as
  the partial trace, at a cell;
* `t2eCoordsFull_cell`: (T2e) as printed at a cell, in the setting of (T2);
* `lemma_15_75_full_atCell_printed`, `lemma_15_75_full_printed`: **Lemma 15.75 as printed** at the cells, from their
  closure laws.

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

section Cell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

/-- **Lemma 15.75 at a cell and a place, as printed**: for every string `T₁` of pieces running from a
minimal realisable central projection `k₀` and cuts `e ≤ k₀` and `ẽ = f` below the projection reached, with
`e T₁ = T₁ ẽ ≠ 0`, the clauses (T2a) to (T2e), (T2e) in the signed coordinates as printed (`T2eCoordsFull`: the adjoint element read
as the adjoint matrix, the closure from the right read as the partial trace), and the identification of the inverse of the transport as the transport
along the dual string (`T2bDual`). -/
def Lemma1575FullPrinted {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) : Prop :=
  ∀ (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ},
    MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀ →
    (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns
      (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)) →
    ∀ e f, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) f →
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
          (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) *
          pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) =
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) *
          numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst).length f →
      pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst) *
          numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw.map Prod.fst).length f ≠ 0 →
      T2ClausesFull Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (Lw.map Prod.fst) k₀
          (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e f ∧
        T2bDual Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (Lw.map Prod.fst) e f

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **The closure laws of (T2e) at a cell**: the closures of an operator of the kind along a path are of the same kind
(`SameKindClosures`), and the closure from the right is read as the partial trace (`RightCloseRead`, at the
factor `r` of the closures of the pieces of the cell). -/
def CellClosureLaws {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ}
    (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) : Prop :=
  (∀ (xs ys : List (Cs.X pieceSort)) (k₀ k₁ e f : Fin k → ℂ) (p : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ),
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₁ f →
      ChartClosePath Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O xs e f p →
      SameKindClosures Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs xs ys e f) ∧
    ∀ Sw : (n : ℕ) → Matrix (wordL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc n))
        (wordL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc n)) ℂ,
      RightCloseRead Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O ((Yc.hostDB : ℕ) : ℂ) Sw

/-- **(T2e) in signed coordinates at a cell, as printed** (Lemma 15.75 (T2e)), with the closure laws of the cell, in the setting of (T2) along a string from `k₀`:
the two summands of every active pair lie at one place (Lemma 15.72, Step 8) when the maps `Θ` of the places are maps
of the lifts, and the signed reading of every cut piece follows (the dual pair from the places). -/
theorem t2eCoordsFull_cell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (hΘ : ∀ l r, O.sort l = false → O.sort r = true →
      IsLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (B := gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) (B' := gradeZeroAlgBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)
        (zeroAlgTheta Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O l r))
    (hcl : CellClosureLaws Yc hper hpc Rs O) :
    ∀ (L₁ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀' e' f' : Fin k → ℂ},
      T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ k₀' e' f' →
      T2eCoordsFull Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (L₁.map Prod.fst) k₀'
        (CutAlgebra.stringEnd k₀' (L₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e' f' := by
  intro L₁ k₀' e' f' h
  have hpl : ∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
      IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
        (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x)) e →
      leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
      ∀ i j, (∃ a ∈ chartDomain Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e i j,
          pieceChartN Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) a ≠ 0) →
        ∃ l r : Fin (O.n + 2), O.sort l = false ∧ O.sort r = true ∧
          CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e i l r ∧ CutSummandAtPlace Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O e j l r := by
    intro x e he _ i j ha
    have hc : IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e := ⟨he.1.1, he.2.2.1, he.2.1⟩
    have hagree := wordRight_eq_wordLeft_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs he.1
    let ω : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e) := SignedCoordsAt.cutSignedCoords_printed
      Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs ⟨e, hc, hagree⟩ O he he.2.2.2.2.1
    exact cutSummand_common_place Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O hc
      (zeroAlgPass_leftMulR_of_inNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs hc he.1) hagree ω hΘ
      (zeroAlgThetaCutIdeal_holds Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O hc.2.1 hc.1 hagree) Yc.jFineCut (hostDB_pos Yc)
      (hostDB_eq_jFineCut_vacuum Yc) (G := pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) i j ha
  obtain ⟨hletter, hread⟩ := chart_dual_from_places Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (hostDB_pos Yc) Yc.jFineCut
    (hostDB_eq_jFineCut_vacuum Yc) (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) hpl
  exact t2eCoordsFull_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O L₁ h hletter (hostDB_pos Yc)
    (ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs) (ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs)
    hread hcl.1 hcl.2

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.75 as printed at a cell with its codes and their cross laws** (`Lemma1575FullPrinted`), from the closure
laws of the cell. -/
theorem lemma_15_75_full_atCell_printed (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
    (hcl : CellClosureLaws Yc hper hpc Rs O) :
    Lemma1575FullPrinted Yc hper hpc Rs O := by
  intro Lw k₀ hk₀ hL e f he hf heq hne
  obtain ⟨⟨h2a, h2b, h2c, h2d, h2e, -⟩, hdual⟩ :=
    lemma_15_75_full_atCell Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL e f he hf heq hne
  have hset : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O Lw
      k₀ e f :=
    ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
      ⟨((Yc.hostDB : ℕ) : ℂ), Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne',
        fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
          ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
      pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₀, hL, he, hf, heq, hne⟩
  exact ⟨⟨h2a, h2b, h2c, h2d, h2e, t2eCoordsFull_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O
    (zeroAlgTheta_isLiftMap_cell Yc hper hpc Rs O) hcl Lw hset⟩, hdual⟩

end Cell

open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.75 as printed** at every cell of every support pair of a two-power cyclic presentation of period
`2 ^ s`, `1 < s`, of finite type with conjugation roots, at every place, numbering and opening, from the closure laws
of the cell: `Lemma1575FullPrinted`. -/
theorem lemma_15_75_full_printed :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      CellClosureLaws cell (two_lt_two_pow hs) hpc Rs O →
      Lemma1575FullPrinted cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O hcl
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_75_full_atCell_printed cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O hcl

end SymPlGH.Paper.Section15Steps
