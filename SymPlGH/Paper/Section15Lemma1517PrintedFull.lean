module

public import SymPlGH.Paper.Section15Lemma1572PrintedFull

/-!
# Lemma 15.17 (pieces) in full, at the printed objects

At every cell of every support pair of a two-power cyclic presentation of period `2 ^ s`, `1 < s` (Parts C and D:
the period is at least four), of finite type with conjugation roots, at every place, at the family `Fp` of Lemma
15.67(a) with any numbering `𝒩` adjoined. The pieces are the ranges of the projections `Θ_x` of the numbered labels
`x` of `J`.

* `Clause1517c`: **Lemma 15.17(c)** at the pieces of the cell: for a cut `e` as in Lemma 15.71 below the left end
  projection of a piece, signed coordinates at `e` exist, and in every signed coordinates at `e` the algebra of the
  piece is `End(S)`, `S = ℂ^(p|q)`, `p + q = d`, its products and unit read as those of `End(S)`, the closure of an
  operator as the trace of its matrix and of a projection as its rank (`CutPieceSignedReadingRank`); and along every
  string of pieces from a minimal realisable central projection the coordinates carried by the transport are signed
  coordinates, the product of the algebras of the letters is the graded tensor product of the `End(S_i)`, passages
  read with the sign for two odd vectors ((T2e) of Lemma 15.75);
* `Lemma1517AtCellFull`: the four parts (a)–(d) at a cell and a place;
* `lemma_15_17_printed_full`: **Lemma 15.17** at the printed objects.

Paper: Lemma 15.17; Lemmas 15.71, 15.72 and 15.75; Section 15, Parts C and D.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15.RNatCell

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

set_option hygiene false in
local notation "ZB" => centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)

set_option hygiene false in
local notation "GA" => ((FineCut.centreCornerAt Yc.jFineCut).centreRefinedCut
  ((FineCut.centreCornerAt Yc.jFineCut).realizable (FineCut.readersRealizable _))
  (FineCut.summandBalanced Yc.jFineCut)).cutAlg

set_option hygiene false in
local notation "Fq" => jointFamily Yc.lxfer
  (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)

set_option hygiene false in
local notation "Gp" => pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R x

set_option hygiene false in
local notation "ςB" => centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror

set_option hygiene false in
local notation "cPd" => R.carrierPass
  (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)


open scoped Kronecker

/-- **Lemma 15.17(c)** at a cell and a place: for every piece `Θ_x` and every central projection `e` as in Lemma
15.71 below its left end projection (`e ∈ 𝒞`, the closed diagrams of the lifts scalars on `e`, `eΘ_x ≠ 0`), signed
coordinates at `e` exist, and there are numbered summands `i`, `j` such that in every signed coordinates `K` at `e`
the algebra of the piece is `End(ℂ^(p|q))`, `p + q = d`, `d` the residual dimension, with its products, unit and
parity, the closure of an operator read as the trace of its matrix and the closure of a projection as its rank
(`CutPieceSignedReadingRank`); and for every string of pieces running from a minimal realisable central projection
`k₀`, at cuts `e` under `k₀` and `f` under the projection reached with `e T = T f ≠ 0`, (T2e) and its coordinates:
the coordinates at `e` carried by the transport are signed coordinates at `f`, the chart of a string is an isomorphism
of algebras onto the operators commuting with the right action, and in the coordinates at `e` the product of the
algebras of the letters is the graded tensor product of their algebras `End(S_i)` (`T2e`, `T2eCoords`). -/
def Clause1517c (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Prop :=
  ∀ (Cs : (Fq).Coords) (k : ℕ) (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)),
    (∀ (x : Cs.X pieceSort) (e : Fin k → ℂ),
      IsNumCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e →
      InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O e →
      ClosedDiagramsScalarOn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e →
      regAlgProd (frobRegAlg Rs) e (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc Rs (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x))
        = e →
      leftCut Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e
        (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs x) ≠ 0 →
      Nonempty (CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc hper Rs e)) ∧
      ∃ i j : Cs.X centreSortJ, ∀ K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
          Yc.d.conjMirror Yc.lxfer hpc hper Rs e),
        CutPieceSignedReadingRank Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
          Rs K x e i j Yc.hostDB) ∧
    ∀ (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) (k₀ : Fin k → ℂ),
      MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper
        Rs k₀ →
      (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns
        (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
          hper Rs) k₀
        (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
          p.1, p.2)) →
      ∀ e f, IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
          (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e →
        IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
          (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
          (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
            Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) f →
        (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw.map Prod.fst).length))
            (strType q₀ (doubledWord (Lw.map Prod.fst).length)) ℂ)) *
            pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
              (Lw.map Prod.fst) =
          pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
              (Lw.map Prod.fst) *
            numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
              (Lw.map Prod.fst).length f →
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
              (Lw.map Prod.fst) *
            numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs
              (Lw.map Prod.fst).length f ≠ 0 →
        T2e Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (Lw.map Prod.fst)
            k₀ e f ∧
          T2eCoords Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
            (Lw.map Prod.fst) k₀ (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj
              Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e f

open Classical in
/-- **Lemma 15.17 at a cell and a place, as printed**, at the family of Lemma 15.67(a) (with the fine code data read through the
conjugate mirror), `d = hostDB` the residual dimension:

(a) the grades of the two sides, the centre and the two structures of piece labels act on the doubled wire by dagger
actions natural for every member of the family, their numbered labels by orthogonal realisable projections adding up
to `1` and commuting with the two actions of `𝒩` (`PartsAtFamily`, which also records that these projections
commute);
(b) `d` is the residual dimension (`residualDimension`); the grades permute the summands `p_a` of the grade-zero
algebra, an element of the grade `γ` carrying each summand to one summand; the grades fixing a summand form a group
`Γ₀`, the same for every summand, the grades with a loop there; `|Γ| = s_R s_L`; for every orthonormal basis of the
labels of the bundle of the centre, the matrices `ς_a` by which they act on the leg, the centre acting through its own
product, satisfy `Σ_a |tr ς_a|² = d ct`, `ct = |Γ₀| |S| |T| / (d |Γ|)` (also with the transposed matrices, on the leg
`V`); the Gram matrix of the slices `ρ_λ` of the labels of `J` on the doubled wire is `d` times a projection; both
partial traces of every piece are `d` times its end projections, which are realisable central projections; and a
further cut by a summand agrees with the piece on every simple summand of `𝒩` that it meets (`PartsAtFamily`);
(c) in signed coordinates the algebra of a piece is `End(ℂ^(p|q))`, `p + q = d`, with its products and unit, the
closure of a projection its rank, and the algebra of a string of pieces read in the carried coordinates
(`Clause1517c`);
(d) the transport of the minimal realisable central projections through the pieces (`PiecesTransport`). -/
def Lemma1517AtCellFull (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Prop :=
  PartsAtFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper ∧
  type_of% (residualDimension Yc) ∧
  ((∀ g (x : Matrix _ _ ℂ), x ∈ (GA).part g → ∀ b, x * (ZB).p b = (ZB).p ((ZB).move g b) * x) ∧
    (∀ g, Function.Bijective ((ZB).move g)) ∧
    (∀ a b, summandStabilizer (ZB) b = summandStabilizer (ZB) a) ∧
    (∀ b, gradesWithLoopFull (centreCutBlocks_mem_loop (FineCut.centreCutCopiesAt Yc.jFineCut))
        (centreCut_fullLoops (FineCut.centreCutCopiesAt Yc.jFineCut)) b = summandStabilizer (ZB) b) ∧
    Fintype.card (GA).G = cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false) ∧
  (∀ a : Fin (ZB).r,
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star (∑ z, U z t • ςB hpc z).trace * (∑ z, U z t • ςB hpc z).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GA).G : ℂ)))) ∧
    (∀ (ι : Type) [Fintype ι]
      (U : Matrix (centreBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).base.Λ.L ι ℂ),
      U * Uᴴ = 1 →
      ∑ t, star ((∑ z, U z t • ςB hpc z)ᵀ).trace * ((∑ z, U z t • ςB hpc z)ᵀ).trace =
        (Yc.hostDB : ℂ) * (((Finset.univ.filter fun g => g ∈ summandStabilizer (ZB) a).card : ℂ) *
          ((pair.rightSupport.card : ℂ) * pair.leftSupport.card) /
          ((Yc.hostDB : ℂ) * (Fintype.card (GA).G : ℂ))))) ∧
  (∃ Pm : Matrix _ _ ℂ, IsOrthProjection Pm ∧
    famGram (placeSlice (bundlePairAct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc true)) =
      (Yc.hostDB : ℂ) • Pm) ∧
  (∀ (Cs : (Fq).Coords) (k : ℕ) (R : Cs.FrameResolution k) (x : Cs.X pieceSort),
    SymPlGH.Evaluation.Odd.Codes.ptrR (Gp) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    SymPlGH.Evaluation.Odd.Codes.ptrL (cPd * Gp * (cPd)ᴴ) = (Yc.hostDB : ℂ) • leftMulR (frobRegAlg R)
      (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R
      (leftEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp)) ∧
    RealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R
      (rightEndProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc R (Gp))) ∧
  Clause1517c Yc hper hpc ∧
  ∀ (Cs : (Fq).Coords) (k : ℕ) (R : Cs.FrameResolution k),
    PiecesTransport Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper R

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17(c) at a cell with the data of its codes** (`Clause1517c`), from Lemma 15.72(ii) and (T2e) of
Lemma 15.75. -/
theorem clause1517c_atCell (L : CrossLaws (DtS)) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Clause1517c Yc hper hpc := by
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty Yc
  intro Cs k Rs O
  refine ⟨fun x e hc hC hdiag hle hne => ?_, fun Lw k₀ hk₀ hL e f he hf hrun hne => ?_⟩
  · obtain ⟨hK, i, j, -, -, -, -, -, hread⟩ :=
      clause1572ii_atCell Yc hper hpc Rs O Hg Hz comp kc Dd L a₀ x e hc hC hdiag hle hne
    exact ⟨hK, i, j, hread⟩
  · exact ((lemma_15_72_full_atCell Yc hper hpc Rs O Hg Hz comp kc Dd L a₀).2.2.2.2.2 Lw k₀ hk₀ hL).2.1 e f he hf
      hrun hne |>.2.2.2.2

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17 at a cell with the data of its codes** (`Lemma1517AtCellFull`). -/
theorem lemma_15_17_full_atCell (L : CrossLaws (DtS)) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) : Lemma1517AtCellFull Yc hper hpc := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := lemma_15_17_atCell Yc hper Hg Hz comp kc Dd L hpc
  exact ⟨h1, h2, h3, h4, h5, h6, clause1517c_atCell Yc hper Hg Hz comp kc Dd L hpc, h8⟩

end SymPlGH.Paper.Section15.RNatCell

/-! ### Lemma 15.17 -/

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Assembly.OuterJoin
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Paper.Section15

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.17 (pieces)**: at every cell of every support pair of a two-power cyclic presentation of period `2 ^ s`,
`1 < s` (the period at least four), of finite type with conjugation roots, and at every place, the four parts (a)–(d)
at the family of Lemma 15.67(a) (`Lemma1517AtCellFull`). -/
theorem lemma_15_17_printed_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc),
      Section15.RNatCell.Lemma1517AtCellFull cell (two_lt_two_pow hs) hpc := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc
  exact Section15.RNatCell.lemma_15_17_full_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld
    cell.centreLetterDataOld (jCutCompEvery jCutDataEvery C hs finite roots pair S cell)
    (cellsJWholeDiag C hs finite roots pair S cell).1 (cellsJWholeDiag C hs finite roots pair S cell).2.1
    (cellsJ_crossLaws C hs finite roots pair S cell) hpc

end SymPlGH.Paper.Section15Steps
