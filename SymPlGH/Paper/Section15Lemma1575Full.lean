module

public import SymPlGH.Paper.Section15Lemma1575Assembly
public import SymPlGH.Paper.Section15Lemma1517PrintedFull
public import SymPlGH.Paper.Section15RootsPresentation

/-!
# Lemma 15.75 ((T2) transport along a string) at the printed objects

At every cell of every support pair of a two-power cyclic presentation of period `2 ^ s`, `1 < s`, of finite type, at
every place, at the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, every resolution and opening.

* `T2bDual`: the inverse of the transport in (T2b) is the transport along the dual string: a reading `τ` of the
  calculus of the lifts at `ẽ` in that at `e` which on every map `h′` of the calculus at `ẽ`, between the lifts of any
  two words, gives the map at `e` whose transport along `T₁` is `h′` (`InvTransportW`), and is inverse to the
  transport on the maps of the lifts (`InvTransport`);
* `lemma_15_75_full`: **Lemma 15.75** at every cell over a presentation with conjugation and roots: for every string
  `T₁` of pieces running from a minimal realisable central projection `k₀` and cuts `e ≤ k₀`, `ẽ` below the
  projection reached with `e T₁ = T₁ ẽ ≠ 0`, the clauses (T2a) to (T2e) (`T2Clauses`) and `T2bDual`;
* `lemma_15_75_all_presentations`: the same for every cyclic presentation of finite type in the range of Part D.

Paper: Lemma 15.75.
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

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The inverse of the transport is the transport along the dual string** ((T2b)) at the cuts `e` and `ẽ = f` of the
string `xs`: a reading `τ` of the calculus of the lifts at `ẽ` in that at `e` (linear, injective, respecting
composition, identities, adjoints, products over `𝒩`, the passages and the traces) such that on every map `h′` of the
calculus at `ẽ` between the lifts of two words, `τ h′` is the map at `e` whose transport along the string is `h′`
(`InvTransportW`: `R_{X′,T₁}(τ h′ ⊗ 1) = (1_{T₁} ⊗ h′) R_{X,T₁}` on `e X^♮ ⊗_𝒩 T₁`), and `τ` is inverse to the transport
on the maps of the lifts, a bijection of the maps of the two calculi (`InvTransport`). -/
def T2bDual (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  ∃ τ : CalcReading (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e)
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R f),
    InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ ∧
    InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ

end Family

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

section Cell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

/-- **Lemma 15.75 at a cell and a place**, at the printed objects: for every string `T₁` of pieces running from a
minimal realisable central projection `k₀` and cuts `e ≤ k₀` and `ẽ = f` below the projection reached, with
`e T₁ = T₁ ẽ ≠ 0`, the clauses (T2a) to (T2e) and the identification of the inverse of the transport as the transport
along the dual string (`T2bDual`). -/
def Lemma1575Full {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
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
      T2Clauses Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O (Lw.map Prod.fst) k₀
          (CutAlgebra.stringEnd k₀ (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) e f ∧
        T2bDual Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (Lw.map Prod.fst) e f

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option maxHeartbeats 1600000 in
/-- **Lemma 15.75 at a cell with its codes and their cross laws** (`Lemma1575Full`). -/
theorem lemma_15_75_full_atCell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    Lemma1575Full Yc hper hpc Rs O := by
  intro Lw k₀ hk₀ hL e f he hf heq hne
  refine ⟨lemma_15_75_printedFamily Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL e f he hf heq hne, ?_⟩
  have hset : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O Lw
      k₀ e f :=
    ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
      ⟨((Yc.hostDB : ℕ) : ℂ), Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne',
        fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
          ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
      pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₀, hL, he, hf, heq, hne⟩
  exact Lemma1575Stubs.transportReading_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
    Yc.lxfer hpc hper Rs O Lw hset

end Cell

/-! ### Lemma 15.75 -/

open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.75 ((T2) transport along a string)**: at every cell of every support pair of a two-power cyclic
presentation of period `2 ^ s`, `1 < s` (the period at least four), of finite type with conjugation roots, at every
place, at the family of Lemma 15.67(a) with every numbering adjoined, every resolution and opening, `Lemma1575Full`:
for every string `T₁` of pieces running from a minimal realisable central projection `k₀` and cuts `e ≤ k₀`, `ẽ` with
`e T₁ = T₁ ẽ ≠ 0`, the clauses (T2a) to (T2e), the inverse of the transport being the transport along the dual
string. -/
theorem lemma_15_75_full :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1575Full cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_75_full_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

open scoped Classical in
set_option maxHeartbeats 2400000 in
/-- **Lemma 15.75 for every cyclic presentation of finite type in the range of Part D**: at every cell, place,
numbering and opening of the presentation with conjugation and roots that represents it, `Lemma1575Full`. -/
theorem lemma_15_75_all_presentations {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
          Lemma1575Full cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', roots, hf, hrep⟩ := exists_rootsPresentation C finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact lemma_15_75_full C' hs hf roots pair S cell hpc Rs O

end SymPlGH.Paper.Section15Steps
