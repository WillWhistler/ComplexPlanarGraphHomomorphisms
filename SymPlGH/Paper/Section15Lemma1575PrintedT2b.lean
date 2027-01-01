module

public import SymPlGH.Paper.Section15Lemma1575PrintedInverse
public import SymPlGH.Paper.Section15Lemma1575AllPresentationsT2e

/-!
# Lemma 15.75 ((T2) transport along a string) as printed, with (T2b) in the printed form

* `T2bPrinted r xs e f`: **(T2b) as printed** at the cuts `e` and `ẽ = f` of the string `T₁ = xs`: the transport is a
  bijection from the maps of the calculus at `e` onto those at `ẽ`, its inverse `τ` a reading of the calculi,
  respecting sums, composition, products over `𝒩` and adjoints (`InvTransport`, `InvTransportW`), and that inverse is
  the transport along the dual string `T₁^∨` of (15.tptback): on every map `h′` of the calculus at `ẽ`,
  `τ h′ = tpDualW r xs e h′`, letter by letter from the last to the first `g ↦ r⁻¹ cl_Y(R_{X′,Y}⁻¹ (1_Y ⊗ g) R_{X,Y})`,
  the closure over `Y` from the right, cut by `e`; the transport along the dual string is itself inverse to the
  transport on the words; and the transport is made letter by letter;
* `t2bPrinted_of_setting`: (T2b) as printed in the setting of (T2), the closure of every piece from the right being
  `r L_(sp′)`, `r ≠ 0`, at every family;
* `Lemma1575PrintedT2b`, `lemma_15_75_printed_T2b_cell`: at every cell and place, with `r` the weight `d` of the host;
* `lemma_15_75_printed_T2b`: **Lemma 15.75 as printed** for every cyclic presentation of finite type in the range of
  Part D, with (T2b) in the printed form and (T2e) in full.

Paper: Lemma 15.75 (T2b); (15.tptback).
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

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **(T2b) as printed** at the cuts `e` and `ẽ = f` of the string `T₁` with the labels `xs`: the transport is a
bijection from the maps of the calculus at `e` onto those at `ẽ`, with an inverse `τ` that is a reading of the calculi
(respecting sums, composition, products over `𝒩` and adjoints) inverse to the transport on the maps of the lifts and
on the words, and this inverse is the transport along the dual string `T₁^∨`: on every map `h′` of the calculus at `ẽ`,
`τ h′` is `tpDualW r xs e h′`, for each letter `Y` of `T₁` in turn, from the last to the first, `r⁻¹` times the
closure over `Y` from the right of `R_{X′,Y}⁻¹ (1_Y ⊗ g) R_{X,Y}`, the result cut by `e`; the transport along the dual
string is inverse to the transport on the words; and the transport is made letter by letter. -/
def T2bPrinted (r : ℂ) (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) : Prop :=
  (∃ τ : CalcReading (CL e) (CL f),
    InvTransport M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ ∧
    InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f τ.τ ∧
    ∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
      (h' : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
      h' ∈ (CL f).maps U U' → τ.τ U U' h' = tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U' h') ∧
  InvTransportW M xfer roots conj keep positive d lxfer hpc hper R xs e f
    (fun U U' => tpDualW M xfer roots conj keep positive d lxfer hpc R r xs e U U') ∧
  LetterByLetter M xfer roots conj keep positive d lxfer hpc hper R e f xs

/-- (T2b) as printed gives (T2b). -/
theorem T2bPrinted.t2b {r : ℂ} {xs : List (Cs.X pieceSort)} {e f : Fin k → ℂ}
    (h : T2bPrinted M xfer roots conj keep positive d lxfer hpc hper R r xs e f) :
    T2b M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  obtain ⟨⟨τ, hτ, -, -⟩, -, hl⟩ := h
  exact ⟨⟨τ.τ, hτ⟩, hl⟩

/-- **(T2b) as printed in the setting of (T2)**, at every family: with the closure of every piece from the right
`r L_(sp′)`, `r ≠ 0`, the inverse of the transport along the string is the transport along the dual string of
(15.tptback), cut by `e`. -/
theorem t2bPrinted_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    {r : ℂ} (hr0 : r ≠ 0)
    (hR : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    T2bPrinted M xfer roots conj keep positive d lxfer hpc hper R r (L.map Prod.fst) e f := by
  obtain ⟨τ, hτ, hτW⟩ := Lemma1575Stubs.transportReading_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hone := onePieceAll_of_setting h
  have hsurj := onePieceOnto_of_setting h
  have he := isNumCentralProj_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  have hch := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  refine ⟨⟨τ, hτ, hτW, fun U U' h' hh' => ?_⟩, tpDualW_invTransportW hr0 hR hsurj he hch,
    letterByLetter_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h⟩
  exact tpDualW_eq_of_invTransportW hr0 hR hone hsurj he hch τ.τ (fun U U' h' hh' => hτ.1 U U' h' hh') hτW U U' h' hh'

end Family

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

section Cell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period)

/-- **(T2b) of Lemma 15.75 as printed at a cell and a place**: for every string `T₁` of pieces running from a minimal
realisable central projection `k₀` and cuts `e ≤ k₀` and `ẽ = f` below the projection reached, with
`e T₁ = T₁ ẽ ≠ 0`, (T2b) in the printed form (`T2bPrinted`), the closures of the pieces from the right being `d L_(sp′)`
with `d` the weight of the host. -/
def Lemma1575PrintedT2b {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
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
      T2bPrinted Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs
        ((Yc.hostDB : ℕ) : ℂ) (Lw.map Prod.fst) e f

variable (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option maxHeartbeats 1600000 in
/-- **(T2b) as printed at a cell with its codes and their cross laws** (`Lemma1575PrintedT2b`). -/
theorem lemma_15_75_printed_T2b_atCell (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M)) :
    Lemma1575PrintedT2b Yc hper hpc Rs O := by
  intro Lw k₀ hk₀ hL e f he hf heq hne
  have hset : T2Setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O Lw
      k₀ e f :=
    ⟨leftRightAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O, rightLeftAt_cell Yc hper Hg Hz comp kc Dd L a hpc Rs O,
      ⟨((Yc.hostDB : ℕ) : ℂ), Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne',
        fun x => ⟨ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x,
          ptrL_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x⟩⟩,
      pieceChartOnto_cell Yc hper Hg Hz comp kc Dd hpc L a Rs O, hk₀, hL, he, hf, heq, hne⟩
  exact t2bPrinted_of_setting Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs O
    Lw hset (Nat.cast_ne_zero.mpr (hostDB_pos Yc).ne') (fun x => ptrR_pieceProj_cell Yc hper Hg Hz comp kc Dd L a hpc Rs x)

end Cell

open SymPlGH.Assembly.OuterJoin

set_option maxHeartbeats 4000000 in
/-- **(T2b) of Lemma 15.75 as printed at every cell**: at every cell of every support pair of a two-power cyclic
presentation of period `2 ^ s`, `1 < s`, of finite type with conjugation roots, at every place, resolution and opening,
`Lemma1575PrintedT2b`: the inverse of the transport along every string is the transport along the dual string of
(15.tptback), cut by `e`. -/
theorem lemma_15_75_printed_T2b_cell :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
      (_ : D.ConjugationRoots)
      (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
      [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
      {pc : CodeFamily.Tup (shoreFamily cell.M) bundleSort → ℂ} (hpc : IsPlace cell.M bundleSort pc)
      {Cs : (jointFamily cell.lxfer (partCFamily cell.M cell.xfer cell.roots cell.conj cell.keep cell.positive
        cell.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily cell.M)),
      Lemma1575PrintedT2b cell (two_lt_two_pow hs) hpc Rs O := by
  intro q P Rp D s C hs finite roots pair _ _ S cell pc hpc Cs k Rs O
  obtain ⟨a₀⟩ := Lemma1517Stubs.RNatCell.centreSummand_nonempty cell
  exact lemma_15_75_printed_T2b_atCell cell (two_lt_two_pow hs) cell.gradeLetterDataOld cell.centreLetterDataOld
    (jCutCompEvery jCutDataEvery C hs finite roots pair S cell) (cellsJWholeDiag C hs finite roots pair S cell).1
    (cellsJWholeDiag C hs finite roots pair S cell).2.1 (cellsJ_crossLaws C hs finite roots pair S cell) a₀ hpc Rs O

set_option maxHeartbeats 2400000 in
/-- **Lemma 15.75 as printed, with (T2b) in the printed form, for every cyclic presentation of finite type in the
range of Part D**: at every cell, place, numbering and opening of the presentation with conjugation and roots that
represents it, the clauses of `lemma_15_75_all_presentations_T2e` ((T2a) to (T2e), with (T2e) in the signed
coordinates as printed) and, at the same readings, (T2b) as printed (`Lemma1575PrintedT2b`): the inverse of the
transport along `T₁` is the transport along the dual string `T₁^∨`, letter by letter from the last to the first
`g ↦ d⁻¹ cl_Y(R_{X′,Y}⁻¹ (1_Y ⊗ g) R_{X,Y})`, cut by `e`. -/
theorem lemma_15_75_printed_T2b {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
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
          (Lemma1575Full cell (two_lt_two_pow hs) hpc Rs O ∧ Lemma1575FullPrinted cell (two_lt_two_pow hs) hpc Rs O) ∧
            Lemma1575PrintedT2b cell (two_lt_two_pow hs) hpc Rs O := by
  obtain ⟨P', R', D', C', hf, roots, hrep, hall⟩ := lemma_15_75_all_presentations_T2e C hs finite
  refine ⟨P', R', D', C', hf, roots, hrep, ?_⟩
  intro pair
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have : Nonempty pair.leftSupport := pair.left.swapShores.rightSupport_nonempty.to_subtype
  intro S cell pc hpc Cs k Rs O
  exact ⟨hall pair S cell hpc Rs O, lemma_15_75_printed_T2b_cell C' hs hf roots pair S cell hpc Rs O⟩

/-- **Lemma 15.75 ((T2) Transport along a string).** The printed statement: `lemma_15_75_printed_T2b`. -/
alias transport_along_string := lemma_15_75_printed_T2b

end SymPlGH.Paper.Section15Steps
