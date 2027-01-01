module

public import SymPlGH.Paper.Section15Lemma1574Reach
public import SymPlGH.Paper.Section15Lemma1571ClosedScalar

/-!
# The pieces carry the minimal projections of `𝒞` (Lemma 15.72(iii), the last assertion)

At the family of Lemma 15.67(a) with one numbering adjoined, for the piece `Y` of a numbered label of `J` with the
projection `G`, the left end projection `sp′` and the right end projection `sp`, given (15.leftright) from either end:

* `CutAlgebra.b_inj_of_le`: in an algebra of cuts, two central idempotents below `sp` with the same cut of `G` are
  equal;
* `pieces_carry_cuts`: every minimal projection `e` of `𝒞` below `sp′` has the two properties of Lemma 15.71 (its two
  actions agree on the lifts, and the closed diagrams of the lifts are scalars on it); the projection `ẽ ≤ sp` with
  `eG = Gẽ` exists, and every such `ẽ` is a minimal projection of `𝒞` below `sp` with `eY = Yẽ ≠ 0`; and `e ↦ ẽ` is a
  bijection from the minimal projections of `𝒞` below `sp′` onto those below `sp`.

Paper: Lemma 15.72(iii).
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

namespace CutAlgebra

variable {Z O : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O] {S : CutAlgebra Z O}

/-- **Two central idempotents below an end projection with the same cut are equal**, from the separation of nested
ones. -/
theorem b_inj_of_le (hS : S.Laws) {G : O} {spb : Z}
    (hfb1 : ∀ x y, S.Cen x → S.p x x = x → S.Cen y → S.p y y = y → S.p x y = x → S.p y spb = y →
      S.b x G = S.b y G → x = y)
    {x y : Z} (hx : S.Cen x) (hxx : S.p x x = x) (hxs : S.p x spb = x) (hy : S.Cen y) (hyy : S.p y y = y)
    (hys : S.p y spb = y) (h : S.b x G = S.b y G) : x = y := by
  have hw := hS.cen_p x y hx hy
  have hww := idem_p hS hx hy hxx hyy
  have hbw : S.b (S.p x y) G = S.b x G := by
    rw [← hS.b_mul x y G hx hy, ← h, hS.b_mul x x G hx hx, hxx]
  have h1 : S.p x y = x := hfb1 _ x hw hww hx hxx (p_le_left hS hx hy hxx) hxs hbw
  have hwy : S.p (S.p x y) y = S.p x y := by rw [hS.assoc, hyy]
  have h2 : S.p x y = y := hfb1 _ y hw hww hy hyy hwy hys (hbw.trans h)
  exact h1.symm.trans h2

/-- A bijection of subtypes carried along two equivalences of the predicates, with a relation of its pairs. -/
theorem equiv_transfer {α : Type} {P Q P' Q' : α → Prop} (hP : ∀ e, P e ↔ P' e) (hQ : ∀ e, Q e ↔ Q' e)
    (r : α → α → Prop) (φ : {e // P e} ≃ {e // Q e}) (hφ : ∀ e, r e.1 (φ e).1) :
    ∃ ψ : {e // P' e} ≃ {e // Q' e}, ∀ e, r e.1 (ψ e).1 :=
  ⟨⟨fun e => ⟨(φ ⟨e.1, (hP _).2 e.2⟩).1, (hQ _).1 (φ ⟨e.1, (hP _).2 e.2⟩).2⟩,
    fun e => ⟨(φ.symm ⟨e.1, (hQ _).2 e.2⟩).1, (hP _).1 (φ.symm ⟨e.1, (hQ _).2 e.2⟩).2⟩,
    fun e => by simp, fun e => by simp⟩, fun e => hφ ⟨e.1, (hP _).2 e.2⟩⟩

end CutAlgebra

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

set_option quotPrecheck false
set_option hygiene false

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc
local notation "G₇" => pieceProj M xfer roots conj keep positive d lxfer hpc R
local notation "spL" => leftEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "spR" => rightEndProj M xfer roots conj keep positive d lxfer hpc R
local notation "CutU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R O

/-- **The pieces carry the minimal projections of `𝒞`** (Lemma 15.72(iii), the last assertion), at the piece of the
label `x`: every minimal projection `e` of `𝒞` below `sp′` has the two properties of Lemma 15.71; a central projection
`ẽ ≤ sp` with `eG = Gẽ` exists, and every such `ẽ` is a minimal projection of `𝒞` below `sp` with `Gẽ ≠ 0`; and
`e ↦ ẽ` is a bijection from the minimal projections of `𝒞` below `sp′` onto those below `sp`. -/
def PiecesCarryCuts (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) : Prop :=
    (∀ e, CutU (spL (G₇ x)) e →
      InNumberedC M xfer roots conj keep positive d lxfer Wc R O e ∧
      ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R e ∧
      (∃ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
        regAlgProd (frobRegAlg R) e' (spR (G₇ x)) = e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc R e (G₇ x) =
          rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x)) ∧
      ∀ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
        regAlgProd (frobRegAlg R) e' (spR (G₇ x)) = e' →
        leftCut M xfer roots conj keep positive d lxfer hpc R e (G₇ x) =
          rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x) →
        CutU (spR (G₇ x)) e' ∧ rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x) ≠ 0) ∧
    ∃ φ : {e // CutU (spL (G₇ x)) e} ≃ {e' // CutU (spR (G₇ x)) e'},
      ∀ e, leftCut M xfer roots conj keep positive d lxfer hpc R e.1 (G₇ x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R (φ e).1 (G₇ x) 

set_option maxHeartbeats 4000000 in
include hper in
/-- **The pieces carry the minimal projections of `𝒞`** (Lemma 15.72(iii), the last assertion), given (15.leftright)
from either end of the piece `Y` of the label `x` (the projection `G`, the end projections `sp′` and `sp`): every minimal
projection `e` of `𝒞` below `sp′` lies in `𝒞` (its two actions agree on the lifts at all places) and the closed
diagrams of the lifts are scalars on it; there is a central projection `ẽ ≤ sp` with `eG = Gẽ`; every central
projection `ẽ ≤ sp` with `eG = Gẽ` is a minimal projection of `𝒞` below `sp` with `Gẽ ≠ 0`; and `e ↦ ẽ` is a bijection
from the minimal projections of `𝒞` below `sp′` onto those below `sp`. -/
theorem pieces_carry_cuts (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort)
    (hleft : LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x) :
    (∀ e, CutU (spL (G₇ x)) e →
      InNumberedC M xfer roots conj keep positive d lxfer Wc R O e ∧
      ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R e ∧
      (∃ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' ∧
        regAlgProd (frobRegAlg R) e' (spR (G₇ x)) = e' ∧
        leftCut M xfer roots conj keep positive d lxfer hpc R e (G₇ x) =
          rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x)) ∧
      ∀ e', IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' →
        regAlgProd (frobRegAlg R) e' (spR (G₇ x)) = e' →
        leftCut M xfer roots conj keep positive d lxfer hpc R e (G₇ x) =
          rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x) →
        CutU (spR (G₇ x)) e' ∧ rightCut M xfer roots conj keep positive d lxfer hpc R e' (G₇ x) ≠ 0) ∧
    ∃ φ : {e // CutU (spL (G₇ x)) e} ≃ {e' // CutU (spR (G₇ x)) e'},
      ∀ e, leftCut M xfer roots conj keep positive d lxfer hpc R e.1 (G₇ x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R (φ e).1 (G₇ x) := by
  let G := G₇ x
  let S := printedCuts M xfer roots conj keep positive d lxfer hpc R
  let Cc := IsCProj M xfer roots conj keep positive d lxfer hpc R O
  have hL := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R G
  have hin {z : Fin k → ℂ} (hz : RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z) :=
    realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
      ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
  have hLC := hin (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hRC := hin (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have hstar := fun z hz hzz => centralIdem_star M xfer roots conj keep positive d lxfer hpc R (z := z) hz hzz
  obtain ⟨hex, φ, hφ⟩ := CutAlgebra.lemma_15_74_piece (S := S) (Cc := Cc) (G := G)
    (spa := spL G) (spb := spR G) (k₀ := spL G) (k := spR G)
    (printedCuts_laws M xfer roots conj keep positive d lxfer hpc R)
    (fun z hz => isCProj_central_idem M xfer roots conj keep positive d lxfer hpc R O hz)
    (fun y z hy hz => isCProj_prod M xfer roots conj keep positive d lxfer hpc R O hy hz)
    (fun f hf => isCProj_sum_cuts M xfer roots conj keep positive d lxfer hpc R O hf)
    (fun y hy hyy hys h0 => isLeftEndProj_faithful M xfer roots conj keep positive d lxfer hpc R hL y hy hyy hys h0)
    (fun y z hy hyy hz hzz hyz hzs h =>
      isRightEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc R hR hy hyy hz hzz hyz hzs h)
    (fun y hy hyy hys h0 => isRightEndProj_faithful M xfer roots conj keep positive d lxfer hpc R hR y hy hyy hys h0)
    (fun z z' hz hz' hzz hzs h =>
      ⟨carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x hR hRC hz hz' hzz hzs h,
        hstar z' hz' hzz, hzz⟩)
    (fun z z' hz hz' hzz hzs h =>
      ⟨carry_left_printed M xfer roots conj keep positive d lxfer hpc R O x hL hLC hz hz' hzz hzs h,
        hstar z' hz' hzz, hzz⟩)
    ⟨hLC, hL.1.2.2, hL.1.2.1⟩ ⟨hRC, hR.1.2.2, hR.1.2.1⟩ hL.1.2.1 (hL.2.1.trans hR.2.1.symm)
    (fun z hz => by
      have hz' := (hcut _ _).1 hz
      have hn : leftCut M xfer roots conj keep positive d lxfer hpc R z G ≠ 0 :=
        fun h0 => hz'.2.2.2.2.1 (hL.2.2 z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.2.2.2.1 h0)
      obtain ⟨b, hb, hbs, heq⟩ := hleft z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.1
        (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hz') hz'.2.2.2.1 hn
      exact ⟨b, hb.1, hb.2.1, hbs, heq⟩)
    (fun z hz => by
      have hz' := (hcut _ _).1 hz
      have hn : rightCut M xfer roots conj keep positive d lxfer hpc R z G ≠ 0 :=
        fun h0 => hz'.2.2.2.2.1 (hR.2.2 z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.2.2.2.1 h0)
      obtain ⟨b, hb, hbs, heq⟩ := hright z ⟨hz'.1.1, hz'.2.2.1, hz'.2.1⟩ hz'.1
        (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O hz') hz'.2.2.2.1 hn
      exact ⟨b, hb.1, hb.2.1, hbs, heq⟩)
    (fun y z hy hyy hz hzz hyz hzs h =>
      isLeftEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc R hL hy hyy hz hzz hyz hzs h)
    hR.1.2.1
  have hfb1 := fun y z hy hyy hz hzz hyz hzs h =>
    isRightEndProj_eq_of_le M xfer roots conj keep positive d lxfer hpc R hR (x := y) (y := z) hy hyy hz hzz hyz hzs h
  obtain ⟨ψ, hψ⟩ := CutAlgebra.equiv_transfer (fun e => hcut (spL G) e) (fun e => hcut (spR G) e)
    (fun e e' => S.a e G = S.b e' G) φ fun e => (hφ e).1
  refine ⟨fun e he => ?_, ψ, fun e => hψ e⟩
  have he' : S.IsCCut Cc (spL G) e := (hcut _ _).2 he
  have hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e := ⟨he.1.1, he.2.2.1, he.2.1⟩
  obtain ⟨e', ⟨he'c, heq, hne⟩, -⟩ := hex e he'
  have he'' := (hcut _ _).1 he'c
  have hc' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e' := ⟨he''.1.1, he''.2.2.1, he''.2.1⟩
  refine ⟨he.1, closedLiftDiagramsScalarOn_of_diag M xfer roots conj keep positive d lxfer hpc hper R
      ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O he.1⟩
      (cut_closedDiagramsScalar M xfer roots conj keep positive d lxfer hpc R O he),
    ⟨e', hc', he''.2.2.2.1, heq⟩, fun f hf hfs hef => ?_⟩
  have hfe : f = e' := CutAlgebra.b_inj_of_le (S := S) (printedCuts_laws M xfer roots conj keep positive d lxfer hpc R)
    hfb1 hf.1 hf.2.1 hfs hc'.1 hc'.2.1 he''.2.2.2.1 (hef.symm.trans heq)
  subst hfe
  exact ⟨he'', hne⟩

end SymPlGH.Paper.Section15Steps
