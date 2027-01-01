module

public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs
public import SymPlGH.Paper.Section15PiecesT2_1572ActPass
public import SymPlGH.Paper.Section15PiecesT2_1572TpLiftFinal

/-!
# Lemma 15.75 (T2a) at the family of Lemma 15.67(a): the transport along the cuts reached letter by letter

* `stringReach_of_cut_eq`: by (T1), a cut `e ≤ k₀` with `e T₁ = T₁ ẽ ≠ 0` for a cut `ẽ` reaches `ẽ` letter by letter;
* `HonChain`, `honChain_of_reach`, `honChain_of_setting`: the cuts reached letter by letter, with the chart of every
  cut letter onto its algebra; `cutChain_of_honChain`, `cutChain_of_setting`;
* `strRule_exists_hon`: **the transport along a string exists** and is the right multiplication of a map of the lifts;
* `t2a_of_honChain`, `t2a_of_setting`: (T2a).

Paper: Lemma 15.75 (T2a); Lemma 15.74 (T1).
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
local notation "Obj" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "B₀" => chartSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-! ### The cuts reached letter by letter -/

/-- **(T1), letter by letter**: for (15.leftright) at every piece from either end and the closures of the pieces from
the right `r L_(sp′)`, `r ≠ 0`, a cut `e ≤ k₀` with `e T₁ = T₁ ẽ ≠ 0` for a cut `ẽ` below the projection reached
reaches `ẽ` along the string, letter by letter. -/
theorem stringReach_of_cut_eq (O : OuterOpening (shoreFamily M))
    (hleft : ∀ x, LeftRightAt M xfer roots conj keep positive d lxfer hpc R O x)
    (hright : ∀ x, RightLeftAt M xfer roots conj keep positive d lxfer hpc R O x)
    {r : ℂ} (hr0 : r ≠ 0)
    (htr : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrR (GG x) =
      r • leftMulR (frobRegAlg R) (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)))
    (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀)
    (hL : (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
      (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
      (L.map fun p => (GG p.1, p.2)))
    {e f : Fin k → ℂ}
    (he : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O k₀ e)
    (hf : IsNumberedCutUnder M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      R O (CutAlgebra.stringEnd k₀ (L.map fun p => (GG p.1, p.2))) f)
    (heq : (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord (L.map Prod.fst).length))
        (strType q (doubledWord (L.map Prod.fst).length)) ℂ)) *
        pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) =
      pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
        numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f)
    (hne : pieceString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) *
        numRightString M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst).length f ≠ 0) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringReach
      (IsCProj M xfer roots conj keep positive d lxfer hpc R O) e (L.map fun p => (GG p.1, p.2)) f := by
  set S := printedCuts M xfer roots conj keep positive d lxfer hpc R
  set Cc := IsCProj M xfer roots conj keep positive d lxfer hpc R O
  have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
  have hpc' : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₁ →
      S.a k₀ (GG x) = S.b k₁ (GG x) → S.b k₁ (GG x) ≠ 0 →
      (∀ e, S.IsCCut Cc k₀ e → ∃! e', S.IsCCut Cc k₁ e' ∧ S.a e (GG x) = S.b e' (GG x) ∧ S.b e' (GG x) ≠ 0) ∧
      ∃ φ : {e // S.IsCCut Cc k₀ e} ≃ {e' // S.IsCCut Cc k₁ e'},
        ∀ e, S.a e.1 (GG x) = S.b (φ e).1 (GG x) ∧ S.b (φ e).1 (GG x) ≠ 0 := by
    intro x k₀ k₁ hk₀ hk₁ hrun hne
    obtain ⟨h1, φ, hφ⟩ := lemma_15_74_piece_printed_of M xfer roots conj keep positive d lxfer
        hpc hper R O x (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)
        (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) (hleft x) (hright x)
        (fun z z' hz hz' hzz hzs h => carry_right_printed M xfer roots conj keep positive d lxfer hpc R O x
          (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
          (realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
            ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O
            (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x))
          hz hz' hzz hzs h)
        (fun z z' hz hz' hzz hzs h => carry_left_printed M xfer roots conj keep positive d lxfer hpc R O x
          (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
          (realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
            ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O
            (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x))
          hz hz' hzz hzs h)
        hk₀ hk₁ hrun hne
    refine ⟨fun e he => ?_, ?_⟩
    · obtain ⟨e', ⟨h'1, h'2, h'3⟩, hu⟩ := h1 e ((hcut k₀ e).1 he)
      exact ⟨e', ⟨(hcut k₁ e').2 h'1, h'2, h'3⟩, fun e'' h'' => hu e'' ⟨(hcut k₁ e'').1 h''.1, h''.2.1, h''.2.2⟩⟩
    · let ψ₀ : {e // S.IsCCut Cc k₀ e} ≃ {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) R O k₀ e} :=
        Equiv.subtypeEquivRight fun e => hcut k₀ e
      let ψ₁ : {e // S.IsCCut Cc k₁ e} ≃ {e // IsNumberedCutUnder M xfer roots conj keep positive d lxfer
          (partCFamily M xfer roots conj keep positive d hpc) R O k₁ e} :=
        Equiv.subtypeEquivRight fun e => hcut k₁ e
      exact ⟨ψ₀.trans (φ.trans ψ₁.symm), fun e => hφ (ψ₀ e)⟩
  obtain ⟨h1, -⟩ := CutAlgebra.lemma_15_74_string (S := S) (Cc := Cc)
    (MinR := MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) GG hpc' L hk₀ hL
  obtain ⟨e', ⟨he', hr⟩, -⟩ := h1 e ((hcut k₀ e).2 he)
  obtain ⟨h1', -⟩ := lemma_15_74_printed_of_leftright M xfer roots conj keep positive d lxfer hpc hper R O hleft hright
    hr0 htr L hk₀ hL
  obtain ⟨e'', -, hu⟩ := h1' e he
  have hle : ∀ (x : Cs.X pieceSort) (k₀ k₁ : Fin k → ℂ),
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀ →
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₁ →
      leftCut M xfer roots conj keep positive d lxfer hpc R k₀ (GG x) = rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x) →
      rightCut M xfer roots conj keep positive d lxfer hpc R k₁ (GG x) ≠ 0 →
      regAlgProd (frobRegAlg R) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₀ := by
    intro x k₀ k₁ hk₀ hk₁ hrun hne
    refine minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper R
      (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
      (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₀ ?_
    rw [hrun]; exact hne
  have hfe : f = e'' := hu f ⟨hf, heq, hne⟩
  have he'e : e' = e'' := hu e' ⟨(hcut _ e').1 he',
    pieceString_cut_of_reach M xfer roots conj keep positive d lxfer hpc R O L he.1.1 hr,
    pieceString_rightCut_ne_zero M xfer roots conj keep positive d lxfer hpc hper R O hr0 htr hle L k₀ e e' hk₀ hL he hr⟩
  rw [hfe, ← he'e]
  exact hr

/-- **The cuts reached letter by letter, with the charts onto the algebras of the cut letters**: from `e`, each letter
`x` has its cut piece `e G_x` charted onto its algebra and carries `e` to a central projection `e₁` below its right
end projection with `e G_x = G_x e₁`; the last one is `f`. -/
def HonChain : List (Cs.X pieceSort) → (Fin k → ℂ) → (Fin k → ℂ) → Prop
  | [], e, f => f = e
  | x :: xs, e, f => (∀ T ∈ cutPieceAlgebra M xfer roots conj keep positive d lxfer hpc R e (GG x),
        ∃ a, pieceChartN M xfer roots conj keep positive d lxfer hpc R e (GG x) a = T) ∧
      ∃ e₁, OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁ ∧ HonChain xs e₁ f

theorem cutChain_of_honChain : ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ),
    HonChain M xfer roots conj keep positive d lxfer hpc R xs e f →
    CutChain M xfer roots conj keep positive d lxfer hpc R xs e f
  | [], _, _, h => h
  | x :: xs, e, f, ⟨_, e₁, ⟨h1, h2, h3⟩, h⟩ => ⟨e₁, h1, h2, h3, cutChain_of_honChain xs e₁ f h⟩

/-- **A cut of `𝒞` reaching a cut along a running string gives the chain of the cuts reached**, the chart of every cut
letter onto its algebra. -/
theorem honChain_of_reach (O : OuterOpening (shoreFamily M))
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O) :
    ∀ (L : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ e f : Fin k → ℂ},
      MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R k₀ →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringRuns
        (MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R) k₀
        (L.map fun p => (GG p.1, p.2)) →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).IsCCut
        (IsCProj M xfer roots conj keep positive d lxfer hpc R O) k₀ e →
      (printedCuts M xfer roots conj keep positive d lxfer hpc R).StringReach
        (IsCProj M xfer roots conj keep positive d lxfer hpc R O) e (L.map fun p => (GG p.1, p.2)) f →
      HonChain M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) e f
  | [], _, _, _, _, _, _, h => h.symm
  | (x, k₁) :: L, k₀, e, f, hk₀, ⟨hrun, hne, hk₁, hL⟩, he, ⟨e₁, he₁, heq, hne₁, hr⟩ => by
    have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
    have hcut := isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O
    have hk₀le : regAlgProd (frobRegAlg R) k₀ (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₀ := by
      refine minimalRealisable_le_leftEnd M xfer roots conj keep positive d lxfer hpc hper R
        (leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₀ ?_
      change (printedCuts M xfer roots conj keep positive d lxfer hpc R).a k₀ (GG x) ≠ 0
      rw [hrun]; exact hne
    have hk₁le : regAlgProd (frobRegAlg R) k₁ (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) = k₁ :=
      minimalRealisable_le_rightEnd M xfer roots conj keep positive d lxfer hpc hper R
        (rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R _)
        (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x) hk₁ hne
    have heL := CutAlgebra.isCCut_of_le hS he hk₀le
    refine ⟨hon x e ((hcut _ e).1 heL) ?_, e₁, ⟨?_, ?_, heq⟩, ?_⟩
    · change (printedCuts M xfer roots conj keep positive d lxfer hpc R).a e (GG x) ≠ 0
      rw [heq]; exact hne₁
    · obtain ⟨-, h2, h3, -, -, -⟩ := (hcut _ e₁).1 he₁
      exact ⟨he₁.1.1.1, h3, h2⟩
    · have h2 : regAlgProd (frobRegAlg R) e₁ k₁ = e₁ := he₁.2.1
      have h3 : regAlgProd (frobRegAlg R) (regAlgProd (frobRegAlg R) e₁ k₁)
          (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x)) =
          regAlgProd (frobRegAlg R) e₁ (regAlgProd (frobRegAlg R) k₁
            (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GG x))) := hS.assoc _ _ _
      rw [hk₁le, h2] at h3
      exact h3
    · exact honChain_of_reach O hon L hk₁ hL he₁ hr

/-! ### (T2a) -/

/-- **The transport along a string exists, as the right multiplication of a map of the lifts** (Lemma 15.75 (T2a),
letter by letter): for a map `g` of the lifts and a chain of cuts reached with the charts of the cut letters onto
their algebras, the transport rule along the string has a solution `n` whose right multiplication is a map of the
lifts. -/
theorem strRule_exists_hon {B B' : LiftObj M xfer roots conj keep positive d hpc} {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (g : Matrix (Fin k × B'.L) (Fin k × B.L) ℂ),
      IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      HonChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      ∃ n : B'.L → B.L → (Fin k → ℂ), StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e ∧
        IsLiftMap M xfer roots conj keep positive d lxfer hpc hper R (rightMulMat (frobRegAlg R) n)
  | [], e, f, g, hg, he, _ => by
    refine ⟨fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit, ?_⟩
    have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g hg.2.1
    have h0 := strRule_nil M xfer roots conj keep positive d lxfer hpc R B B'
      (fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit) e
    rw [← hgeq] at h0 ⊢
    exact ⟨h0, hg⟩
  | x :: xs, e, f, g, hg, he, ⟨hon, e', ⟨he', hsp, hc⟩, hch'⟩ => by
    obtain ⟨n1, hT, hC1⟩ := onePiece_transportRel_isLiftMap M xfer roots conj keep positive d lxfer
      hpc hper R x g hg he he' hsp hc hon hdd (hcl x)
    have h1 := onePieceRule_of_transportRel M xfer roots conj keep positive d lxfer hpc R x g n1 he hg.2.1 hg.2.2.1 hT
    obtain ⟨n2, h2, hC2⟩ := strRule_exists_hon hdd hcl xs e' f _ hC1 he' hch'
    exact ⟨n2, strRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he'.1 h1 h2
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B xs)
      (stringLiftPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R B' xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2), hC2⟩

/-- **(T2a)** along a chain of cuts reached, with the charts of the cut letters onto their algebras. -/
theorem t2a_of_honChain {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x *
        (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (xs : List (Cs.X pieceSort)) {e f : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hch : HonChain M xfer roots conj keep positive d lxfer hpc R xs e f) :
    T2a M xfer roots conj keep positive d lxfer hpc hper R xs e f := by
  intro B B' g hg
  have huniq := fun n n' h h' => strRule_unique M xfer roots conj keep positive d lxfer hpc R xs g n n' he
    (cutChain_of_honChain M xfer roots conj keep positive d lxfer hpc R xs e f hch) h h'
  obtain ⟨n, hn, hC⟩ := strRule_exists_hon M xfer roots conj keep positive d lxfer hpc hper R hdd hcl xs e f g hg he hch
  refine ⟨⟨n, hn, hC, ?_⟩, huniq⟩
  have hex : ∃ n, StrRule M xfer roots conj keep positive d lxfer hpc R B B' xs g n e := ⟨n, hn⟩
  unfold tpString
  rw [dite_cond_eq_true (eq_true hex)]
  congr 1
  funext x' x
  exact huniq _ _ hex.choose_spec hn x' x

/-! ### (T2e): the carried coordinates -/

/-- **The cuts reached letter by letter in the setting of (T2)**, with the charts of the cut letters onto their
algebras. -/
theorem honChain_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    HonChain M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) e f := by
  obtain ⟨hleft, hright, ⟨dd, hdd, hcl⟩, hon, hk₀, hL, he, hf, heq, hne⟩ := h
  exact honChain_of_reach M xfer roots conj keep positive d lxfer hpc hper R O hon L hk₀ hL
    ((isCCut_iff_isNumberedCutUnder M xfer roots conj keep positive d lxfer hpc R O k₀ e).2 he)
    (stringReach_of_cut_eq M xfer roots conj keep positive d lxfer hpc hper R O hleft hright hdd (fun x => (hcl x).1)
      L hk₀ hL he hf heq hne)

/-- **The cuts reached letter by letter in the setting of (T2)** (Lemma 15.74 (T1)). -/
theorem cutChain_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    CutChain M xfer roots conj keep positive d lxfer hpc R (L.map Prod.fst) e f :=
  cutChain_of_honChain M xfer roots conj keep positive d lxfer hpc R _ e f
    (honChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h)

/-- **(T2a)** in the setting of (T2). -/
theorem t2a_of_setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    T2a M xfer roots conj keep positive d lxfer hpc hper R (L.map Prod.fst) e f := by
  obtain ⟨-, -, ⟨dd, hdd, hcl⟩, -, -, -, he, -⟩ := id h
  exact t2a_of_honChain M xfer roots conj keep positive d lxfer hpc hper R hdd (fun x => (hcl x).2) _ ⟨he.1.1, he.2.2.1, he.2.1⟩
    (honChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h)

end SymPlGH.Paper.Section15Steps
