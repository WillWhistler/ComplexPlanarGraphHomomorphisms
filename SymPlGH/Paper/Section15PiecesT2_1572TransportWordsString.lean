module

public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsPass
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordString
public import SymPlGH.Paper.Section15Lemma1575AssemblyChain

/-!
# Lemma 15.75 (T2a): the transport along a string exists for the lifts with their passages

For lifts with their passages, passed by the lifts (`LiftDatum`; one bundle, or the product over `𝒩` of the lifts
of a word):

* `datum_onePieceRule`: the rule through one piece read without the cuts, from the rule on the cut piece;
* `datumStrRule_exists_hon`: **the transport along a string exists**, along a chain of cuts reached with the charts of
  the cut letters onto their algebras, and its right multiplication is a map of the lifts lying in every class of maps
  that contains `g` and is kept by the transport through one piece and by multiples.

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece* and *properties* (letter by letter, (L1)).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "ZA" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₀" => doubledCarrier M xfer roots conj keep positive d lxfer hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)

local notation "DW" => strType q [false, true]

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable {M xfer roots conj keep positive d lxfer hpc R}

/-- **The rule through one piece, read without the cuts**, for lifts with their passages: for a map `g` of bimodules
and its transport `n` through the cut piece `eG`,
`R_{X′,Y}(g ⊗ 1)(L_e ⊗ 1 ⊗ 1) = (1_{Vᵛ V} ⊗_𝒩 n) R_{X,Y}(L_e ⊗ 1 ⊗ 1)`. -/
theorem datum_onePieceRule (x : Cs.X pieceSort) {X X' : TransportDatum M xfer roots conj keep positive d lxfer hpc R}
    (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) (n : X'.Y → X.Y → (Fin k → ℂ)) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hgl : ∀ z, g * (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) =
      (leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * g)
    (hgr : ∀ w, g * datumRight X w = datumRight X' w * g)
    (hT : TransportRel (rightActLin M xfer roots conj keep positive d lxfer hpc R)
      (leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (datumCutPass X x e) (datumCutPass X' x e) (g ⊗ₖ (1 : Matrix DW DW ℂ)) n) :
    datumPiecePass X'.toPassDatum x * (g ⊗ₖ (1 : Matrix DW DW ℂ)) *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) (rightMulMat (frobRegAlg R) n) *
          datumPiecePass X.toPassDatum x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
  set G := pieceProj M xfer roots conj keep positive d lxfer hpc R x with hG
  set P := datumPiecePass X.toPassDatum x
  set P' := datumPiecePass X'.toPassDatum x
  set Le := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)
  set Le' := (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)
  set Q := leftCut M xfer roots conj keep positive d lxfer hpc R e G
  set AC := afterCarrier (R.carrierPass X.V) G
  set AC' := afterCarrier (R.carrierPass X'.V) G
  have hGl : ∀ z, numLeft M xfer roots conj keep positive d lxfer hpc R z * G =
      G * numLeft M xfer roots conj keep positive d lxfer hpc R z := fun z =>
    numLeft_pieceProj_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hGr : ∀ z, G * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * G := fun z =>
    pieceProj_numRight_comm M xfer roots conj keep positive d lxfer hpc R x z
  have hQr : ∀ z, Q * numRight M xfer roots conj keep positive d lxfer hpc R z =
      numRight M xfer roots conj keep positive d lxfer hpc R z * Q := fun z =>
    leftCut_comm_numRight M xfer roots conj keep positive d lxfer hpc R hGr z
  have hcut : ∀ Xd : TransportDatum M xfer roots conj keep positive d lxfer hpc R,
      datumCutPass Xd x e = datumPiecePass Xd.toPassDatum x *
        ((leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix Xd.Y Xd.Y ℂ)) ⊗ₖ (1 : Matrix DW DW ℂ)) := by
    intro Xd
    have i1 := datumPiecePass_intertwine_left Xd.toPassDatum x e
    have r1 := (datumPiecePass_ranges Xd.toPassDatum x).1
    unfold datumCutPass
    rw [i1, show leftCut M xfer roots conj keep positive d lxfer hpc R e (pieceProj M xfer roots conj keep positive d lxfer hpc R x) =
      numLeft M xfer roots conj keep positive d lxfer hpc R e * G from rfl, ← kronOne_mul_kronOne, Matrix.mul_assoc, r1]
  have hLeh : Leᴴ = Le := by
    simp only [Le, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, he.2.2]
  have hLei : Le * Le = Le := by
    simp only [Le, kronOne_mul_kronOne, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), he.2.1]
  have hPi : Pᴴ * P = AC := (datumPiecePass_unitary X.toPassDatum x).1
  have hLeP : Le * AC = AC * Le := (datum_afterCarrier_leftAct_comm X x e).symm
  have hgLe : Le' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) = (g ⊗ₖ (1 : Matrix DW DW ℂ)) * Le := by
    simp only [Le, Le', kronOne_mul_kronOne, hgl]
  have hgPi : (g ⊗ₖ (1 : Matrix DW DW ℂ)) * AC = AC' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) :=
    kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ g hgr G (fun z => (hGl z).symm)
  have hr' : P' * AC' = P' := (datumPiecePass_ranges X'.toPassDatum x).2
  have hQ1 : (Q ⊗ₖ (1 : Matrix X.Y X.Y ℂ)) * (P * Le) = P * Le := by
    rw [← hcut X]; unfold datumCutPass
    rw [← Matrix.mul_assoc, kronOne_mul_kronOne,
      leftCut_idem M xfer roots conj keep positive d lxfer hpc R (pieceProj_idem M xfer roots conj keep positive d lxfer hpc R x) hGl he]
  have hT' := hT
  unfold TransportRel at hT'
  rw [hcut X, hcut X', Matrix.conjTranspose_mul, hLeh, Matrix.mul_assoc Le, ← Matrix.mul_assoc Pᴴ, hPi,
    ← Matrix.mul_assoc Le, hLeP, Matrix.mul_assoc _ Le Le, hLei,
    besideR_eq_cut_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R Q hQr n] at hT'
  have hcomm := kron_mul_carriedPast M xfer roots conj keep positive d lxfer hpc R _ _ Q hQr (rightMulMat (frobRegAlg R) n)
    (rightMulMat_leftLinear M xfer roots conj keep positive d lxfer hpc R n)
  have step1 : P' * Le' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (AC * Le) = P' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * Le := by
    calc P' * Le' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (AC * Le)
        = P' * (Le' * (g ⊗ₖ (1 : Matrix DW DW ℂ))) * (AC * Le) := by simp only [Matrix.mul_assoc]
      _ = P' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * (Le * AC) * Le := by rw [hgLe]; simp only [Matrix.mul_assoc]
      _ = P' * ((g ⊗ₖ (1 : Matrix DW DW ℂ)) * AC) * (Le * Le) := by rw [hLeP]; simp only [Matrix.mul_assoc]
      _ = P' * AC' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * Le := by rw [hgPi, hLei]; simp only [Matrix.mul_assoc]
      _ = P' * (g ⊗ₖ (1 : Matrix DW DW ℂ)) * Le := by rw [hr']
  have step2 : (Q ⊗ₖ (1 : Matrix X'.Y X'.Y ℂ)) * carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀)
      (rightMulMat (frobRegAlg R) n) * P * Le =
      carriedPast M xfer roots conj keep positive d lxfer hpc R (V₀) (rightMulMat (frobRegAlg R) n) * P * Le := by
    rw [hcomm, Matrix.mul_assoc, Matrix.mul_assoc, hQ1, ← Matrix.mul_assoc]
  rw [← step1, hT', ← Matrix.mul_assoc, step2]

/-- **The transport along a string exists** (Lemma 15.75 (T2a), letter by letter), for lifts with their passages,
passed by the lifts: for a map `g` of the lifts and a chain of cuts reached with the charts of the cut letters onto
their algebras, the transport rule along the string has a solution `n` whose right multiplication is a map of the
lifts; it lies in every class `Rl` of maps that contains `g` and is kept by the transport through one piece and by
multiples. -/
theorem datumStrRule_exists_hon {X X' : LiftDatum M xfer roots conj keep positive d lxfer hpc R}
    (Rl : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ → Prop)
    (hRl : ∀ (x : Cs.X pieceSort) (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ),
      IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g →
      Rl g → Rl (datumTransport X.toTransportDatum X'.toTransportDatum x g))
    (hRs : ∀ (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ) (a : ℂ), Rl g → Rl (a • g))
    {dd : ℂ} (hdd : dd ≠ 0)
    (hcl : ∀ x : Cs.X pieceSort, SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (V₀) *
        pieceProj M xfer roots conj keep positive d lxfer hpc R x * (R.carrierPass (V₀))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R
        (pieceProj M xfer roots conj keep positive d lxfer hpc R x))) :
    ∀ (xs : List (Cs.X pieceSort)) (e f : Fin k → ℂ) (g : Matrix (Fin k × X'.Y) (Fin k × X.Y) ℂ),
      IsDatumLiftMap X.toTransportDatum X'.toTransportDatum g → Rl g →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e →
      HonChain M xfer roots conj keep positive d lxfer hpc R xs e f →
      ∃ n : X'.Y → X.Y → (Fin k → ℂ),
        DatumStrRule M xfer roots conj keep positive d lxfer hpc R X.toPassDatum X'.toPassDatum xs g n e ∧
        IsDatumLiftMap X.toTransportDatum X'.toTransportDatum (rightMulMat (frobRegAlg R) n) ∧
        Rl (rightMulMat (frobRegAlg R) n)
  | [], e, f, g, hg, hR, he, _ => by
    refine ⟨fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit, ?_⟩
    have hgeq := eq_rightMulMat_of_leftLinear (frobRegAlg R) (frobRegAlg_mul_unit R) g hg.left
    have h0 := datumStrRule_nil M xfer roots conj keep positive d lxfer hpc R X.toPassDatum X'.toPassDatum
      (fun x' x => sliceBlock g x' x *ᵥ (frobRegAlg R).unit) e
    rw [← hgeq] at h0 ⊢
    exact ⟨h0, hg, hR⟩
  | x :: xs, e, f, g, hg, hR, he, ⟨hon, e', ⟨he', hsp, hc⟩, hch'⟩ => by
    obtain ⟨n1, hT, hT1, hC1⟩ := datum_onePiece_transportRel_isDatumLiftMap x hg he he' hsp hc hon hdd (hcl x)
    have hR1 : Rl (rightMulMat (frobRegAlg R) n1) := by
      rw [hT1]; exact hRs _ _ (hRl x g hg hR)
    have h1 := datum_onePieceRule x g n1 he hg.left hg.right hT
    obtain ⟨n2, h2, hC2, hR2⟩ := datumStrRule_exists_hon Rl hRl hRs hdd hcl xs e' f _ hC1 hR1 he' hch'
    exact ⟨n2, datumStrRule_cons M xfer roots conj keep positive d lxfer hpc R x xs g n1 n2 hc he'.1 h1 h2
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X.toPassDatum xs)
      (datumStringPass_leftLinear_assoc M xfer roots conj keep positive d lxfer hpc R X'.toPassDatum xs)
      (besideStr_leftLinear M xfer roots conj keep positive d lxfer hpc R xs.length n2), hC2, hR2⟩

end SymPlGH.Paper.Section15Steps
