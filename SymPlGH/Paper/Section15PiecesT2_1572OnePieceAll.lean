module

public import SymPlGH.Paper.Section15Lemma1575ReadingOne
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsExists
public import SymPlGH.Paper.Section15PiecesT2_1572TransportWordsString
public import SymPlGH.Paper.Section15Lemma1575AssemblyDefs
public import SymPlGH.Paper.Section15PiecesT2_1572DualWordCount

/-!
# Lemma 15.75 (T2a): the transport through every piece at the lifts of words, in the setting of (T2)

* `isNumberedCutUnder_of_unit`: a cut of `𝒞` under `1` below a projection `k` of `𝒞` is a cut under `k`;
* `leftCut_ne_zero_of_le_leftEndProj`: a nonzero central projection below the left end projection `sp′` of a piece does
  not annihilate it;
* `onePieceWordTransport_of_setting`, `onePieceAll_of_setting`: **in the setting of (T2), every map of the lifts of
  words has a transport through every piece at every cut of the chains, again a map of the lifts of words**, from the
  chart of the cut piece onto its algebra and the closure `d L_{sp}` of the piece from the left;
* `onePieceWordTransport_of_atoms`, `onePieceAtoms_of_setting`: the same at every edge `eG = Gẽ` between atoms of `𝒞`
  (the inequalities `e ≤ sp′`, `ẽ ≤ sp` read off the atoms when `eG ≠ 0`; the transport `0` when `eG = 0`).

Paper: Lemma 15.75 (T2a), the proof, *the transport through one piece*, (15.tpt), (15.tpt-rule); Lemma 15.72(ii),
(iii); (15.chartonto).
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
local notation "GX" => fun (x : Cs.X pieceSort) => pieceProj M xfer roots conj keep positive d lxfer hpc R x

set_option quotPrecheck false in
set_option hygiene false in
local notation "CC" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

variable {M xfer roots conj keep positive d lxfer hpc hper R}

/-- **A cut of `𝒞` under `1` below a projection `k` is a cut under `k`** (Lemma 15.72(iii)): the minimality does not
depend on `k`. -/
theorem isNumberedCutUnder_of_unit {O : OuterOpening (shoreFamily M)} {kk e : Fin k → ℂ}
    (he : CC O (frobRegAlg R).unit e) (hle : regAlgProd (frobRegAlg R) e kk = e) : CC O kk e :=
  ⟨he.1, he.2.1, he.2.2.1, hle, he.2.2.2.2⟩

/-- **A nonzero central projection below the left end projection `sp′` of a piece does not annihilate it**: `eG ≠ 0`. -/
theorem leftCut_ne_zero_of_le_leftEndProj (x : Cs.X pieceSort) {e : Fin k → ℂ}
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e) (hne : e ≠ 0)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e) :
    leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) ≠ 0 :=
  fun h0 => hne ((leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R (GX x)).2.2 e he hle h0)

/-- **The transport through one piece at the lifts of words** (Lemma 15.75 (T2a), the proof, *the transport through
one piece*): at a cut `e` of `𝒞` under `1` and under the left end projection of the piece, with `eG = Gẽ` and `ẽ`
under its right end projection, from the chart of the cut piece onto its algebra and the closure `d L_{sp}` of the
piece from the left (`d ≠ 0`), every map of the lifts of words has a transport through the piece, again a map of the
lifts of words. -/
theorem onePieceWordTransport_of_chart {O : OuterOpening (shoreFamily M)}
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O) {dd : ℂ} (hdd : dd ≠ 0)
    (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (x : Cs.X pieceSort) {e e' : Fin k → ℂ}
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        GX x * (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (he : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (he' : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e')
    (hu : CC O (frobRegAlg R).unit e)
    (hle : regAlgProd (frobRegAlg R) e (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e)
    (hsp : regAlgProd (frobRegAlg R) e' (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = e')
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R e (GX x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R e' (GX x)) :
    OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' e := by
  intro g hg
  have hgD := isDatumLiftMap_of_isWordLiftMap hper hg
  have hne := leftCut_ne_zero_of_le_leftEndProj x he hu.2.2.2.2.1 hle
  obtain ⟨n, hn, hT, hD⟩ := datum_onePiece_transportRel_isDatumLiftMap
    (X := (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B).toLiftDatum)
    (X' := (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B').toLiftDatum) x
    hgD he he' hsp hcut (hon x e (isNumberedCutUnder_of_unit hu hle) hne) hdd hL
  have hR : DatumRealisable hper (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B)
      (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') (rightMulMat (frobRegAlg R) n) := by
    rw [hT]
    exact datumRealisable_smul hper _ _ (datumRealisable_transport hper
      (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B)
      (RealDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x hg.1) _
  refine ⟨n, ?_, isWordLiftMap_of_isDatumLiftMap hper hR hD⟩
  have h14 := datum_onePieceRule (X := (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B).toTransportDatum)
    (X' := (LiftDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B').toTransportDatum) x g n he hgD.left hgD.right hn
  convert h14 using 2 <;> rfl

/-- **In the setting of (T2), every map of the lifts of words has a transport through every piece at every cut of the
chains** (Lemma 15.75 (T2a), the proof, *the transport through one piece*), again a map of the lifts of words. -/
theorem onePieceAll_of_setting {O : OuterOpening (shoreFamily M)} {L : List (Cs.X pieceSort × (Fin k → ℂ))}
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f) :
    OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O := by
  obtain ⟨_, _, ⟨dd, hdd, hcl⟩, hon, _⟩ := h
  intro B B' x e e' he he' hu hle hsp hcut
  exact onePieceWordTransport_of_chart hon hdd B B' x (hcl x).2 he he' hu hle hsp hcut

/-- **The transport through one piece at every edge between atoms of `𝒞`** (Lemma 15.75 (T2a), (T2b), (v)): at atoms
`e`, `ẽ` of `𝒞` with `eG = Gẽ`, every map of the lifts of words has a transport through the piece, again a map of the
lifts of words; when `eG ≠ 0` the atoms lie below the end projections of the piece, and when `eG = 0` the transport is
`0`. -/
theorem onePieceWordTransport_of_atoms {O : OuterOpening (shoreFamily M)}
    (hon : PieceChartOnto M xfer roots conj keep positive d lxfer hpc R O) {dd : ℂ} (hdd : dd ≠ 0)
    (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) (x : Cs.X pieceSort) {i j : Fin k → ℂ}
    (hL : SymPlGH.Evaluation.Odd.Codes.ptrL (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc) *
        GX x * (R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc))ᴴ) =
      dd • leftMulR (frobRegAlg R) (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)))
    (hi : CC O (frobRegAlg R).unit i) (hj : CC O (frobRegAlg R).unit j)
    (hcut : leftCut M xfer roots conj keep positive d lxfer hpc R i (GX x) =
      rightCut M xfer roots conj keep positive d lxfer hpc R j (GX x)) :
    OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' i := by
  have hec : ∀ {z}, CC O (frobRegAlg R).unit z → IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R z :=
    fun hz => ⟨hz.1.1, hz.2.2.1, hz.2.1⟩
  by_cases hz : leftCut M xfer roots conj keep positive d lxfer hpc R i (GX x) = 0
  · intro g hg
    have hgD := isDatumLiftMap_of_isWordLiftMap hper hg
    have hW0 : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
        (0 : Matrix (Fin k × wordL M xfer roots conj keep positive d hpc B') (Fin k × wordL M xfer roots conj keep positive d hpc B) ℂ) := by
      have h0 := isWordLiftMap_of_isDatumLiftMap hper (Or.inl (zero_smul ℂ g)) (hgD.smul 0)
      rwa [zero_smul] at h0
    have hrm : rightMulMat (frobRegAlg R) (fun (_ : wordL M xfer roots conj keep positive d hpc B')
        (_ : wordL M xfer roots conj keep positive d hpc B) => (0 : Fin k → ℂ)) = 0 := by
      unfold rightMulMat
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      have : rightMulR (frobRegAlg R) (0 : Fin k → ℂ) = 0 := by ext i a; simp [rightMulR]
      rw [this, Matrix.zero_kronecker]
    refine ⟨fun _ _ => 0, ?_, by rw [hrm]; exact hW0⟩
    have hgl : g * (leftMulR (frobRegAlg R) i ⊗ₖ
        (1 : Matrix (wordL M xfer roots conj keep positive d hpc B) (wordL M xfer roots conj keep positive d hpc B) ℂ)) =
        (leftMulR (frobRegAlg R) i ⊗ₖ
          (1 : Matrix (wordL M xfer roots conj keep positive d hpc B') (wordL M xfer roots conj keep positive d hpc B') ℂ)) * g :=
      hg.2.1 i
    have hGN : (GX x ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B')
        (wordL M xfer roots conj keep positive d hpc B') ℂ)) *
        ((numRight M xfer roots conj keep positive d lxfer hpc R j ⊗ₖ (1 : Matrix (wordL M xfer roots conj keep positive d hpc B')
          (wordL M xfer roots conj keep positive d hpc B') ℂ)) *
          datumPiecePass (PassDatum.ofWord M xfer roots conj keep positive d lxfer hpc R B') x) = 0 := by
      rw [← Matrix.mul_assoc, kronOne_mul_kronOne,
        show pieceProj M xfer roots conj keep positive d lxfer hpc R x * numRight M xfer roots conj keep positive d lxfer hpc R j =
          rightCut M xfer roots conj keep positive d lxfer hpc R j (GX x) from rfl, ← hcut, hz, Matrix.zero_kronecker,
        Matrix.zero_mul]
    rw [hrm, carriedPast_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc, kronOne_mul_kronOne, hgl,
      ← kronOne_mul_kronOne, ← Matrix.mul_assoc,
      wordPiecePass_mul_cut M xfer roots conj keep positive d lxfer hpc R x B' hcut, hGN, Matrix.zero_mul]
  · have hreal : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z →
        InNumberedC M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc) R O z :=
      fun z hz => realisableCentralProj_inNumberedC_of_nonempty M xfer roots conj keep positive d lxfer hpc hper
        ⟨Sum.inr (Sum.inl ()), partCFamily_bundle_nonempty M xfer roots conj keep positive d hpc _⟩ R O hz
    have hle : regAlgProd (frobRegAlg R) i (leftEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = i := by
      rw [mirror_atom_left M xfer roots conj keep positive d lxfer hpc R O hi x
        (hreal _ (leftEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)), ite_eq_right hz]
    have hsp : regAlgProd (frobRegAlg R) j (rightEndProj M xfer roots conj keep positive d lxfer hpc R (GX x)) = j := by
      rw [mirror_atom_right M xfer roots conj keep positive d lxfer hpc R O hj x
        (hreal _ (rightEndProj_realisable M xfer roots conj keep positive d lxfer hpc hper R x)), ite_eq_right (hcut ▸ hz)]
    exact onePieceWordTransport_of_chart hon hdd B B' x hL (hec hi) (hec hj) hi hle hsp hcut

/-- **In the setting of (T2), every map of the lifts of words has a transport through every piece at every edge
between atoms of `𝒞`** (Lemma 15.75 (T2a), (T2b), (v)), again a map of the lifts of words. -/
theorem onePieceAtoms_of_setting {O : OuterOpening (shoreFamily M)} {L : List (Cs.X pieceSort × (Fin k → ℂ))}
    {k₀ e f : Fin k → ℂ} (h : T2Setting M xfer roots conj keep positive d lxfer hpc hper R O L k₀ e f)
    (B B' : List (LiftObj M xfer roots conj keep positive d hpc)) :
    ∀ (x : Cs.X pieceSort) (i j : Fin k → ℂ), CC O (frobRegAlg R).unit i → CC O (frobRegAlg R).unit j →
      leftCut M xfer roots conj keep positive d lxfer hpc R i (GX x) =
        rightCut M xfer roots conj keep positive d lxfer hpc R j (GX x) →
      OnePieceWordTransport M xfer roots conj keep positive d lxfer hpc hper R x B B' i := by
  obtain ⟨_, _, ⟨dd, hdd, hcl⟩, hon, _⟩ := h
  intro x i j hi hj hcut
  exact onePieceWordTransport_of_atoms hon hdd B B' x (hcl x).2 hi hj hcut

end SymPlGH.Paper.Section15Steps
