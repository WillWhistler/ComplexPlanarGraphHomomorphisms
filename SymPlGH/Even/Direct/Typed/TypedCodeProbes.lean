module

public import SymPlGH.Even.Direct.EntranceCodes
public import SymPlGH.Problem.Native.NativeMixedSourceProbe

/-!
# The passages of the codes through the strands at every source

Lemma 14.24 (between `P` and `σ_X P` the actual restrictions are used, the restricted code cable on both rails
for every current; the passages
of the codes through the strands: the own rectangle for `Q_s` on its own shore, the opposite
crossings for `Q_(s')`, and for `D_R` the inverse `g⁻¹` on `A_R` and the restriction
`v_a = s_a|_(D A)` on `A_L`). Here the passage of a code through a current is the restriction of
the cable of its passages at the sources of the two rails of the current.

* `codeStrandL t c`, `codeStrandR t c`: the passage `c^t` of the code `c` through `A_L` and through `A_R` at the
  source `t` (through `A_R` at the mirrored source).
* `exists_typedCodeProbes_left`, `exists_typedCodeProbes_right`: probe placements of the three codes through each
  strand at every source whose passages are these matrices.
* `NativeProbePlacement.mixedMatrixProbe_image_saturated`: the cable of two probe placements of one code, one
  through each rail of the matrix host, maps the probe current of every saturated current onto it.
* `NativeBankShoreData.exists_restrictedMixedCodeProbe`: its restriction to the carried atom chart of every current
  of the bank is an actual restricted probe.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeProbePlacement

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
  (A B : NativeProbePlacement R colour embed side probe J)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins

variable {Z : Type} [Fintype Z] [Nonempty I] [Nonempty D]

/-- **The mixed cable of two placements of one code passes every saturated current** (for Lemma 14.24): the cable
whose first rail is the passage of `A` and whose second rail is the genuine mate of the passage of `B` maps the
probe current of a saturated current onto it. -/
theorem mixedMatrixProbe_image_saturated
    (C : NativeUniformCodeModel R side colour embed)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (U : Matrix (I×I) Z ℂ) {mass : ℕ} (positive : 0 < mass)
    (source : NativeAnchoredChannel R host pins embed (normalizedGramChannel U mass))
    (saturation : normalizedGramChannel U mass * C.expectation = normalizedGramChannel U mass)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (s : P.field.K) (live : s ≠ 0)
    (readL : L.table.map embed = embed s •
      (orderedProductChart H J * mixedProbePassage A.passage B.passage * (orderedProductChart J H)ᴴ))
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conjugate (P.block x y))
    (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conjugate (P.leftFields.get m x))
    (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conjugate (P.rightFields.get m x)) :
    (mixedProbePassage A.passage B.passage *ᵥ ·) ''
        (probeCurrent (D := D) (krausColumnSpan U) : Set (D×(I×I) → ℂ)) =
      {v | ∀ j, (fun p => v (p,j)) ∈ krausColumnSpan U} := by
  obtain ⟨jBar,eBar,sBar,L',E',eRead,lRead'⟩ :=
    exists_conjugatedMixedProbeResources colour J A.chartIso A.passage B.passage L A.identity mirror
      embed conjugate compatible edge left right A.identityScale s A.identityLive live A.identityRead readL
  have e (i j) := (congrArg embed (edge i j)).trans (compatible (P.block i j))
  have l (m j) := (congrArg embed (left m j)).trans (compatible (P.leftFields.get m j))
  have r (m j) := (congrArg embed (right m j)).trans (compatible (P.rightFields.get m j))
  exact (C.nativeSaturatedProbeCable_of_placement complete finite A.passage B.passage A.iso A.coiso B.iso B.coiso
    A.hermitian_block A.hostUnit B.hostUnit A.probeUnit B.probeUnit U positive source saturation
    (J.map (starRingEnd ℂ)) jBar E' L' mirror conjugate compatible e l r
    (conjugate A.identityScale) (conjugate s) eBar sBar eRead lRead').2.2

end SymPlGH.TwoSorted.NativeProbePlacement

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I D : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype D] [DecidableEq D] [Nonempty D]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (B : NativeBankShoreData C)
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

local notation "host" => neutralChannelWord side

/-- **A code passes every bank current between two sources** (for Lemma 14.24): for two actual
passages `Va`, `Vb` of a code through the strand of the bank, the restriction of their mixed cable to the carried
atom chart of a current is an actual restricted probe. -/
theorem exists_restrictedMixedCodeProbe (x : B.Label) (Va Vb : NativeProbePlacement R colour embed side probe J) :
    ∃ s : P.field.K, NativeRestrictedProbe R embed host probe
      (C.physicalCarriedAtomChart x.selected.representative B.root) J s
      (restrictProbePassage (C.carriedAtomProbeChart x.selected.representative B.root)
        (mixedProbePassage Va.passage Vb.passage)) := by
  let M := x.selected
  let W := M.representative
  let control := B.control
  have complete := control.complete
  have finite := B.finiteHost
  have e (i j) := embed.injective ((control.edge i j).trans (control.compatible _).symm)
  have lft (m i) := embed.injective ((control.left m i).trans (control.compatible _).symm)
  have rgt (m i) := embed.injective ((control.right m i).trans (control.compatible _).symm)
  obtain ⟨L, lRead⟩ := Va.exists_nativeMixedMatrixProbe Vb complete control.wire control.wireScale control.readWire
  have lLive : control.wireScale ^ 2 * Va.placementScale * Vb.placementScale ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ control.wireScale.ne_zero) Va.placementLive) Vb.placementLive
  have image := Va.mixedMatrixProbe_image_saturated Vb C complete finite
    (leftKrausFactor W (C.codeAtomMatrix.submatrix Prod.swap id)) Nat.one_pos M.channel
    (C.carriedCurrent_absorption W) L _ lLive lRead control.mirror control.conjugate control.compatible e lft rgt
  have chart := (C.carriedCurrent_fullRank B.root W M.iso M.coiso).2
  have vIso := C.carriedAtomProbeChart_isometry W M.iso M.coiso B.root
  have keeps := mixedProbePassage_restrict_keeps _ (C.carriedAtomProbeChart W B.root) chart Va.passage Vb.passage image
  exact ⟨_, Va.restricted_mixed_matrix_probe Vb (C.carriedAtomProbeChart W B.root) vIso keeps L M.projector _ _
    lLive M.projectorScale.ne_zero lRead M.projectorRead⟩

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The passage `c^t` of a code through `A_L` at the source `t`** (Lemma 14.24): the restriction to the
atoms of `Q_R` of the cable of the crossing `s_t` for `Q_R`, the own rectangle for `Q_L`,
and the restriction of `s_t` to the fine classes for `D_R`. -/
def codeStrandL (t : NativeSourceUnit period phasePeriod) : (c : EntranceCode) →
    Matrix (Fin q × EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c × Fin q) ℂ
  | .right => (restrictProbePassage (T.codeAtomProbeChart DR.root)
      (successiveCablePassage (checkerboardSourceCrossing (C.source DL.control t).matrix)
        (checkerboardSourceCrossing (C.source DL.control t).matrix))ᴴ)ᴴ
  | .left => DL.originalOwnCodePassage
  | .classCode => (restrictProbePassage
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).neutralChart
      (checkerboardSourceCrossing (C.source DL.control t).matrixᴴ))ᴴ

/-- **The passage `c^t` of a code through `A_R` at the source `t`** (Lemma 14.24), read at the mirrored source:
the own rectangle for `Q_R`, the restriction to the atoms of `Q_L` of the cable of the mirrored crossing for `Q_L`,
and the inverse `g⁻¹` of the own passage of the fundamental square for `D_R`, the same at every
source. -/
def codeStrandR (t : NativeSourceUnit period phasePeriod) : (c : EntranceCode) →
    Matrix (Fin q × EntranceCodeType D (L := L) (T := T) DR c) (EntranceCodeType D (L := L) (T := T) DR c × Fin q) ℂ
  | .right => DR.originalOwnCodePassage
  | .left => (restrictProbePassage (L.codeAtomProbeChart DL.root)
      (successiveCablePassage (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix)
        (checkerboardSourceCrossing ((C.source DL.control t).mirrorSource DL.control).matrix))ᴴ)ᴴ
  | .classCode => (reverseEndCoarsePassage (rightPowerRightMatrix D.presentation.field.complexEmbedding
      DR.control.conjugate C.fine C.baseStart.val C.baseFinish.val))ᴴ

set_option maxHeartbeats 2000000 in
/-- **The three codes pass `A_L` at every source** (for Lemma 14.24): probe placements through the left strand
whose passages are `codeStrandL t`. -/
theorem exists_typedCodeProbes_left
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) :
    ∃ V : (c : EntranceCode) → NativeProbePlacement D.residuePalette
        (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
        D.presentation.field.complexEmbedding false (entranceCodeWord c) (entranceCodeChart D DL DR C c),
      ∀ c, (V c).passage = codeStrandL D DL DR C t c := by
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  obtain ⟨VL, hVL, -⟩ := DL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨VR, -, -⟩ := DR.exists_originalOwnCodeProbe rRoot rRead
  obtain ⟨TR, hTR⟩ := DR.exists_originalOppositeCodeProbe DL.control (C.source DL.control t) VR
  have finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))).Finite := by
    rw [show operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = (fun _ : Fin 2 => true) from by
      funext i; fin_cases i <;> rfl]
    exact C.finiteR
  obtain ⟨X, hX, -, -⟩ := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
    C.fine).exists_paidOppositeNeutralFineExchange DL.control (C.source DL.control t) finite
  obtain ⟨VD, hVD⟩ := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
    C.fine).exists_originalRightFineProbeAt DR.control DL.control X dRoot dRead
  refine ⟨fun c => match c with
    | .right => TR
    | .left => VL
    | .classCode => VD, fun c => ?_⟩
  cases c
  · exact hTR
  · exact hVL
  · change VD.passage = _
    rw [hVD, hX]
    rfl

set_option maxHeartbeats 2000000 in
/-- **The three codes pass `A_R` at every source** (for Lemma 14.24): probe placements through the right strand
at the mirrored source whose passages are `codeStrandR t`. -/
theorem exists_typedCodeProbes_right
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (t : NativeSourceUnit period phasePeriod) :
    ∃ V : (c : EntranceCode) → NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c),
      ∀ c, (V c).passage = codeStrandR D DL DR C t c := by
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  obtain ⟨VL, -, -⟩ := DL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨VR, hVR, -⟩ := DR.exists_originalOwnCodeProbe rRoot rRead
  obtain ⟨TL, hTL⟩ := DL.exists_originalOppositeCodeProbe DR.control
    ((C.source DL.control t).mirrorSource DL.control) VL
  obtain ⟨X, hX, -⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
  obtain ⟨VD, hVD⟩ := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
    C.fine).exists_originalRightFineProbe DR.control X dRoot dRead
  refine ⟨fun c => match c with
    | .right => VR
    | .left => TL
    | .classCode => VD, fun c => ?_⟩
  cases c
  · exact hVR
  · exact hTL
  · change VD.passage = _
    rw [hVD, hX]
    rfl

end SymPlGH.Record.Direct
