module

public import SymPlGH.Evaluation.Odd.Structure.OuterCodeFamily
public import SymPlGH.Evaluation.Odd.Structure.CarrierMagic
public import SymPlGH.Evaluation.Odd.Structure.BlockCommute
public import SymPlGH.Problem.Masked.MaskedHadamardSourceTransport

/-!
# The charged carriers as carriers of the outer code family (Theorem 15.11, Lemma 13.19)

Theorem 15.11 (the charged passages of each outer code through the
charge objects, normal with magic Gram projections, on both shores after the source) and Theorem 15.11
(the mixed half-braids), with Lemma 13.19 (a carrier passed by the codes).

At a support pair of a cyclic datum, for each grade `n`, the right carrier is passed by `O_R` at grade
`n` (its charged passage) and by `O_L` at grade `(N − 1) n` (its charged passage transported through
the normalized source), and the left carrier symmetrically; in these common coordinates both are
carriers of the outer code family (`OddSupportPair.outerCarriers_of_cyclic`): unitary, magic, and
braided with every crossing of the family. The transported passage has normal carrier blocks with
magic Gram projections (`chargedSourceTransport_support`), so its powers are magic too.

`OddSupportPair.outerChargedPassage_dualLaws`: the four charged passages `P_R`, `Q_L` and their
transports `P_L`, `Q_R` have normal carrier blocks with idempotent Grams, the period seam blockwise,
and Hermitian passage blocks at grade one (`ChargedDualLaws`), the hypotheses under which the
carrier at grade `N − 1` is the genuine mate of the carrier at grade one (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ}

/-- The charged passage of a code is magic at grade one. -/
private theorem chargedPassage_magic {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ}
    {S : Finset I} (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) : CheckerboardBlockProjections C.chargedPassage :=
  checkerboardBlockProjections_of_copyNatural _ (C.chargedPassage_unitary F hadamard).1
    (C.chargedPassage_unitary F hadamard).2 (C.chargedPassage_copyNatural F hadamard).1
    (C.chargedPassage_inputSum F hadamard)

/-- The transported charged passage is unitary and magic at every grade. -/
private theorem transported_powers {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ}
    {S : Finset I} (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) (N : ℕ) (positive : 0 < N)
    (seam : carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H)
      C.chargedPassage) N = carrierPowerPassage (transportCodePassage
        (MaskedDoubleHadamardForm.normalizedSource H) C.chargedPassage) 0) (n : ℕ) :
    let Q := carrierPowerPassage (transportCodePassage (MaskedDoubleHadamardForm.normalizedSource H)
      C.chargedPassage) n
    (Qᴴ * Q = 1 ∧ Q * Qᴴ = 1) ∧ CheckerboardBlockProjections Q := by
  intro Q
  have : Nonempty I := ⟨C.anchor.val⟩
  obtain ⟨normal, gram⟩ := F.chargedSourceTransport_support hadamard
  have u := normalizedHadamard_unitary H hadamard
  have magic1 := (chargedPassage_magic C F hadamard).transport_unitary _ u.1 u.2
  have copy := (matrixPassNatural_copyProduct_iff _).mpr magic1.rowProduct
  exact ⟨carrierPowerPassage_unitary _ normal gram n,
    carrierPowerPassage_codeMagic _ normal gram copy magic1.rowSum N positive seam n⟩

set_option maxHeartbeats 2000000 in
/-- **The two charged carriers are carriers of the outer code family**, in common coordinates, at
every grade `n` (`O_R` at `n`, `O_L` at `(N − 1) n`). -/
theorem OddSupportPair.outerCarriers_of_cyclic
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) =
      star (D.presentation.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale n) (n : ℕ) :
    let VR := restrictBetweenCurrentCharts charts.right.classInclusion charts.right.classInclusion
      charts.right.neutralPassage
    let VL := restrictBetweenCurrentCharts charts.left.classInclusion charts.left.classInclusion
      charts.left.neutralPassage
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ∃ (hL : SelfPassageLaws VL) (hR : SelfPassageLaws VR),
      (∃ right : (outerCodeFamily VL VR hL hR).Carrier (Fin q),
        right.pass true = carrierPowerPassage P_R n ∧
          right.pass false = carrierPowerPassage Q_R ((period - 1) * n)) ∧
      ∃ left : (outerCodeFamily VL VR hL hR).Carrier (Fin q),
        left.pass true = carrierPowerPassage P_L n ∧
          left.pass false = carrierPowerPassage Q_L ((period - 1) * n) := by
  intro VR VL P_R P_L Q_L' Q_R
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨hR, hL⟩ := pair.outerSelfLaws_of_cyclic C finite charts conj keep roots
  obtain ⟨⟨_, braidRP, braidRL⟩, ⟨_, braidLQ, braidLR⟩⟩ :=
    pair.selfBraids_of_cyclic C finite charts conj keep roots
  obtain ⟨mixR, mixL⟩ := pair.mixedBraids_of_cyclic C finite charts
  obtain ⟨commR, commL⟩ := pair.chargedBlocks_commute_of_cyclic C finite charts n
  obtain ⟨entR, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨magicR, _⟩ := pair.chargedPowers_magic_of_cyclic C finite charts n
  obtain ⟨_, magicL⟩ := pair.chargedPowers_magic_of_cyclic C finite charts ((period - 1) * n)
  have : Nonempty pair.rightSupport := pair.right.rightSupport_nonempty.to_subtype
  have unitR := carrierPowerPassage_unitary P_R entR.normal entR.magic n
  have unitL := carrierPowerPassage_unitary Q_L' entL.normal entL.magic ((period - 1) * n)
  obtain ⟨unitPL, magicPL⟩ := transported_powers charts.right charts.rightForm hadamard period
    C.entryPositive entR.seamSource n
  obtain ⟨unitQR, magicQR⟩ := transported_powers charts.left charts.leftForm hadamard.transpose period
    C.entryPositive entL.seamSource ((period - 1) * n)
  refine ⟨hL, hR, ⟨⟨fun s => match s with
      | false => carrierPowerPassage Q_R ((period - 1) * n)
      | true => carrierPowerPassage P_R n, ?_, ?_, ?_⟩, rfl, rfl⟩,
    ⟨fun s => match s with
      | false => carrierPowerPassage Q_L' ((period - 1) * n)
      | true => carrierPowerPassage P_L n, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro s; cases s
    · exact unitQR
    · exact unitR
  · intro s; cases s
    · exact magicQR
    · exact magicR
  · intro s t; cases s <;> cases t
    · exact braidLR ((period - 1) * n)
    · exact probeHalfBraid_literal_of_commute fun a c b d => (commR b d a c).symm
    · exact mixR n
    · exact braidRP n
  · intro s; cases s
    · exact unitL
    · exact unitPL
  · intro s; cases s
    · exact magicL
    · exact magicPL
  · intro s t; cases s <;> cases t
    · exact braidLQ ((period - 1) * n)
    · exact probeHalfBraid_literal_of_commute fun a c b d => (commL b d a c).symm
    · exact mixL n
    · exact braidRL n

/-- **The laws of a charged passage at the period `N`** (for Lemma 15.17): normal carrier blocks
with idempotent Grams, the period seam on every block, and Hermitian passage blocks at grade one. -/
structure ChargedDualLaws {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
    (T : Matrix (X × Dc) (Dc × X) ℂ) (N : ℕ) : Prop where
  normal : ∀ y x, (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x =
    carrierCodePassageBlock T y x * (carrierCodePassageBlock T y x)ᴴ
  idem : ∀ y x, ((carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) *
      ((carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x) =
    (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x
  seam : ∀ y x, supportedCarrierPower (carrierCodePassageBlock T y x) N =
    supportedCarrierPower (carrierCodePassageBlock T y x) 0
  herm : ∀ a c, (passageBlock (carrierPowerPassage T 1) a c).IsHermitian

private theorem chargedDualLaws_of {X Dc : Type} [Fintype X] [DecidableEq X] [Fintype Dc] [DecidableEq Dc]
    {T : Matrix (X × Dc) (Dc × X) ℂ} {N : ℕ}
    (normal : ∀ y x, (carrierCodePassageBlock T y x)ᴴ * carrierCodePassageBlock T y x =
      carrierCodePassageBlock T y x * (carrierCodePassageBlock T y x)ᴴ)
    (gram : CheckerboardBlockProjections (carrierSupportPassage (carrierCodePassageBlock T)))
    (seam : carrierPowerPassage T N = carrierPowerPassage T 0)
    (magic : CheckerboardBlockProjections (carrierPowerPassage T 1)) : ChargedDualLaws T N where
  normal := normal
  idem y x := by
    have h := gram.idempotent y x
    rw [carrierSupportPassage_block] at h
    exact h
  seam y x := by
    have h := congrArg (fun M => carrierCodePassageBlock M y x) seam
    simpa only [carrierPowerPassage_block] using h
  herm := magic.hermitian

set_option maxHeartbeats 2000000 in
/-- **(for Lemma 15.17) for the four charged passages of a support pair**: `P_R`, `Q_L` and their
transports through the normalized source satisfy `ChargedDualLaws` at the period. -/
theorem OddSupportPair.outerChargedPassage_dualLaws
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period))
    (charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport) :
    let P_R := charts.right.chargedPassage
    let P_L := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)) P_R
    let Q_L := charts.left.chargedPassage
    let Q_R := transportCodePassage (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ) Q_L
    ChargedDualLaws P_R period ∧ ChargedDualLaws Q_L period ∧ ChargedDualLaws P_L period ∧
      ChargedDualLaws Q_R period := by
  intro P_R P_L Q_L Q_R
  obtain ⟨a, _⟩ := pair.right.rightSupport_nonempty
  have positive : 0 < q := a.pos
  have hadamard := core_isHadamard_of_cyclic C positive
  obtain ⟨entR, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨magicR, magicL⟩ := pair.chargedPowers_magic_of_cyclic C finite charts 1
  obtain ⟨normalPL, gramPL⟩ := charts.rightForm.chargedSourceTransport_support hadamard
  obtain ⟨normalQR, gramQR⟩ := charts.leftForm.chargedSourceTransport_support hadamard.transpose
  obtain ⟨_, magicPL⟩ := transported_powers charts.right charts.rightForm hadamard period
    C.entryPositive entR.seamSource 1
  obtain ⟨_, magicQR⟩ := transported_powers charts.left charts.leftForm hadamard.transpose period
    C.entryPositive entL.seamSource 1
  exact ⟨chargedDualLaws_of entR.normal entR.magic entR.seam magicR,
    chargedDualLaws_of entL.normal entL.magic entL.seam magicL,
    chargedDualLaws_of normalPL gramPL entR.seamSource magicPL,
    chargedDualLaws_of normalQR gramQR entL.seamSource magicQR⟩

end SymPlGH.Evaluation.Odd
