module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedSubCode
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCrossSub
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The passages of a sub-code through words are the compressed passages (Lemma 15.17)

See Lemma 15.17.

The literal exchange compresses to the literal exchange, and compression commutes with the restriction of the host.

For a sub-code `L.subCode Dg` of a new code given at its left letters, opened with the source: the half-passages, the
passages through the letters and words, the passages of the outer codes and the passage through every opened word are
the compressions along `Dg.v` of those of `L` (`subCode_cable`, `subCode_succ_left`, `subCode_succ_right`), and the
passages of `L` keep the range `Dg.v Dg.vᴴ` (`subCode_cable_keep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Compress

variable {X H H' : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']

/-- The compressed passage of `R` by `u` is `(1 ⊗ uᴴ) R (u ⊗ 1)`. -/
theorem cabCompress_eq (u : Matrix H H' ℂ) (R : Matrix (X × H) (H × X) ℂ) :
    cabCompress u R = ((1 : Matrix X X ℂ) ⊗ₖ uᴴ) * R * (u ⊗ₖ (1 : Matrix X X ℂ)) := by
  show ((1 : Matrix X X ℂ) ⊗ₖ u)ᴴ * R * (u ⊗ₖ (1 : Matrix X X ℂ)) = _
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- The literal exchange compresses to the literal exchange. -/
theorem cabCompress_literal (u : Matrix H H' ℂ) (hu : uᴴ * u = 1) :
    cabCompress u (coordinateCodeExchange (D := H) (X := X)) = coordinateCodeExchange (D := H') (X := X) :=
  literal_compress u hu

/-- The adjoint of a passage read through `u` on both sides is the compression of the adjoint. -/
theorem conjTranspose_sandwich (u : Matrix H H' ℂ) (Mx : Matrix (H × X) (X × H) ℂ) :
    ((uᴴ ⊗ₖ (1 : Matrix X X ℂ)) * Mx * ((1 : Matrix X X ℂ) ⊗ₖ u))ᴴ = cabCompress u Mxᴴ := by
  rw [cabCompress_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Compression of the code commutes with the restriction of the host. -/
theorem restrictProbePassage_cabCompress_host {Y : Type} [Fintype Y] [DecidableEq Y] (J : Matrix X Y ℂ)
    (u : Matrix H H' ℂ) (R : Matrix (X × H) (H × X) ℂ) :
    restrictProbePassage J (cabCompress u R) = cabCompress u (restrictProbePassage J R) := by
  refine ext_passageBlock fun b b' => ?_
  rw [restrictProbePassage_block, passageBlock_cabCompress, passageBlock_cabCompress]
  simp only [restrictProbePassage_block, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

end Compress

section SubCode

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

variable (L : LeftOpenedCode S) {k : ℕ} (Dg : SubCodeData L k)
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
  (M : pair.ShoreMatrices C finite S.charts) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

set_option hygiene false in
local notation "OL" => L.toOpenedCode M conj keep xfer

set_option hygiene false in
local notation "OD" => (L.subCode Dg).toOpenedCode M conj keep xfer

/-- The projection of the sub-code is the projection of the code read through `v` (both are `1` on the range). -/
theorem subCode_P : (OD).code.P = Dg.vᴴ * L.code.P * Dg.v := by
  have e : Dg.vᴴ * L.code.P * Dg.v = 1 := by rw [Matrix.mul_assoc, Dg.Pv, Dg.v_iso]
  rw [e]
  rfl

/-- The product of the sub-code is the product of the code read through `v`, scaled by `κ`. -/
theorem subCode_m : (OD).code.m = Dg.κ • (Dg.vᴴ * L.code.m * (Dg.v ⊗ₖ Dg.v)) := by
  have e : Dg.vᴴ * Dg.m₁ * (Dg.v ⊗ₖ Dg.v) = Dg.κ • (Dg.vᴴ * L.code.m * (Dg.v ⊗ₖ Dg.v)) := by
    rw [Dg.hm, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Dg.Qv, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Dg.vQ, Matrix.mul_assoc]
  rw [← e]
  rfl

/-- The passage `passW` of the sub-code is the compressed passage of the code. -/
theorem subCode_passW (g : Charged.KeptGrade period) : (OD).passW g = cabCompress Dg.v (L.passW g) :=
  (cabCompress_eq Dg.v (L.passW g)).symm

/-- The passage `passV` of the sub-code is the compressed restricted probe passage of the code. -/
theorem subCode_passV (g : Charged.KeptGrade period) :
    (OD).passV g = cabCompress Dg.v (restrictProbePassage (srcMat D g) (L.passW g)) :=
  (congrArg (restrictProbePassage (srcMat D g)) (subCode_passW L Dg M conj keep xfer g)).trans
    (restrictProbePassage_cabCompress_host _ _ _)

/-- The passage `passW` of the code is natural for the projection `v vᴴ`. -/
theorem toOpened_passW_keep (g : Charged.KeptGrade period) :
    MatrixPassNatural (L.passW g) (L.passW g) (Dg.v * Dg.vᴴ) := by
  rw [Dg.v_range]; exact Dg.passKeep g

/-- The restricted probe passage of the code is natural for the projection `v vᴴ`. -/
theorem toOpened_passV_keep (g : Charged.KeptGrade period) :
    MatrixPassNatural (restrictProbePassage (srcMat D g) (L.passW g)) (restrictProbePassage (srcMat D g) (L.passW g))
      (Dg.v * Dg.vᴴ) :=
  MatrixPassNatural.restrictProbe (toOpened_passW_keep L Dg g) (srcMat D g)

/-- The passage `passV'` of the sub-code is the compressed passage of the code. -/
theorem subCode_passV' (m : ℕ) : (OD).passV' m = cabCompress Dg.v ((OL).passV' m) := by
  unfold OpenedCode.passV'
  split
  · exact subCode_passV L Dg M conj keep xfer _
  · exact (cabCompress_literal Dg.v Dg.v_iso).symm

/-- The passage `passW'` of the sub-code is the compressed passage of the code. -/
theorem subCode_passW' (m : ℕ) : (OD).passW' m = cabCompress Dg.v ((OL).passW' m) := by
  unfold OpenedCode.passW'
  split
  · exact subCode_passW L Dg M conj keep xfer _
  · exact (cabCompress_literal Dg.v Dg.v_iso).symm

/-- The passage `passV'` of the code is natural for the projection `v vᴴ`. -/
theorem toOpened_passV'_keep (m : ℕ) : MatrixPassNatural ((OL).passV' m) ((OL).passV' m) (Dg.v * Dg.vᴴ) := by
  unfold OpenedCode.passV'
  split
  · exact toOpened_passV_keep L Dg _
  · exact literal_keep _

/-- The passage `passW'` of the code is natural for the projection `v vᴴ`. -/
theorem toOpened_passW'_keep (m : ℕ) : MatrixPassNatural ((OL).passW' m) ((OL).passW' m) (Dg.v * Dg.vᴴ) := by
  unfold OpenedCode.passW'
  split
  · exact toOpened_passW_keep L Dg _
  · exact literal_keep _

/-- The letter passages of the sub-code are the compressed letter passages of the code. -/
theorem subCode_letterPass (a : Fin (Charged.dLetters period)) :
    (OD).letterPass a = cabCompress Dg.v ((OL).letterPass a) := by
  unfold OpenedCode.letterPass chargedSel
  split
  · exact subCode_passV' L Dg M conj keep xfer _
  · exact subCode_passW' L Dg M conj keep xfer _

/-- The letter passages of the code are natural for the projection `v vᴴ`. -/
theorem toOpened_letterPass_keep (a : Fin (Charged.dLetters period)) :
    MatrixPassNatural ((OL).letterPass a) ((OL).letterPass a) (Dg.v * Dg.vᴴ) := by
  unfold OpenedCode.letterPass chargedSel
  split
  · exact toOpened_passV'_keep L Dg M conj keep xfer _
  · exact toOpened_passW'_keep L Dg M conj keep xfer _

/-- The word cables of the code are natural for the projection `v vᴴ`. -/
theorem toOpened_wordCable_keep (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural ((OL).wordCable w) ((OL).wordCable w) (Dg.v * Dg.vᴴ) :=
  listCable_keep _ _ w fun a _ => toOpened_letterPass_keep L Dg M conj keep xfer a

/-- The word cables of the sub-code are the compressed word cables of the code. -/
theorem subCode_wordCable (w : List (Fin (Charged.dLetters period))) :
    (OD).wordCable w = cabCompress Dg.v ((OL).wordCable w) :=
  (listCable_compress _ _ Dg.v Dg.v_iso w (fun a _ => toOpened_letterPass_keep L Dg M conj keep xfer a)
    (fun a _ => (subCode_letterPass L Dg M conj keep xfer a).symm)).symm

/-- The adjoint old mixed passages of the sub-code are the compressed adjoint old mixed passages of
the code. -/
theorem subCode_mixAdj (o : Bool) :
    (oldMix S (OD).code (OD).word (OD).emb o)ᴴ = cabCompress Dg.v (oldMix S L.code L.word L.emb o)ᴴ := by
  exact (congrArg conjTranspose (Dg.oldMix_eq o)).trans (conjTranspose_sandwich Dg.v _)

/-- The adjoint old mixed passages of the code are natural for the projection `v vᴴ`. -/
theorem toOpened_mixAdj_keep (o : Bool) :
    MatrixPassNatural (oldMix S (OL).code (OL).word (OL).emb o)ᴴ (oldMix S (OL).code (OL).word (OL).emb o)ᴴ
      (Dg.v * Dg.vᴴ) := by
  rw [Dg.v_range]; exact Dg.mixKeep o

/-- **The passages of the code through an opened word keep the range of the sub-code.** -/
theorem toOpened_cable_keep (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural ((OL).cable w) ((OL).cable w) (Dg.v * Dg.vᴴ) :=
  MatrixPassNatural.successiveCarrier (MatrixPassNatural.successiveCarrier
    (toOpened_mixAdj_keep L Dg M conj keep xfer false) (toOpened_mixAdj_keep L Dg M conj keep xfer true))
    (toOpened_wordCable_keep L Dg M conj keep xfer w)

/-- **The passage of the sub-code through an opened word is the passage of the code read through `v`.** -/
theorem subCode_cable (w : List (Fin (Charged.dLetters period))) :
    (OD).cable w = cabCompress Dg.v ((OL).cable w) := by
  have e1 := compressPass_successive (successiveCarrierPassage (oldMix S L.code L.word L.emb false)ᴴ
    (oldMix S L.code L.word L.emb true)ᴴ) ((OL).wordCable w) Dg.v Dg.v_iso
    (toOpened_wordCable_keep L Dg M conj keep xfer w)
  have e2 := compressPass_successive (oldMix S L.code L.word L.emb false)ᴴ (oldMix S L.code L.word L.emb true)ᴴ
    Dg.v Dg.v_iso (toOpened_mixAdj_keep L Dg M conj keep xfer true)
  have m0 := subCode_mixAdj L Dg M conj keep xfer false
  have m1 := subCode_mixAdj L Dg M conj keep xfer true
  have c := subCode_wordCable L Dg M conj keep xfer w
  unfold OpenedCode.cable
  rw [m0, m1, c]
  have e3 := e1.trans (congrArg (fun A => successiveCarrierPassage A _) e2)
  exact e3.symm

/-- The successive passage of a letter and then a word for the sub-code is the compressed successive
passage of the code. -/
theorem subCode_succ_left (a : Fin (Charged.dLetters period)) (w : List (Fin (Charged.dLetters period))) :
    successiveCarrierPassage ((OD).letterPass a) ((OD).cable w) =
      cabCompress Dg.v (successiveCarrierPassage ((OL).letterPass a) ((OL).cable w)) := by
  have e := compressPass_successive ((OL).letterPass a) ((OL).cable w) Dg.v Dg.v_iso
    (toOpened_cable_keep L Dg M conj keep xfer w)
  rw [subCode_letterPass L Dg M conj keep xfer a, subCode_cable L Dg M conj keep xfer w]
  exact e.symm

/-- The successive passage of a word and then a letter for the sub-code is the compressed successive
passage of the code. -/
theorem subCode_succ_right (a : Fin (Charged.dLetters period)) (w : List (Fin (Charged.dLetters period))) :
    successiveCarrierPassage ((OD).cable w) ((OD).letterPass a) =
      cabCompress Dg.v (successiveCarrierPassage ((OL).cable w) ((OL).letterPass a)) := by
  have e := compressPass_successive ((OL).cable w) ((OL).letterPass a) Dg.v Dg.v_iso
    (toOpened_letterPass_keep L Dg M conj keep xfer a)
  rw [subCode_letterPass L Dg M conj keep xfer a, subCode_cable L Dg M conj keep xfer w]
  exact e.symm

end SubCode


end SymPlGH.Evaluation.Odd.Record
