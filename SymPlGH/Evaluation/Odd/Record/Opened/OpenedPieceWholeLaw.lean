module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyMirrorPositions

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reader law of a piece from its parts, and the whole fused actions as opened maps (Lemma 15.17)

Lemma 15.17 (the opened reader of a slot is `Θ_i = ∑ₓ R(h_(i,x)) ⊗ ρ_x`), Lemma 15.17 (the reader commutes with
the exterior actions), Section 15.

A map `g` of a word `u` read at the unit as `∑ₓ A_x ⊗ σ_x` satisfies the left reader law `(h ◁ g) W = W g` with a left
action `W` of a word `h` once the passage of `h` moves every reference factor among the factors,
`c⁻¹ (1 ⊗ A_x) c = ∑_z A_z ⊗ B_(z x)`, every `A_x ⊗ 1` passes `W`, and `W` carries `1 ⊗ σ_z` to
`1 ⊗ ∑ₓ B_(z x) ⊗ σ_x` (`RecordDatum.wordRd_whiskerLeft_comm_of_moves`); for factors passing `h` literally the slices
are carried to `1 ⊗ 1_h ⊗ σ_x` (`RecordDatum.wordRd_whiskerLeft_comm_of_passes`). On the right no passage is involved
(`RecordDatum.wordRd_whiskerRight_comm_of_slices`). A factor `R(y)` with `y` central passing the letters of the source
and target words passes every map of words (`RecordDatum.wordMatChart_comm_rightMul`).

The cut reader `φ† (z Θ) φ` of a piece is an opened map (`RecordDatum.wordRd_piece_eq`), so these give the reader laws
of a piece from the parts of its reading (`RecordDatum.pieceLeft_comm_of_moves`, `pieceLeft_comm_of_passes`,
`pieceRight_comm_of_slices`).

The whole turned fused actions of a vacuum are read from opened maps: the action on one letter after the projection
of the vacuum (`RecordDatum.RecordVacua.wholeSideRO`, `wholeSideLO`), placed on the fused pair word as the turned
actions are (`RecordDatum.RecordVacua.wholeFusedLactO`, `wholeFusedRactO`, `wordRd_wholeFusedLactO`,
`wordRd_wholeFusedRactO`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Reference factors passing a word -/

/-- **A matrix on the reference commuting with the passage of a word passes it as itself**, read in `ℂ`:
`c⁻¹ (1 ⊗ M) c = M ⊗ 1`. -/
theorem rightCutMat_wordPassC_of_slotComm {w : List (Fin R.letters)} {M : Matrix R.Reg R.Reg L.K}
    (h : R.SlotComm (wordPassage (R.refPassage laws) w) M) :
    rightCutMat (R.wordPassC laws w) (M.map L.complexEmbedding) =
      M.map L.complexEmbedding ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) ℂ) := by
  have e : rightCutMat (wordPassage (R.refPassage laws) w) M =
      M ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) := by
    unfold SlotComm at h
    rw [rightCutMat, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, RefPassage.cinv_c, Matrix.one_mul]
  change rightCutMat ((wordPassage (R.refPassage laws) w).mapRing L.complexEmbedding) (M.map L.complexEmbedding) = _
  rw [rightCutMat_mapRing, e]
  exact (kron_one_map M).symm

/-! ### Reader laws from reference factors and slices -/

/-! ### The cut reader of a piece -/

/-- **The cut reader of a piece is an opened map**: `φ† (z Θ) φ`. -/
theorem wordRd_piece_eq {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ) {z : R.Reg → L.K}
    (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ) :
    wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ =
      wordRd laws (ocomp laws φ (ocomp laws (ocut R z Θ) (oadj laws φ))) := by
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_ocut hz hΘ) (obimod_oadj laws hφ)) hφ,
    wordRd_ocomp laws (obimod_oadj laws hφ) (obimod_ocut hz hΘ), Category.assoc]

/-- The piece `φ (z Θ) φ*` built from bimodule maps is a bimodule map. -/
theorem obimod_piece {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ) {z : R.Reg → L.K}
    (hz : R.IsCentral z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ) :
    R.OBimod laws (ocomp laws φ (ocomp laws (ocut R z Θ) (oadj laws φ))) :=
  obimod_ocomp hφ (obimod_ocomp (obimod_ocut hz hΘ) (obimod_oadj laws hφ))

/-! ### The whole turned fused actions as opened maps -/

namespace RecordVacua

variable {laws} (X : RecordVacua laws) {d : Fin R.letters} (B : X.BlockLetterActs d) (ξ : L.K)

/-- **The whole turned left action on `d` as an opened map**: the turned action after the projection of the vacuum,
at the scale `ξ`. -/
def wholeSideRO (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OMap (X.host v ++ [d]) [d] :=
  ξ • ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d]))

/-- **The whole turned left action on a fused pair word as an opened map** (Section 15). -/
def wholeFusedLactO (v : X.V) (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b : Bool, R.OMap (X.host v ++ [fusedX R d b, fusedY R d b]) [fusedX R d b, fusedY R d b]
  | true => ocast R (List.append_assoc _ _ _) rfl (otensor laws (X.wholeSideRO B ξ v hH) (oid laws [R.dual d]))
  | false => X.passLeft v (R.dual d) d
      (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (oid laws [R.dual d]) (X.wholeSideRO B ξ v hH)))

variable {X B}

/-- The whole right side action is a bimodule map. -/
theorem obimod_wholeSideRO (hB : B.Obimod) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    R.OBimod laws (X.wholeSideRO B ξ v hH) :=
  obimod_smul ξ (obimod_ocomp (obimod_turnedSideRU hB v hH) (obimod_otensor (X.obimod_e v) (obimod_oid laws _)))

/-- The word reading of the whole right side action is the whole right turned action. -/
theorem wordRd_wholeSideRO (hB : B.Obimod) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    wordRd laws (X.wholeSideRO B ξ v hH) = X.wholeTurnedR B ξ v hH := by
  have hf : R.OBimod laws (ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d]))) :=
    obimod_ocomp (obimod_turnedSideRU hB v hH) (obimod_otensor (X.obimod_e v) (obimod_oid laws _))
  unfold wholeSideRO
  rw [wordRd_smul laws ξ hf (obimod_smul ξ hf), wordRd_ocomp laws (obimod_otensor (X.obimod_e v)
    (obimod_oid laws _)) (obimod_turnedSideRU hB v hH), wordRd_otensor laws (X.obimod_e v) (obimod_oid laws _),
    wordRd_oid, MonoidalCategory.tensorHom_id]

/-- Every whole fused left action is a bimodule map. -/
theorem obimod_wholeFusedLactO (hB : B.Obimod) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) :
    ∀ b, R.OBimod laws (X.wholeFusedLactO B ξ v hH b)
  | true => obimod_ocast (List.append_assoc _ _ _) rfl
      (obimod_otensor (obimod_wholeSideRO ξ hB v hH) (obimod_oid laws _))
  | false => obimod_ocomp (obimod_ocast (List.append_assoc _ _ _).symm rfl
      (obimod_otensor (obimod_oid laws _) (obimod_wholeSideRO ξ hB v hH)))
      (obimod_ocast (List.append_assoc _ _ _) rfl (obimod_otensor (X.obimod_pass v _) (obimod_oid laws _)))

/-- **The whole turned left action on a fused pair word is read from its opened map.** -/
theorem wordRd_wholeFusedLactO (hB : B.Obimod) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (b : Bool) :
    wordRd laws (X.wholeFusedLactO B ξ v hH b) = wholeFusedLact B ξ v hH b := by
  cases b with
  | true =>
    change wordRd laws (ocast R (List.append_assoc (X.host v) [d] [R.dual d]) rfl
      (otensor laws (X.wholeSideRO B ξ v hH) (oid laws [R.dual d]))) =
        pairL (X.wholeTurnedR B ξ v hH) (⟨[R.dual d]⟩ : WordCat laws)
    unfold pairL
    rw [← wordRd_wholeSideRO ξ hB v hH, wordRd_ocast,
      wordRd_otensor laws (obimod_wholeSideRO ξ hB v hH) (obimod_oid laws _), wordRd_oid,
      MonoidalCategory.tensorHom_id]
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  | false =>
    change wordRd laws (X.passLeft v (R.dual d) d _) =
      passAct (y := (⟨[d]⟩ : WordCat laws)) (X.rP v (R.dual d)) (X.wholeTurnedR B ξ v hH)
    unfold passLeft passAct
    rw [← wordRd_wholeSideRO ξ hB v hH,
      wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (X.obimod_pass v _) (obimod_oid laws _)))
        (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_wholeSideRO ξ hB v hH))),
      wordRd_ocast, wordRd_ocast, wordRd_otensor laws (X.obimod_pass v _) (obimod_oid laws _),
      wordRd_otensor laws (obimod_oid laws _) (obimod_wholeSideRO ξ hB v hH), wordRd_oid, wordRd_oid,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
    rw [show (α_ (⟨[R.dual d]⟩ : WordCat laws) (X.rH v) ⟨[d]⟩).hom = 𝟙 _ from rfl, Category.id_comp]
    congr 1

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
