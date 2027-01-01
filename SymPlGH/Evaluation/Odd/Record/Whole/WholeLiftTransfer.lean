module

public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Record maps reading as a vacuum block

Lemmas 15.16 and 15.17 (the dagger Frobenius laws of the whole lifted vacuum),
Lemma 15.17 (the cut by a central support).

Record maps of a word whose readings are the projection, the product multiplied by `√b`, the unit divided by `√b` and
the self-passage of a vacuum block of dimension `b²` of the opened words, supported on a central projection
(`BlockReads`), satisfy the record forms of the laws of a whole lift: the range, the supports of the product and the
unit, associativity, the two unit laws, the Frobenius law, the loops `b` of the product and of the unit, and the
separability law.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)
open SymPlGH.Evaluation.Odd.Structure (RangeBlockAt)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **Record maps reading as a vacuum block at the standard scaling** (Lemma 15.17): for a vacuum block of the opened
words of dimension `b²` supported on a central projection, the range projection, the product multiplied by `√b`, the
unit divided by `√b` and the self-passage. -/
structure BlockReads {w : List (Fin R.letters)} {z : R.Reg → L.K} {hz : R.IsCentral z}
    (B : RangeBlockAt (wordDagger laws) (⟨w⟩ : WordCat laws) (wordCentral laws hz)) (b : ℕ) (s : L.K)
    (P : R.OMap w w) (M : R.OMap (w ++ w) w) (U : R.OMap [] w) (S : R.OMap (w ++ w) (w ++ w)) : Prop where
  obimod_P : R.OBimod laws P
  obimod_M : R.OBimod laws M
  obimod_U : R.OBimod laws U
  obimod_S : R.OBimod laws S
  b_pos : 0 < b
  dB_eq : B.dB = (b : ℝ) ^ 2
  s_eq : L.complexEmbedding s = ((Real.sqrt b : ℝ) : ℂ)
  read_P : wordRd laws P = B.e
  read_M : wordRd laws M = L.complexEmbedding s • B.mul
  read_U : wordRd laws U = (L.complexEmbedding s)⁻¹ • B.unit
  read_S : wordRd laws S = B.self

/-- Closes bimodule conditions of composites of the bimodule maps of the context. -/
local macro "obimod_ctx" : tactic =>
  `(tactic| (repeat' (first
    | with_reducible assumption | with_reducible apply obimod_ocomp | with_reducible apply obimod_otensor
    | with_reducible apply obimod_ocast | with_reducible apply obimod_oadj | with_reducible apply obimod_oid)))

namespace BlockReads

variable {w : List (Fin R.letters)} {z : R.Reg → L.K} {hz : R.IsCentral z}
  {B : RangeBlockAt (wordDagger laws) (⟨w⟩ : WordCat laws) (wordCentral laws hz)} {b : ℕ} {s : L.K}
  {P : R.OMap w w} {M : R.OMap (w ++ w) w} {U : R.OMap [] w} {S : R.OMap (w ++ w) (w ++ w)}

private theorem smul_tensorHom' {X Y X' Y' : WordCat laws} (c : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    MonoidalCategory.tensorHom_def]

private theorem tensorHom_smul' {X Y X' Y' : WordCat laws} (c : ℂ) (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    MonoidalCategory.tensorHom_def]

variable (h : BlockReads B b s P M U S)
include h

/-- The complex image of the scale is nonzero. -/
theorem c_ne_zero : L.complexEmbedding s ≠ 0 := by
  rw [h.s_eq, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.2 (Nat.cast_pos.2 h.b_pos)).ne'

/-- The adjoint of the multiple of `f` by the complex image of the scale is the same multiple of
    the adjoint. -/
theorem adjoint_smul (f : (⟨w⟩ : WordCat laws) ⊗ ⟨w⟩ ⟶ ⟨w⟩) :
    (wordDagger laws).adjoint (L.complexEmbedding s • f) = L.complexEmbedding s • (wordDagger laws).adjoint f := by
  rw [LinearMap.map_smulₛₗ, h.s_eq, Complex.conj_ofReal]

/-- The transferred projection is idempotent. -/
theorem proj_idem : ocomp laws P P = P := by
  have hP := h.obimod_P
  refine wordRd_injective laws (by obimod_ctx) hP ?_
  rw [wordRd_ocomp laws hP hP, h.read_P, B.e_idem]

/-- The transferred projection is self-adjoint. -/
theorem proj_adj : oadj laws P = P := by
  have hP := h.obimod_P
  refine wordRd_injective laws (by obimod_ctx) hP ?_
  rw [wordRd_oadj laws hP, h.read_P, B.e_adj]

/-- The transferred product absorbs the projections on its source. -/
theorem mul_proj : ocomp laws M (otensor laws P P) = M := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  refine wordRd_injective laws (by obimod_ctx) hM ?_
  rw [wordRd_ocomp laws (obimod_otensor hP hP) hM, wordRd_otensor laws hP hP, h.read_P, h.read_M, Linear.comp_smul,
    B.tensor_mul]

/-- The transferred product absorbs the projection on its target. -/
theorem proj_mul : ocomp laws P M = M := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  refine wordRd_injective laws (by obimod_ctx) hM ?_
  rw [wordRd_ocomp laws hM hP, h.read_P, h.read_M, Linear.smul_comp, B.mul_proj]

/-- The transferred unit absorbs the projection. -/
theorem proj_unit : ocomp laws P U = U := by
  have hP := h.obimod_P
  have hU := h.obimod_U
  refine wordRd_injective laws (by obimod_ctx) hU ?_
  rw [wordRd_ocomp laws hU hP, h.read_P, h.read_U, Linear.smul_comp, B.unit_supp]

/-- The transferred product is associative. -/
theorem mul_assoc : ocomp laws M (otensor laws M P) =
    ocomp laws M (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws P M)) := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  refine wordRd_injective laws (by obimod_ctx) (by obimod_ctx) ?_
  rw [wordRd_ocomp laws (obimod_otensor hM hP) hM, wordRd_ocomp laws (by obimod_ctx) hM, wordRd_ocast,
    wordRd_otensor laws hM hP, wordRd_otensor laws hP hM, eqToHom_word_assoc, eqToHom_refl, Category.comp_id,
    h.read_P, h.read_M]
  simp only [smul_tensorHom', tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [B.whiskerLeft_mul, B.whiskerRight_mul, B.mul_assoc]

/-- The transferred unit is a left unit. -/
theorem unit_mul : ocomp laws M (otensor laws U P) = P := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  have hU := h.obimod_U
  refine wordRd_injective laws (by obimod_ctx) hP ?_
  have e := B.unit_mul
  rw [leftUnitor_inv_comp_word] at e
  rw [wordRd_ocomp laws (obimod_otensor hU hP) hM, wordRd_otensor laws hU hP, h.read_P, h.read_M, h.read_U]
  simp only [smul_tensorHom', Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_inv_cancel₀ h.c_ne_zero, one_smul, MonoidalCategory.tensorHom_def, Category.assoc, B.whiskerLeft_mul, e]

/-- The transferred unit is a right unit. -/
theorem mul_unit : ocomp laws M (ocast R (List.append_nil _) rfl (otensor laws P U)) = P := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  have hU := h.obimod_U
  refine wordRd_injective laws (by obimod_ctx) hP ?_
  rw [wordRd_ocomp laws (by obimod_ctx) hM, wordRd_ocast, wordRd_otensor laws hP hU, eqToHom_word_nil_right,
    eqToHom_refl, Category.comp_id, h.read_P, h.read_M, h.read_U]
  simp only [tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_inv_cancel₀ h.c_ne_zero, one_smul, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [B.whiskerRight_mul, B.mul_unit]

/-- The transferred product satisfies the Frobenius law. -/
theorem frobenius : ocomp laws (otensor laws M P) (ocast R rfl (List.append_assoc _ _ _).symm
    (otensor laws P (oadj laws M))) = ocomp laws (oadj laws M) M := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  refine wordRd_injective laws (by obimod_ctx) (by obimod_ctx) ?_
  rw [wordRd_ocomp laws (by obimod_ctx) (obimod_otensor hM hP), wordRd_ocomp laws hM (obimod_oadj laws hM),
    wordRd_ocast, wordRd_otensor laws hP (obimod_oadj laws hM), wordRd_otensor laws hM hP, wordRd_oadj laws hM,
    eqToHom_refl, eqToHom_word_assoc_symm, Category.id_comp, h.read_P, h.read_M, h.adjoint_smul]
  simp only [smul_tensorHom', tensorHom_smul', Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have hme : (wordDagger laws).adjoint B.mul ≫ ((⟨w⟩ : WordCat laws) ◁ B.e) = (wordDagger laws).adjoint B.mul := by
    have e := congrArg (wordDagger laws).adjoint B.whiskerLeft_mul
    rwa [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft, B.e_adj] at e
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Category.assoc]
  rw [reassoc_of% B.frobenius, reassoc_of% B.whiskerRight_mul, hme]

/-- The transferred product times its adjoint is `b` times the projection. -/
theorem loop_mul : ocomp laws M (oadj laws M) = (b : L.K) • P := by
  have hP := h.obimod_P
  have hM := h.obimod_M
  refine wordRd_injective laws (by obimod_ctx) (obimod_smul _ hP) ?_
  rw [wordRd_ocomp laws (obimod_oadj laws hM) hM, wordRd_oadj laws hM, wordRd_smul laws _ hP (obimod_smul _ hP),
    h.read_P, h.read_M, h.s_eq, map_natCast]
  have := (B.standard (b := (b : ℝ)) (Nat.cast_pos.2 h.b_pos) h.dB_eq).1
  rw [Complex.ofReal_natCast] at this
  exact this

/-- The norm of the transferred unit is `b` times the cut identity. -/
theorem loop_unit : ocomp laws (oadj laws U) U = (b : L.K) • ocut R z (oid laws []) := by
  have hU := h.obimod_U
  have hc : R.OBimod laws (ocut R z (oid laws [])) := obimod_ocut hz (obimod_oid laws [])
  refine wordRd_injective laws (by obimod_ctx) (obimod_smul _ hc) ?_
  rw [wordRd_ocomp laws hU (obimod_oadj laws hU), wordRd_oadj laws hU, wordRd_smul laws _ hc (obimod_smul _ hc),
    wordRd_ocut laws hz (obimod_oid laws []), wordRd_oid, Category.comp_id, h.read_U, h.s_eq, map_natCast]
  have := (B.standard (b := (b : ℝ)) (Nat.cast_pos.2 h.b_pos) h.dB_eq).2.1
  rw [Complex.ofReal_natCast] at this
  rw [this]
  congr 1
  exact (Structure.cutL_unit (z := wordCentral laws hz)).symm

/-- The transferred product is separable. -/
theorem separable : ocomp laws M (ocomp laws (otensor laws (oid laws w) M) (ocomp laws (otensor laws (oid laws w) S)
    (ocast R (List.nil_append _) (List.append_assoc _ _ _) (otensor laws (ocomp laws (oadj laws M) U)
      (oid laws w))))) = ocomp laws U (oadj laws U) := by
  have hM := h.obimod_M
  have hU := h.obimod_U
  have hS := h.obimod_S
  refine wordRd_injective laws (by obimod_ctx) (by obimod_ctx) ?_
  rw [wordRd_ocomp laws (by obimod_ctx) hM, wordRd_ocomp laws (by obimod_ctx) (by obimod_ctx),
    wordRd_ocomp laws (by obimod_ctx) (by obimod_ctx), wordRd_ocast,
    wordRd_otensor laws (by obimod_ctx) (by obimod_ctx), wordRd_otensor laws (by obimod_ctx) hS,
    wordRd_otensor laws (by obimod_ctx) hM, wordRd_ocomp laws hU (by obimod_ctx),
    wordRd_oadj laws hM, wordRd_oid, wordRd_ocomp laws (obimod_oadj laws hU) hU, wordRd_oadj laws hU,
    eqToHom_word_nil, eqToHom_word_assoc, h.read_M, h.read_U, h.read_S, h.s_eq]
  have := (B.standard (b := (b : ℝ)) (Nat.cast_pos.2 h.b_pos) h.dB_eq).2.2
  rw [← this]
  unfold sepMorW
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

end BlockReads

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
