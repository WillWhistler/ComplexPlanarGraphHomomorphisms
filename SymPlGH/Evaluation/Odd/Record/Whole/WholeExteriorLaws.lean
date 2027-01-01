module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorActions
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorAlgebra
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# The module laws of the action of the whole letter through the two exterior actions

Lemma 15.17 (the product chart of the two exterior actions: multiplicative, with both units
mapped to the supported unit), Lemma 15.16 (the laws of the vacua, their crossings and their
passages).

For realized vacua with their laws on the opened words and two exterior actions with their laws:

* the block maps of a whole type read on the opened words: the braided-opposite product `S (Q ⊗ Q) m Q`
  (`wordRd_mopR`), the product of a block (`wordRd_mbR`), the twist of two copies (`wordRd_twistR`) and the whole
  product (`wordRd_wmulR`);
* the turned right action is a module for the product of its block (`tact_mul`) and satisfies the middle crossing
  relation with the left action (`tact_interchange`), so the unscaled action is a module for the twisted product
  (`rAct_mul`) on which the units of the blocks act as the reader (`rAct_unit`);
* the action of the whole letter, scaled by `√b` and cut by the incidence, lands in the reader, absorbs the range
  projection and the reader on its source, and is a module for the product and the unit of the whole type
  (`reader_act`, `act_reader`, `act_mul`, `act_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cutBy cutBy_comp cutBy_comp_left comp_cutBy cutBy_whiskerRight cutBy_tensorHom
  cutBy_smul)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-- Closes the bimodule conditions of composites of the maps of realized vacua. -/
local macro "obimod_rv" : tactic =>
  `(tactic| (repeat' (first
    | with_reducible apply obimod_ocomp | with_reducible apply obimod_otensor | with_reducible apply obimod_ocast
    | with_reducible apply obimod_oid | with_reducible apply RecordVacua.obimod_Q
    | with_reducible apply RecordVacua.obimod_pass | with_reducible apply RecordVacua.obimod_vcross
    | with_reducible apply RecordVacua.obimod_mul | with_reducible apply RecordVacua.obimod_unit)))

/-! ### The block maps of a whole type on the opened words -/

/-- The word reading of the right block multiplication operator is the cut product. -/
theorem wordRd_mopR (v : X.V) (i : X.ι v) :
    wordRd laws (X.mopR v i) = X.rX v v ≫ (X.rQ v i ⊗ₘ X.rQ v i) ≫ X.rM v ≫ X.rQ v i := by
  unfold mopR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor]
  simp only [Category.assoc]

/-- The word reading of the right block product is the product cut by the block. -/
theorem wordRd_mbR (v : X.V) (j : X.ι v) : wordRd laws (X.mbR v j) = X.rM v ≫ X.rQ v j := by
  unfold mbR
  rw [wordRd_ocomp laws (X.obimod_mul v) (X.obimod_Q v j)]

/-- The self-crossing of a vacuum carries the block cuts: `S (Q_i ⊗ Q_j) = (Q_j ⊗ Q_i) S`. -/
theorem rX_tensor_cut (hX : X.RecordLaws) (v : X.V) (i j : X.ι v) :
    X.rX v v ≫ (X.rQ v i ⊗ₘ X.rQ v j) = (X.rQ v j ⊗ₘ X.rQ v i) ≫ X.rX v v := by
  rw [MonoidalCategory.tensorHom_def, ← Category.assoc, ← hX.Q_self_right, Category.assoc, ← hX.Q_self_left,
    ← Category.assoc, ← MonoidalCategory.tensorHom_def']

/-- The word reading of the right twist is the twist of the crossed blocks. -/
theorem wordRd_twistR (hX : X.RecordLaws) (v : X.V) (i j : X.ι v) :
    wordRd laws (X.twistR v i j) = ((X.rQ v i ⊗ₘ X.rQ v j) ⊗ₘ (X.rQ v i ⊗ₘ X.rQ v j)) ≫
      TwoActions.twist ((X.rQ v j ⊗ₘ X.rQ v i) ≫ X.rX v v) := by
  rw [← TwoActions.twist_cuts (hX.Q_idem v i) (hX.Q_idem v j) (rX_tensor_cut hX v i j)]
  unfold twistR twistMidR bcrossR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast]
  simp only [eqToHom_refl, eqToHom_word_assoc, eqToHom_word_assoc_symm, Category.id_comp, Category.assoc]
  rfl

/-- The word reading of the right whole product is the block multiplication beside the block
product. -/
theorem wordRd_wmulR (hX : X.RecordLaws) (v : X.V) (i j : X.ι v) :
    wordRd laws (X.wmulR v i j) = ((X.rQ v i ⊗ₘ X.rQ v j) ⊗ₘ (X.rQ v i ⊗ₘ X.rQ v j)) ≫
      TwoActions.twist ((X.rQ v j ⊗ₘ X.rQ v i) ≫ X.rX v v) ≫
        (wordRd laws (X.mopR v i) ⊗ₘ (X.rM v ≫ X.rQ v j)) := by
  unfold wmulR
  rw [wordRd_ocomp laws (X.obimod_twistR v i j) (obimod_otensor (X.obimod_mopR v i) (X.obimod_mbR v j)),
    wordRd_otensor laws (X.obimod_mopR v i) (X.obimod_mbR v j), wordRd_mbR, wordRd_twistR hX, Category.assoc]

/-- The word reading of the right whole unit is the tensor of the cut units. -/
theorem wordRd_wunitR (v : X.V) (i j : X.ι v) :
    wordRd laws (X.wunitR v i j) = (λ_ (𝟙_ (WordCat laws))).inv ≫
      ((X.rU v ≫ X.rQ v i) ⊗ₘ (X.rU v ≫ X.rQ v j)) := by
  unfold wunitR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast]
  rw [eqToHom_word_nil (laws := laws) []]
  simp only [eqToHom_refl, Category.comp_id]
  rfl

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {E : X.ExteriorActions rd}

section Algebra

variable (hX : X.RecordLaws) (hE : E.Laws) (a : Fin p)
include hX hE

/-- The left action absorbs the cut of its block. -/
theorem rL_cut : (X.rQ (E.ty a).1 (E.ty a).2.1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a = E.rL a := by
  calc (X.rQ (E.ty a).1 (E.ty a).2.1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a =
        (X.rQ (E.ty a).1 (E.ty a).2.1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫
          (X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ wordRd laws (rd a)) ≫ E.rL a := by rw [hE.reader_lact]
    _ = ((X.rQ (E.ty a).1 (E.ty a).2.1 ≫ X.rQ (E.ty a).1 (E.ty a).2.1) ⊗ₘ (𝟙 _ ≫ wordRd laws (rd a))) ≫
          E.rL a := by rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    _ = E.rL a := by rw [hX.Q_idem, Category.id_comp, hE.reader_lact]

/-- The right action absorbs the cut of its block. -/
theorem rR_cut : ((⟨[base a]⟩ : WordCat laws) ◁ X.rQ (E.ty a).1 (E.ty a).2.2.1) ≫ E.rR a = E.rR a := by
  calc ((⟨[base a]⟩ : WordCat laws) ◁ X.rQ (E.ty a).1 (E.ty a).2.2.1) ≫ E.rR a =
        ((⟨[base a]⟩ : WordCat laws) ◁ X.rQ (E.ty a).1 (E.ty a).2.2.1) ≫
          (wordRd laws (rd a) ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1) ≫ E.rR a := by rw [hE.reader_ract]
    _ = ((𝟙 _ ≫ wordRd laws (rd a)) ⊗ₘ (X.rQ (E.ty a).1 (E.ty a).2.2.1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1)) ≫
          E.rR a := by rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    _ = E.rR a := by rw [hX.Q_idem, Category.id_comp, hE.reader_ract]

/-- The turned right action read on the opened words: the passage of the cut block, then the right action. -/
theorem wordRd_tact' : wordRd laws (E.tact a) = (X.rQ (E.ty a).1 (E.ty a).2.2.1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫
    X.rP (E.ty a).1 (base a) ≫ E.rR a := by
  rw [wordRd_tact hE, rR_cut hX hE]

/-- **The turned right action is a module for the product of its block** (Lemma 15.17). -/
theorem tact_mul : ((X.rM (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1) ▷ (⟨[base a]⟩ : WordCat laws)) ≫
    wordRd laws (E.tact a) = (α_ _ _ _).hom ≫ (X.rH (E.ty a).1 ◁ wordRd laws (E.tact a)) ≫ wordRd laws (E.tact a) := by
  rw [wordRd_tact' hX hE]
  refine TwoActions.turned_mul (hX.Q_idem _ _) (rR_cut hX hE a) (hX.pass_cut _ _ _) (hE.pass_ract a _) ?_ ?_
    (hX.pass_mul _ _) ?_
  · rw [← wordRd_mopR]
    exact hE.ract_mul a
  · rw [← Category.assoc, hX.cross_inv, MonoidalCategory.tensorHom_comp_tensorHom, e_wQ (vacuaOfLaws_laws hX)]
  · rw [MonoidalCategory.tensorHom_def, Category.assoc, hX.Q_mul_right, ← Category.assoc, hX.Q_mul_left,
      Category.assoc, hX.Q_idem]

/-- **The turned right action and the left action satisfy the middle crossing relation** (Lemma 15.17). -/
theorem tact_interchange : (X.rH (E.ty a).1 ◁ E.rL a) ≫ wordRd laws (E.tact a) =
    (α_ _ _ _).inv ≫ (((X.rQ (E.ty a).1 (E.ty a).2.2.1 ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.1) ≫
      X.rX (E.ty a).1 (E.ty a).1) ▷ (⟨[base a]⟩ : WordCat laws)) ≫ (α_ _ _ _).hom ≫
        (X.rH (E.ty a).1 ◁ wordRd laws (E.tact a)) ≫ E.rL a := by
  rw [wordRd_tact' hX hE]
  exact TwoActions.turned_interchange (rL_cut hX hE a) (hX.Q_idem _ _) (hE.pass_lact a _) (hE.comm a)
    (hX.Q_self_left _ _) (hX.Q_self_right _ _)

/-- **The unscaled action is a module for the twisted product of the two blocks** (Lemma 15.17). -/
theorem rAct_mul : ((TwoActions.twist ((X.rQ (E.ty a).1 (E.ty a).2.2.1 ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.1) ≫
      X.rX (E.ty a).1 (E.ty a).1) ≫ (wordRd laws (X.mopR (E.ty a).1 (E.ty a).2.1) ⊗ₘ
        (X.rM (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1))) ▷ (⟨[base a]⟩ : WordCat laws)) ≫ E.rAct a =
    (α_ _ _ _).hom ≫ ((X.rH (E.ty a).1 ⊗ X.rH (E.ty a).1) ◁ E.rAct a) ≫ E.rAct a :=
  TwoActions.whole_mul (hE.lact_mul a) (tact_mul hX hE a) (tact_interchange hX hE a)

end Algebra

section Readers

variable (hX : X.RecordLaws) (hE : E.Laws) (hrd : X.Readers rd) (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
include hX hE

omit hX hE in
include hrd hrdb in
/-- The passage of a vacuum through the letter of a piece carries its reader (Section 15). -/
theorem rP_reader (v : X.V) : (X.rH v ◁ wordRd laws (rd a)) ≫ X.rP v (base a) =
    X.rP v (base a) ≫ (wordRd laws (rd a) ▷ X.rH v) := by
  have h := congrArg (wordRd laws) (hrd.reader v a)
  rwa [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (hrdb a)) (X.obimod_pass v _),
    wordRd_ocomp laws (X.obimod_pass v _) (obimod_otensor (hrdb a) (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) (hrdb a), wordRd_otensor laws (hrdb a) (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at h

include hrd hrdb in
/-- The turned right action absorbs the reader on the letter. -/
theorem tact_reader : (X.rH (E.ty a).1 ◁ wordRd laws (rd a)) ≫ wordRd laws (E.tact a) = wordRd laws (E.tact a) := by
  rw [wordRd_tact' hX hE]
  exact TwoActions.turned_reader (hX.Q_idem _ _) (hX.pass_cut _ _ _) (rP_reader hrd hrdb a _) (hE.reader_ract a)

/-- The turned right action absorbs the cut of its block. -/
theorem tact_cut : (X.rQ (E.ty a).1 (E.ty a).2.2.1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫ wordRd laws (E.tact a) =
    wordRd laws (E.tact a) := by
  rw [wordRd_tact' hX hE, ← MonoidalCategory.comp_whiskerRight_assoc, hX.Q_idem]

/-- The unscaled action absorbs the block cuts of its source. -/
theorem rAct_cut : ((X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1) ▷ (⟨[base a]⟩ : WordCat laws)) ≫
    E.rAct a = E.rAct a :=
  TwoActions.act_cut (rL_cut hX hE a) (tact_cut hX hE a)

include hrd hrdb in
/-- The unscaled action absorbs the reader on its source. -/
theorem rAct_reader : ((X.rH (E.ty a).1 ⊗ X.rH (E.ty a).1) ◁ wordRd laws (rd a)) ≫ E.rAct a = E.rAct a :=
  TwoActions.act_whiskerLeft (tact_reader hX hE hrd hrdb a)

include hrd hrdb in
/-- The unscaled action absorbs the reader on its source, the ambient word of the type written as one word. -/
theorem rAct_reader' : ((⟨X.host (E.ty a).1 ++ X.host (E.ty a).1⟩ : WordCat laws) ◁ wordRd laws (rd a)) ≫ E.rAct a =
    E.rAct a :=
  rAct_reader hX hE hrd hrdb a

include hrd hrdb in
/-- The unscaled action absorbs the block cuts and the reader on its source. -/
theorem rAct_proj : ((X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1) ⊗ₘ wordRd laws (rd a)) ≫
    E.rAct a = E.rAct a := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, rAct_reader hX hE hrd hrdb a, rAct_cut hX hE a]

omit hX in
/-- The unscaled action lands in the reader. -/
theorem rAct_rd : E.rAct a ≫ wordRd laws (rd a) = E.rAct a := by
  simp only [rAct, Category.assoc, hE.lact_reader]

/-- **The units of the two blocks act as the reader** (Lemma 15.17). -/
theorem rAct_unit : (((λ_ (𝟙_ (WordCat laws))).inv ≫ ((X.rU (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.1) ⊗ₘ
      (X.rU (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1))) ⊗ₘ wordRd laws (rd a)) ≫ E.rAct a =
    (λ_ (⟨[base a]⟩ : WordCat laws)).hom ≫ wordRd laws (rd a) := by
  have hPU : ((X.rU (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1) ▷ (⟨[base a]⟩ : WordCat laws)) ≫
      X.rP (E.ty a).1 (base a) = (λ_ _).hom ≫ (ρ_ _).inv ≫
        ((⟨[base a]⟩ : WordCat laws) ◁ (X.rU (E.ty a).1 ≫ X.rQ (E.ty a).1 (E.ty a).2.2.1)) := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hX.pass_cut, ← Category.assoc, hX.pass_unit,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
  unfold rAct
  rw [wordRd_tact' hX hE]
  exact TwoActions.whole_unit (by rw [Category.assoc, hX.Q_idem]) (by rw [Category.assoc, hX.Q_idem])
    (hE.reader_lact a) (hE.reader_ract a) (hE.lact_unit a) (hE.ract_unit a) hPU

end Readers

/-! ### The laws of the action of the whole letter -/

/-- The cut of a map on the left of a tensor product is the cut of the tensor product. -/
theorem cutBy_tensorHom_left' (z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)) {A B A' B' : WordCat laws} (f : A ⟶ B)
    (g : A' ⟶ B') : cutBy z f ⊗ₘ g = cutBy z (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, cutBy_whiskerRight, cutBy_comp_left, ← MonoidalCategory.tensorHom_def]

/-- The action read on the opened words as a cut. -/
theorem wordRd_act' (hE : E.Laws) (a : Fin p) : wordRd laws (E.act a) =
    cutBy (wordCentral laws (X.z_central (E.ty a).1 (E.ty a).2.2.2))
      (L.complexEmbedding (X.sqrtb (E.ty a).1) • E.rAct a) := by
  rw [wordRd_act hE, Chains.unitLeft_natural]
  rfl

section Action

variable (hX : X.RecordLaws) (hE : E.Laws) (hrd : X.Readers rd) (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
include hX hE

omit hX in
/-- **The action lands in the reader.** -/
theorem reader_act (hrdb : ∀ a, R.OBimod laws (rd a)) : ocomp laws (rd a) (E.act a) = E.act a := by
  refine wordRd_injective laws (obimod_ocomp (hrdb a) (obimod_act hE a)) (obimod_act hE a) ?_
  rw [wordRd_ocomp laws (obimod_act hE a) (hrdb a), wordRd_act' hE, cutBy_comp_left, Linear.smul_comp,
    rAct_rd hE a]

include hrd hrdb in
/-- **The action absorbs the range projection of the whole type and the reader.** -/
theorem act_reader : ocomp laws (E.act a) (otensor laws (X.wholeLifts.proj (E.ty a)) (rd a)) = E.act a := by
  have hP := X.obimod_projR (E.ty a)
  refine wordRd_injective laws (obimod_ocomp (obimod_act hE a) (obimod_otensor hP (hrdb a))) (obimod_act hE a) ?_
  rw [wordRd_ocomp laws (obimod_otensor hP (hrdb a)) (obimod_act hE a), wordRd_otensor laws hP (hrdb a),
    wordRd_projR, wordRd_act' hE, cutBy_tensorHom_left', cutBy_comp (X.zW_idem _ _), Linear.comp_smul]
  exact congrArg (fun f => cutBy (wordCentral laws (X.z_central (E.ty a).1 (E.ty a).2.2.2))
    (L.complexEmbedding (X.sqrtb (E.ty a).1) • f)) (rAct_proj hX hE hrd hrdb a)

end Action

section MulUnit

variable (hX : X.RecordLaws) (hE : E.Laws) (hrd : X.Readers rd) (hrdb : ∀ a, R.OBimod laws (rd a)) (a : Fin p)
include hX hE hrd hrdb

/-- The unscaled action is a module for the record whole product. -/
theorem rAct_wmul : (wordRd laws (X.wmulR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1) ⊗ₘ wordRd laws (rd a)) ≫ E.rAct a =
    (α_ _ _ _).hom ≫ ((X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1) ⊗ₘ E.rAct a) ≫ E.rAct a := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, rAct_reader' hX hE hrd hrdb a, wordRd_wmulR hX,
    MonoidalCategory.comp_whiskerRight, Category.assoc, rAct_mul hX hE a, ← MonoidalCategory.tensorHom_id,
    associator_naturality_assoc, ← MonoidalCategory.id_tensorHom _ (E.rAct a),
    MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id, MonoidalCategory.tensorHom_id,
    rAct_cut hX hE a]

omit hX hE hrd hrdb in
/-- The whole product read on the opened words: the scaled record product cut by the incidence. -/
theorem wordRd_mulW : wordRd laws (X.wholeLifts.mul (E.ty a)) =
    cutBy (wordCentral laws (X.z_central (E.ty a).1 (E.ty a).2.2.2))
      (L.complexEmbedding (X.sqrtb (E.ty a).1) • wordRd laws (X.wmulR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1)) := by
  have h1 := X.obimod_wmulR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1
  show wordRd laws (ocut R _ (X.sqrtb (E.ty a).1 • X.wmulR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1)) = _
  rw [wordRd_ocut laws (X.z_central _ _) (obimod_smul _ h1), wordRd_smul laws _ h1 (obimod_smul _ h1),
    Chains.unitLeft_natural]
  rfl

omit hX hE hrd hrdb in
/-- The whole unit read on the opened words: the scaled record unit cut by the incidence. -/
theorem wordRd_unitW : wordRd laws (X.wholeLifts.unit (E.ty a)) =
    cutBy (wordCentral laws (X.z_central (E.ty a).1 (E.ty a).2.2.2))
      (L.complexEmbedding ((X.sqrtb (E.ty a).1)⁻¹) •
        wordRd laws (X.wunitR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1)) := by
  have h1 := X.obimod_wunitR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1
  show wordRd laws (ocut R _ ((X.sqrtb (E.ty a).1)⁻¹ • X.wunitR (E.ty a).1 (E.ty a).2.1 (E.ty a).2.2.1)) = _
  rw [wordRd_ocut laws (X.z_central _ _) (obimod_smul _ h1), wordRd_smul laws _ h1 (obimod_smul _ h1),
    Chains.unitLeft_natural]
  rfl

/-- **The action is a module for the product of the whole type** (Lemma 15.17, the product chart is multiplicative). -/
theorem act_mul : ocomp laws (E.act a) (otensor laws (X.wholeLifts.mul (E.ty a)) (rd a)) =
    ocomp laws (E.act a) (ocast R (List.append_assoc _ _ _).symm rfl
      (otensor laws (X.wholeLifts.proj (E.ty a)) (E.act a))) := by
  have hM := X.obimod_mulW (E.ty a)
  have hP := X.obimod_projR (E.ty a)
  have hA := obimod_act hE a
  have hzz := X.zW_idem (E.ty a).1 (E.ty a).2.2.2
  refine wordRd_injective laws (obimod_ocomp hA (obimod_otensor hM (hrdb a)))
    (obimod_ocomp hA (obimod_ocast _ _ (obimod_otensor hP hA))) ?_
  rw [wordRd_ocomp laws (obimod_otensor hM (hrdb a)) hA, wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor hP hA)) hA,
    wordRd_ocast, wordRd_otensor laws hM (hrdb a), wordRd_otensor laws hP hA, wordRd_mulW a, wordRd_projR,
    wordRd_act' hE, eqToHom_word_assoc, eqToHom_refl, Category.comp_id, cutBy_tensorHom_left', cutBy_comp hzz,
    cutBy_tensorHom hzz (X.zW_comm _ _ _), Category.assoc, cutBy_comp hzz, comp_cutBy]
  simp only [SymPlGH.Tensor.Symmetry.smul_tensorHom, SymPlGH.Tensor.Symmetry.tensorHom_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  rw [rAct_wmul hX hE hrd hrdb a]
  rfl

omit hrd in
/-- **The unit of the whole type acts as the reader** (Lemma 15.17: both units map to the supported unit). -/
theorem act_unit : ocomp laws (E.act a) (otensor laws (X.wholeLifts.unit (E.ty a)) (rd a)) = rd a := by
  have hU := X.obimod_unitW (E.ty a)
  have hA := obimod_act hE a
  have hzz := X.zW_idem (E.ty a).1 (E.ty a).2.2.2
  have hκ : L.complexEmbedding ((X.sqrtb (E.ty a).1)⁻¹) * L.complexEmbedding (X.sqrtb (E.ty a).1) = 1 := by
    rw [map_inv₀, inv_mul_cancel₀]
    rw [X.sqrtb_spec]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hX.b_pos _)))
  have hΘ : cutBy (wordCentral laws (X.z_central (E.ty a).1 (E.ty a).2.2.2)) (wordRd laws (rd a)) =
      wordRd laws (rd a) := by
    conv_rhs => rw [← hE.reader_inc a]
    rw [wordRd_ocut laws (X.z_central _ _) (hrdb a), Chains.unitLeft_natural]
    rfl
  refine wordRd_injective laws (obimod_ocomp hA (obimod_otensor hU (hrdb a))) (hrdb a) ?_
  rw [wordRd_ocomp laws (obimod_otensor hU (hrdb a)) hA, wordRd_otensor laws hU (hrdb a), wordRd_unitW a,
    wordRd_act' hE, cutBy_tensorHom_left', cutBy_comp hzz, SymPlGH.Tensor.Symmetry.smul_tensorHom, Linear.smul_comp,
    Linear.comp_smul,
    smul_smul, hκ, one_smul, wordRd_wunitR, rAct_unit hX hE a]
  exact (congrArg _ (Category.id_comp _)).trans hΘ

end MulUnit

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
