module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorCharts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftDensity

/-!
# The laws of the two exterior actions cut by a central element passing the vacua

Lemma 15.16 (central cuts: a cut passes a range when the two actions agree on it),
Lemma 15.17 (the two exterior actions), Theorem 15.1 (the corner at an atom).

A central idempotent `c` acts on the opened words by the left action `κ` of its central unit; this action is natural,
idempotent, and on a tensor product it is the action on the left factor. When `c` passes the projection of every
vacuum, it passes the host of every vacuum on the range of its projection
(`RecordVacua.unitRight_whisker_of_cut`): the right action of the central unit on a host followed by a map absorbing
the projection is the left action. The cut of two lawful exterior actions by such a `c` is then lawful on the cut
readers (`ExteriorActions.Laws.cut`): each law moves the action of the central unit to the front by naturality and
idempotence, and the actions of the central unit inside a host become left actions by the passing of the host.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {c : R.Reg → L.K} (hc : R.IsCentral c)

/-- The action of the central unit of `c` on the left of an opened word is idempotent when `c` is. -/
theorem unitLeft_wordCentral_idem (hcc : R.prod c c = c) (Y : WordCat laws) :
    Chains.unitLeft (wordCentral laws hc) Y ≫ Chains.unitLeft (wordCentral laws hc) Y =
      Chains.unitLeft (wordCentral laws hc) Y := by
  have h := wordCentral_comp (laws := laws) hc hc hcc
  unfold Chains.unitLeft
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, h]

/-- The action of a central unit on the left of a tensor product is its action on the left factor. -/
theorem unitLeft_tensor_word (z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)) (Y Z : WordCat laws) :
    Chains.unitLeft z (Y ⊗ Z) = Chains.unitLeft z Y ▷ Z := by
  unfold Chains.unitLeft
  monoidal

/-- The action of a central unit on the left of the right factor is its action on the right of the left factor. -/
theorem whiskerLeft_unitLeft_word (z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)) (Y Z : WordCat laws) :
    Y ◁ Chains.unitLeft z Z = Chains.unitRight z Y ▷ Z := by
  unfold Chains.unitLeft Chains.unitRight
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  monoidal

variable (hcV : ∀ v, ocut R c (X.e v) = rcut laws c (X.e v))
include hcV

/-- **A cut passing the projection of a vacuum passes its host on the range of the projection**: the left and the
right action of the central unit agree after the projection. -/
theorem unitLeft_e_of_cut (v : X.V) :
    Chains.unitLeft (wordCentral laws hc) (X.rH v) ≫ X.rE v =
      X.rE v ≫ Chains.unitRight (wordCentral laws hc) (X.rH v) := by
  have h := congrArg (wordRd laws) (hcV v)
  rw [wordRd_ocut laws hc (X.obimod_e v), wordRd_rcut hc (X.obimod_e v)] at h
  exact h

/-- **The right action of the central unit on a host followed by a map absorbing its projection is the left
action.** -/
theorem unitRight_whisker_of_cut (v : X.V) {Y Z : WordCat laws} (g : X.rH v ⊗ Y ⟶ Z)
    (hg : (X.rE v ▷ Y) ≫ g = g) :
    (Chains.unitRight (wordCentral laws hc) (X.rH v) ▷ Y) ≫ g =
      (Chains.unitLeft (wordCentral laws hc) (X.rH v) ▷ Y) ≫ g := by
  rw [← hg, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
    ← MonoidalCategory.comp_whiskerRight, Chains.unitRight_natural, unitLeft_e_of_cut hc hcV v]

omit hcV in
/-- The passage of a vacuum through a letter absorbs the projection of the vacuum on its source. -/
theorem rE_rP (hX : X.RecordLaws) (v : X.V) (b : Fin R.letters) :
    (X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b = X.rP v b := by
  rw [← hX.pass_supp b v, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hX.e_idem]

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {E : X.ExteriorActions rd}
  (hcc : R.prod c c = c) (hX : X.RecordLaws) (hrdb : ∀ a, R.OBimod laws (rd a)) (hE : E.Laws)

set_option hygiene false in
local notation "κ" => Chains.unitLeft (wordCentral laws hc)

include hc hcc hX hrdb hE in
/-- **The cut of two lawful exterior actions by a central self-adjoint idempotent passing the vacua is lawful** on
the cut readers (Section 15): the action of the central unit moves to the front of each law by naturality and
idempotence; inside a host it is a left action by the passing of the host on the range of its projection. -/
theorem Laws.cut : (E.cut c).Laws := by
  have kk : ∀ Y : WordCat laws, κ Y ≫ κ Y = κ Y := unitLeft_wordCentral_idem hc hcc
  have kka : ∀ {Y Z : WordCat laws} (f : Y ⟶ Z), κ Y ≫ κ Y ≫ f = κ Y ≫ f := fun f => by
    rw [← Category.assoc, kk]
  have kn : ∀ {Y Z : WordCat laws} (f : Y ⟶ Z), f ≫ κ Z = κ Y ≫ f := fun f =>
    (Chains.unitLeft_natural _ f).symm
  have kt : ∀ Y Z : WordCat laws, κ (Y ⊗ Z) = κ Y ▷ Z := unitLeft_tensor_word _
  have hL : ∀ a, (E.cut c).rL a = κ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a := fun a =>
    wordRd_ocut laws hc (hE.obimod_lact a)
  have hR : ∀ a, (E.cut c).rR a = κ ((⟨[base a]⟩ : WordCat laws) ⊗ X.rH (E.ty a).1) ≫ E.rR a := fun a =>
    wordRd_ocut laws hc (hE.obimod_ract a)
  have hT : ∀ a, wordRd laws (ocut R c (rd a)) = κ (⟨[base a]⟩ : WordCat laws) ≫ wordRd laws (rd a) := fun a =>
    wordRd_ocut laws hc (hrdb a)
  have hLe : ∀ a, (X.rE (E.ty a).1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a = E.rL a := fun a => rL_e hX hE a
  have hW := unitRight_whisker_of_cut hc hcV
  refine
    { obimod_lact := fun a => obimod_ocut hc (hE.obimod_lact a)
      obimod_ract := fun a => obimod_ocut hc (hE.obimod_ract a)
      lact_reader := fun a => ?_
      reader_lact := fun a => ?_
      ract_reader := fun a => ?_
      reader_ract := fun a => ?_
      lact_mul := fun a => ?_
      lact_unit := fun a => ?_
      ract_mul := fun a => ?_
      ract_unit := fun a => ?_
      comm := fun a => ?_
      pass_lact := fun a w => ?_
      pass_ract := fun a w => ?_
      reader_inc := fun a => ?_ }
  · rw [hL, hT, Category.assoc, ← Category.assoc (E.rL a), kn, Category.assoc, kka, hE.lact_reader a]
  · -- reader_lact
    rw [hL, hT]
    have e1 : X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ (κ (⟨[base a]⟩ : WordCat laws) ≫ wordRd laws (rd a)) =
        (X.rH (E.ty a).1 ◁ κ (⟨[base a]⟩ : WordCat laws)) ≫
          (X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ wordRd laws (rd a)) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    have hg : (X.rE (E.ty a).1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫
        κ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a =
        κ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a := by
      rw [← Category.assoc, kn, Category.assoc, hLe]
    rw [e1, Category.assoc, ← Category.assoc (X.rQ _ _ ⊗ₘ _), kn, Category.assoc, hE.reader_lact a,
      whiskerLeft_unitLeft_word, hW _ _ hg, ← kt, kka]
  · rw [hR, hT, Category.assoc, ← Category.assoc (E.rR a), kn, Category.assoc, kka, hE.ract_reader a]
  · -- reader_ract
    rw [hR, hT]
    have e1 : (κ (⟨[base a]⟩ : WordCat laws) ≫ wordRd laws (rd a)) ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1 =
        (κ (⟨[base a]⟩ : WordCat laws) ▷ X.rH (E.ty a).1) ≫
          (wordRd laws (rd a) ⊗ₘ X.rQ (E.ty a).1 (E.ty a).2.2.1) := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    rw [e1, ← kt, Category.assoc, ← Category.assoc (_ ⊗ₘ X.rQ _ _), kn, Category.assoc, kka, hE.reader_ract a]
  · -- lact_mul
    rw [hL]
    have hg : (X.rE (E.ty a).1 ▷ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws))) ≫
        κ (X.rH (E.ty a).1 ⊗ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws))) ≫
          (X.rH (E.ty a).1 ◁ E.rL a) ≫ E.rL a =
        κ (X.rH (E.ty a).1 ⊗ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws))) ≫
          (X.rH (E.ty a).1 ◁ E.rL a) ≫ E.rL a := by
      rw [← Category.assoc, kn, Category.assoc, ← Category.assoc (X.rE _ ▷ _),
        ← MonoidalCategory.whisker_exchange, Category.assoc, hLe]
    conv_lhs => rw [← Category.assoc, kn, Category.assoc, hE.lact_mul a]
    conv_rhs =>
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (X.rH _ ◁ E.rL a), kn,
        whiskerLeft_unitLeft_word, Category.assoc, hW _ _ hg, ← kt, kka, ← Category.assoc, kn, Category.assoc]
  · -- lact_unit
    rw [hL, hT]
    simp only [← Category.assoc]
    rw [kn]
    simp only [Category.assoc]
    rw [hE.lact_unit a]
  · -- ract_mul
    rw [hR]
    conv_lhs => rw [← Category.assoc, kn, Category.assoc, hE.ract_mul a]
    conv_rhs =>
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← Category.assoc (E.rR a ▷ _), kn, ← kt,
        Category.assoc, kka, ← Category.assoc, kn, Category.assoc]
  · -- ract_unit
    rw [hR, hT]
    simp only [← Category.assoc]
    rw [kn]
    simp only [Category.assoc]
    rw [hE.ract_unit a]
  · -- comm
    rw [hL, hR]
    have hg : (X.rE (E.ty a).1 ▷ ((⟨[base a]⟩ : WordCat laws) ⊗ X.rH (E.ty a).1)) ≫
        κ (X.rH (E.ty a).1 ⊗ ((⟨[base a]⟩ : WordCat laws) ⊗ X.rH (E.ty a).1)) ≫
          (X.rH (E.ty a).1 ◁ E.rR a) ≫ E.rL a =
        κ (X.rH (E.ty a).1 ⊗ ((⟨[base a]⟩ : WordCat laws) ⊗ X.rH (E.ty a).1)) ≫
          (X.rH (E.ty a).1 ◁ E.rR a) ≫ E.rL a := by
      rw [← Category.assoc, kn, Category.assoc, ← Category.assoc (X.rE _ ▷ _),
        ← MonoidalCategory.whisker_exchange, Category.assoc, hLe]
    conv_lhs =>
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← Category.assoc (E.rL a ▷ _), kn, ← kt,
        Category.assoc, kka, hE.comm a]
    conv_rhs =>
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc (X.rH _ ◁ E.rR a), kn,
        whiskerLeft_unitLeft_word, Category.assoc, hW _ _ hg, ← kt, kka, ← Category.assoc, kn, Category.assoc]
  · -- pass_lact
    rw [hL]
    have hg : (X.rE w ▷ (X.rH (E.ty a).1 ⊗ (⟨[base a]⟩ : WordCat laws))) ≫ (X.rH w ◁ E.rL a) ≫ X.rP w (base a) =
        (X.rH w ◁ E.rL a) ≫ X.rP w (base a) := by
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, rE_rP hX]
    conv_lhs =>
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unitLeft_word, hW _ _ hg, ← kt,
        hE.pass_lact a w]
    conv_rhs =>
      rw [MonoidalCategory.comp_whiskerRight, ← kt]
      simp only [← Category.assoc]
      rw [kn]
    simp only [Category.assoc]
  · -- pass_ract
    rw [hR]
    have hg : (X.rE w ▷ ((⟨[base a]⟩ : WordCat laws) ⊗ X.rH (E.ty a).1)) ≫ (X.rH w ◁ E.rR a) ≫ X.rP w (base a) =
        (X.rH w ◁ E.rR a) ≫ X.rP w (base a) := by
      rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc, rE_rP hX]
    conv_lhs =>
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unitLeft_word, hW _ _ hg, ← kt,
        hE.pass_ract a w]
    conv_rhs =>
      rw [MonoidalCategory.comp_whiskerRight, ← kt]
      simp only [← Category.assoc]
      rw [kn]
    simp only [Category.assoc]
  · change ocut R (X.z (E.ty a).1 (E.ty a).2.2.2) (ocut R c (rd a)) = ocut R c (rd a)
    rw [ocut_ocut laws, ← prod_comm_of_central hc, ← ocut_ocut laws, hE.reader_inc a]

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
