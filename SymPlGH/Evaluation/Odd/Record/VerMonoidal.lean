module

public import SymPlGH.Evaluation.Odd.Record.VerTensor
public import SymPlGH.Literature.CompactOpeningDagger

/-!
# The verification category is a monoidal dagger category

Lemmas 13.25 and 15.16 (the tensor rule of opened maps).

The tensor product of two words is their concatenation; the tensor product of two maps is the balanced
product transported to the joined word (`VComponent.tmap`). The associator and the unitors are the
identifications of equal words. Their naturality reduces, on readings of diagrams, to the associativity
and the unit laws of the opened tensor product (`otensor_assoc`, `oid_nil_otensor`, `otensor_oid_nil`),
and extends to the span of the readings by linearity. The adjoint is compatible with the tensor product
since the identifications of balanced products are unitary (`VWord.monoidalDagger`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A statement additive and homogeneous in each of three arguments holds on spans when it holds on
generators. -/
theorem span_induction₃ {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    [AddCommGroup M₃] [Module ℂ M₃] {s₁ : Set M₁} {s₂ : Set M₂} {s₃ : Set M₃} (P : M₁ → M₂ → M₃ → Prop)
    (hgen : ∀ x ∈ s₁, ∀ y ∈ s₂, ∀ z ∈ s₃, P x y z)
    (h0₁ : ∀ y z, P 0 y z) (h0₂ : ∀ x z, P x 0 z) (h0₃ : ∀ x y, P x y 0)
    (ha₁ : ∀ x x' y z, P x y z → P x' y z → P (x + x') y z)
    (ha₂ : ∀ x y y' z, P x y z → P x y' z → P x (y + y') z)
    (ha₃ : ∀ x y z z', P x y z → P x y z' → P x y (z + z'))
    (hs₁ : ∀ (c : ℂ) x y z, P x y z → P (c • x) y z)
    (hs₂ : ∀ (c : ℂ) x y z, P x y z → P x (c • y) z)
    (hs₃ : ∀ (c : ℂ) x y z, P x y z → P x y (c • z))
    {x : M₁} {y : M₂} {z : M₃} (hx : x ∈ Submodule.span ℂ s₁) (hy : y ∈ Submodule.span ℂ s₂)
    (hz : z ∈ Submodule.span ℂ s₃) : P x y z := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      induction hz using Submodule.span_induction with
      | mem z hz' => exact hgen x hx' y hy' z hz'
      | zero => exact h0₃ x y
      | add z z' _ _ h1 h2 => exact ha₃ x y z z' h1 h2
      | smul c z _ h1 => exact hs₃ c x y z h1
    | zero => exact h0₂ x z
    | add y y' _ _ h1 h2 => exact ha₂ x y y' z h1 h2
    | smul c y _ h1 => exact hs₂ c x y z h1
  | zero => exact h0₁ y z
  | add x x' _ _ h1 h2 => exact ha₁ x x' y z h1 h2
  | smul c x _ h1 => exact hs₁ c x y z h1

namespace VComponent

variable (D : VComponent laws)

/-! ## The physical readings of the coherence diagrams -/

/-- The physical map of a tensor of identities is the identity. -/
theorem phys_tensor_id (U V : List (Fin D.G.pieces)) :
    (VDiag.tensor (VDiag.id U) (VDiag.id V) : VDiag D.G _ _).phys laws D.e =
      (VDiag.id (U ++ V) : VDiag D.G _ _).phys laws D.e := by
  rw [phys_cut D.hG D.he D.hee D.hes D.hep]
  change ocut R D.e (ocast R _ _ (otensor laws (ocut R R.unit (projWord laws D.G.proj U))
    (ocut R R.unit (projWord laws D.G.proj V)))) = ocut R D.e (projWord laws D.G.proj (U ++ V))
  rw [ocut_unit laws, ocut_unit laws, projWord_append laws D.G.proj D.hG.proj_bimod]

/-- The physical tensor product is associative up to heterogeneous equality. -/
theorem phys_tensor_assoc {U V U' V' U'' V'' : List (Fin D.G.pieces)} (d : VDiag D.G U V)
    (d' : VDiag D.G U' V') (d'' : VDiag D.G U'' V'') :
    HEq ((VDiag.tensor (VDiag.tensor d d') d'').phys laws D.e)
      ((VDiag.tensor d (VDiag.tensor d' d'')).phys laws D.e) := by
  change HEq (ocast R _ _ (otensor laws (ocast R _ _ (otensor laws (d.phys laws D.e) (d'.phys laws D.e)))
      (d''.phys laws D.e)))
    (ocast R _ _ (otensor laws (d.phys laws D.e) (ocast R _ _ (otensor laws (d'.phys laws D.e)
      (d''.phys laws D.e)))))
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  refine HEq.trans (heq_otensor (laws := laws) (R.jflat_append D.G.base U U') (R.jflat_append D.G.base V V') rfl rfl
    (heq_ocast _ _ _) HEq.rfl) ?_
  refine HEq.trans (heq_otensor_assoc (laws := laws) _ _ _) ?_
  exact heq_otensor (laws := laws) rfl rfl (R.jflat_append D.G.base U' U'').symm (R.jflat_append D.G.base V' V'').symm
    HEq.rfl (heq_ocast _ _ _).symm

/-- Tensoring with the empty identity on the left keeps the physical map. -/
theorem phys_tensor_unit_left {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) :
    HEq ((VDiag.tensor (VDiag.id []) d).phys laws D.e) (d.phys laws D.e) := by
  have hb := obimod_phys_cut D.hG D.he D.hee D.hes D.hep d
  change HEq (ocast R _ _ (otensor laws (ocut R D.e (oid laws [])) (d.phys laws D.e))) (d.phys laws D.e)
  refine (heq_ocast _ _ _).trans (heq_of_eq ?_)
  rw [otensor_ocut_left laws D.he, oid_nil_otensor laws _ hb.1, ocut_phys_cut D.hG D.he D.hee D.hes D.hep]

/-- Tensoring with the empty identity on the right keeps the physical map. -/
theorem phys_tensor_unit_right {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) :
    HEq ((VDiag.tensor d (VDiag.id [])).phys laws D.e) (d.phys laws D.e) := by
  have hb := obimod_phys_cut D.hG D.he D.hee D.hes D.hep d
  change HEq (ocast R _ _ (otensor laws (d.phys laws D.e) (ocut R D.e (oid laws [])))) (d.phys laws D.e)
  refine (heq_ocast _ _ _).trans ?_
  rw [otensor_ocut_right_on laws D.he _ (D.hep U) _ _ (atUnit_eq_mul_projWord (laws := laws) (U := U)
      (projWord_idem laws _ D.hG.proj_bimod D.hG.proj_idem U) (compressed_phys_cut D.hG D.he D.hee D.hes D.hep d))
      hb.2.1,
    otensor_oid_nil laws _ hb.1, ocut_ocast]
  exact (heq_ocast _ _ _).trans (heq_of_eq (ocut_phys_cut D.hG D.he D.hee D.hes D.hep d))

/-! ## The coherence laws on the span of the readings -/

/-- The tensor map of identities is the identity. -/
theorem tmap_id_id (U V : List (Fin D.G.pieces)) : D.tmap (D.rd (.id U)) (D.rd (.id V)) = D.rd (.id (U ++ V)) := by
  rw [← rd_tensor]
  exact VComponent.openedHom_congr (D.phys_tensor_id U V) _ _

/-- The tensor map is associative on the morphism span. -/
theorem tmap_assoc_mem {U V U' V' U'' V'' : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V}
    {g : D.obj U' ⟶ D.obj V'} {h : D.obj U'' ⟶ D.obj V''} (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan U' V')
    (hh : h ∈ D.homSpan U'' V'') :
    D.tmap (D.tmap f g) h ≫ eqToHom (congrArg D.obj (List.append_assoc V V' V'')) =
      eqToHom (congrArg D.obj (List.append_assoc U U' U'')) ≫ D.tmap f (D.tmap g h) := by
  refine span_induction₃ (fun f g h => D.tmap (D.tmap f g) h ≫ eqToHom (congrArg D.obj (List.append_assoc V V' V'')) =
      eqToHom (congrArg D.obj (List.append_assoc U U' U'')) ≫ D.tmap f (D.tmap g h)) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg hh
  · rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩ _ ⟨d'', rfl⟩
    rw [← rd_tensor, ← rd_tensor, ← rd_tensor, ← rd_tensor,
      D.rd_heq (List.append_assoc U U' U'') (List.append_assoc V V' V'') (.tensor (.tensor d d') d'')
        (.tensor d (.tensor d' d'')) (D.phys_tensor_assoc d d' d'')]
    simp
  · intro y z; simp [tmap_zero_left]
  · intro x z; simp [tmap_zero_left, tmap_zero_right]
  · intro x y; simp [tmap_zero_right]
  · intro x x' y z h1 h2; simp only [tmap_add_left, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  · intro x y y' z h1 h2
    simp only [tmap_add_left, tmap_add_right, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  · intro x y z z' h1 h2; simp only [tmap_add_right, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  · intro c x y z h1; simp only [tmap_smul_left, Linear.smul_comp, Linear.comp_smul, h1]
  · intro c x y z h1; simp only [tmap_smul_left, tmap_smul_right, Linear.smul_comp, Linear.comp_smul, h1]
  · intro c x y z h1; simp only [tmap_smul_right, Linear.smul_comp, Linear.comp_smul, h1]

/-- Tensoring with the empty identity on the left keeps members of the morphism span. -/
theorem tmap_unit_left_mem {U V : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.tmap (D.rd (.id [])) f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    rw [← rd_tensor, D.rd_heq rfl rfl d (.tensor (.id []) d) (D.phys_tensor_unit_left d).symm]
    simp
  | zero => exact D.tmap_zero_right _
  | add x y _ _ h1 h2 => rw [tmap_add_right, h1, h2]
  | smul c x _ h1 => rw [tmap_smul_right, h1]

/-- Tensoring with the empty identity on the right keeps members up to transport. -/
theorem tmap_unit_right_mem {U V : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.tmap f (D.rd (.id [])) ≫ eqToHom (congrArg D.obj (List.append_nil V)) =
      eqToHom (congrArg D.obj (List.append_nil U)) ≫ f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    rw [← rd_tensor, D.rd_heq (List.append_nil U).symm (List.append_nil V).symm d (.tensor d (.id []))
      (D.phys_tensor_unit_right d).symm]
    simp
  | zero => simp [tmap_zero_left]
  | add x y _ _ h1 h2 => rw [tmap_add_left, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  | smul c x _ h1 => rw [tmap_smul_left, Linear.smul_comp, Linear.comp_smul, h1]

end VComponent

namespace VWord

variable {D : VComponent laws}

/-- The bimodule map of a composite with a transport is the composite with the transported identity.
-/
theorem hom_comp_eqToHom {X Y Z : VWord laws D} (f : X ⟶ Y) (h : Y = Z) :
    hom (f ≫ eqToHom h) = hom f ≫ eqToHom (congrArg (fun W : VWord laws D => D.obj W.word) h) := by
  subst h; simp

/-- The bimodule map of a transport followed by a morphism is the transported identity followed by
    the bimodule map of the morphism. -/
theorem hom_eqToHom_comp {X Y Z : VWord laws D} (h : X = Y) (f : Y ⟶ Z) :
    hom (eqToHom h ≫ f) = eqToHom (congrArg (fun W : VWord laws D => D.obj W.word) h) ≫ hom f := by
  subst h; simp

/-- The tensor product of words and of maps, with the identifications of equal words as coherence maps. -/
instance monoidalStruct : MonoidalCategoryStruct (VWord laws D) where
  tensorObj X Y := ⟨X.word ++ Y.word⟩
  whiskerLeft X _ _ f := ⟨D.tmap (D.rd (.id X.word)) f.1, D.tmap_mem (D.rd_mem _) f.2⟩
  whiskerRight f Y := ⟨D.tmap f.1 (D.rd (.id Y.word)), D.tmap_mem f.2 (D.rd_mem _)⟩
  tensorHom f g := ⟨D.tmap f.1 g.1, D.tmap_mem f.2 g.2⟩
  tensorUnit := ⟨[]⟩
  associator X Y Z := eqToIso (congrArg VWord.mk (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (rfl : (⟨[] ++ X.word⟩ : VWord laws D) = X)
  rightUnitor X := eqToIso (congrArg VWord.mk (List.append_nil X.word))

/-- The word of a tensor of words is the concatenation. -/
@[simp] theorem tensorObj_word (X Y : VWord laws D) : (X ⊗ Y).word = X.word ++ Y.word := rfl
/-- The bimodule map of a tensor of morphisms is the tensor map. -/
@[simp] theorem hom_tensorHom {X Y X' Y' : VWord laws D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    hom (f ⊗ₘ g) = D.tmap (hom f) (hom g) := rfl
/-- The bimodule map of a left whiskering is the tensor map with the identity. -/
@[simp] theorem hom_whiskerLeft (X : VWord laws D) {Y Z : VWord laws D} (f : Y ⟶ Z) :
    hom (X ◁ f) = D.tmap (D.rd (.id X.word)) (hom f) := rfl
/-- The bimodule map of a right whiskering is the tensor map with the identity. -/
@[simp] theorem hom_whiskerRight {X Y : VWord laws D} (f : X ⟶ Y) (Z : VWord laws D) :
    hom (f ▷ Z) = D.tmap (hom f) (D.rd (.id Z.word)) := rfl

/-- The tensor of identities is the identity. -/
theorem id_tensorHom_id' (X Y : VWord laws D) : (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y) :=
  hom_ext (D.tmap_id_id X.word Y.word)

/-- Tensoring a transport with an identity is a transport. -/
theorem eqToHom_tensorHom_id {X X' : VWord laws D} (h : X = X') (Z : VWord laws D) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (congrArg (· ⊗ Z) h) := by
  subst h; exact id_tensorHom_id' _ _

/-- Tensoring an identity with a transport is a transport. -/
theorem id_tensorHom_eqToHom (W : VWord laws D) {X X' : VWord laws D} (h : X = X') :
    (𝟙 W ⊗ₘ eqToHom h) = eqToHom (congrArg (W ⊗ ·) h) := by
  subst h; exact id_tensorHom_id' _ _

/-- The associator is the transport along the associativity of words. -/
theorem associator_hom' (X Y Z : VWord laws D) :
    (α_ X Y Z).hom = eqToHom (congrArg VWord.mk (List.append_assoc X.word Y.word Z.word)) := rfl

/-- The left unitor is the identity transport. -/
theorem leftUnitor_hom' (X : VWord laws D) :
    (λ_ X).hom = eqToHom (rfl : (⟨[] ++ X.word⟩ : VWord laws D) = X) := rfl

/-- The right unitor is the transport along the empty suffix. -/
theorem rightUnitor_hom' (X : VWord laws D) :
    (ρ_ X).hom = eqToHom (congrArg VWord.mk (List.append_nil X.word)) := rfl

/-- The associator is natural. -/
theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : VWord laws D} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  apply hom_ext
  rw [associator_hom', associator_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  exact D.tmap_assoc_mem f₁.2 f₂.2 f₃.2

/-- The left unitor is natural. -/
theorem leftUnitor_naturality' {X Y : VWord laws D} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (VWord laws D)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply hom_ext
  rw [leftUnitor_hom', leftUnitor_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact D.tmap_unit_left_mem f.2

/-- The right unitor is natural. -/
theorem rightUnitor_naturality' {X Y : VWord laws D} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (VWord laws D))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply hom_ext
  rw [rightUnitor_hom', rightUnitor_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  exact D.tmap_unit_right_mem f.2

/-- The pentagon identity. -/
theorem pentagon' (W X Y Z : VWord laws D) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  simp only [associator_hom', eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]

/-- The triangle identity. -/
theorem triangle' (X Y : VWord laws D) :
    (α_ X (𝟙_ (VWord laws D)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
  simp only [associator_hom', leftUnitor_hom', rightUnitor_hom', eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    eqToHom_trans]

/-- **The verification category is monoidal** (Section 15). -/
instance monoidal : MonoidalCategory (VWord laws D) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id')
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext (D.tmap_comp _ _ _ _).symm)
    (associator_naturality := associator_naturality')
    (leftUnitor_naturality := leftUnitor_naturality')
    (rightUnitor_naturality := rightUnitor_naturality')
    (pentagon := pentagon')
    (triangle := triangle')

/-- The verification category is monoidal preadditive. -/
instance monoidalPreadditive : MonoidalPreadditive (VWord laws D) where
  whiskerLeft_zero := hom_ext (D.tmap_zero_right _)
  zero_whiskerRight := hom_ext (D.tmap_zero_left _)
  whiskerLeft_add _ _ := hom_ext (D.tmap_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (D.tmap_add_left _ _ _)

/-- The verification category is monoidal `ℂ`-linear. -/
instance monoidalLinear : MonoidalLinear ℂ (VWord laws D) where
  whiskerLeft_smul := by intros; exact hom_ext (D.tmap_smul_right _ _ _)
  smul_whiskerRight := by intros; exact hom_ext (D.tmap_smul_left _ _ _)

/-- The adjoint of the identity reading is the identity reading. -/
theorem adj_rd_id (U : List (Fin D.G.pieces)) : Chains.BimCat.adj (D.rd (.id U)) = D.rd (.id U) :=
  congrArg hom (dagger.adjoint_id (⟨U⟩ : VWord laws D))

/-- The adjoint of a transport is the inverse transport. -/
theorem adjoint_eqToHom {X Y : VWord laws D} (h : X = Y) : dagger.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h; exact dagger.adjoint_id _

/-- **The verification category is a monoidal dagger category.** -/
def monoidalDagger : SymPlGH.MonoidalDagger (VWord laws D) where
  toComplexDagger := dagger
  adjoint_whiskerLeft X _ _ f := hom_ext (by
    change Chains.BimCat.adj (D.tmap _ _) = D.tmap _ _
    rw [D.adj_tmap, adj_rd_id]
    rfl)
  adjoint_whiskerRight f X := hom_ext (by
    change Chains.BimCat.adj (D.tmap _ _) = D.tmap _ _
    rw [D.adj_tmap, adj_rd_id]
    rfl)
  adjoint_associator X Y Z := adjoint_eqToHom (congrArg VWord.mk (List.append_assoc X.word Y.word Z.word))
  adjoint_leftUnitor X := adjoint_eqToHom (rfl : (⟨[] ++ X.word⟩ : VWord laws D) = X)
  adjoint_rightUnitor X := adjoint_eqToHom (congrArg VWord.mk (List.append_nil X.word))

end VWord

end SymPlGH.Evaluation.Odd.Record
