module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCategory
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorIso
public import SymPlGH.Literature.CompactOpeningDagger

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral category at an atom is a monoidal dagger category

Lemma 15.17 and Section 13 (the tensor rule of opened maps),
Section 43 (the balanced product).

The bimodule of the joined word `U ++ U'` is the balanced product of the bimodules of `U` and `U'` through the
multiplication map (`RecordDatum.openedTensorIso`); the tensor product of two maps is their balanced tensor product
transported through it (`AtomDatum.tmap`). On readings of neutral maps at the atom it is the reading of their
opened tensor product (`AtomDatum.rd_tensor`), so the span of the readings is closed under it. The tensor product
of two words is their concatenation; the associator and the unitors are the identifications of equal words. Their
naturality reduces, on readings, to the associativity and the unit laws of the opened tensor product
(`otensor_assoc`, `oid_nil_otensor`, `otensor_oid_nil`; the atom passes the second factor since the first factor
absorbs the range projection of its source), and extends to the span by linearity. The adjoint is compatible with
the tensor product since the identifications of balanced products are unitary (`AtomWord.monoidalDagger`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- A statement additive and homogeneous in each of three arguments holds on spans when it holds on
generators. -/
alias AtomDatum.span_induction₃ := SymPlGH.Evaluation.Odd.Record.span_induction₃

namespace AtomDatum

variable (D : AtomDatum laws)

/-! ### The tensor product of maps -/

/-- The identification of the balanced product of the bimodules of two words with the bimodule of the joined
word. -/
def tIso (U U' : List (Fin D.p)) : D.obj U ⊗ D.obj U' ≅ D.obj (U ++ U') :=
  R.openedTensorIso laws _ _ ≪≫ eqToIso (congrArg (R.openedObj laws) (D.W.wword_map_append_ty D.ty U U').symm)

/-- **The tensor product of maps of words**: the balanced tensor product, transported to the joined words. -/
def tmap {U V U' V' : List (Fin D.p)} (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.obj (U ++ U') ⟶ D.obj (V ++ V') :=
  (D.tIso U U').inv ≫ (f ⊗ₘ g) ≫ (D.tIso V V').hom

/-- The tensor product of maps of the span respects composition. -/
theorem tmap_comp {U V X U' V' X' : List (Fin D.p)} (f : D.obj U ⟶ D.obj V) (f' : D.obj V ⟶ D.obj X)
    (g : D.obj U' ⟶ D.obj V') (g' : D.obj V' ⟶ D.obj X') :
    D.tmap (f ≫ f') (g ≫ g') = D.tmap f g ≫ D.tmap f' g' := by
  simp [tmap]

section Linear

variable {U V U' V' : List (Fin D.p)}

/-- The tensor product of maps is additive in the left factor. -/
theorem tmap_add_left (f f' : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap (f + f') g = D.tmap f g + D.tmap f' g := by
  simp [tmap, MonoidalPreadditive.add_tensor]

/-- The tensor product of maps is additive in the right factor. -/
theorem tmap_add_right (f : D.obj U ⟶ D.obj V) (g g' : D.obj U' ⟶ D.obj V') :
    D.tmap f (g + g') = D.tmap f g + D.tmap f g' := by
  simp [tmap, MonoidalPreadditive.tensor_add]

/-- The tensor product of maps is homogeneous in the left factor. -/
theorem tmap_smul_left (c : ℂ) (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap (c • f) g = c • D.tmap f g := by
  simp [tmap, MonoidalCategory.tensorHom_def]

/-- The tensor product of maps is homogeneous in the right factor. -/
theorem tmap_smul_right (c : ℂ) (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap f (c • g) = c • D.tmap f g := by
  simp [tmap, MonoidalCategory.tensorHom_def]

/-- The tensor product with a zero left factor is zero. -/
theorem tmap_zero_left (g : D.obj U' ⟶ D.obj V') : D.tmap (0 : D.obj U ⟶ D.obj V) g = 0 := by
  simpa using D.tmap_smul_left (0 : ℂ) (0 : D.obj U ⟶ D.obj V) g

/-- The tensor product with a zero right factor is zero. -/
theorem tmap_zero_right (f : D.obj U ⟶ D.obj V) : D.tmap f (0 : D.obj U' ⟶ D.obj V') = 0 := by
  simpa using D.tmap_smul_right (0 : ℂ) f (0 : D.obj U' ⟶ D.obj V')

/-- The tensor product of maps of words as a bilinear map. -/
def tmapL : (D.obj U ⟶ D.obj V) →ₗ[ℂ] (D.obj U' ⟶ D.obj V') →ₗ[ℂ] (D.obj (U ++ U') ⟶ D.obj (V ++ V')) :=
  LinearMap.mk₂ ℂ D.tmap D.tmap_add_left D.tmap_smul_left D.tmap_add_right D.tmap_smul_right

end Linear

variable {D}

/-- **The tensor product of readings is the reading of the tensor product.** -/
theorem rd_tensor {U V U' V' : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} {g : R.OMap (D.wd U') (D.wd V')}
    (hf : D.At f) (hg : D.At g) : D.rd (tens f g) (at_tens hf hg) = D.tmap (D.rd f hf) (D.rd g hg) := by
  have h := openedHom_heq (D.W.wword_map_append_ty D.ty U U').symm (D.W.wword_map_append_ty D.ty V V').symm
    (heq_tens f g).symm (obimod_otensor hf.1.1 hg.1.1) (at_tens hf hg).1.1
  change R.openedHom laws _ _ = _ at h
  rw [rd]
  refine h.trans ?_
  rw [R.openedHom_otensor laws hf.1.1 hg.1.1]
  simp [tmap, tIso, rd]

/-- The span of the diagrams is closed under tensor products. -/
theorem tmap_mem {U V U' V' : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} {g : D.obj U' ⟶ D.obj V'}
    (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan U' V') : D.tmap f g ∈ D.homSpan (U ++ U') (V ++ V') := by
  change D.tmapL f g ∈ _
  refine bilin_mem_span _ ?_ hf hg
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  change D.tmap (D.rd f hf) (D.rd g hg) ∈ _
  rw [← rd_tensor]
  exact rd_mem _ _

/-- The adjoint of an identification of equal words is its inverse. -/
theorem adj_eqToHom {u u' : List (Fin R.letters)} (h : u = u') :
    Chains.BimCat.adj (eqToHom (congrArg (R.openedObj laws) h)) =
      eqToHom (congrArg (R.openedObj laws) h.symm) := by
  subst h
  exact Chains.BimHom.ext (by simp)

variable (D) in
/-- The adjoint of the tensor comparison is its inverse. -/
theorem adj_tIso_hom (U U' : List (Fin D.p)) : Chains.BimCat.adj (D.tIso U U').hom = (D.tIso U U').inv := by
  have ec : ∀ {A B C : Chains.BimCat (R.refFrobenius laws)} (x : A ⟶ B) (y : B ⟶ C),
      Chains.BimCat.adj (x ≫ y) = Chains.BimCat.adj y ≫ Chains.BimCat.adj x :=
    fun x y => Chains.BimHom.ext (by simp [Matrix.conjTranspose_mul])
  change Chains.BimCat.adj ((R.openedTensorIso laws _ _).hom ≫
      eqToHom (congrArg (R.openedObj laws) (D.W.wword_map_append_ty D.ty U U').symm)) =
    eqToHom (congrArg (R.openedObj laws) (D.W.wword_map_append_ty D.ty U U').symm).symm ≫
      (R.openedTensorIso laws _ _).inv
  rw [ec, adj_eqToHom (laws := laws) (D.W.wword_map_append_ty D.ty U U').symm]
  rfl

/-- **The tensor product commutes with the adjoint.** -/
theorem adj_tmap {U V U' V' : List (Fin D.p)} (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    Chains.BimCat.adj (D.tmap f g) = D.tmap (Chains.BimCat.adj f) (Chains.BimCat.adj g) := by
  have e1 : Chains.BimCat.adj (f ⊗ₘ g) = Chains.BimCat.adj f ⊗ₘ Chains.BimCat.adj g :=
    Chains.BimHom.ext (Chains.BimCat.tmat_conjTranspose _ _)
  have e2 : Chains.BimCat.adj (D.tIso U U').inv = (D.tIso U U').hom := by
    rw [← D.adj_tIso_hom U U']; exact Chains.BimHom.ext (Matrix.conjTranspose_conjTranspose _)
  have ec : ∀ {A B C E : Chains.BimCat (R.refFrobenius laws)} (x : A ⟶ B) (y : B ⟶ C) (z : C ⟶ E),
      Chains.BimCat.adj (x ≫ y ≫ z) = Chains.BimCat.adj z ≫ Chains.BimCat.adj y ≫ Chains.BimCat.adj x :=
    fun x y z => Chains.BimHom.ext (by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc])
  rw [tmap, ec, D.adj_tIso_hom, e1, e2]
  rfl

/-! ### The coherence of the tensor product on neutral maps -/

/-- The tensor product of opened maps is associative up to the identification of words. -/
theorem tens_assoc_heq {U V U' V' U'' V'' : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V))
    (g : R.OMap (D.wd U') (D.wd V')) (h : R.OMap (D.wd U'') (D.wd V'')) :
    HEq (tens (tens f g) h) (tens f (tens g h)) := by
  refine (heq_tens _ _).trans (HEq.trans ?_ (heq_tens _ _).symm)
  refine HEq.trans (heq_otensor (laws := laws) (D.W.wword_map_append_ty D.ty U U')
    (D.W.wword_map_append_ty D.ty V V') rfl rfl (heq_tens f g) HEq.rfl) ?_
  refine HEq.trans (RecordDatum.heq_otensor_assoc (laws := laws) _ _ _) ?_
  exact heq_otensor (laws := laws) rfl rfl (D.W.wword_map_append_ty D.ty U' U'').symm
    (D.W.wword_map_append_ty D.ty V' V'').symm HEq.rfl (heq_tens g h).symm

/-- Tensoring with the identity of the empty word on the left gives the same map. -/
theorem tens_unit_left_heq {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    HEq (tens (D.idm []) f) f := by
  refine (heq_tens _ _).trans (heq_of_eq ?_)
  change otensor laws (ocut R D.ev (oid laws [])) f = f
  rw [otensor_ocut_left laws D.e_central, oid_nil_otensor laws _ hf.1.1.1, hf.2]

/-- Tensoring with the identity of the empty word on the right gives the same map. -/
theorem tens_unit_right_heq {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    HEq (tens f (D.idm [])) f := by
  refine (heq_tens _ _).trans ?_
  change HEq (otensor laws f (ocut R D.ev (oid laws []))) f
  rw [otensor_ocut_right_of_proj D.hW D.e_scalar hf.1.1 (ocomp_projWord_of_neutral D.hW hf.1) _
      (R.leftLinear_oid laws []),
    otensor_oid_nil laws _ hf.1.1.1, ocut_ocast, hf.2]
  exact heq_ocast _ _ _

/-! ### The coherence laws on the span of the readings -/

variable (D) in
/-- The tensor product of two identities is the identity of the concatenated word. -/
theorem tmap_id_id (U V : List (Fin D.p)) :
    D.tmap (D.rd (D.idm U) (D.at_idm U)) (D.rd (D.idm V) (D.at_idm V)) = D.rd (D.idm (U ++ V)) (D.at_idm _) := by
  rw [← rd_tensor]
  exact rd_congr (tens_idm U V) _ _

/-- The tensor product of maps of the span is associative up to the identification of words. -/
theorem tmap_assoc_mem {U V U' V' U'' V'' : List (Fin D.p)} {f : D.obj U ⟶ D.obj V}
    {g : D.obj U' ⟶ D.obj V'} {h : D.obj U'' ⟶ D.obj V''} (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan U' V')
    (hh : h ∈ D.homSpan U'' V'') :
    D.tmap (D.tmap f g) h ≫ eqToHom (congrArg D.obj (List.append_assoc V V' V'')) =
      eqToHom (congrArg D.obj (List.append_assoc U U' U'')) ≫ D.tmap f (D.tmap g h) := by
  refine span_induction₃ (fun f g h => D.tmap (D.tmap f g) h ≫ eqToHom (congrArg D.obj (List.append_assoc V V' V''))
      = eqToHom (congrArg D.obj (List.append_assoc U U' U'')) ≫ D.tmap f (D.tmap g h)) ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg hh
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    rw [← rd_tensor, ← rd_tensor, ← rd_tensor, ← rd_tensor,
      rd_heq (List.append_assoc U U' U'') (List.append_assoc V V' V'') (at_tens (at_tens hf hg) hh)
        (at_tens hf (at_tens hg hh)) (tens_assoc_heq f g h)]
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

/-- The tensor product with the identity of the empty word on the left fixes a map of the span. -/
theorem tmap_unit_left_mem {U V : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.tmap (D.rd (D.idm []) (D.at_idm [])) f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← rd_tensor, rd_heq rfl rfl hf (at_tens (D.at_idm []) hf) (tens_unit_left_heq hf).symm]
    simp
  | zero => exact D.tmap_zero_right _
  | add x y _ _ h1 h2 => rw [tmap_add_right, h1, h2]
  | smul c x _ h1 => rw [tmap_smul_right, h1]

/-- The tensor product with the identity of the empty word on the right fixes a map of the span, up to the
identification of words. -/
theorem tmap_unit_right_mem {U V : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.tmap f (D.rd (D.idm []) (D.at_idm [])) ≫ eqToHom (congrArg D.obj (List.append_nil V)) =
      eqToHom (congrArg D.obj (List.append_nil U)) ≫ f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← rd_tensor, rd_heq (List.append_nil U).symm (List.append_nil V).symm hf (at_tens hf (D.at_idm []))
      (tens_unit_right_heq hf).symm]
    simp
  | zero => simp [tmap_zero_left]
  | add x y _ _ h1 h2 => rw [tmap_add_left, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  | smul c x _ h1 => rw [tmap_smul_left, Linear.smul_comp, Linear.comp_smul, h1]

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-- The underlying map of `f` followed by an identification of objects is the underlying map of `f`
    followed by the identification of the words. -/
theorem hom_comp_eqToHom {X Y Z : AtomWord laws D} (f : X ⟶ Y) (h : Y = Z) :
    hom (f ≫ eqToHom h) = hom f ≫ eqToHom (congrArg (fun W : AtomWord laws D => D.obj W.word) h) := by
  subst h; simp

/-- The underlying map of an identification of objects followed by `f` is the identification of the
    words followed by the underlying map of `f`. -/
theorem hom_eqToHom_comp {X Y Z : AtomWord laws D} (h : X = Y) (f : Y ⟶ Z) :
    hom (eqToHom h ≫ f) = eqToHom (congrArg (fun W : AtomWord laws D => D.obj W.word) h) ≫ hom f := by
  subst h; simp

/-- The tensor product of words and of maps, with the identifications of equal words as coherence maps. -/
instance monoidalStruct : MonoidalCategoryStruct (AtomWord laws D) where
  tensorObj X Y := ⟨X.word ++ Y.word⟩
  whiskerLeft X _ _ f := ⟨D.tmap (D.rd (D.idm X.word) (D.at_idm _)) f.1, tmap_mem (rd_mem _ _) f.2⟩
  whiskerRight f Y := ⟨D.tmap f.1 (D.rd (D.idm Y.word) (D.at_idm _)), tmap_mem f.2 (rd_mem _ _)⟩
  tensorHom f g := ⟨D.tmap f.1 g.1, tmap_mem f.2 g.2⟩
  tensorUnit := ⟨[]⟩
  associator X Y Z := eqToIso (congrArg AtomWord.mk (List.append_assoc X.word Y.word Z.word))
  leftUnitor X := eqToIso (rfl : (⟨[] ++ X.word⟩ : AtomWord laws D) = X)
  rightUnitor X := eqToIso (congrArg AtomWord.mk (List.append_nil X.word))

/-- The word of a tensor product of atom words is the concatenation. -/
@[simp] theorem tensorObj_word (X Y : AtomWord laws D) : (X ⊗ Y).word = X.word ++ Y.word := rfl
/-- The underlying map of a tensor product of maps is the tensor product of the underlying maps. -/
@[simp] theorem hom_tensorHom {X Y X' Y' : AtomWord laws D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    hom (f ⊗ₘ g) = D.tmap (hom f) (hom g) := rfl
/-- The underlying map of `X ◁ f` is the tensor of the identity of the word of `X` with the
    underlying map of `f`. -/
@[simp] theorem hom_whiskerLeft (X : AtomWord laws D) {Y Z : AtomWord laws D} (f : Y ⟶ Z) :
    hom (X ◁ f) = D.tmap (D.rd (D.idm X.word) (D.at_idm _)) (hom f) := rfl
/-- The underlying map of `f ▷ Z` is the tensor of the underlying map of `f` with the identity of
    the word of `Z`. -/
@[simp] theorem hom_whiskerRight {X Y : AtomWord laws D} (f : X ⟶ Y) (Z : AtomWord laws D) :
    hom (f ▷ Z) = D.tmap (hom f) (D.rd (D.idm Z.word) (D.at_idm _)) := rfl

/-- The tensor product of two identities is the identity. -/
theorem id_tensorHom_id' (X Y : AtomWord laws D) : (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y) :=
  hom_ext (D.tmap_id_id X.word Y.word)

/-- An identification of objects tensored with an identity is an identification of objects. -/
theorem eqToHom_tensorHom_id {X X' : AtomWord laws D} (h : X = X') (Z : AtomWord laws D) :
    (eqToHom h ⊗ₘ 𝟙 Z) = eqToHom (congrArg (· ⊗ Z) h) := by
  subst h; exact id_tensorHom_id' _ _

/-- An identity tensored with an identification of objects is an identification of objects. -/
theorem id_tensorHom_eqToHom (W : AtomWord laws D) {X X' : AtomWord laws D} (h : X = X') :
    (𝟙 W ⊗ₘ eqToHom h) = eqToHom (congrArg (W ⊗ ·) h) := by
  subst h; exact id_tensorHom_id' _ _

/-- The associator is the identification of words along associativity of concatenation. -/
theorem associator_hom' (X Y Z : AtomWord laws D) :
    (α_ X Y Z).hom = eqToHom (congrArg AtomWord.mk (List.append_assoc X.word Y.word Z.word)) := rfl

/-- The inverse associator is the identification of words along associativity of concatenation. -/
theorem associator_inv' (X Y Z : AtomWord laws D) :
    (α_ X Y Z).inv = eqToHom (congrArg AtomWord.mk (List.append_assoc X.word Y.word Z.word)).symm := rfl

/-- The left unitor is the identity identification. -/
theorem leftUnitor_hom' (X : AtomWord laws D) :
    (λ_ X).hom = eqToHom (rfl : (⟨[] ++ X.word⟩ : AtomWord laws D) = X) := rfl

/-- The inverse left unitor is the identity identification. -/
theorem leftUnitor_inv' (X : AtomWord laws D) :
    (λ_ X).inv = eqToHom (rfl : (⟨[] ++ X.word⟩ : AtomWord laws D) = X).symm := rfl

/-- The right unitor is the identification along `X ++ [] = X`. -/
theorem rightUnitor_hom' (X : AtomWord laws D) :
    (ρ_ X).hom = eqToHom (congrArg AtomWord.mk (List.append_nil X.word)) := rfl

/-- The inverse right unitor is the identification along `X ++ [] = X`. -/
theorem rightUnitor_inv' (X : AtomWord laws D) :
    (ρ_ X).inv = eqToHom (congrArg AtomWord.mk (List.append_nil X.word)).symm := rfl

/-- Naturality of the associator. -/
theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : AtomWord laws D} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) : ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  apply hom_ext
  rw [associator_hom', associator_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  exact tmap_assoc_mem f₁.2 f₂.2 f₃.2

/-- Naturality of the left unitor. -/
theorem leftUnitor_naturality' {X Y : AtomWord laws D} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (AtomWord laws D)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  apply hom_ext
  rw [leftUnitor_hom', leftUnitor_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact tmap_unit_left_mem f.2

/-- Naturality of the right unitor. -/
theorem rightUnitor_naturality' {X Y : AtomWord laws D} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (AtomWord laws D))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  apply hom_ext
  rw [rightUnitor_hom', rightUnitor_hom', hom_comp_eqToHom, hom_eqToHom_comp]
  exact tmap_unit_right_mem f.2

/-- The pentagon identity. -/
theorem pentagon' (W X Y Z : AtomWord laws D) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  simp only [associator_hom', eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans]

/-- The triangle identity. -/
theorem triangle' (X Y : AtomWord laws D) :
    (α_ X (𝟙_ (AtomWord laws D)) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = ((ρ_ X).hom ⊗ₘ 𝟙 Y) := by
  simp only [associator_hom', leftUnitor_hom', rightUnitor_hom', eqToHom_tensorHom_id, id_tensorHom_eqToHom,
    eqToHom_trans]

/-- **The neutral category at an atom is monoidal** (Section 15). -/
instance monoidal : MonoidalCategory (AtomWord laws D) :=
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

/-- The monoidal category of atom words is monoidal preadditive. -/
instance monoidalPreadditive : MonoidalPreadditive (AtomWord laws D) where
  whiskerLeft_zero := hom_ext (D.tmap_zero_right _)
  zero_whiskerRight := hom_ext (D.tmap_zero_left _)
  whiskerLeft_add _ _ := hom_ext (D.tmap_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (D.tmap_add_left _ _ _)

/-- The monoidal category of atom words is monoidal `ℂ`-linear. -/
instance monoidalLinear : MonoidalLinear ℂ (AtomWord laws D) where
  whiskerLeft_smul := by intros; exact hom_ext (D.tmap_smul_right _ _ _)
  smul_whiskerRight := by intros; exact hom_ext (D.tmap_smul_left _ _ _)

/-- The reading of the identity of a word is self-adjoint. -/
theorem adj_rd_id (U : List (Fin D.p)) :
    Chains.BimCat.adj (D.rd (D.idm U) (D.at_idm U)) = D.rd (D.idm U) (D.at_idm U) :=
  congrArg hom (dagger.adjoint_id (⟨U⟩ : AtomWord laws D))

/-- The dagger of an identification of objects is the inverse identification. -/
theorem adjoint_eqToHom {X Y : AtomWord laws D} (h : X = Y) : dagger.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h; exact dagger.adjoint_id _

/-- **The neutral category at an atom is a monoidal dagger category.** -/
def monoidalDagger : SymPlGH.MonoidalDagger (AtomWord laws D) where
  toComplexDagger := dagger
  adjoint_whiskerLeft X _ _ f := hom_ext (by
    change Chains.BimCat.adj (D.tmap _ _) = D.tmap _ _
    rw [adj_tmap, adj_rd_id]
    rfl)
  adjoint_whiskerRight f X := hom_ext (by
    change Chains.BimCat.adj (D.tmap _ _) = D.tmap _ _
    rw [adj_tmap, adj_rd_id]
    rfl)
  adjoint_associator X Y Z := adjoint_eqToHom (congrArg AtomWord.mk (List.append_assoc X.word Y.word Z.word))
  adjoint_leftUnitor X := adjoint_eqToHom (rfl : (⟨[] ++ X.word⟩ : AtomWord laws D) = X)
  adjoint_rightUnitor X := adjoint_eqToHom (congrArg AtomWord.mk (List.append_nil X.word))

/-- The tensor product of maps attached to neutral maps is the map attached to their tensor product. -/
theorem tensorHom_ofAt {U V U' V' : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)}
    {g : R.OMap (D.wd U') (D.wd V')} (hf : D.At f) (hg : D.At g) :
    (ofAt f hf ⊗ₘ ofAt g hg : (⟨U⟩ : AtomWord laws D) ⊗ ⟨U'⟩ ⟶ (⟨V⟩ : AtomWord laws D) ⊗ ⟨V'⟩) =
      ofAt (tens f g) (at_tens hf hg) :=
  hom_ext (rd_tensor hf hg).symm

end AtomWord

end SymPlGH.Evaluation.Odd.Record
