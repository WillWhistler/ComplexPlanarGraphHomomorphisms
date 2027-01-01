module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedHat
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorCoherence
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorUnit
public import SymPlGH.Evaluation.Odd.Record.OpeningWords
public import SymPlGH.Evaluation.Odd.Record.RealizeTensor
public import SymPlGH.Evaluation.Odd.Record.Support.SupportChartSep
public import SymPlGH.Evaluation.Odd.Record.VerSetup
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal
public import SymPlGH.Evaluation.Odd.Chains.SeedGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened words of a record as a monoidal dagger category

Lemma 13.19 (an opened map is determined by its bimodule map; the tensor rule: the opened word of a
juxtaposition is the balanced product of the opened words).

The words of a record, with the maps of bimodules over the reference between their opened objects, form a category
(`RecordDatum.WordCat`). The juxtaposition of words, and the balanced products of maps transported along the
identifications `openedTensorIso`, make it a monoidal category induced from the bimodules (`Monoidal.induced`): the
identifications are coherent with the associators and the unitors (`openedTensorIso_assoc`,
`openedTensorIso_leftUnitor`, `openedTensorIso_rightUnitor`). With the adjoint of the bimodules it is a monoidal
dagger category (`RecordDatum.wordDagger`). The reading of an opened bimodule map as a map of opened words
(`RecordDatum.wordHom`) is injective and carries the opened composition, adjoint, identity, tensor product,
reindexing, cut by a central element and scalar multiple to the structure of this category on the nose
(`wordHom_ocomp`, `wordHom_oadj`, `wordHom_oid`, `wordHom_otensor`, `wordHom_ocast`, `wordHom_ocut`,
`wordHom_smul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open Chains (BimCat)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The opened words of a record**: the words, with the maps of bimodules between their opened objects. -/
@[ext]
structure WordCat (laws : R.Laws) : Type where
  /-- The word. -/
  word : List (Fin R.letters)

variable (laws : R.Laws)

instance : Category (WordCat laws) where
  Hom u v := R.openedObj laws u.word ⟶ R.openedObj laws v.word
  id u := 𝟙 (R.openedObj laws u.word)
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- **The opened object of a word.** -/
def wordFunctor : WordCat laws ⥤ BimCat (R.refFrobenius laws) where
  obj u := R.openedObj laws u.word
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (wordFunctor laws).Faithful where
  map_injective h := h

/-- The opened object of a word is its image under the word functor. -/
@[simp]
theorem wordFunctor_obj (u : WordCat laws) : (wordFunctor laws).obj u = R.openedObj laws u.word := rfl

instance : MonoidalCategoryStruct (WordCat laws) where
  tensorObj u v := ⟨u.word ++ v.word⟩
  whiskerLeft u _ _ g := ptmap laws (𝟙 (R.openedObj laws u.word)) g
  whiskerRight f w := ptmap laws f (𝟙 (R.openedObj laws w.word))
  tensorHom f g := ptmap laws f g
  tensorUnit := ⟨[]⟩
  associator u v w := eqToIso (WordCat.ext (List.append_assoc u.word v.word w.word))
  leftUnitor _ := Iso.refl _
  rightUnitor u := eqToIso (WordCat.ext (List.append_nil u.word))

/-- The word of a tensor product is the concatenation. -/
@[simp]
theorem tensorObj_word (u v : WordCat laws) : (u ⊗ v).word = u.word ++ v.word := rfl

/-- The word of the unit is empty. -/
@[simp]
theorem tensorUnit_word : (𝟙_ (WordCat laws)).word = [] := rfl

/-- **The data inducing the monoidal structure of the opened words**: the identifications of the opened words of
juxtapositions with the balanced products, coherent with the associators and the unitors. -/
def wordData : Monoidal.InducingFunctorData (wordFunctor laws) where
  μIso u v := R.openedTensorIso laws u.word v.word
  whiskerLeft_eq u _ _ g := by
    change ptmap laws (𝟙 (R.openedObj laws u.word)) g = _
    unfold ptmap
    rw [MonoidalCategory.id_tensorHom]
    rfl
  whiskerRight_eq f w := by
    change ptmap laws f (𝟙 (R.openedObj laws w.word)) = _
    unfold ptmap
    rw [MonoidalCategory.tensorHom_id]
    rfl
  tensorHom_eq f g := rfl
  εIso := R.openedUnitIso laws
  associator_eq u v w := by
    have h := R.openedTensorIso_assoc laws u.word v.word w.word
    have hp : (u ⊗ v) ⊗ w = u ⊗ (v ⊗ w) := WordCat.ext (List.append_assoc u.word v.word w.word)
    change (wordFunctor laws).map (eqToHom hp) = _
    rw [eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom, Category.assoc, wordFunctor_obj, tensorObj_word]
    rw [← h]
    simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  leftUnitor_eq u := by
    have h := R.openedTensorIso_leftUnitor laws u.word
    change 𝟙 (R.openedObj laws u.word) = _
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, MonoidalCategory.tensorHom_id,
      Category.assoc, wordFunctor_obj, tensorObj_word, tensorUnit_word]
    rw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]
    rfl
  rightUnitor_eq u := by
    have h := R.openedTensorIso_rightUnitor laws u.word
    have hp : u ⊗ 𝟙_ (WordCat laws) = u := WordCat.ext (List.append_nil u.word)
    change (wordFunctor laws).map (eqToHom hp) = _
    rw [eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, MonoidalCategory.id_tensorHom,
      Category.assoc, wordFunctor_obj, tensorObj_word, tensorUnit_word]
    rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id_assoc]

instance : MonoidalCategory (WordCat laws) := Monoidal.induced (wordFunctor laws) (wordData laws)

/-! ### The coherence isomorphisms of words as reindexings -/

/-- The transport along associativity is the associator. -/
theorem eqToHom_word_assoc (a b c : List (Fin R.letters)) (h : (⟨(a ++ b) ++ c⟩ : WordCat laws) = ⟨a ++ (b ++ c)⟩) :
    eqToHom h = (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ ⟨c⟩).hom := rfl

/-- The inverse transport along associativity is the inverse associator. -/
theorem eqToHom_word_assoc_symm (a b c : List (Fin R.letters))
    (h : (⟨a ++ (b ++ c)⟩ : WordCat laws) = ⟨(a ++ b) ++ c⟩) :
    eqToHom h = (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ ⟨c⟩).inv := rfl

/-- The transport along the empty prefix is the inverse left unitor. -/
theorem eqToHom_word_nil (a : List (Fin R.letters)) (h : (⟨a⟩ : WordCat laws) = ⟨[] ++ a⟩) :
    eqToHom h = (λ_ (⟨a⟩ : WordCat laws)).inv := rfl

/-- The transport along the empty suffix is the inverse right unitor. -/
theorem eqToHom_word_nil_right (a : List (Fin R.letters)) (h : (⟨a⟩ : WordCat laws) = ⟨a ++ []⟩) :
    eqToHom h = (ρ_ (⟨a⟩ : WordCat laws)).inv := rfl

/-- The left unitor of a word is the identity. -/
theorem leftUnitor_inv_comp_word (a : List (Fin R.letters)) {Z : WordCat laws}
    (f : (⟨[] ++ a⟩ : WordCat laws) ⟶ Z) : (λ_ (⟨a⟩ : WordCat laws)).inv ≫ f = f :=
  Category.id_comp f

instance : Preadditive (WordCat laws) where
  homGroup u v := (inferInstance : AddCommGroup (R.openedObj laws u.word ⟶ R.openedObj laws v.word))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := BimCat (R.refFrobenius laws)) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := BimCat (R.refFrobenius laws)) _ _ _ f g g'

instance : Linear ℂ (WordCat laws) where
  homModule u v := (inferInstance : Module ℂ (R.openedObj laws u.word ⟶ R.openedObj laws v.word))
  smul_comp _ _ _ c f g := Linear.smul_comp (C := BimCat (R.refFrobenius laws)) _ _ _ c f g
  comp_smul _ _ _ f c g := Linear.comp_smul (C := BimCat (R.refFrobenius laws)) _ _ _ f c g

instance : MonoidalPreadditive (WordCat laws) where
  whiskerLeft_zero {u _ _} := by
    change ptmap laws (𝟙 (R.openedObj laws u.word)) 0 = 0
    unfold ptmap
    rw [MonoidalCategory.id_tensorHom, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  zero_whiskerRight {u _ _} := by
    change ptmap laws 0 (𝟙 (R.openedObj laws u.word)) = 0
    unfold ptmap
    rw [MonoidalCategory.tensorHom_id, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
  whiskerLeft_add {u _ _} f g := by
    change ptmap laws (𝟙 (R.openedObj laws u.word)) (f + g) =
      ptmap laws (𝟙 (R.openedObj laws u.word)) f + ptmap laws (𝟙 (R.openedObj laws u.word)) g
    unfold ptmap
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
  add_whiskerRight {u _ _} f g := by
    change ptmap laws (f + g) (𝟙 (R.openedObj laws u.word)) =
      ptmap laws f (𝟙 (R.openedObj laws u.word)) + ptmap laws g (𝟙 (R.openedObj laws u.word))
    unfold ptmap
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

instance : MonoidalLinear ℂ (WordCat laws) where
  whiskerLeft_smul u _ _ c f := by
    change ptmap laws (𝟙 (R.openedObj laws u.word)) (c • f) = c • ptmap laws (𝟙 (R.openedObj laws u.word)) f
    unfold ptmap
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
  smul_whiskerRight c _ _ f u := by
    change ptmap laws (c • f) (𝟙 (R.openedObj laws u.word)) = c • ptmap laws f (𝟙 (R.openedObj laws u.word))
    unfold ptmap
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]

/-- **The monoidal dagger of the opened words**: the adjoint of the bimodules. -/
def wordDagger : SymPlGH.MonoidalDagger (WordCat laws) where
  adjoint {u v} := BimCat.bimMonoidalDagger.adjoint (X := R.openedObj laws u.word) (Y := R.openedObj laws v.word)
  adjoint_adjoint f := BimCat.bimMonoidalDagger.adjoint_adjoint f
  adjoint_comp f g := BimCat.bimMonoidalDagger.adjoint_comp f g
  adjoint_id u := BimCat.bimMonoidalDagger.adjoint_id (R.openedObj laws u.word)
  adjoint_whiskerLeft u _ _ f := by
    change BimCat.adj (ptmap laws (𝟙 (R.openedObj laws u.word)) f) = ptmap laws (𝟙 (R.openedObj laws u.word))
      (BimCat.adj f)
    rw [adj_ptmap]
    congr 1
    exact BimCat.bimMonoidalDagger.adjoint_id (R.openedObj laws u.word)
  adjoint_whiskerRight f u := by
    change BimCat.adj (ptmap laws f (𝟙 (R.openedObj laws u.word))) = ptmap laws (BimCat.adj f)
      (𝟙 (R.openedObj laws u.word))
    rw [adj_ptmap]
    congr 1
    exact BimCat.bimMonoidalDagger.adjoint_id (R.openedObj laws u.word)
  adjoint_associator u v w := by
    change BimCat.adj ((wordFunctor laws).map (eqToHom _)) = (wordFunctor laws).map (eqToHom _)
    rw [eqToHom_map, eqToHom_map, adj_eqToHom_bim]
  adjoint_leftUnitor u := BimCat.bimMonoidalDagger.adjoint_id (R.openedObj laws u.word)
  adjoint_rightUnitor u := by
    change BimCat.adj ((wordFunctor laws).map (eqToHom _)) = (wordFunctor laws).map (eqToHom _)
    rw [eqToHom_map, eqToHom_map, adj_eqToHom_bim]

/-- **The reading of an opened bimodule map** as a map of opened words. -/
def wordHom {u v : List (Fin R.letters)} (f : R.OMap u v) (hf : R.OBimod laws f) :
    (⟨u⟩ : WordCat laws) ⟶ ⟨v⟩ :=
  R.openedHom laws f hf

/-- The word morphism is injective. -/
theorem wordHom_injective {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (h : wordHom laws f hf = wordHom laws g hg) : f = g :=
  R.openedHom_injective laws hf hg h

/-- The word morphism is compatible with composition. -/
theorem wordHom_ocomp {u v w : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v w} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) :
    wordHom laws (ocomp laws g f) (obimod_ocomp hg hf) = wordHom laws f hf ≫ wordHom laws g hg :=
  R.openedHom_ocomp laws hf hg

/-- The word morphism is compatible with the adjoint. -/
theorem wordHom_oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    wordHom laws (oadj laws f) (obimod_oadj laws hf) = (wordDagger laws).adjoint (wordHom laws f hf) :=
  R.openedHom_oadj laws hf

/-- The word morphism of the identity is the identity. -/
theorem wordHom_oid (u : List (Fin R.letters)) :
    wordHom laws (oid laws u) (obimod_oid laws u) = 𝟙 (⟨u⟩ : WordCat laws) :=
  R.openedHom_oid laws u

/-- The word morphism is compatible with tensor products. -/
theorem wordHom_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    wordHom laws (otensor laws f g) (obimod_otensor hf hg) = wordHom laws f hf ⊗ₘ wordHom laws g hg :=
  R.openedHom_otensor laws hf hg

/-- **The central endomorphism of the empty opened word** of a central element. -/
def wordCentral {z : R.Reg → L.K} (hz : R.IsCentral z) : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws) :=
  ((R.openedUnitIso laws).inv ≫ Chains.BimCat.centralUnit (R.refCentral laws z) (refCentral_comm hz) ≫
    (R.openedUnitIso laws).hom : R.openedObj laws [] ⟶ R.openedObj laws [])

/-- The left unit insertion of a central word element is the central unit. -/
theorem unitLeft_wordCentral {z : R.Reg → L.K} (hz : R.IsCentral z) (u : List (Fin R.letters)) :
    Chains.unitLeft (wordCentral laws hz) (⟨u⟩ : WordCat laws) =
      Chains.unitLeft (Chains.BimCat.centralUnit (R.refCentral laws z) (refCentral_comm hz)) (R.openedObj laws u) := by
  have h := R.openedTensorIso_leftUnitor laws u
  have hinv : (λ_ (R.openedObj laws u)).inv =
      (R.openedTensorIso laws [] u).inv ≫ ((R.openedUnitIso laws).inv ▷ R.openedObj laws u) := by
    rw [← cancel_mono (λ_ (R.openedObj laws u)).hom, Iso.inv_hom_id, ← h, Category.assoc,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  change 𝟙 _ ≫ ptmap laws (wordCentral laws hz) (𝟙 (R.openedObj laws u)) ≫ 𝟙 _ = _
  unfold Chains.unitLeft ptmap wordCentral
  rw [hinv, ← h, MonoidalCategory.tensorHom_id, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc, Category.id_comp, Category.comp_id]
  rfl

/-- The word morphism of a cut is the cut unit insertion followed by the morphism. -/
theorem wordHom_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    wordHom laws (ocut R z f) (obimod_ocut hz hf) = Chains.unitLeft (wordCentral laws hz) ⟨u⟩ ≫ wordHom laws f hf := by
  rw [unitLeft_wordCentral]
  exact openedHom_ocut_eq hz hf

/-- The word morphism commutes with scalars through the complex embedding. -/
theorem wordHom_smul {u v : List (Fin R.letters)} (c : L.K) (f : R.OMap u v) (hf : R.OBimod laws f)
    (hcf : R.OBimod laws (c • f)) : wordHom laws (c • f) hcf = L.complexEmbedding c • wordHom laws f hf :=
  VWord.openedHom_smul c f hf hcf

/-! ### The reading without the bimodule proofs -/

open Classical in
/-- **The reading of an opened map** as a map of opened words: the reading of a bimodule map, zero otherwise. -/
def wordRd {u v : List (Fin R.letters)} (f : R.OMap u v) : (⟨u⟩ : WordCat laws) ⟶ ⟨v⟩ :=
  if h : R.OBimod laws f then wordHom laws f h else 0

/-- The word reading of a bimodule map is its word morphism. -/
theorem wordRd_eq {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    wordRd laws f = wordHom laws f hf := dite_eq_left hf

/-- The word reading is injective. -/
theorem wordRd_injective {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) (h : wordRd laws f = wordRd laws g) : f = g := by
  rw [wordRd_eq laws hf, wordRd_eq laws hg] at h
  exact wordHom_injective laws hf hg h

/-- The word reading is compatible with composition. -/
theorem wordRd_ocomp {u v w : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap v w} (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) : wordRd laws (ocomp laws g f) = wordRd laws f ≫ wordRd laws g := by
  rw [wordRd_eq laws (obimod_ocomp hg hf), wordRd_eq laws hf, wordRd_eq laws hg, wordHom_ocomp]

/-- The word reading is compatible with tensor products. -/
theorem wordRd_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {g : R.OMap u' v'}
    (hf : R.OBimod laws f) (hg : R.OBimod laws g) :
    wordRd laws (otensor laws f g) = wordRd laws f ⊗ₘ wordRd laws g := by
  rw [wordRd_eq laws (obimod_otensor hf hg), wordRd_eq laws hf, wordRd_eq laws hg, wordHom_otensor]

/-- The word reading of the identity is the identity. -/
theorem wordRd_oid (u : List (Fin R.letters)) : wordRd laws (oid laws u) = 𝟙 (⟨u⟩ : WordCat laws) := by
  rw [wordRd_eq laws (obimod_oid laws u), wordHom_oid]

/-- The word reading of a transported map is the transported reading. -/
theorem wordRd_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    wordRd laws (ocast R hu hv f) =
      eqToHom (congrArg (WordCat.mk (laws := laws)) hu.symm) ≫ wordRd laws f ≫
        eqToHom (congrArg (WordCat.mk (laws := laws)) hv) := by
  subst hu hv
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The word reading is compatible with the adjoint. -/
theorem wordRd_oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    wordRd laws (oadj laws f) = (wordDagger laws).adjoint (wordRd laws f) := by
  rw [wordRd_eq laws (obimod_oadj laws hf), wordRd_eq laws hf, wordHom_oadj]

/-- The word reading of a cut is the cut unit insertion followed by the reading. -/
theorem wordRd_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    wordRd laws (ocut R z f) = Chains.unitLeft (wordCentral laws hz) ⟨u⟩ ≫ wordRd laws f := by
  rw [wordRd_eq laws (obimod_ocut hz hf), wordRd_eq laws hf, wordHom_ocut]

/-- The word reading commutes with scalars through the complex embedding. -/
theorem wordRd_smul {u v : List (Fin R.letters)} (c : L.K) {f : R.OMap u v} (hf : R.OBimod laws f)
    (hcf : R.OBimod laws (c • f)) : wordRd laws (c • f) = L.complexEmbedding c • wordRd laws f := by
  rw [wordRd_eq laws hcf, wordRd_eq laws hf, wordHom_smul]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
