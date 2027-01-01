module

public import SymPlGH.Evaluation.Odd.Record.VerCategory
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorIso
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The tensor product of the verification category

Lemma 15.16 (tensor products in the verification category), Lemma 13.25 (the
tensor rule of opened maps), Section 43 (the balanced product).

The bimodule of the joined word `U ++ U'` is the balanced product of the bimodules of `U` and `U'`
through the multiplication map (`RecordDatum.openedTensorIso`); the tensor product of two maps of
bimodules is their balanced tensor product transported through it (`VComponent.tmap`). On readings of
diagrams it is the reading of the tensor diagram (`VComponent.rd_tensor`), so the span of the readings is
closed under it (`VComponent.tmap_mem`). A reading of a diagram is determined by its physical reading up
to the identification of equal words (`VComponent.rd_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VComponent

variable (D : VComponent laws)

omit D in
/-- The bimodule morphisms of heterogeneously equal maps agree up to transports. -/
theorem openedHom_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') (hf : R.OBimod laws f) (hf' : R.OBimod laws f') :
    R.openedHom laws f' hf' = eqToHom (congrArg (R.openedObj laws) hu.symm) ≫ R.openedHom laws f hf ≫
      eqToHom (congrArg (R.openedObj laws) hv) := by
  subst hu hv
  cases eq_of_heq h
  simp

/-- **A reading is determined by the physical reading**, up to the identification of equal words. -/
theorem rd_heq {U V U' V' : List (Fin D.G.pieces)} (hU : U = U') (hV : V = V') (d : VDiag D.G U V)
    (d' : VDiag D.G U' V') (h : HEq (d.phys laws D.e) (d'.phys laws D.e)) :
    D.rd d' = eqToHom (congrArg D.obj hU.symm) ≫ D.rd d ≫ eqToHom (congrArg D.obj hV) := by
  subst hU hV
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact VComponent.openedHom_congr (eq_of_heq h).symm _ _

/-- The identification of the balanced product of two words with their joined word. -/
def tIso (U U' : List (Fin D.G.pieces)) : D.obj U ⊗ D.obj U' ≅ D.obj (U ++ U') :=
  R.openedTensorIso laws _ _ ≪≫ eqToIso (congrArg (R.openedObj laws) (R.jflat_append D.G.base U U').symm)

/-- **The tensor product of maps of words**: the balanced tensor product, transported to the joined
words. -/
def tmap {U V U' V' : List (Fin D.G.pieces)} (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.obj (U ++ U') ⟶ D.obj (V ++ V') :=
  (D.tIso U U').inv ≫ (f ⊗ₘ g) ≫ (D.tIso V V').hom

/-- The tensor map is compatible with composition. -/
theorem tmap_comp {U V W U' V' W' : List (Fin D.G.pieces)} (f : D.obj U ⟶ D.obj V) (f' : D.obj V ⟶ D.obj W)
    (g : D.obj U' ⟶ D.obj V') (g' : D.obj V' ⟶ D.obj W') :
    D.tmap (f ≫ f') (g ≫ g') = D.tmap f g ≫ D.tmap f' g' := by
  simp [tmap]

section Linear

variable {U V U' V' : List (Fin D.G.pieces)}

/-- The tensor map is additive on the left. -/
theorem tmap_add_left (f f' : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap (f + f') g = D.tmap f g + D.tmap f' g := by
  simp [tmap, MonoidalPreadditive.add_tensor]

/-- The tensor map is additive on the right. -/
theorem tmap_add_right (f : D.obj U ⟶ D.obj V) (g g' : D.obj U' ⟶ D.obj V') :
    D.tmap f (g + g') = D.tmap f g + D.tmap f g' := by
  simp [tmap, MonoidalPreadditive.tensor_add]

/-- The tensor map is linear on the left under scalars. -/
theorem tmap_smul_left (c : ℂ) (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap (c • f) g = c • D.tmap f g := by
  simp [tmap, MonoidalCategory.tensorHom_def]

/-- The tensor map is linear on the right under scalars. -/
theorem tmap_smul_right (c : ℂ) (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
    D.tmap f (c • g) = c • D.tmap f g := by
  simp [tmap, MonoidalCategory.tensorHom_def]

/-- The tensor map with zero on the left is zero. -/
theorem tmap_zero_left (g : D.obj U' ⟶ D.obj V') : D.tmap (0 : D.obj U ⟶ D.obj V) g = 0 := by
  simpa using D.tmap_smul_left (0 : ℂ) (0 : D.obj U ⟶ D.obj V) g

/-- The tensor map with zero on the right is zero. -/
theorem tmap_zero_right (f : D.obj U ⟶ D.obj V) : D.tmap f (0 : D.obj U' ⟶ D.obj V') = 0 := by
  simpa using D.tmap_smul_right (0 : ℂ) f (0 : D.obj U' ⟶ D.obj V')

/-- The tensor product of maps of words as a bilinear map. -/
def tmapL : (D.obj U ⟶ D.obj V) →ₗ[ℂ] (D.obj U' ⟶ D.obj V') →ₗ[ℂ] (D.obj (U ++ U') ⟶ D.obj (V ++ V')) :=
  LinearMap.mk₂ ℂ D.tmap D.tmap_add_left D.tmap_smul_left D.tmap_add_right D.tmap_smul_right

end Linear

/-- **The tensor product of readings is the reading of the tensor diagram.** -/
theorem rd_tensor {U V U' V' : List (Fin D.G.pieces)} (d : VDiag D.G U V) (d' : VDiag D.G U' V') :
    D.rd (.tensor d d') = D.tmap (D.rd d) (D.rd d') := by
  have hb := obimod_phys_cut D.hG D.he D.hee D.hes D.hep d
  have hb' := obimod_phys_cut D.hG D.he D.hee D.hes D.hep d'
  have h := openedHom_heq (R.jflat_append D.G.base U U').symm (R.jflat_append D.G.base V V').symm
    (heq_ocast _ _ (otensor laws (d.phys laws D.e) (d'.phys laws D.e))).symm (obimod_otensor hb hb')
    (obimod_phys_cut D.hG D.he D.hee D.hes D.hep (.tensor d d'))
  change R.openedHom laws _ _ = _ at h
  rw [rd]
  refine h.trans ?_
  rw [R.openedHom_otensor laws hb hb']
  simp [tmap, tIso, rd]

/-- The morphism span is closed under the tensor map. -/
theorem tmap_mem {U V U' V' : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} {g : D.obj U' ⟶ D.obj V'}
    (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan U' V') : D.tmap f g ∈ D.homSpan (U ++ U') (V ++ V') := by
  change D.tmapL f g ∈ _
  refine bilin_mem_span _ ?_ hf hg
  rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩
  change D.tmap (D.rd d) (D.rd d') ∈ _
  rw [← rd_tensor]
  exact D.rd_mem _

/-- The adjoint of an identification of equal words is its inverse. -/
theorem adj_eqToHom {u u' : List (Fin R.letters)} (h : u = u') :
    Chains.BimCat.adj (eqToHom (congrArg (R.openedObj laws) h)) = eqToHom (congrArg (R.openedObj laws) h.symm) := by
  subst h
  exact Chains.BimHom.ext (by simp)

/-- The adjoint of the forward tensor isomorphism is its inverse. -/
theorem adj_tIso_hom (U U' : List (Fin D.G.pieces)) : Chains.BimCat.adj (D.tIso U U').hom = (D.tIso U U').inv := by
  have ec : ∀ {A B C : Chains.BimCat (R.refFrobenius laws)} (x : A ⟶ B) (y : B ⟶ C),
      Chains.BimCat.adj (x ≫ y) = Chains.BimCat.adj y ≫ Chains.BimCat.adj x :=
    fun x y => Chains.BimHom.ext (by simp [Matrix.conjTranspose_mul])
  change Chains.BimCat.adj ((R.openedTensorIso laws _ _).hom ≫
      eqToHom (congrArg (R.openedObj laws) (R.jflat_append D.G.base U U').symm)) =
    eqToHom (congrArg (R.openedObj laws) (R.jflat_append D.G.base U U').symm).symm ≫
      (R.openedTensorIso laws _ _).inv
  rw [ec, adj_eqToHom (laws := laws) (R.jflat_append D.G.base U U').symm]
  rfl

/-- **The tensor product commutes with the adjoint.** -/
theorem adj_tmap {U V U' V' : List (Fin D.G.pieces)} (f : D.obj U ⟶ D.obj V) (g : D.obj U' ⟶ D.obj V') :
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

end VComponent

end SymPlGH.Evaluation.Odd.Record
