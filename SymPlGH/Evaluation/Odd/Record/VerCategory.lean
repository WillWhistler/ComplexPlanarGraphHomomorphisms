module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# The linear verification category at a component

See Section 21.

At a component `e` (a central self-adjoint idempotent passing the ranges of the letter algebras,
Lemma 15.17) the generators `G` give the
linear verification category `VWord D`: its objects are the words of pieces, the bimodule of a word `U`
over the reference being the opened word `F(jflat U)` (`RecordDatum.openedObj`); its maps `U → V` are
the complex span of the readings of the diagrams `VDiag G U V` cut by `e` (`VComponent.homSpan`), as maps
of bimodules (`RecordDatum.openedHom`). The identity of `U` is the reading of the grade-zero projection of
the word, composition is that of bimodule maps, the adjoint is the conjugate transpose. The category is
`ℂ`-linear with finite-dimensional Hom spaces; the trace is a faithful positive functional on every
object (`VComponent.rowState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A component of the verification category with its generators** (for Lemma 21.6): the
generators with their laws and a central self-adjoint idempotent passing the ranges of the letter algebras. -/
structure VComponent where
  G : VGens R
  hG : G.Laws laws
  e : R.Reg → L.K
  he : R.IsCentral e
  hee : R.prod e e = e
  hes : R.star e = e
  /-- `e` passes the ranges of the letter algebras (Lemma 15.17). -/
  hep : PassesWords (laws := laws) G e

namespace VComponent

variable {laws} (D : VComponent laws)

/-- The bimodule of a word of pieces: the opened physical word of its letter algebras. -/
abbrev obj (U : List (Fin D.G.pieces)) : Chains.BimCat (R.refFrobenius laws) :=
  R.openedObj laws (R.jflat D.G.base U)

/-- **The reading of a diagram** cut by the component, as a map of bimodules. -/
def rd {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) : D.obj U ⟶ D.obj V :=
  R.openedHom laws (d.phys laws D.e) (obimod_phys_cut D.hG D.he D.hee D.hes D.hep d)

/-- **The maps of the verification category**: the complex span of the readings of the diagrams. -/
def homSpan (U V : List (Fin D.G.pieces)) : Submodule ℂ (D.obj U ⟶ D.obj V) :=
  Submodule.span ℂ (Set.range (D.rd (U := U) (V := V)))

/-- The reading of every diagram is in the morphism span. -/
theorem rd_mem {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) : D.rd d ∈ D.homSpan U V :=
  Submodule.subset_span ⟨d, rfl⟩

/-- Equal opened bimodule maps give equal morphisms. -/
theorem openedHom_congr {u v : List (Fin R.letters)} {f g : R.OMap u v} (h : f = g) (hf : R.OBimod laws f)
    (hg : R.OBimod laws g) : R.openedHom laws f hf = R.openedHom laws g hg := by
  subst h; rfl

/-- The reading of a composite diagram is the composite of the readings. -/
theorem rd_comp {U V W : List (Fin D.G.pieces)} (g : VDiag D.G V W) (f : VDiag D.G U V) :
    D.rd (.comp g f) = D.rd f ≫ D.rd g :=
  R.openedHom_ocomp laws _ _

/-- The reading of an adjoint diagram is the adjoint of the reading. -/
theorem rd_adj {U V : List (Fin D.G.pieces)} (f : VDiag D.G U V) :
    D.rd (.adj f) = Chains.BimCat.adj (D.rd f) :=
  R.openedHom_oadj laws _

/-- A bilinear map sending pairs of generators into a submodule sends pairs of span elements into it. -/
theorem bilin_mem_span {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] (B : M →ₗ[ℂ] N →ₗ[ℂ] P) {s : Set M} {t : Set N} {W : Submodule ℂ P}
    (h : ∀ x ∈ s, ∀ y ∈ t, B x y ∈ W) {x : M} {y : N} (hx : x ∈ Submodule.span ℂ s)
    (hy : y ∈ Submodule.span ℂ t) : B x y ∈ W := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' => exact h x hx' y hy'
    | zero => simp
    | add y y' _ _ h1 h2 => rw [map_add]; exact W.add_mem h1 h2
    | smul c y _ h1 => rw [map_smul]; exact W.smul_mem c h1
  | zero => simp
  | add x x' _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact W.add_mem h1 h2
  | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply]; exact W.smul_mem c h1

/-- The morphism span is closed under composition. -/
theorem comp_mem {U V W : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} {g : D.obj V ⟶ D.obj W}
    (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan V W) : f ≫ g ∈ D.homSpan U W := by
  change Linear.comp (S := ℂ) (D.obj U) (D.obj V) (D.obj W) f g ∈ _
  refine bilin_mem_span _ ?_ hf hg
  rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩
  change D.rd d ≫ D.rd d' ∈ _
  rw [← rd_comp]
  exact D.rd_mem _

/-- The morphism span is closed under adjoints. -/
theorem adj_mem {U V : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    Chains.BimCat.adj f ∈ D.homSpan V U := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨d, rfl⟩ := hx; rw [← rd_adj]; exact D.rd_mem _
  | zero => exact (show Chains.BimCat.adj (0 : D.obj U ⟶ D.obj V) = 0 from
      Chains.BimHom.ext (by simp)) ▸ Submodule.zero_mem _
  | add x y _ _ h1 h2 =>
    have e : Chains.BimCat.adj (x + y) = Chains.BimCat.adj x + Chains.BimCat.adj y :=
      Chains.BimHom.ext (by simp [Matrix.conjTranspose_add])
    rw [e]; exact Submodule.add_mem _ h1 h2
  | smul c x _ h1 =>
    have e : Chains.BimCat.adj (c • x) = (starRingEnd ℂ c) • Chains.BimCat.adj x :=
      Chains.BimHom.ext (by simp [Matrix.conjTranspose_smul])
    rw [e]; exact Submodule.smul_mem _ _ h1

/-! ## The projections act as identities -/

section Projections

omit D

variable (D : VComponent laws)

/-- Every compressed map absorbs the word projection on the right. -/
theorem ocomp_projWord_right {U V : List (Fin D.G.pieces)} {x : R.OMap (R.jflat D.G.base U) (R.jflat D.G.base V)}
    (hx : R.Compressed laws D.G.proj x) : ocomp laws x (projWord laws D.G.proj U) = x := by
  have hP := projWord_idem laws D.G.proj D.hG.proj_bimod D.hG.proj_idem U
  have hx' : compress laws D.G.proj x = x := hx
  unfold compress at hx'
  rw [← hx', ← ocomp_assoc, ← ocomp_assoc, hP]

/-- Every compressed map absorbs the word projection on the left. -/
theorem ocomp_projWord_left {U V : List (Fin D.G.pieces)} {x : R.OMap (R.jflat D.G.base U) (R.jflat D.G.base V)}
    (hx : R.Compressed laws D.G.proj x) : ocomp laws (projWord laws D.G.proj V) x = x := by
  have hP := projWord_idem laws D.G.proj D.hG.proj_bimod D.hG.proj_idem V
  have hx' : compress laws D.G.proj x = x := hx
  unfold compress at hx'
  rw [← hx', ocomp_assoc, hP]

/-- Composing a diagram with the identity diagram on the right gives the diagram. -/
theorem phys_comp_id {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) :
    ocomp laws (d.phys laws D.e) ((VDiag.id U : VDiag D.G U U).phys laws D.e) = d.phys laws D.e := by
  have hb := obimod_phys_cut D.hG D.he D.hee D.hes D.hep d
  change ocomp laws (d.phys laws D.e) (ocut R D.e (projWord laws D.G.proj U)) = _
  rw [ocomp_ocut_right laws D.he _ _ hb.1 hb.2.1,
    ocomp_projWord_right D (compressed_phys_cut D.hG D.he D.hee D.hes D.hep d),
    ocut_phys_cut D.hG D.he D.hee D.hes D.hep d]

/-- Composing a diagram with the identity diagram on the left gives the diagram. -/
theorem phys_id_comp {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) :
    ocomp laws ((VDiag.id V : VDiag D.G V V).phys laws D.e) (d.phys laws D.e) = d.phys laws D.e := by
  change ocomp laws (ocut R D.e (projWord laws D.G.proj V)) (d.phys laws D.e) = _
  rw [← ocut_ocomp, ocomp_projWord_left D (compressed_phys_cut D.hG D.he D.hee D.hes D.hep d),
    ocut_phys_cut D.hG D.he D.hee D.hes D.hep d]

/-- The identity reading is a left unit on the morphism span. -/
theorem id_comp_mem {U V : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.rd (.id U) ≫ f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    rw [← rd_comp]
    exact openedHom_congr (phys_comp_id D d) _ _
  | zero => exact Limits.comp_zero
  | add x y _ _ h1 h2 => rw [Preadditive.comp_add, h1, h2]
  | smul c x _ h1 => rw [Linear.comp_smul, h1]

/-- The identity reading is a right unit on the morphism span. -/
theorem comp_id_mem {U V : List (Fin D.G.pieces)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    f ≫ D.rd (.id V) = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    rw [← rd_comp]
    exact openedHom_congr (phys_id_comp D d) _ _
  | zero => exact Limits.zero_comp
  | add x y _ _ h1 h2 => rw [Preadditive.add_comp, h1, h2]
  | smul c x _ h1 => rw [Linear.smul_comp, h1]

end Projections

end VComponent

/-- **The words of pieces**, the objects of the verification category at a component. -/
structure VWord (D : VComponent laws) where
  word : List (Fin D.G.pieces)

namespace VWord

variable {laws} {D : VComponent laws}

/-- **The linear verification category** (Section 15). -/
instance category : Category (VWord laws D) where
  Hom X Y := D.homSpan X.word Y.word
  id X := ⟨D.rd (.id X.word), D.rd_mem _⟩
  comp f g := ⟨f.1 ≫ g.1, D.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (D.id_comp_mem f.2)
  comp_id f := Subtype.ext (D.comp_id_mem f.2)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The bimodule map of a map of the verification category. -/
abbrev hom {X Y : VWord laws D} (f : X ⟶ Y) : D.obj X.word ⟶ D.obj Y.word := f.1

/-- Morphisms of the verification category are determined by their bimodule maps. -/
@[ext] theorem hom_ext {X Y : VWord laws D} {f g : X ⟶ Y} (h : hom f = hom g) : f = g := Subtype.ext h

/-- The bimodule map of a composite is the composite. -/
@[simp] theorem hom_comp {X Y Z : VWord laws D} (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = hom f ≫ hom g := rfl

/-- The bimodule map of the identity is the identity reading. -/
@[simp] theorem hom_id (X : VWord laws D) : hom (𝟙 X) = D.rd (.id X.word) := rfl

/-- The verification category is preadditive. -/
instance preadditive : Preadditive (VWord laws D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (D.homSpan X.word Y.word))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

/-- The verification category is `ℂ`-linear. -/
instance linear : Linear ℂ (VWord laws D) where
  homModule X Y := inferInstanceAs (Module ℂ (D.homSpan X.word Y.word))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

/-- The bimodule map of a sum is the sum. -/
@[simp] theorem hom_add {X Y : VWord laws D} (f g : X ⟶ Y) : hom (f + g) = hom f + hom g := rfl
/-- The bimodule map of a scalar multiple is the scalar multiple. -/
@[simp] theorem hom_smul {X Y : VWord laws D} (c : ℂ) (f : X ⟶ Y) : hom (c • f) = c • hom f := rfl
/-- The bimodule map of zero is zero. -/
@[simp] theorem hom_zero {X Y : VWord laws D} : hom (0 : X ⟶ Y) = 0 := rfl

/-- The map of a diagram. -/
def ofDiag {U V : List (Fin D.G.pieces)} (d : VDiag D.G U V) : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩ :=
  ⟨D.rd d, D.rd_mem d⟩

/-- **The adjoint of the verification category**: the conjugate transpose. -/
def dagger : SymPlGH.ComplexDagger (VWord laws D) where
  adjoint :=
    { toFun := fun f => ⟨Chains.BimCat.adj f.1, D.adj_mem f.2⟩
      map_add' := fun f g => Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_add _ _))
      map_smul' := fun c f => Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_smul _ _)) }
  adjoint_adjoint f := Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_conjTranspose _))
  adjoint_comp f g := Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_mul _ _))
  adjoint_id X := by
    apply Subtype.ext
    change Chains.BimCat.adj (D.rd (.id X.word)) = D.rd (.id X.word)
    rw [← VComponent.rd_adj]
    apply VComponent.openedHom_congr
    change oadj laws (ocut R D.e (projWord laws D.G.proj X.word)) = ocut R D.e (projWord laws D.G.proj X.word)
    rw [oadj_ocut laws D.he _ (obimod_projWord laws _ D.hG.proj_bimod _).2.1, D.hes,
      projWord_adj laws D.G.proj D.hG.proj_bimod D.hG.proj_adj]

/-- The bimodule map of the adjoint is the adjoint. -/
@[simp] theorem hom_adjoint {X Y : VWord laws D} (f : X ⟶ Y) :
    hom (dagger.adjoint f) = Chains.BimCat.adj (hom f) := rfl

/-- **The trace is a faithful positive functional** on every object. -/
def rowState (X : VWord laws D) : dagger.RowState X where
  functional := (Chains.BimCat.bimRowState (D.obj X.word)).functional ∘ₗ (D.homSpan X.word X.word).subtype
  hermitian a := (Chains.BimCat.bimRowState (D.obj X.word)).hermitian a.1
  positive Y f := (Chains.BimCat.bimRowState (D.obj X.word)).positive (D.obj Y.word) f.1
  faithful Y f hf := Subtype.ext ((Chains.BimCat.bimRowState (D.obj X.word)).faithful (D.obj Y.word) f.1 hf)

/-- **The Hom spaces are finite-dimensional.** -/
theorem finiteDimensional (X Y : VWord laws D) : FiniteDimensional ℂ (X ⟶ Y) := by
  have := Chains.BimCat.bim_finiteDimensional (D.obj X.word) (D.obj Y.word)
  exact inferInstanceAs (FiniteDimensional ℂ (D.homSpan X.word Y.word))

end VWord

end SymPlGH.Evaluation.Odd.Record
