module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimHom
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.CategoryTheory.Linear.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The neutral category of the whole lifts at an atom

Lemma 15.17 (on each simple
component of the endomorphisms of the unit the category carries the graded fibre functor of Section 13).

For whole lifts `W` with their laws, a family `ty` of whole types (the whole letters of the pieces) and an atom
`e` of the scalar algebra (`AtomDatum`), the neutral category at `e` (`AtomWord D`) has the words of pieces as
objects, the bimodule of a word `U` being the opened ambient word of `U.map ty`. Its maps `U → V` are the
complex span of the neutral maps cut by `e` (`AtomDatum.homSpan`), read as maps of bimodules
(`RecordDatum.openedHom`). The identity of `U` is the range projection of its word cut by `e`, composition is
that of bimodule maps, the adjoint is the conjugate transpose. The category is `ℂ`-linear with
finite-dimensional Hom spaces, and the trace is a faithful positive functional on every object
(`AtomWord.rowState`).

The neutral maps at `e` (`AtomDatum.At`) are closed under composition, adjoint and the tensor product of words
(`at_ocomp`, `at_oadj`, `at_tens`), and contain the cut range projections (`at_idm`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The datum of the neutral category at an atom** (for Lemma 15.16): whole lifts with their laws, a family of
whole types (the whole letters of the pieces) and an atom of the scalar algebra. -/
structure AtomDatum where
  W : R.WholeLifts laws
  hW : W.Laws
  p : ℕ
  ty : Fin p → W.T
  ev : R.Reg → L.K
  hev : W.IsAtom ev

namespace AtomDatum

variable {laws} (D : AtomDatum laws)

/-- The ambient word of a word of pieces. -/
abbrev wd (U : List (Fin D.p)) : List (Fin R.letters) := D.W.wword (U.map D.ty)

/-- The bimodule of a word of pieces: the opened ambient word. -/
abbrev obj (U : List (Fin D.p)) : Chains.BimCat (R.refFrobenius laws) := R.openedObj laws (D.wd U)

/-- The atom. -/
def e : D.W.Atom := ⟨D.ev, D.hev⟩

/-- **The neutral maps at the atom** between two words of pieces: neutral maps cut by the atom (the neutral maps at
the atom `D.e`, `WholeLifts.NeutralAt`). -/
abbrev At {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) : Prop :=
  D.W.NeutralMap (U := U.map D.ty) (U' := V.map D.ty) f ∧ ocut R D.ev f = f

/-- The atom is a scalar of the whole lifts. -/
theorem e_scalar : D.W.Scalar D.ev := D.hev.1

/-- The atom is central. -/
theorem e_central : R.IsCentral D.ev := D.hev.1.1

/-- The atom is self-adjoint. -/
theorem e_star : R.star D.ev = D.ev := D.hev.2.1

/-- The atom is idempotent. -/
theorem e_idem : R.prod D.ev D.ev = D.ev := D.hev.2.2.1

/-- The atom is nonzero. -/
theorem e_ne : D.ev ≠ 0 := D.hev.2.2.2.1

/-! ### The neutral maps at the atom -/

variable {D}

/-- A map in the neutral category at the atom is a bimodule map. -/
theorem At.obimod {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) : R.OBimod laws f :=
  hf.1.1

/-- A map in the neutral category at the atom is fixed by the cut by the atom. -/
theorem At.cut {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) : ocut R D.ev f = f :=
  hf.2

/-- The neutral category at the atom is closed under composition. -/
theorem at_ocomp {U V X : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} {g : R.OMap (D.wd V) (D.wd X)}
    (hf : D.At f) (hg : D.At g) : D.At (ocomp laws g f) :=
  ⟨neutralMap_ocomp D.hW hf.1 hg.1, by rw [ocut_ocomp, hg.2]⟩

/-- The neutral category at the atom is closed under adjoints. -/
theorem at_oadj {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) : D.At (oadj laws f) := by
  refine ⟨neutralMap_oadj D.hW hf.1, ?_⟩
  calc ocut R D.ev (oadj laws f) = ocut R (R.star D.ev) (oadj laws f) := by rw [D.e_star]
    _ = oadj laws (ocut R D.ev f) := (oadj_ocut laws D.e_central f hf.1.1.2.1).symm
    _ = oadj laws f := by rw [hf.2]

/-- The neutral category at the atom is closed under scalar multiplication. -/
theorem at_smul {U V : List (Fin D.p)} (c : L.K) {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    D.At (c • f) :=
  ⟨neutralMap_smul c hf.1, by rw [ocut_smul, hf.2]⟩

/-- The zero map lies in the neutral category at the atom. -/
theorem at_zero {U V : List (Fin D.p)} : D.At (0 : R.OMap (D.wd U) (D.wd V)) :=
  ⟨neutralMap_zero, by rw [ocut_zero]⟩

variable (D)

/-- **The identity of a word at the atom**: its range projection cut by the atom. -/
def idm (U : List (Fin D.p)) : R.OMap (D.wd U) (D.wd U) := ocut R D.ev (D.W.projWord (U.map D.ty))

/-- The identity of a word lies in the neutral category at the atom. -/
theorem at_idm (U : List (Fin D.p)) : D.At (D.idm U) :=
  ⟨neutralMap_ocut D.hW D.e_scalar (neutralMap_projWord D.hW _), by rw [idm, ocut_ocut laws, D.e_idem]⟩

variable {D}

/-- Composing with the identity of the source word fixes a map of the neutral category. -/
theorem ocomp_idm {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    ocomp laws f (D.idm U) = f := by
  rw [idm, ocomp_ocut_right laws D.e_central _ _ hf.1.1.1 hf.1.1.2.1, ocomp_projWord_of_neutral D.hW hf.1, hf.2]

/-- Composing with the identity of the target word fixes a map of the neutral category. -/
theorem idm_ocomp {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    ocomp laws (D.idm V) f = f := by
  rw [idm, ← ocut_ocomp, projWord_ocomp_of_neutral D.hW hf.1, hf.2]

/-- The identity of a word is self-adjoint. -/
theorem oadj_idm (U : List (Fin D.p)) : oadj laws (D.idm U) = D.idm U := by
  rw [idm, oadj_ocut laws D.e_central _ (obimod_projWord D.hW _).2.1, D.e_star, oadj_projWord D.hW]

/-- **The tensor product of maps of words of pieces**, transported to the joined words. -/
def tens {U V U' V' : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (g : R.OMap (D.wd U') (D.wd V')) :
    R.OMap (D.wd (U ++ U')) (D.wd (V ++ V')) :=
  ocast R (D.W.wword_map_append_ty D.ty U U').symm (D.W.wword_map_append_ty D.ty V V').symm (otensor laws f g)

/-- The tensor product of the neutral category is the tensor product of opened maps. -/
theorem heq_tens {U V U' V' : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (g : R.OMap (D.wd U') (D.wd V')) :
    HEq (tens f g) (otensor laws f g) := heq_ocast _ _ _

/-- The neutral category at the atom is closed under tensor products. -/
theorem at_tens {U V U' V' : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} {g : R.OMap (D.wd U') (D.wd V')}
    (hf : D.At f) (hg : D.At g) : D.At (tens f g) := by
  refine ⟨neutralMap_of_heq (List.map_append ..).symm (List.map_append ..).symm
    ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (neutralMap_otensor D.hW hf.1 hg.1), ?_⟩
  rw [tens, ocut_ocast, ← otensor_ocut_left laws D.e_central, hf.2]

/-- The tensor product of two cut range projections is the cut range projection of the joined word. -/
theorem tens_idm (U V : List (Fin D.p)) : tens (D.idm U) (D.idm V) = D.idm (U ++ V) := by
  apply eq_of_heq
  have hπ := obimod_projWord D.hW (U.map D.ty)
  have e1 : otensor laws (D.idm U) (D.idm V) =
      ocut R D.ev (otensor laws (D.W.projWord (U.map D.ty)) (D.W.projWord (V.map D.ty))) := by
    rw [idm, idm, otensor_ocut_left laws D.e_central,
      otensor_ocut_right_of_proj D.hW D.e_scalar hπ (projWord_idem D.hW _) _ (leftLinear_projWord D.hW _),
      ocut_ocut laws, D.e_idem]
  refine (heq_tens _ _).trans ?_
  rw [e1]
  refine HEq.trans ?_ (heq_ocut D.ev (by rw [List.map_append]) (by rw [List.map_append])
    (congr_arg_heq D.W.projWord (List.map_append ..))).symm
  exact heq_ocut D.ev (by simp [wword]) (by simp [wword]) (heq_projWord_append D.hW _ _).symm

/-! ### The maps of the category -/

variable (D)

/-- **The reading of a neutral map at the atom**, as a map of bimodules. -/
def rd {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) : D.obj U ⟶ D.obj V :=
  R.openedHom laws f hf.1.1

/-- **The maps of the neutral category at the atom**: the complex span of the readings of the neutral maps at the
atom. -/
def homSpan (U V : List (Fin D.p)) : Submodule ℂ (D.obj U ⟶ D.obj V) :=
  Submodule.span ℂ {x | ∃ (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f), D.rd f hf = x}

variable {D}

/-- The reading of a map of the neutral category lies in the span of the diagrams. -/
theorem rd_mem {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) : D.rd f hf ∈ D.homSpan U V :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- The reading respects equality of maps. -/
theorem rd_congr {U V : List (Fin D.p)} {f g : R.OMap (D.wd U) (D.wd V)} (h : f = g) (hf : D.At f) (hg : D.At g) :
    D.rd f hf = D.rd g hg := by
  subst h; rfl

/-- The reading of a composite is the composite of the readings. -/
theorem rd_comp {U V X : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} {g : R.OMap (D.wd V) (D.wd X)}
    (hf : D.At f) (hg : D.At g) : D.rd (ocomp laws g f) (at_ocomp hf hg) = D.rd f hf ≫ D.rd g hg :=
  R.openedHom_ocomp laws hf.1.1 hg.1.1

/-- The reading of an adjoint is the adjoint of the reading. -/
theorem rd_adj {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    D.rd (oadj laws f) (at_oadj hf) = Chains.BimCat.adj (D.rd f hf) :=
  R.openedHom_oadj laws hf.1.1

/-- The reading is linear for scalars of the field, through its complex embedding. -/
theorem rd_smul {U V : List (Fin D.p)} (c : L.K) {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    D.rd (c • f) (at_smul c hf) = L.complexEmbedding c • D.rd f hf := by
  apply Chains.BimHom.ext
  change R.unitValC laws (c • f) = L.complexEmbedding c • R.unitValC laws f
  ext p q
  simp [unitValC, atUnit_smul]

/-- The reading of a map up to the identification of equal words. -/
alias openedHom_heq := SymPlGH.Evaluation.Odd.Record.VComponent.openedHom_heq

/-- **A reading is determined by the map**, up to the identification of equal words. -/
theorem rd_heq {U V U' V' : List (Fin D.p)} (hU : U = U') (hV : V = V') {f : R.OMap (D.wd U) (D.wd V)}
    {f' : R.OMap (D.wd U') (D.wd V')} (hf : D.At f) (hf' : D.At f') (h : HEq f f') :
    D.rd f' hf' = eqToHom (congrArg D.obj hU.symm) ≫ D.rd f hf ≫ eqToHom (congrArg D.obj hV) := by
  subst hU hV
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact rd_congr (eq_of_heq h).symm _ _

/-- A bilinear map sending pairs of generators into a submodule sends pairs of span elements into it. -/
theorem bilin_mem_span {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] (B : M →ₗ[ℂ] N →ₗ[ℂ] P) {s : Set M} {t : Set N} {S : Submodule ℂ P}
    (h : ∀ x ∈ s, ∀ y ∈ t, B x y ∈ S) {x : M} {y : N} (hx : x ∈ Submodule.span ℂ s)
    (hy : y ∈ Submodule.span ℂ t) : B x y ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' => exact h x hx' y hy'
    | zero => simp
    | add y y' _ _ h1 h2 => rw [map_add]; exact S.add_mem h1 h2
    | smul c y _ h1 => rw [map_smul]; exact S.smul_mem c h1
  | zero => simp
  | add x x' _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact S.add_mem h1 h2
  | smul c x _ h1 => rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem c h1

/-- The span of the diagrams is closed under composition. -/
theorem comp_mem {U V X : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} {g : D.obj V ⟶ D.obj X}
    (hf : f ∈ D.homSpan U V) (hg : g ∈ D.homSpan V X) : f ≫ g ∈ D.homSpan U X := by
  change Linear.comp (S := ℂ) (D.obj U) (D.obj V) (D.obj X) f g ∈ _
  refine bilin_mem_span _ ?_ hf hg
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  change D.rd f hf ≫ D.rd g hg ∈ _
  rw [← rd_comp]
  exact rd_mem _ _

/-- The span of the diagrams is closed under adjoints. -/
theorem adj_mem {U V : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    Chains.BimCat.adj f ∈ D.homSpan V U := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨f, hf, rfl⟩ := hx; rw [← rd_adj]; exact rd_mem _ _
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

/-- The reading of the identity is a left identity on the span of the diagrams. -/
theorem id_comp_mem {U V : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    D.rd (D.idm U) (D.at_idm U) ≫ f = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← rd_comp]
    exact rd_congr (ocomp_idm hf) _ _
  | zero => exact Limits.comp_zero
  | add x y _ _ h1 h2 => rw [Preadditive.comp_add, h1, h2]
  | smul c x _ h1 => rw [Linear.comp_smul, h1]

/-- The reading of the identity is a right identity on the span of the diagrams. -/
theorem comp_id_mem {U V : List (Fin D.p)} {f : D.obj U ⟶ D.obj V} (hf : f ∈ D.homSpan U V) :
    f ≫ D.rd (D.idm V) (D.at_idm V) = f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← rd_comp]
    exact rd_congr (idm_ocomp hf) _ _
  | zero => exact Limits.zero_comp
  | add x y _ _ h1 h2 => rw [Preadditive.add_comp, h1, h2]
  | smul c x _ h1 => rw [Linear.smul_comp, h1]

end AtomDatum

/-- **The words of pieces**, the objects of the neutral category at an atom. -/
structure AtomWord (D : AtomDatum laws) where
  word : List (Fin D.p)

namespace AtomWord

open AtomDatum

variable {laws} {D : AtomDatum laws}

/-- **The neutral category at an atom** (Section 15). -/
instance category : Category (AtomWord laws D) where
  Hom X Y := D.homSpan X.word Y.word
  id X := ⟨D.rd (D.idm X.word) (D.at_idm X.word), rd_mem _ _⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (id_comp_mem f.2)
  comp_id f := Subtype.ext (comp_id_mem f.2)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The bimodule map of a map of the neutral category. -/
abbrev hom {X Y : AtomWord laws D} (f : X ⟶ Y) : D.obj X.word ⟶ D.obj Y.word := f.1

/-- Maps of the category of atom words are equal when their underlying maps are. -/
@[ext] theorem hom_ext {X Y : AtomWord laws D} {f g : X ⟶ Y} (h : hom f = hom g) : f = g := Subtype.ext h

/-- The underlying map of a composite is the composite of the underlying maps. -/
@[simp] theorem hom_comp {X Y Z : AtomWord laws D} (f : X ⟶ Y) (g : Y ⟶ Z) : hom (f ≫ g) = hom f ≫ hom g := rfl

/-- The underlying map of an identity is the reading of the identity of the word. -/
@[simp] theorem hom_id (X : AtomWord laws D) : hom (𝟙 X) = D.rd (D.idm X.word) (D.at_idm X.word) := rfl

/-- The category of atom words is preadditive. -/
instance preadditive : Preadditive (AtomWord laws D) where
  homGroup X Y := inferInstanceAs (AddCommGroup (D.homSpan X.word Y.word))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

/-- The category of atom words is `ℂ`-linear. -/
instance linear : Linear ℂ (AtomWord laws D) where
  homModule X Y := inferInstanceAs (Module ℂ (D.homSpan X.word Y.word))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

/-- The underlying map of a sum is the sum of the underlying maps. -/
@[simp] theorem hom_add {X Y : AtomWord laws D} (f g : X ⟶ Y) : hom (f + g) = hom f + hom g := rfl
/-- The underlying map of a scalar multiple is the scalar multiple of the underlying map. -/
@[simp] theorem hom_smul {X Y : AtomWord laws D} (c : ℂ) (f : X ⟶ Y) : hom (c • f) = c • hom f := rfl
/-- The underlying map of zero is zero. -/
@[simp] theorem hom_zero {X Y : AtomWord laws D} : hom (0 : X ⟶ Y) = 0 := rfl

/-- The map of a neutral map at the atom. -/
def ofAt {U V : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (hf : D.At f) :
    (⟨U⟩ : AtomWord laws D) ⟶ ⟨V⟩ :=
  ⟨D.rd f hf, rd_mem f hf⟩

/-- The map attached to a neutral map respects equality of maps. -/
theorem ofAt_congr {U V : List (Fin D.p)} {f g : R.OMap (D.wd U) (D.wd V)} (h : f = g) (hf : D.At f)
    (hg : D.At g) : ofAt f hf = ofAt g hg := by
  subst h; rfl

/-- The map attached to a composite is the composite of the attached maps. -/
theorem ofAt_comp {U V X : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} {g : R.OMap (D.wd V) (D.wd X)}
    (hf : D.At f) (hg : D.At g) : ofAt (ocomp laws g f) (at_ocomp hf hg) = ofAt f hf ≫ ofAt g hg :=
  hom_ext (rd_comp hf hg)

/-- The map attached to the identity of a word is the identity. -/
theorem ofAt_idm (U : List (Fin D.p)) : ofAt (D.idm U) (D.at_idm U) = 𝟙 (⟨U⟩ : AtomWord laws D) := rfl

/-- The map attached to a scalar multiple is the scalar multiple, through the complex embedding. -/
theorem ofAt_smul {U V : List (Fin D.p)} (c : L.K) {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    ofAt (c • f) (at_smul c hf) = L.complexEmbedding c • ofAt f hf :=
  hom_ext (rd_smul c hf)

/-- **The adjoint of the neutral category**: the conjugate transpose. -/
def dagger : SymPlGH.ComplexDagger (AtomWord laws D) where
  adjoint :=
    { toFun := fun f => ⟨Chains.BimCat.adj f.1, adj_mem f.2⟩
      map_add' := fun f g => Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_add _ _))
      map_smul' := fun c f => Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_smul _ _)) }
  adjoint_adjoint f := Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_conjTranspose _))
  adjoint_comp f g := Subtype.ext (Chains.BimHom.ext (Matrix.conjTranspose_mul _ _))
  adjoint_id X := by
    apply Subtype.ext
    change Chains.BimCat.adj (D.rd (D.idm X.word) (D.at_idm X.word)) = D.rd (D.idm X.word) (D.at_idm X.word)
    rw [← rd_adj]
    exact rd_congr (oadj_idm X.word) _ _

/-- The underlying map of the dagger of a map is the adjoint of its underlying map. -/
@[simp] theorem hom_adjoint {X Y : AtomWord laws D} (f : X ⟶ Y) :
    hom (dagger.adjoint f) = Chains.BimCat.adj (hom f) := rfl

/-- The dagger of the map attached to a neutral map is the map attached to its adjoint. -/
theorem adjoint_ofAt {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    dagger.adjoint (ofAt f hf) = ofAt (oadj laws f) (at_oadj hf) :=
  hom_ext (rd_adj hf).symm

/-- **The trace is a faithful positive functional** on every object. -/
def rowState (X : AtomWord laws D) : dagger.RowState X where
  functional := (Chains.BimCat.bimRowState (D.obj X.word)).functional ∘ₗ (D.homSpan X.word X.word).subtype
  hermitian a := (Chains.BimCat.bimRowState (D.obj X.word)).hermitian a.1
  positive Y f := (Chains.BimCat.bimRowState (D.obj X.word)).positive (D.obj Y.word) f.1
  faithful Y f hf := Subtype.ext ((Chains.BimCat.bimRowState (D.obj X.word)).faithful (D.obj Y.word) f.1 hf)

/-- **The Hom spaces are finite-dimensional.** -/
theorem finiteDimensional (X Y : AtomWord laws D) : FiniteDimensional ℂ (X ⟶ Y) := by
  have := Chains.BimCat.bim_finiteDimensional (D.obj X.word) (D.obj Y.word)
  exact inferInstanceAs (FiniteDimensional ℂ (D.homSpan X.word Y.word))

end AtomWord

end SymPlGH.Evaluation.Odd.Record
