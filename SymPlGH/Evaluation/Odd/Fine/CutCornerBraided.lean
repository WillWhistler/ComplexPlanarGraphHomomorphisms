module

public import SymPlGH.Evaluation.Odd.Fine.CutCornerRange
public import SymPlGH.Evaluation.Odd.Chains.BraidedStrandsSymm
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Decision.Spaces.Pair.CentralUnits

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut route for two symmetric braided strands with the native twist (Lemma 15.16, Lemma 15.17)

Lemma 15.16 (the induced crossings generate a symmetric C*-tensor category: `c_(Y,X) c_(X,Y) = 1`, the hexagons
hold by cabling, the braid identity by the naturality at each other's passages),
Lemma 15.17 (the twisted vacuum `C_0 = D_0 ⊗_τ A_0`, the passage of the host through
itself, its simple components of the endomorphisms of the unit; symmetry of the cup says exactly that the counit
is tracial).

For two strands with passages through every object (`StrandPassages`) whose passages are natural in the passed slot
for the products, units and passages of both strands, with trivial mixed monodromy (the passage of the strand
`false` through the strand `true` followed by the passage back is the identity), in particular for symmetric strands
(`StrandPassages.Symm`):

* `StrandPassages.nativeTwist`: **the native twist**, the passage of the strand `false` through the algebra of the
  strand `true`; it twists the two algebras (`nativeTwist_twist'`, and `nativeTwist_twist` for symmetric strands) and
  carries the cable of the strands in one order to the other through every object (`nativeTwist_flips`);
  `BraidedStrands.ofNative'`, `BraidedStrands.ofNative`: the braided strands with the native twist;
* `VacuumStrand.ofSpecial`, `CutVacua.ofBraided`, `VacuumCrossingsCore.ofBraided`: a special algebra as a vacuum
  strand with the identity as vacuum projection, the vacua of braided strands, and their crossings up to the closed
  arrows when the units and products of the strands pass every object; the vacuum maps of these vacua are the
  structure maps of the twisted host (`ofBraided_vacMul`, `ofBraided_vacUnit`, `ofBraided_vacSelf`);
* `VacuumCrossingsCore.component_of_native`: when the passage of the strand `false` through the strand `true` is the
  twist, every minimal natural projection with nonzero vacua is a component;
* `VacuumCrossingsCore.cutPowers_of_powers`: the finite power rays of `G` give those of its cut by any projection;
* `VacuumCrossingsCore.exists_components`: a natural projection of the unit is the orthogonal sum of the minimal
  natural projections below it (`exists_simpleUnits` in the natural category).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The native twist of two symmetric strands -/

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace StrandPassages

variable {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)

/-- **The native twist** of two strands (Lemma 15.16, the induced crossing): the passage of the strand `false` through
the algebra of the strand `true`. -/
abbrev nativeTwist : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj := S.pass false (A true).obj

/-- When the passage of the strand `false` through the strand `true` followed by the passage back is the identity (the
mixed monodromy is trivial), the passage of the strand `true` through the strand `false` is the adjoint of the native
twist. -/
theorem pass_true_eq' (mixed : S.pass false (A true).obj ≫ S.pass true (A false).obj = 𝟙 _) :
    S.pass true (A false).obj = d.adjoint S.nativeTwist := by
  have h2 : d.adjoint (S.pass false (A true).obj) ≫ S.pass false (A true).obj = 𝟙 _ := S.unitary false _
  calc S.pass true (A false).obj = (d.adjoint (S.pass false (A true).obj) ≫ S.pass false (A true).obj) ≫
        S.pass true (A false).obj := by rw [h2, Category.id_comp]
    _ = d.adjoint S.nativeTwist := by rw [Category.assoc, mixed, Category.comp_id]

/-- For symmetric strands the passage of the strand `true` through the strand `false` is the adjoint of the native
twist. -/
theorem pass_true_eq (symm : S.Symm) : S.pass true (A false).obj = d.adjoint S.nativeTwist :=
  S.pass_true_eq' (symm false true)

/-- **The native twist twists the two algebras** (Lemma 15.16, Lemma 15.17) when the mixed monodromy is trivial: it is
unitary, passes the product and the unit of the strand `true` by the naturality of the strand `false`, and its
adjoint, the passage back, passes those of the strand `false`. -/
theorem nativeTwist_twist' (natMul : ∀ p p', (S.X p).Natural (A p').mul)
    (natUnit : ∀ p p', (S.X p).Natural (A p').unit)
    (mixed : S.pass false (A true).obj ≫ S.pass true (A false).obj = 𝟙 _) :
    TwistPassage (A true) (A false) S.nativeTwist where
  unitary := S.unitary false _
  unitary' := S.unitary' false _
  natR := by
    have h : (A false).obj ◁ (A true).mul ≫ S.pass false (A true).obj =
        S.pass false ((A true).obj ⊗ (A true).obj) ≫ (A true).mul ▷ (A false).obj := natMul false true
    rw [S.tensor false] at h
    exact h
  natL' := by
    have h : (A true).obj ◁ (A false).mul ≫ S.pass true (A false).obj =
        S.pass true ((A false).obj ⊗ (A false).obj) ≫ (A false).mul ▷ (A true).obj := natMul true false
    rw [S.tensor true, S.pass_true_eq' mixed] at h
    exact h
  unitR := by
    have h : (A false).obj ◁ (A true).unit ≫ S.pass false (A true).obj =
        S.pass false (𝟙_ C) ≫ (A true).unit ▷ (A false).obj := natUnit false true
    rw [S.unit false] at h
    exact h
  unitL' := by
    have h : (A true).obj ◁ (A false).unit ≫ S.pass true (A false).obj =
        S.pass true (𝟙_ C) ≫ (A false).unit ▷ (A true).obj := natUnit true false
    rw [S.unit true, S.pass_true_eq' mixed] at h
    exact h

/-- **The native twist carries the cable of the strands in one order to the cable in the other order** through
every object (Lemma 15.16: the braid identity by the naturality at each other's passages): the naturality of the
strand `false` at the passage of the strand `true`. -/
theorem nativeTwist_flips (braid : ∀ p p' (T : C), (S.X p).Natural (S.pass p' T)) (T : C) :
    DetectorPassage.Flips (DetectorPassage.cable (S.X false) (S.X true))
      (DetectorPassage.cable (S.X true) (S.X false)) S.nativeTwist T := by
  have h : (A false).obj ◁ S.pass true T ≫ S.pass false (T ⊗ (A true).obj) =
      S.pass false ((A true).obj ⊗ T) ≫ S.pass true T ▷ (A false).obj := braid false true T
  rw [S.tensor false, S.tensor false] at h
  unfold DetectorPassage.Flips
  change (S.nativeTwist ▷ T) ≫ ((α_ (A true).obj (A false).obj T).hom ≫ ((A true).obj ◁ S.pass false T) ≫
      (α_ (A true).obj T (A false).obj).inv ≫ (S.pass true T ▷ (A false).obj) ≫
      (α_ T (A true).obj (A false).obj).hom) =
    ((α_ (A false).obj (A true).obj T).hom ≫ ((A false).obj ◁ S.pass true T) ≫
      (α_ (A false).obj T (A true).obj).inv ≫ (S.pass false T ▷ (A true).obj) ≫
      (α_ T (A false).obj (A true).obj).hom) ≫ (T ◁ S.nativeTwist)
  have h' := congrArg (fun g => (α_ (A false).obj (A true).obj T).hom ≫ g ≫ (α_ T (A true).obj (A false).obj).hom) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  simp only [Category.assoc]
  exact h'.symm

end StrandPassages

/-- **The braided strands with the native twist** (Lemmas 15.16 and 15.17): strands natural in the passed slot
for the products, units and passages of both strands, passing their units and products through each other's
algebras, with trivial mixed monodromy, twisted by the native twist. The passage of a strand through its own algebra
need not square to one. -/
def BraidedStrands.ofNative' {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)
    (natMul : ∀ p p', (S.X p).Natural (A p').mul) (natUnit : ∀ p p', (S.X p).Natural (A p').unit)
    (braid : ∀ p p' (T : C), (S.X p).Natural (S.pass p' T))
    (flipUnit : ∀ p p', (S.X p).UnitFlip (A p).unit (A p').obj)
    (flipMul : ∀ p p', (S.X p).MulFlip (A p).mul (A p').obj)
    (mixed : S.pass false (A true).obj ≫ S.pass true (A false).obj = 𝟙 _) :
    BraidedStrands A S.nativeTwist where
  toStrandPassages := S
  twist := S.nativeTwist_twist' natMul natUnit mixed
  natMul := natMul
  natUnit := natUnit
  natTau p := braid p false (A true).obj
  braid := braid
  flipUnit := flipUnit
  flipMul := flipMul
  flipTau p' := S.nativeTwist_flips braid (A p').obj

/-- **The braided strands with the native twist** of symmetric strands (Lemmas 15.16 and 15.17). -/
def BraidedStrands.ofNative {A : Bool → FrobeniusAlgebra d} (S : StrandPassages A)
    (natMul : ∀ p p', (S.X p).Natural (A p').mul) (natUnit : ∀ p p', (S.X p).Natural (A p').unit)
    (braid : ∀ p p' (T : C), (S.X p).Natural (S.pass p' T))
    (flipUnit : ∀ p p', (S.X p).UnitFlip (A p).unit (A p').obj)
    (flipMul : ∀ p p', (S.X p).MulFlip (A p).mul (A p').obj) (symm : S.Symm) :
    BraidedStrands A S.nativeTwist :=
  BraidedStrands.ofNative' S natMul natUnit braid flipUnit flipMul (symm false true)

end SymPlGH.Evaluation.Odd.Chains

/-! ### The cut route for braided strands -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- **A special algebra as a vacuum strand** (Lemma 15.16 at `s = 1`): the whole algebra is the vacuum, the rows hold by
specialness. -/
def VacuumStrand.ofSpecial (A : FrobeniusAlgebra D) (hne : 𝟙 A.obj ≠ 0) : VacuumStrand D where
  A := A
  P := 𝟙 A.obj
  s := 1
  s_pos := Nat.one_pos
  adj := D.adjoint_id _
  idem := Category.id_comp _
  ne_zero := hne
  unit_vac := Category.comp_id _
  exposed := by rw [id_whiskerRight, Category.id_comp, A.special, Nat.cast_one, inv_one, one_smul]
  vacuum := by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, A.special, Nat.cast_one, inv_one, one_smul]
  closed := by rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id, Category.id_comp]
  cupVacuum := by rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-- **The vacua of two braided strands** (Lemma 15.17): each algebra is its own vacuum, with the twist of the
strands. -/
def CutVacua.ofBraided {A : Bool → FrobeniusAlgebra D} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
    (B : Chains.BraidedStrands A τ) (hne : ∀ p, 𝟙 (A p).obj ≠ 0) : CutVacua D where
  strand p := VacuumStrand.ofSpecial (A p) (hne p)
  τ := τ
  τ_unitary := B.twist.unitary
  τ_cov := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ τ = τ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

section Braided

variable {A : Bool → FrobeniusAlgebra D} {τ : (A false).obj ⊗ (A true).obj ⟶ (A true).obj ⊗ (A false).obj}
  (B : Chains.BraidedStrands A τ) (hne : ∀ p, 𝟙 (A p).obj ≠ 0)

/-- The vacuum projection of the cut vacua of braided strands is the identity. -/
theorem CutVacua.ofBraided_vacE : (CutVacua.ofBraided B hne).vacE = 𝟙 _ :=
  MonoidalCategory.id_tensorHom_id _ _

/-- The vacuum product of the vacua of braided strands is the product of the twisted host. -/
theorem CutVacua.ofBraided_vacMul : (CutVacua.ofBraided B hne).vacMul = B.host.mul := by
  unfold CutVacua.vacMul
  rw [CutVacua.ofBraided_vacE, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  change (((Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) : ℝ) : ℂ)) • _ = _
  rw [Nat.cast_one, mul_one, Real.sqrt_one, Complex.ofReal_one, one_smul]
  rfl

/-- The vacuum unit of the vacua of braided strands is the unit of the twisted host. -/
theorem CutVacua.ofBraided_vacUnit : (CutVacua.ofBraided B hne).vacUnit = B.host.unit := by
  unfold CutVacua.vacUnit
  change ((((Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ)) • _ = _
  rw [Nat.cast_one, mul_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
  rfl

variable (symm : B.toStrandPassages.Symm) (flipUnit : ∀ p (T : C), (B.X p).UnitFlip (A p).unit T)
  (flipMul : ∀ p (T : C), (B.X p).MulFlip (A p).mul T)

/-- **The crossings of the vacua of braided strands up to the closed arrows** (Lemma 15.16,
Lemma 15.17): the passages of the strands, whose units and products pass every object, with trivial vacuum laws, the
monodromy of each strand with itself being trivial by the symmetry. -/
def VacuumCrossingsCore.ofBraided : VacuumCrossingsCore (CutVacua.ofBraided B hne) where
  pass := B.pass
  tensor := B.tensor
  unit := B.unit
  unitary := B.unitary
  unitary' := B.unitary'
  natTau p := B.natTau p
  natMul p p' := B.natMul p p'
  natUnit p p' := B.natUnit p p'
  natProj p p' := DetectorPassage.natural_id _
  braid p p' T := B.braid p p' T
  flipUnit p T := flipUnit p T
  flipMul p T := flipMul p T
  flipVac p T := by
    change (𝟙 _ ▷ T) ≫ B.pass p T = B.pass p T ≫ (T ◁ 𝟙 _)
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  vacuumLeft p := by
    change (𝟙 _ ▷ _) ≫ B.pass p (A p).obj ≫ B.pass p (A p).obj = 𝟙 _ ▷ _
    rw [id_whiskerRight, Category.id_comp, symm p p]
  vacuumRight p := by
    change (_ ◁ 𝟙 _) ≫ B.pass p (A p).obj ≫ B.pass p (A p).obj = _ ◁ 𝟙 _
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, symm p p]

/-- The self-passage of the vacuum of braided strands is the self-passage of the twisted host. -/
theorem VacuumCrossingsCore.ofBraided_vacSelf :
    (VacuumCrossingsCore.ofBraided B hne symm flipUnit flipMul).vacSelf = B.hostCable.map := by
  unfold VacuumCrossingsCore.vacSelf
  rw [CutVacua.ofBraided_vacE, MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-- The centre projection of the vacuum of braided strands is the separability projection of the twisted host formed
with its self-passage. -/
theorem VacuumCrossingsCore.ofBraided_vacZ :
    (VacuumCrossingsCore.ofBraided B hne symm flipUnit flipMul).vacZ =
      sepMorW D B.host.mul B.host.unit B.hostCable.map := by
  unfold VacuumCrossingsCore.vacZ
  rw [CutVacua.ofBraided_vacMul, CutVacua.ofBraided_vacUnit, VacuumCrossingsCore.ofBraided_vacSelf]
  rfl

end Braided

namespace VacuumCrossingsCore

variable {K : CutVacua D} (Cr : VacuumCrossingsCore K)

/-- **A minimal natural projection with nonzero vacua is a component** when the passage of the strand `false` through
the strand `true` is the twist and the two strands are symmetric: the twist laws hold before any cut. -/
theorem component_of_native {o : 𝟙_ C ⟶ 𝟙_ C} (hproj : UnitProj D o) (hnat : Cr.NaturalUnit o)
    (hmin : ∀ z, Cr.NaturalUnit z → ∃ c : ℂ, o ≫ z ≫ o = c • o)
    (hne : ∀ p, lact o (K.strand p).A.obj ≫ (K.strand p).P ≠ 0)
    (htw : Cr.pass false (K.strand true).A.obj = K.τ)
    (hsymm : Cr.pass false (K.strand true).A.obj ≫ Cr.pass true (K.strand false).A.obj = 𝟙 _) :
    Cr.Component o where
  proj := hproj
  natural := hnat
  minimal := hmin
  vac_ne := hne
  twist := by rw [htw]
  twistBack := by
    have h2 : D.adjoint (Cr.pass false (K.strand true).A.obj) ≫ Cr.pass false (K.strand true).A.obj = 𝟙 _ :=
      Cr.unitary false _
    have e : Cr.pass true (K.strand false).A.obj = D.adjoint K.τ := by
      calc Cr.pass true (K.strand false).A.obj =
            (D.adjoint (Cr.pass false (K.strand true).A.obj) ≫ Cr.pass false (K.strand true).A.obj) ≫
              Cr.pass true (K.strand false).A.obj := by rw [h2, Category.id_comp]
        _ = D.adjoint K.τ := by rw [Category.assoc, hsymm, Category.comp_id, htw]
    rw [e]

/-- The left action of an idempotent closed arrow commutes with every endomorphism and is idempotent, so the powers of
the cut are the cuts of the powers. -/
private theorem pow_lact {o : 𝟙_ C ⟶ 𝟙_ C} (ho : o ≫ o = o) {X : C} (g : X ⟶ X) (n : ℕ) :
    (End.of (lact o X ≫ g) ^ (n + 1)).asHom = lact o X ≫ (End.of g ^ (n + 1)).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (End.of (lact o X ≫ g)) (n + 1), pow_succ (End.of g) (n + 1), End.mul_asHom, End.mul_asHom, ih]
    change (lact o X ≫ g) ≫ lact o X ≫ (End.of g ^ (n + 1)).asHom = lact o X ≫ g ≫ (End.of g ^ (n + 1)).asHom
    calc (lact o X ≫ g) ≫ lact o X ≫ (End.of g ^ (n + 1)).asHom
        = lact o X ≫ (g ≫ lact o X) ≫ (End.of g ^ (n + 1)).asHom := by simp only [Category.assoc]
      _ = lact o X ≫ (lact o X ≫ g) ≫ (End.of g ^ (n + 1)).asHom := by rw [lact_natural o g]
      _ = lact o X ≫ g ≫ (End.of g ^ (n + 1)).asHom := by
          simp only [Category.assoc]
          rw [← Category.assoc (lact o X) (lact o X), lact_comp, ho]

/-- **The finite power rays of the cut of `G` by a projection** follow from those of `G`: the rays of the cuts are the
images of the rays under the linear cut. -/
theorem cutPowers_of_powers {o : 𝟙_ C ⟶ 𝟙_ C} (hproj : UnitProj D o)
    (h : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of Cr.vacG ^ (n + 1)).asHom).Finite) :
    Cr.CutPowers o := by
  let L : (K.hostObj ⟶ K.hostObj) →ₗ[ℂ] (K.hostObj ⟶ K.hostObj) :=
    { toFun := fun g => lact o K.hostObj ≫ g
      map_add' := fun g g' => Preadditive.comp_add _ _ _ _ _ _
      map_smul' := fun c g => Linear.comp_smul _ _ _ _ _ _ }
  refine (h.image (fun l => l.map L)).subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨projectiveRay ℂ (End.of Cr.vacG ^ (n + 1)).asHom, ⟨_, ⟨n, rfl⟩, rfl⟩, ?_⟩
  change (ℂ ∙ (End.of Cr.vacG ^ (n + 1)).asHom).map L = ℂ ∙ (End.of (lact o K.hostObj ≫ Cr.vacG) ^ (n + 1)).asHom
  rw [Submodule.map_span, Set.image_singleton, pow_lact hproj.idem]
  rfl

/-- **The minimal natural projections below a natural projection** Lemma 15.17, Section 44: a natural projection
`e` of the unit is the orthogonal sum of the nonzero minimal natural projections below it (`exists_simpleUnits` in the
natural category; a minimal `o` has `o e o` scalar, so `o e` is `0` or `o`). -/
theorem exists_components (rows : ∀ X : C, D.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {e : 𝟙_ C ⟶ 𝟙_ C} (he : UnitProj D e) (hnat : Cr.NaturalUnit e) :
    ∃ (k : ℕ) (o : Fin k → (𝟙_ C ⟶ 𝟙_ C)),
      (∀ i, UnitProj D (o i) ∧ Cr.NaturalUnit (o i) ∧ (∀ z, Cr.NaturalUnit z → ∃ c : ℂ, o i ≫ z ≫ o i = c • o i) ∧
        o i ≫ e = o i ∧ o i ≠ 0) ∧
      (∀ i j, i ≠ j → o i ≫ o j = 0) ∧ ∑ i, o i = e := by
  classical
  obtain ⟨k, O, hs, horth, hsum, -⟩ := exists_simpleUnits (d := naturalDagger Cr.Xs)
    (naturalRowState Cr.Xs rows) (natural_finiteDimensional Cr.Xs fin)
  let eN : 𝟙_ (NaturalCat Cr.Xs) ⟶ 𝟙_ (NaturalCat Cr.Xs) := ⟨e, hnat⟩
  have hee : eN ≫ eN = eN := WideSubcategory.hom_ext _ he.idem
  -- each simple unit lies below `e` or is orthogonal to it
  have hdich : ∀ i, O i ≫ eN = O i ∨ O i ≫ eN = 0 := by
    intro i
    obtain ⟨c, hc⟩ := (hs i).minimal eN
    have hcomm : O i ≫ eN = eN ≫ O i := unitEnd_comm _ _
    have hOe : O i ≫ eN = c • O i := by
      calc O i ≫ eN = (O i ≫ O i) ≫ eN := by rw [(hs i).proj.idem]
        _ = O i ≫ eN ≫ O i := by rw [Category.assoc, hcomm]
        _ = c • O i := hc
    have hidem : (O i ≫ eN) ≫ (O i ≫ eN) = O i ≫ eN := by
      calc (O i ≫ eN) ≫ (O i ≫ eN) = O i ≫ (eN ≫ O i) ≫ eN := by simp only [Category.assoc]
        _ = O i ≫ (O i ≫ eN) ≫ eN := by rw [← hcomm]
        _ = O i ≫ eN := by rw [Category.assoc, hee, ← Category.assoc, (hs i).proj.idem]
    rw [hOe, Linear.smul_comp, Linear.comp_smul, (hs i).proj.idem, smul_smul] at hidem
    have hc2 : (c * c - c) • O i = 0 := by rw [sub_smul, hidem, sub_self]
    rcases smul_eq_zero.1 hc2 with h0 | h0
    · have : c = 0 ∨ c = 1 := by
        have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h0
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.1 h)
      rcases this with h | h
      · right; rw [hOe, h, zero_smul]
      · left; rw [hOe, h, one_smul]
    · exact absurd h0 (hs i).ne_zero
  let J := {i : Fin k // O i ≫ eN = O i}
  let eq := Fintype.equivFin J
  have hval : ∀ (s : Finset (Fin k)) (F : Fin k → (𝟙_ (NaturalCat Cr.Xs) ⟶ 𝟙_ (NaturalCat Cr.Xs))),
      NaturalCat.val (∑ i ∈ s, F i) = ∑ i ∈ s, NaturalCat.val (F i) := fun s F =>
    map_sum (NaturalCat.valLinear (𝟙_ (NaturalCat Cr.Xs)) (𝟙_ (NaturalCat Cr.Xs))) F s
  refine ⟨Fintype.card J, fun j => NaturalCat.val (O (eq.symm j).1), fun j => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨congrArg NaturalCat.val (hs _).proj.idem, congrArg NaturalCat.val (hs _).proj.sa⟩
  · exact (O (eq.symm j).1).2
  · intro z hz
    obtain ⟨c, hc⟩ := (hs (eq.symm j).1).minimal ⟨z, hz⟩
    exact ⟨c, congrArg NaturalCat.val hc⟩
  · exact congrArg NaturalCat.val (eq.symm j).2
  · intro h0
    refine (hs (eq.symm j).1).ne_zero (NaturalCat.val_injective ?_)
    exact h0
  · intro i j hij
    exact congrArg NaturalCat.val (horth _ _ (fun h => hij (eq.symm.injective (Subtype.ext h))))
  · have h1 : ∑ i, O i ≫ eN = eN := by
      have h := congrArg (fun g => g ≫ eN) hsum
      simp only [Preadditive.sum_comp, Category.id_comp] at h
      exact h
    have he' : e = ∑ i, NaturalCat.val (O i ≫ eN) := by
      rw [← hval]
      exact (congrArg NaturalCat.val h1).symm
    rw [he']
    calc ∑ j, NaturalCat.val (O (eq.symm j).1) = ∑ x : J, NaturalCat.val (O x.1) :=
          Fintype.sum_equiv eq.symm _ _ (fun _ => rfl)
      _ = ∑ i ∈ Finset.univ.filter (fun i => O i ≫ eN = O i), NaturalCat.val (O i) :=
          (Finset.sum_subtype _ (fun i => by simp) (fun i => NaturalCat.val (O i))).symm
      _ = ∑ i, if O i ≫ eN = O i then NaturalCat.val (O i) else 0 := Finset.sum_filter _ _
      _ = ∑ i, NaturalCat.val (O i ≫ eN) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hdich i with h | h
          · rw [ite_eq_left h, h]
          · rw [ite_eq_right (fun h' => (hs i).ne_zero (h'.symm.trans h)), h]
            rfl

end VacuumCrossingsCore

end SymPlGH.Evaluation.Odd.Fine
