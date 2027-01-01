module

public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Evaluation.Frames.Transparent

/-!
# The functor of the literal code category into the ranges

See Theorem 13.16 (the coordinate rule) and Lemma 17.6: a
physical rule for the literal code category of the code `K` of the first opening
(`CodeOpeningCoordinates.PhysicalRule`) realizes it in the ranges of the strand
(`PhysicalRule.rangeFunctor`): a range `(w, p)` of the literal code category goes to the range
`(pair word of w, phys p)`, a map to its realization. The functor is braided, its images are
transparent to every range, and it lifts to the centre as a `CodeRealization`
(`PhysicalRule.realization`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

namespace CodeOpeningCoordinates

open CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  {k : ℕ} {x₀ : Fin k}

local notation "Lit" => ordinary k (CodeGen k) (codeGenRead x₀)

variable (Kin k x₀) in
/-- **A physical rule for the literal code category** (Lemma 13.19): a realization `phys` of the
generated literal maps on the pair words, multiplicative, monoidal, compatible with adjoints,
sending identities to the projection onto `K` on every letter, the coherence maps and the flips of
words to those of the pair words restricted to `K`, and the product, unit and named point to `μ_K`,
`η_K` and the vacuum `e₀`. -/
structure PhysicalRule where
  phys : ∀ {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y), M ∈ (Lit).homSpan X Y →
    Word.Mat F₁.dim (physWord X) (physWord Y)
  phys_mem : ∀ {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y) (hM : M ∈ (Lit).homSpan X Y),
    phys M hM ∈ F₁.homSpan (physWord X) (physWord Y)
  phys_comp : ∀ {X Y Z : Word Bool} {M : Word.Mat (fun _ => k) X Y} {N : Word.Mat (fun _ => k) Y Z}
    (hM : M ∈ (Lit).homSpan X Y) (hN : N ∈ (Lit).homSpan Y Z),
    phys (N * M) ((Lit).comp_mem hM hN) = phys N hN * phys M hM
  phys_tensor : ∀ {X Y Z W : Word Bool} {M : Word.Mat (fun _ => k) X Y} {N : Word.Mat (fun _ => k) Z W}
    (hM : M ∈ (Lit).homSpan X Y) (hN : N ∈ (Lit).homSpan Z W),
    phys (X := .tensor X Z) (Y := .tensor Y W) (M ⊗ₖ N) ((Lit).tensor_mem hM hN) = phys M hM ⊗ₖ phys N hN
  phys_adjoint : ∀ {X Y : Word Bool} {M : Word.Mat (fun _ => k) X Y} (hM : M ∈ (Lit).homSpan X Y),
    phys Mᴴ ((Lit).adjoint_mem hM) = (phys M hM)ᴴ
  phys_one : ∀ X : Word Bool, phys (1 : Word.Mat (fun _ => k) X X) ((Lit).one_mem X) = codeWord (Kin := Kin) X
  phys_assoc : ∀ (X Y Z : Word Bool)
    (hM : (ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Bool => k) X) (Word.Index (fun _ : Bool => k) Y)
      (Word.Index (fun _ : Bool => k) Z)) : Word.Mat (fun _ => k)
      (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) ∈ (Lit).homSpan (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))),
    phys _ hM = ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim (physWord X)) (Word.Index F₁.dim (physWord Y))
      (Word.Index F₁.dim (physWord Z))) * codeWord (Kin := Kin) (.tensor (.tensor X Y) Z)
  phys_unitL : ∀ (X : Word Bool)
    (hM : (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => k) X) Unit) :
      Word.Mat (fun _ => k) (.tensor .empty X) X) ∈ (Lit).homSpan (.tensor .empty X) X),
    phys _ hM = ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim (physWord X)) Unit) *
      codeWord (Kin := Kin) (.tensor .empty X)
  phys_unitR : ∀ (X : Word Bool)
    (hM : (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => k) X) Unit) :
      Word.Mat (fun _ => k) (.tensor X .empty) X) ∈ (Lit).homSpan (.tensor X .empty) X),
    phys _ hM = ofEquiv (Equiv.prodUnique (Word.Index F₁.dim (physWord X)) Unit) *
      codeWord (Kin := Kin) (.tensor X .empty)
  phys_cross : ∀ (X Y : Word Bool)
    (hM : (ofEquiv (Equiv.prodComm (Word.Index (fun _ : Bool => k) X) (Word.Index (fun _ : Bool => k) Y)) :
      Word.Mat (fun _ => k) (.tensor X Y) (.tensor Y X)) ∈ (Lit).homSpan (.tensor X Y) (.tensor Y X)),
    phys _ hM = Φ.passage.c (physWord X) (physWord Y) * (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y)
  phys_mul : ∀ hM : (codeGenRead x₀ CodeGen.mul : Word.Mat (fun _ => k) _ _) ∈
      (Lit).homSpan (.tensor (.letter true) (.letter true)) (.letter true),
    phys _ hM = Kin.mul
  phys_unit : ∀ hM : (codeGenRead x₀ CodeGen.unit : Word.Mat (fun _ => k) _ _) ∈
      (Lit).homSpan .empty (.letter true),
    phys _ hM = Kin.unit
  phys_point : ∀ hM : (codeGenRead x₀ CodeGen.point : Word.Mat (fun _ => k) _ _) ∈
      (Lit).homSpan .empty (.letter true),
    phys _ hM = Kin.point

/-- The physical realization depends only on the morphism, not on the membership proof. -/
theorem PhysicalRule.phys_congr
    (D : PhysicalRule Kin k x₀) {X Y : Word Bool}
    {M M' : Word.Mat (fun _ => k) X Y} (h : M = M') (hM : M ∈ (Lit).homSpan X Y)
    (hM' : M' ∈ (Lit).homSpan X Y) : D.phys M hM = D.phys M' hM' := by
  subst h; rfl

/-- The matrix of a map of the literal code category, in the literal coordinates. -/
abbrev litRead {X Y : Obj (Lit)} (f : X ⟶ Y) : Word.Mat (fun _ => k) X.word Y.word := Obj.read f

/-- The reading of a morphism of the literal code category lies in the literal span. -/
theorem litRead_mem {X Y : Obj (Lit)} (f : X ⟶ Y) : litRead f ∈ (Lit).homSpan X.word Y.word := f.2

/-- The realization of an idempotent of the literal code category. -/
def PhysicalRule.rangeObj (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) : Φ.Ranges :=
  ⟨⟨⟨physWord A.obj.X.word⟩,
      Obj.ofMem (D.phys (litRead A.obj.p) (litRead_mem _)) (D.phys_mem _ _),
      Obj.read_injective (by
        change D.phys (litRead A.obj.p) (litRead_mem _) * D.phys (litRead A.obj.p) (litRead_mem _) =
          D.phys (litRead A.obj.p) (litRead_mem _)
        rw [← D.phys_comp]
        exact D.phys_congr (congrArg litRead A.obj.idem) _ _)⟩,
    Obj.read_injective (by
      change (D.phys (litRead A.obj.p) (litRead_mem _))ᴴ = D.phys (litRead A.obj.p) (litRead_mem _)
      rw [← D.phys_adjoint]
      exact D.phys_congr (congrArg litRead A.property) _ _)⟩

/-- **The realization functor** of the literal code category into the ranges. -/
def PhysicalRule.rangeFunctor (D : PhysicalRule Kin k x₀) :
    CodeCategory k x₀ ⥤ Φ.Ranges where
  obj := D.rangeObj
  map {A A'} f := ObjectProperty.homMk
    ⟨Obj.ofMem (D.phys (litRead f.hom.f) (litRead_mem _)) (D.phys_mem _ _),
      Obj.read_injective (by
        change D.phys (litRead A'.obj.p) (litRead_mem _) * D.phys (litRead f.hom.f) (litRead_mem _) *
            D.phys (litRead A.obj.p) (litRead_mem _) = D.phys (litRead f.hom.f) (litRead_mem _)
        rw [← D.phys_comp]
        exact (D.phys_comp (M := litRead A.obj.p) (N := litRead A'.obj.p * litRead f.hom.f)
          (litRead_mem _) ((Lit).comp_mem (litRead_mem _) (litRead_mem _))).symm.trans
          (D.phys_congr (congrArg litRead f.hom.comm) _ _))⟩
  map_id A := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change D.phys (litRead (f.hom.f ≫ g.hom.f)) (litRead_mem _) =
      D.phys (litRead g.hom.f) (litRead_mem _) * D.phys (litRead f.hom.f) (litRead_mem _)
    rw [← D.phys_comp]
    rfl

/-- The projection realizing a range of the literal code category. -/
abbrev PhysicalRule.proj (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) : Word.Mat F₁.dim (physWord A.obj.X.word) (physWord A.obj.X.word) :=
  D.phys (litRead A.obj.p) (litRead_mem _)

/-- The range projection of each object is idempotent. -/
theorem PhysicalRule.proj_idem (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) : D.proj A * D.proj A = D.proj A :=
  congrArg Obj.read (D.rangeObj A).obj.idem

/-- The range projection of a tensor product of objects is the Kronecker product of their
    projections. -/
theorem PhysicalRule.proj_tensor (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    D.proj (A ⊗ A') = D.proj A ⊗ₖ D.proj A' := by
  unfold PhysicalRule.proj
  exact (D.phys_congr rfl _ ((Lit).tensor_mem (litRead_mem _) (litRead_mem _))).trans
    (D.phys_tensor (litRead_mem _) (litRead_mem _))

/-- The realized projection of a tensor of ranges, on the product index. -/
abbrev PhysicalRule.projT (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    Matrix (Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word))
      (Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word)) ℂ :=
  D.proj (A ⊗ A')

/-- The range projection of a pair of objects is the Kronecker product of their projections. -/
theorem PhysicalRule.projT_eq (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) : D.projT A A' = D.proj A ⊗ₖ D.proj A' :=
  D.proj_tensor A A'

/-- The reading of the image of a morphism under the range functor is its physical realization. -/
theorem PhysicalRule.map_read (D : PhysicalRule Kin k x₀)
    {A A' : CodeCategory k x₀} (f : A ⟶ A') :
    Obj.read (D.rangeFunctor.map f).hom.f = D.phys (litRead f.hom.f) (litRead_mem _) := rfl

/-- The tensorator of the realization: the identity of the tensor of the two realized projections. -/
def PhysicalRule.mu (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    D.rangeFunctor.obj A ⊗ D.rangeFunctor.obj A' ≅ D.rangeFunctor.obj (A ⊗ A') where
  hom := ObjectProperty.homMk
    ⟨Obj.ofMem (D.proj A ⊗ₖ D.proj A') (F₁.tensor_mem (D.phys_mem _ _) (D.phys_mem _ _)),
      Obj.read_injective (by
        change D.projT A A' * (D.proj A ⊗ₖ D.proj A') * (D.proj A ⊗ₖ D.proj A') =
          D.proj A ⊗ₖ D.proj A'
        rw [D.projT_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, D.proj_idem,
          D.proj_idem, D.proj_idem, D.proj_idem])⟩
  inv := ObjectProperty.homMk
    ⟨Obj.ofMem (D.proj A ⊗ₖ D.proj A') (F₁.tensor_mem (D.phys_mem _ _) (D.phys_mem _ _)),
      Obj.read_injective (by
        change (D.proj A ⊗ₖ D.proj A') * (D.proj A ⊗ₖ D.proj A') * D.projT A A' =
          D.proj A ⊗ₖ D.proj A'
        rw [D.projT_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, D.proj_idem,
          D.proj_idem, D.proj_idem, D.proj_idem])⟩
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change (D.proj A ⊗ₖ D.proj A') * (D.proj A ⊗ₖ D.proj A') = D.proj A ⊗ₖ D.proj A'
    rw [← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change (D.proj A ⊗ₖ D.proj A') * (D.proj A ⊗ₖ D.proj A') = D.projT A A'
    rw [← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem, D.projT_eq]

/-- The realization of a map of the literal code category. -/
abbrev PhysicalRule.physHom (D : PhysicalRule Kin k x₀)
    {A A' : CodeCategory k x₀} (f : A ⟶ A') :
    Word.Mat F₁.dim (physWord A.obj.X.word) (physWord A'.obj.X.word) :=
  D.phys (litRead f.hom.f) (litRead_mem _)

/-- The range projections absorb the physical realization of a morphism. -/
theorem PhysicalRule.physHom_proj (D : PhysicalRule Kin k x₀)
    {A A' : CodeCategory k x₀} (f : A ⟶ A') :
    D.proj A' * D.physHom f = D.physHom f ∧ D.physHom f * D.proj A = D.physHom f := by
  have comm := congrArg Obj.read (D.rangeFunctor.map f).hom.comm
  change D.proj A' * D.physHom f * D.proj A = D.physHom f at comm
  constructor
  · conv_lhs => rw [← comm]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, D.proj_idem, comm]
  · conv_lhs => rw [← comm]
    rw [Matrix.mul_assoc, D.proj_idem, comm]

/-- The realized projection of the unit range, on the unit index. -/
abbrev PhysicalRule.projUnit (D : PhysicalRule Kin k x₀) :
    Matrix Unit Unit ℂ :=
  D.proj (𝟙_ (CodeCategory k x₀))

/-- The range projection of the unit is the identity. -/
theorem PhysicalRule.projUnit_eq (D : PhysicalRule Kin k x₀) :
    D.projUnit = 1 :=
  D.phys_one .empty

/-- The unit comparison of the realization. -/
def PhysicalRule.eps (D : PhysicalRule Kin k x₀) :
    𝟙_ Φ.Ranges ≅ D.rangeFunctor.obj (𝟙_ (CodeCategory k x₀)) where
  hom := ObjectProperty.homMk ⟨(𝟙_ Φ.Ranges).obj.p,
    Obj.read_injective (by
      change D.projUnit * (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) = 1
      rw [D.projUnit_eq, Matrix.mul_one, Matrix.mul_one])⟩
  inv := ObjectProperty.homMk ⟨(𝟙_ Φ.Ranges).obj.p,
    Obj.read_injective (by
      change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) * D.projUnit = 1
      rw [D.projUnit_eq, Matrix.mul_one, Matrix.mul_one])⟩
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) = 1
    exact Matrix.mul_one _
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ) = D.projUnit
    rw [D.projUnit_eq, Matrix.mul_one]

/-- The realization of a map between tensors of ranges, on the product indices. -/
abbrev PhysicalRule.physHomT (D : PhysicalRule Kin k x₀)
    {A A' C C' : CodeCategory k x₀} (f : A ⊗ C ⟶ A' ⊗ C') :
    Matrix (Word.Index F₁.dim (physWord A'.obj.X.word) × Word.Index F₁.dim (physWord C'.obj.X.word))
      (Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord C.obj.X.word)) ℂ :=
  D.physHom f

/-- The physical realization of a right whiskering is a Kronecker product with the range
    projection. -/
theorem PhysicalRule.physHom_whiskerRight (D : PhysicalRule Kin k x₀)
    {A A' : CodeCategory k x₀} (f : A ⟶ A') (C : CodeCategory k x₀) :
    D.physHomT (f ▷ C) = D.physHom f ⊗ₖ D.proj C :=
  (D.phys_congr rfl _ ((Lit).tensor_mem (litRead_mem _) (litRead_mem _))).trans
    (D.phys_tensor (litRead_mem _) (litRead_mem _))

/-- The physical realization of a left whiskering is a Kronecker product with the range projection. -/
theorem PhysicalRule.physHom_whiskerLeft (D : PhysicalRule Kin k x₀)
    (C : CodeCategory k x₀) {A A' : CodeCategory k x₀} (f : A ⟶ A') :
    D.physHomT (C ◁ f) = D.proj C ⊗ₖ D.physHom f :=
  (D.phys_congr rfl _ ((Lit).tensor_mem (litRead_mem _) (litRead_mem _))).trans
    (D.phys_tensor (litRead_mem _) (litRead_mem _))

/-- The monoidal structure of the range functor is natural in the left object. -/
theorem PhysicalRule.mu_natural_left (D : PhysicalRule Kin k x₀)
    {A A' : CodeCategory k x₀} (f : A ⟶ A') (C : CodeCategory k x₀) :
    D.rangeFunctor.map f ▷ D.rangeFunctor.obj C ≫ (D.mu A' C).hom =
      (D.mu A C).hom ≫ D.rangeFunctor.map (f ▷ C) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change (D.proj A' ⊗ₖ D.proj C) * (D.physHom f ⊗ₖ D.proj C) =
    D.physHomT (f ▷ C) * (D.proj A ⊗ₖ D.proj C)
  rw [D.physHom_whiskerRight, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    (D.physHom_proj f).1, (D.physHom_proj f).2, D.proj_idem]

/-- The monoidal structure of the range functor is natural in the right object. -/
theorem PhysicalRule.mu_natural_right (D : PhysicalRule Kin k x₀)
    (C : CodeCategory k x₀) {A A' : CodeCategory k x₀} (f : A ⟶ A') :
    D.rangeFunctor.obj C ◁ D.rangeFunctor.map f ≫ (D.mu C A').hom =
      (D.mu C A).hom ≫ D.rangeFunctor.map (C ◁ f) := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change (D.proj C ⊗ₖ D.proj A') * (D.proj C ⊗ₖ D.physHom f) =
    D.physHomT (C ◁ f) * (D.proj C ⊗ₖ D.proj A)
  rw [D.physHom_whiskerLeft, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    (D.physHom_proj f).1, (D.physHom_proj f).2, D.proj_idem]

/-- The code projection absorbs the output of the physical realization. -/
theorem PhysicalRule.codeWord_mul_phys (D : PhysicalRule Kin k x₀)
    {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y) (hM : M ∈ (Lit).homSpan X Y) :
    codeWord (Kin := Kin) Y * D.phys M hM = D.phys M hM := by
  exact ((congrArg (fun P => P * D.phys M hM) (D.phys_one Y)).symm.trans
    (D.phys_comp hM ((Lit).one_mem Y)).symm).trans (D.phys_congr (Matrix.one_mul M) _ _)

/-- The physical realization absorbs the code projection on its input. -/
theorem PhysicalRule.phys_mul_codeWord (D : PhysicalRule Kin k x₀)
    {X Y : Word Bool} (M : Word.Mat (fun _ => k) X Y) (hM : M ∈ (Lit).homSpan X Y) :
    D.phys M hM * codeWord (Kin := Kin) X = D.phys M hM := by
  exact ((congrArg (fun P => D.phys M hM * P) (D.phys_one X)).symm.trans
    (D.phys_comp ((Lit).one_mem X) hM).symm).trans (D.phys_congr (Matrix.mul_one M) _ _)

/-- The physical realization of the associator is the associativity reindexing restricted to the
    ranges. -/
theorem PhysicalRule.physHom_assoc (D : PhysicalRule Kin k x₀)
    (A A' C : CodeCategory k x₀) :
    (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word) × (Word.Index F₁.dim (physWord A'.obj.X.word) ×
        Word.Index F₁.dim (physWord C.obj.X.word)))
      ((Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word)) ×
        Word.Index F₁.dim (physWord C.obj.X.word)) ℂ from D.physHom (α_ A A' C).hom) =
      ofEquiv (Equiv.prodAssoc _ _ _) * ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C) := by
  have hα : (ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Bool => k) A.obj.X.word)
      (Word.Index (fun _ : Bool => k) A'.obj.X.word) (Word.Index (fun _ : Bool => k) C.obj.X.word)) :
      Word.Mat (fun _ => k) (.tensor (.tensor A.obj.X.word A'.obj.X.word) C.obj.X.word)
        (.tensor A.obj.X.word (.tensor A'.obj.X.word C.obj.X.word))) ∈ (Lit).homSpan _ _ :=
    (Lit).read_mem (.assoc _ _ _)
  have hP := (Lit).tensor_mem ((Lit).tensor_mem (litRead_mem A.obj.p) (litRead_mem A'.obj.p))
    (litRead_mem C.obj.p)
  calc _ = D.phys _ ((Lit).comp_mem hP hα) := rfl
    _ = D.phys _ hα * D.phys _ hP := D.phys_comp hP hα
    _ = _ := by
        rw [D.phys_assoc, Matrix.mul_assoc]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        refine (D.codeWord_mul_phys _ hP).trans ?_
        exact (D.phys_tensor ((Lit).tensor_mem (litRead_mem A.obj.p) (litRead_mem A'.obj.p))
          (litRead_mem C.obj.p)).trans
          (congrArg (· ⊗ₖ D.proj C) (D.phys_tensor (litRead_mem A.obj.p) (litRead_mem A'.obj.p)))

/-- For idempotents `P`, `P'` with `P' * A = A * P`, the identity `A * P * P * P = P' * P' * (A *
    P)` holds. -/
theorem assoc_projection_algebra {α β : Type} [Fintype α] [Fintype β] (A : Matrix β α ℂ)
    (P : Matrix α α ℂ) (P' : Matrix β β ℂ) (hP : P * P = P) (hP' : P' * P' = P')
    (nat : P' * A = A * P) : A * P * P * P = P' * P' * (A * P) := by
  rw [Matrix.mul_assoc A P P, hP, Matrix.mul_assoc A P P, hP, hP', ← Matrix.mul_assoc, nat,
    Matrix.mul_assoc, hP]

/-- The monoidal structure of the range functor is associative. -/
theorem PhysicalRule.mu_assoc (D : PhysicalRule Kin k x₀)
    (A A' C : CodeCategory k x₀) :
    (D.mu A A').hom ▷ D.rangeFunctor.obj C ≫ (D.mu (A ⊗ A') C).hom ≫ D.rangeFunctor.map (α_ A A' C).hom =
      (α_ (D.rangeFunctor.obj A) (D.rangeFunctor.obj A') (D.rangeFunctor.obj C)).hom ≫
        D.rangeFunctor.obj A ◁ (D.mu A' C).hom ≫ (D.mu A (A' ⊗ C)).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word) × (Word.Index F₁.dim (physWord A'.obj.X.word) ×
        Word.Index F₁.dim (physWord C.obj.X.word)))
      ((Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word)) ×
        Word.Index F₁.dim (physWord C.obj.X.word)) ℂ from D.physHom (α_ A A' C).hom) *
      (D.projT A A' ⊗ₖ D.proj C) * ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C) =
    (D.proj A ⊗ₖ D.projT A' C) * (D.proj A ⊗ₖ (D.proj A' ⊗ₖ D.proj C)) *
      (ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim (physWord A.obj.X.word))
        (Word.Index F₁.dim (physWord A'.obj.X.word)) (Word.Index F₁.dim (physWord C.obj.X.word))) *
        ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C))
  rw [D.physHom_assoc, D.projT_eq, D.projT_eq]
  have i3 : ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C) * ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C) =
      (D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem, D.proj_idem]
  have i3' : (D.proj A ⊗ₖ (D.proj A' ⊗ₖ D.proj C)) * (D.proj A ⊗ₖ (D.proj A' ⊗ₖ D.proj C)) =
      D.proj A ⊗ₖ (D.proj A' ⊗ₖ D.proj C) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem, D.proj_idem]
  have nat : (D.proj A ⊗ₖ (D.proj A' ⊗ₖ D.proj C)) * ofEquiv (Equiv.prodAssoc
      (Word.Index F₁.dim (physWord A.obj.X.word)) (Word.Index F₁.dim (physWord A'.obj.X.word))
      (Word.Index F₁.dim (physWord C.obj.X.word))) =
      ofEquiv (Equiv.prodAssoc (Word.Index F₁.dim (physWord A.obj.X.word))
        (Word.Index F₁.dim (physWord A'.obj.X.word)) (Word.Index F₁.dim (physWord C.obj.X.word))) *
      ((D.proj A ⊗ₖ D.proj A') ⊗ₖ D.proj C) := by
    rw [mul_ofEquiv, ofEquiv_mul]
    ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_assoc]
  exact assoc_projection_algebra _ _ _ i3 i3' nat

/-- The physical realization of the left unitor is the unit reindexing restricted to the range. -/
theorem PhysicalRule.physHom_unitL (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) :
    (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) (Unit × Word.Index F₁.dim (physWord A.obj.X.word)) ℂ
      from D.physHom (λ_ A).hom) =
      ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim (physWord A.obj.X.word)) Unit) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ D.proj A) := by
  have hlu : (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Bool => k) A.obj.X.word) Unit) :
      Word.Mat (fun _ => k) (.tensor .empty A.obj.X.word) A.obj.X.word) ∈ (Lit).homSpan _ _ :=
    (Lit).read_mem (.unitL _)
  have hP := (Lit).tensor_mem ((Lit).one_mem .empty) (litRead_mem A.obj.p)
  calc _ = D.phys _ ((Lit).comp_mem hP hlu) := rfl
    _ = D.phys _ hlu * D.phys _ hP := D.phys_comp hP hlu
    _ = _ := by
        rw [D.phys_unitL, Matrix.mul_assoc]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        refine (D.codeWord_mul_phys _ hP).trans ?_
        exact (D.phys_tensor ((Lit).one_mem .empty) (litRead_mem A.obj.p)).trans
          (congrArg (· ⊗ₖ D.proj A) (D.phys_one .empty))

/-- The physical realization of the right unitor is the unit reindexing restricted to the range. -/
theorem PhysicalRule.physHom_unitR (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) :
    (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) (Word.Index F₁.dim (physWord A.obj.X.word) × Unit) ℂ
      from D.physHom (ρ_ A).hom) =
      ofEquiv (Equiv.prodUnique (Word.Index F₁.dim (physWord A.obj.X.word)) Unit) *
        (D.proj A ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have hru : (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Bool => k) A.obj.X.word) Unit) :
      Word.Mat (fun _ => k) (.tensor A.obj.X.word .empty) A.obj.X.word) ∈ (Lit).homSpan _ _ :=
    (Lit).read_mem (.unitR _)
  have hP := (Lit).tensor_mem (litRead_mem A.obj.p) ((Lit).one_mem .empty)
  calc _ = D.phys _ ((Lit).comp_mem hP hru) := rfl
    _ = D.phys _ hru * D.phys _ hP := D.phys_comp hP hru
    _ = _ := by
        rw [D.phys_unitR, Matrix.mul_assoc]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        refine (D.codeWord_mul_phys _ hP).trans ?_
        exact (D.phys_tensor (litRead_mem A.obj.p) ((Lit).one_mem .empty)).trans
          (congrArg (D.proj A ⊗ₖ ·) (D.phys_one .empty))

/-- For an idempotent `P`, multiplying `U * P` by `P` twice more changes nothing: `U * P = U * P *
    P * P`. -/
theorem projection_triple {α β : Type} [Fintype α] (U : Matrix β α ℂ) (P : Matrix α α ℂ)
    (hP : P * P = P) : U * P = U * P * P * P := by
  rw [Matrix.mul_assoc U P P, hP, Matrix.mul_assoc U P P, hP]

/-- The monoidal structure of the range functor is left unital. -/
theorem PhysicalRule.left_unitality (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) :
    (λ_ (D.rangeFunctor.obj A)).hom =
      D.eps.hom ▷ D.rangeFunctor.obj A ≫ (D.mu (𝟙_ _) A).hom ≫ D.rangeFunctor.map (λ_ A).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change ofEquiv (Equiv.uniqueProd (Word.Index F₁.dim (physWord A.obj.X.word)) Unit) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ D.proj A) =
    (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) (Unit × Word.Index F₁.dim (physWord A.obj.X.word)) ℂ
      from D.physHom (λ_ A).hom) * (D.projUnit ⊗ₖ D.proj A) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ D.proj A)
  rw [D.physHom_unitL, D.projUnit_eq]
  exact projection_triple _ _ (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, D.proj_idem])

/-- The monoidal structure of the range functor is right unital. -/
theorem PhysicalRule.right_unitality (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) :
    (ρ_ (D.rangeFunctor.obj A)).hom =
      D.rangeFunctor.obj A ◁ D.eps.hom ≫ (D.mu A (𝟙_ _)).hom ≫ D.rangeFunctor.map (ρ_ A).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change ofEquiv (Equiv.prodUnique (Word.Index F₁.dim (physWord A.obj.X.word)) Unit) *
      (D.proj A ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
    (show Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) (Word.Index F₁.dim (physWord A.obj.X.word) × Unit) ℂ
      from D.physHom (ρ_ A).hom) * (D.proj A ⊗ₖ D.projUnit) * (D.proj A ⊗ₖ (1 : Matrix Unit Unit ℂ))
  rw [D.physHom_unitR, D.projUnit_eq]
  exact projection_triple _ _ (by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, D.proj_idem])

/-- **The realization functor is monoidal.** -/
def PhysicalRule.coreMonoidal (D : PhysicalRule Kin k x₀) :
    D.rangeFunctor.CoreMonoidal where
  εIso := D.eps
  μIso := D.mu
  μIso_hom_natural_left f C := D.mu_natural_left f C
  μIso_hom_natural_right C f := D.mu_natural_right C f
  associativity A A' C := D.mu_assoc A A' C
  left_unitality A := D.left_unitality A
  right_unitality A := D.right_unitality A

/-- The physical realization of the braiding is the crossing restricted to the ranges. -/
theorem PhysicalRule.physHom_braid (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    (show Matrix (Word.Index F₁.dim (physWord A'.obj.X.word) × Word.Index F₁.dim (physWord A.obj.X.word))
      (Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word)) ℂ
      from D.physHom (β_ A A').hom) =
      Φ.passage.c (physWord A.obj.X.word) (physWord A'.obj.X.word) * (D.proj A ⊗ₖ D.proj A') := by
  have hβ : (ofEquiv (Equiv.prodComm (Word.Index (fun _ : Bool => k) A.obj.X.word)
      (Word.Index (fun _ : Bool => k) A'.obj.X.word)) :
      Word.Mat (fun _ => k) (.tensor A.obj.X.word A'.obj.X.word) (.tensor A'.obj.X.word A.obj.X.word)) ∈
      (Lit).homSpan _ _ := (Lit).flip_mem ordinary_flips _ _
  have hP := (Lit).tensor_mem (litRead_mem A.obj.p) (litRead_mem A'.obj.p)
  calc _ = D.phys _ ((Lit).comp_mem hP hβ) := rfl
    _ = D.phys _ hβ * D.phys _ hP := D.phys_comp hP hβ
    _ = _ := by
        rw [D.phys_cross, Matrix.mul_assoc]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        refine (D.codeWord_mul_phys _ hP).trans ?_
        exact D.phys_tensor (litRead_mem A.obj.p) (litRead_mem A'.obj.p)

/-- The crossing of physical words intertwines the tensor products of the range projections. -/
theorem PhysicalRule.cross_proj (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    Φ.passage.c (physWord A.obj.X.word) (physWord A'.obj.X.word) * (D.proj A ⊗ₖ D.proj A') =
      (D.proj A' ⊗ₖ D.proj A) * Φ.passage.c (physWord A.obj.X.word) (physWord A'.obj.X.word) := by
  have l := Φ.passage.natural_left (D.phys_mem (litRead A.obj.p) (litRead_mem _)) (physWord A'.obj.X.word)
  have r := Φ.passage.natural_right (physWord A.obj.X.word) (D.phys_mem (litRead A'.obj.p) (litRead_mem _))
  have split : (D.proj A ⊗ₖ D.proj A') =
      (D.proj A ⊗ₖ (1 : Matrix (Word.Index F₁.dim (physWord A'.obj.X.word)) _ ℂ)) *
        ((1 : Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) _ ℂ) ⊗ₖ D.proj A') := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have split' : (D.proj A' ⊗ₖ D.proj A) =
      ((1 : Matrix (Word.Index F₁.dim (physWord A'.obj.X.word)) _ ℂ) ⊗ₖ D.proj A) *
        (D.proj A' ⊗ₖ (1 : Matrix (Word.Index F₁.dim (physWord A.obj.X.word)) _ ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split, split', ← Matrix.mul_assoc, l, Matrix.mul_assoc, r, ← Matrix.mul_assoc]

/-- If `T * P = P' * T`, then `T * P * P = P' * (T * P)`. -/
theorem braid_projection_algebra {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α ℂ)
    (P : Matrix α α ℂ) (P' : Matrix β β ℂ) (hP : P * P = P) (hP' : P' * P' = P')
    (nat : T * P = P' * T) : T * P * P = P' * (T * P) := by
  rw [Matrix.mul_assoc, hP, nat, ← Matrix.mul_assoc, hP']

/-- The range functor is braided: its monoidal structure commutes with the braidings. -/
theorem PhysicalRule.braided (D : PhysicalRule Kin k x₀)
    (A A' : CodeCategory k x₀) :
    (D.mu A A').hom ≫ D.rangeFunctor.map (β_ A A').hom =
      (β_ (D.rangeFunctor.obj A) (D.rangeFunctor.obj A')).hom ≫ (D.mu A' A).hom := by
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  change (show Matrix (Word.Index F₁.dim (physWord A'.obj.X.word) × Word.Index F₁.dim (physWord A.obj.X.word))
      (Word.Index F₁.dim (physWord A.obj.X.word) × Word.Index F₁.dim (physWord A'.obj.X.word)) ℂ
      from D.physHom (β_ A A').hom) * (D.proj A ⊗ₖ D.proj A') =
    (D.proj A' ⊗ₖ D.proj A) * (Φ.passage.c (physWord A.obj.X.word) (physWord A'.obj.X.word) *
      (D.proj A ⊗ₖ D.proj A'))
  rw [D.physHom_braid]
  exact braid_projection_algebra _ _ _
    (by rw [← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem])
    (by rw [← Matrix.mul_kronecker_mul, D.proj_idem, D.proj_idem]) (D.cross_proj A A')

section PairRange

variable {P : Word.Mat F₁.dim pair pair} (hP : P ∈ F₁.homSpan pair pair) (idem : P * P = P) (sa : Pᴴ = P)
  (trans : Φ.passage.c pair strand * Φ.passage.c strand pair *
    ((1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P) =
    (1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P)

variable (Φ) in
/-- **The range of a generated self-adjoint idempotent of the pair** (the code is the range of `P_K`). -/
def pairRange : Φ.Ranges :=
  ⟨⟨⟨pair⟩, ⟨P, hP⟩, Obj.read_injective idem⟩, Obj.read_injective sa⟩

include hP idem trans in
/-- **The monodromy of the strand around the range of `P`** is trivial when the double passage of the strand
around the pair fixes `1 ⊗ P`. -/
theorem pair_monodromy :
    Φ.passage.c pair strand * (P ⊗ₖ (1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ)) *
      (Φ.passage.c strand pair * ((1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P)) =
    (1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P := by
  have nat := Φ.passage.natural_right strand hP
  have idem' : ((1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P) *
      ((1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P) =
      (1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, idem]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P ⊗ₖ _), ← nat, Matrix.mul_assoc, idem',
    ← Matrix.mul_assoc, trans]

include trans in
/-- **The strand is transparent to the range of `P`** when the double passage of the strand around the pair
fixes `1 ⊗ P` Lemma 17.6. -/
theorem strand_transparent_pairRange : Transparent (Φ.strandRange) (pairRange Φ hP idem sa) := by
  unfold Transparent
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact pair_monodromy hP idem trans

end PairRange

/-- A map of ranges given by a generated matrix compatible with the two projections. -/
def rangeHom (A A' : Φ.Ranges) (m : Word.Mat F₁.dim A.obj.X.word A'.obj.X.word)
    (mem : m ∈ F₁.homSpan A.obj.X.word A'.obj.X.word)
    (comm : Obj.read A'.obj.p * m * Obj.read A.obj.p = m) : A ⟶ A' :=
  ObjectProperty.homMk ⟨Obj.ofMem m mem, Obj.read_injective comm⟩

/-- The range of a word with the identity projection. -/
def wordRange (w : Word Unit) : Φ.Ranges :=
  ⟨(toKaroubi (Obj F₁)).obj ⟨w⟩, (Obj.complexDagger F₁).adjoint_id _⟩

/-- Every range is a retract of the range of its word. -/
theorem transparent_of_word {X Z : Φ.Ranges} (h : Transparent X (wordRange (Φ := Φ) Z.obj.X.word)) :
    Transparent X Z := by
  have idem := congrArg Obj.read Z.obj.idem
  change Obj.read Z.obj.p * Obj.read Z.obj.p = Obj.read Z.obj.p at idem
  refine h.retract_right
    (rangeHom Z (wordRange Z.obj.X.word) (Obj.read Z.obj.p) Z.obj.p.2 (by
      change 1 * Obj.read Z.obj.p * Obj.read Z.obj.p = Obj.read Z.obj.p
      rw [Matrix.one_mul, idem]))
    (rangeHom (wordRange Z.obj.X.word) Z (Obj.read Z.obj.p) Z.obj.p.2 (by
      change Obj.read Z.obj.p * Obj.read Z.obj.p * 1 = Obj.read Z.obj.p
      rw [Matrix.mul_one, idem])) ?_
  apply ObjectProperty.hom_ext
  apply Karoubi.hom_ext
  apply Obj.read_injective
  exact idem

/-- The identity on a product index, sandwiched as `(1 ⊗ₖ 1) * 1 * 1`, is the identity. -/
theorem one_kron_one_mul {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) * (1 : Matrix (α × β) (α × β) ℂ) * 1 = 1 := by
  simp

/-- The identity on a product index, sandwiched as `1 * 1 * (1 ⊗ₖ 1)`, is the identity. -/
theorem one_mul_one_kron {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    (1 : Matrix (α × β) (α × β) ℂ) * 1 * ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
  simp

/-- A range transparent to the strand is transparent to every word range. -/
theorem transparent_wordRange {X : Φ.Ranges} (hS : Transparent X Φ.strandRange) :
    ∀ w : Word Unit, Transparent X (wordRange (Φ := Φ) w)
  | .empty => transparent_unit X
  | .letter () => hS
  | .tensor a b => by
    refine ((transparent_wordRange hS a).tensor_right (transparent_wordRange hS b)).retract_right
      (rangeHom (wordRange (.tensor a b)) (wordRange a ⊗ wordRange b)
        (show Word.Mat F₁.dim (wordRange (Φ := Φ) (.tensor a b)).obj.X.word
          (wordRange (Φ := Φ) a ⊗ wordRange b).obj.X.word from
          (1 : Matrix (Word.Index F₁.dim a × Word.Index F₁.dim b) (Word.Index F₁.dim a × Word.Index F₁.dim b) ℂ)) (F₁.one_mem _) one_kron_one_mul)
      (rangeHom (wordRange a ⊗ wordRange b) (wordRange (.tensor a b))
        (show Word.Mat F₁.dim (wordRange (Φ := Φ) a ⊗ wordRange b).obj.X.word
          (wordRange (Φ := Φ) (.tensor a b)).obj.X.word from
          (1 : Matrix (Word.Index F₁.dim a × Word.Index F₁.dim b) (Word.Index F₁.dim a × Word.Index F₁.dim b) ℂ)) (F₁.one_mem _) one_mul_one_kron) ?_
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact Matrix.mul_one (1 : Matrix (Word.Index F₁.dim a × Word.Index F₁.dim b) (Word.Index F₁.dim a × Word.Index F₁.dim b) ℂ)

section PairRange

variable {P : Word.Mat F₁.dim pair pair} (hP : P ∈ F₁.homSpan pair pair) (idem : P * P = P) (sa : Pᴴ = P)

include hP idem in
/-- **The double crossing of the pair is trivial on `P ⊗ P`** when the range of `P` is transparent to
itself. -/
theorem double_cross_of_transparent (h : Transparent (pairRange Φ hP idem sa) (pairRange Φ hP idem sa)) :
    Φ.passage.c pair pair * Φ.passage.c pair pair * (P ⊗ₖ P) = P ⊗ₖ P := by
  have e := congrArg (fun f => Obj.read f.hom.f) h
  change Φ.passage.c pair pair * (P ⊗ₖ P) * (Φ.passage.c pair pair * (P ⊗ₖ P)) = P ⊗ₖ P at e
  have nat_l := Φ.passage.natural_left hP pair
  have natR := Φ.passage.natural_right pair hP
  set c := Φ.passage.c pair pair
  have split : P ⊗ₖ P = (P ⊗ₖ (1 : Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ)) *
      ((1 : Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ) ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have split' : P ⊗ₖ P = ((1 : Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ) ⊗ₖ P) *
      (P ⊗ₖ (1 : Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have nat : c * (P ⊗ₖ P) = (P ⊗ₖ P) * c := by
    rw [split, ← Matrix.mul_assoc, nat_l, Matrix.mul_assoc, natR, ← Matrix.mul_assoc, ← split', ← split]
  have idem2 : (P ⊗ₖ P) * (P ⊗ₖ P) = P ⊗ₖ P := by rw [← Matrix.mul_kronecker_mul, idem]
  rw [nat] at e
  have h2 : (P ⊗ₖ P) * c * ((P ⊗ₖ P) * c) = (P ⊗ₖ P) * c * c := by
    rw [Matrix.mul_assoc (P ⊗ₖ P) c, ← Matrix.mul_assoc c (P ⊗ₖ P) c, nat,
      ← Matrix.mul_assoc (P ⊗ₖ P) ((P ⊗ₖ P) * c) c, ← Matrix.mul_assoc (P ⊗ₖ P) (P ⊗ₖ P) c, idem2]
  rw [Matrix.mul_assoc c c (P ⊗ₖ P), nat, ← Matrix.mul_assoc c (P ⊗ₖ P) c, nat, ← h2, e]

variable (trans : Φ.passage.c pair strand * Φ.passage.c strand pair *
    ((1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P) =
    (1 : Matrix (Word.Index F₁.dim strand) (Word.Index F₁.dim strand) ℂ) ⊗ₖ P)

include trans in
/-- **The range of `P` is transparent to every range** when the double passage of the strand around the pair
fixes `1 ⊗ P`. -/
theorem pairRange_transparent (Z : Φ.Ranges) : Transparent (pairRange Φ hP idem sa) Z :=
  transparent_of_word (transparent_wordRange (strand_transparent_pairRange hP idem sa trans).symm _)

include hP idem sa trans in
/-- **The double crossing of the pair is trivial on `P ⊗ P`** when the double passage of the strand around
the pair fixes `1 ⊗ P`. -/
theorem double_cross_of_strand :
    Φ.passage.c pair pair * Φ.passage.c pair pair * (P ⊗ₖ P) = P ⊗ₖ P :=
  double_cross_of_transparent hP idem sa (pairRange_transparent hP idem sa trans _)

end PairRange

/-- The code is transparent to every range. -/
theorem code_transparent (Z : Φ.Ranges) : Transparent (codeRange Φ Kin) Z :=
  pairRange_transparent Kin.code_mem Kin.code_idem Kin.code_adjoint Kin.transparent Z

/-- The code projection of every word is idempotent. -/
theorem codeWord_idem : ∀ W : Word Bool, codeWord (Kin := Kin) W * codeWord (Kin := Kin) W = codeWord (Kin := Kin) W
  | .empty => Matrix.mul_one _
  | .letter _ => Kin.code_idem
  | .tensor X Z => by
    change (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Z) * (codeWord X ⊗ₖ codeWord Z) =
      codeWord X ⊗ₖ codeWord Z
    rw [← Matrix.mul_kronecker_mul, codeWord_idem X, codeWord_idem Z]

/-- The code projection of every word is self-adjoint. -/
theorem codeWord_adjoint : ∀ W : Word Bool, (codeWord (Kin := Kin) W)ᴴ = codeWord (Kin := Kin) W
  | .empty => Matrix.conjTranspose_one
  | .letter _ => Kin.code_adjoint
  | .tensor X Z => by
    change (codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Z)ᴴ = codeWord X ⊗ₖ codeWord Z
    rw [Matrix.conjTranspose_kronecker, codeWord_adjoint X, codeWord_adjoint Z]

/-- For an idempotent `P`, `P * P * P = P`. -/
theorem idem_three {α : Type} [Fintype α] (P : Matrix α α ℂ) (h : P * P = P) : P * P * P = P := by
  rw [h, h]

/-- The range of the code on every letter of a word. -/
def cwRange (W : Word Bool) : Φ.Ranges :=
  ⟨⟨⟨physWord W⟩, Obj.ofMem (codeWord (Kin := Kin) W) (codeWord_mem W),
    Obj.read_injective (codeWord_idem W)⟩, Obj.read_injective (codeWord_adjoint W)⟩

/-- The code word ranges are transparent to every range. -/
theorem cwRange_transparent (Z : Φ.Ranges) : ∀ W : Word Bool, Transparent (cwRange (Kin := Kin) W) Z
  | .empty => (transparent_unit Z).symm
  | .letter _ => code_transparent Z
  | .tensor X Y => by
    refine ((cwRange_transparent Z X).tensor_left (cwRange_transparent Z Y)).retract_left
      (rangeHom (cwRange (.tensor X Y)) (cwRange X ⊗ cwRange Y)
        (show Word.Mat F₁.dim (cwRange (Kin := Kin) (.tensor X Y)).obj.X.word
          (cwRange (Kin := Kin) X ⊗ cwRange (Kin := Kin) Y).obj.X.word from
          codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y) (codeWord_mem (.tensor X Y)) ?_)
      (rangeHom (cwRange X ⊗ cwRange Y) (cwRange (.tensor X Y))
        (show Word.Mat F₁.dim (cwRange (Kin := Kin) X ⊗ cwRange (Kin := Kin) Y).obj.X.word
          (cwRange (Kin := Kin) (.tensor X Y)).obj.X.word from
          codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) Y) (codeWord_mem (.tensor X Y)) ?_) ?_
    · exact idem_three _ (codeWord_idem (Kin := Kin) (.tensor X Y))
    · exact idem_three _ (codeWord_idem (Kin := Kin) (.tensor X Y))
    · apply ObjectProperty.hom_ext
      apply Karoubi.hom_ext
      apply Obj.read_injective
      exact codeWord_idem (Kin := Kin) (.tensor X Y)

/-- **The realized ranges are transparent to every range** (the code passes literally in both
directions). -/
theorem PhysicalRule.obj_transparent (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) (Z : Φ.Ranges) : Transparent (D.rangeFunctor.obj A) Z := by
  have cw := D.codeWord_mul_phys (litRead A.obj.p) (litRead_mem _)
  have wc := D.phys_mul_codeWord (litRead A.obj.p) (litRead_mem _)
  have idem := D.proj_idem A
  refine (cwRange_transparent (Kin := Kin) Z A.obj.X.word).retract_left
    (rangeHom (D.rangeFunctor.obj A) (cwRange A.obj.X.word) (D.proj A) (D.phys_mem _ _) ?_)
    (rangeHom (cwRange A.obj.X.word) (D.rangeFunctor.obj A) (D.proj A) (D.phys_mem _ _) ?_) ?_
  · change codeWord (Kin := Kin) A.obj.X.word * D.proj A * D.proj A = D.proj A
    rw [Matrix.mul_assoc, idem, cw]
  · change D.proj A * D.proj A * codeWord (Kin := Kin) A.obj.X.word = D.proj A
    rw [idem, wc]
  · apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact idem

/-- The realization functor is braided. -/
@[instance_reducible]
def PhysicalRule.braidedFunctor (D : PhysicalRule Kin k x₀) :
    D.rangeFunctor.Braided :=
  letI := D.coreMonoidal.toMonoidal
  { braided := fun A A' => D.braided A A' }

end CodeOpeningCoordinates

section OfBraided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The central functor of a braided category is braided. -/
@[instance_reducible]
def ofBraidedBraided : (Center.ofBraided C).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    rw [Category.id_comp, Category.comp_id]

end OfBraided

namespace CodeOpeningCoordinates

open CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  {k : ℕ} {x₀ : Fin k}

/-- The central realization functor. -/
abbrev PhysicalRule.centralFunctor (D : PhysicalRule Kin k x₀) :
    CodeCategory k x₀ ⥤ Center Φ.Ranges :=
  D.rangeFunctor ⋙ Center.ofBraided Φ.Ranges

/-- The central realization functor is braided. -/
@[instance_reducible]
def PhysicalRule.centralBraided (D : PhysicalRule Kin k x₀) :
    D.centralFunctor.Braided :=
  letI := D.braidedFunctor
  letI := ofBraidedBraided (C := Φ.Ranges)
  inferInstance

/-- The range projection of the code object is the code projection. -/
theorem PhysicalRule.proj_code (D : PhysicalRule Kin k x₀) :
    (show Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ from
      D.proj (codeObject k x₀)) = Kin.code :=
  D.phys_one (.letter true)

/-- The realized code letter is the code. -/
def PhysicalRule.codeIso (D : PhysicalRule Kin k x₀) :
    D.rangeFunctor.obj (codeObject k x₀) ≅ codeRange Φ Kin where
  hom := rangeHom _ (codeRange Φ Kin) Kin.code Kin.code_mem (by
    change Kin.code * Kin.code * (show Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ from
      D.proj (codeObject k x₀)) = Kin.code
    rw [D.proj_code, Kin.code_idem, Kin.code_idem])
  inv := rangeHom (codeRange Φ Kin) _ Kin.code Kin.code_mem (by
    change (show Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ from
      D.proj (codeObject k x₀)) * Kin.code * Kin.code = Kin.code
    rw [D.proj_code, Kin.code_idem, Kin.code_idem])
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change Kin.code * Kin.code = (show Matrix (Word.Index F₁.dim pair) (Word.Index F₁.dim pair) ℂ from
      D.proj (codeObject k x₀))
    rw [D.proj_code, Kin.code_idem]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact Kin.code_idem

/-- The range projection of each object is self-adjoint. -/
theorem PhysicalRule.proj_adjoint (D : PhysicalRule Kin k x₀)
    (A : CodeCategory k x₀) : (D.proj A)ᴴ = D.proj A :=
  congrArg Obj.read (D.rangeObj A).property

/-- For a self-adjoint `P`, the adjoint of `P * (P * P)` is `P * P * P`. -/
theorem tensor_read_eq {α : Type} [Fintype α] (P : Matrix α α ℂ) (hP : Pᴴ = P) (a b : Matrix α α ℂ)
    (ha : a = P * (P * P)) (hb : b = P * P * P) : aᴴ = b := by
  rw [ha, hb, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, Matrix.mul_assoc]

/-- For an idempotent `c` absorbed by `m` on both sides, `c * (m * ((c ⊗ₖ c) * (c ⊗ₖ c) * (c ⊗ₖ
    c)))` equals `m * (c ⊗ₖ c)`. -/
theorem real_mul_eq {α : Type} [Fintype α] [DecidableEq α] (c : Matrix α α ℂ) (m : Matrix α (α × α) ℂ)
    (P : Matrix (α × α) (α × α) ℂ) (M : Matrix α (α × α) ℂ) (hP : P = c ⊗ₖ c) (hM : M = m)
    (hc : c * c = c) (hcm : c * m = m) (hmP : m * (c ⊗ₖ c) = m) (a b : Matrix α (α × α) ℂ)
    (ha : a = c * (M * (P * P * P))) (hb : b = m * (c ⊗ₖ c)) : a = b := by
  have idem : (c ⊗ₖ c) * (c ⊗ₖ c) = c ⊗ₖ c := by rw [← Matrix.mul_kronecker_mul, hc]
  rw [ha, hb, hP, hM, idem, idem, hmP, hcm]

/-- If `c` fixes `u` and `E₁ * E₂ * E₃ = 1`, then `c * (u * (E₁ * E₂ * E₃)) = u`; this reads a unit
    restricted to a range. -/
theorem real_unit_eq {α : Type} [Fintype α] (c : Matrix α α ℂ) (u : Matrix α Unit ℂ) (U : Matrix α Unit ℂ)
    (hU : U = u) (hcu : c * u = u) (E₁ E₂ E₃ : Matrix Unit Unit ℂ) (hE : E₁ * E₂ * E₃ = 1)
    (a b : Matrix α Unit ℂ) (ha : a = c * (U * (E₁ * E₂ * E₃))) (hb : b = u) : a = b := by
  rw [ha, hb, hE, Matrix.mul_one, hU, hcu]

/-- If `c` fixes `u` and `E₁ * E₂ * E₃ = 1`, then `c * (u * (E₁ * E₂ * E₃)) = u`; this reads a
    point restricted to a range. -/
theorem real_point_eq {α : Type} [Fintype α] (c : Matrix α α ℂ) (u : Matrix α Unit ℂ) (U : Matrix α Unit ℂ)
    (hU : U = u) (hcu : c * u = u) (E₁ E₂ E₃ : Matrix Unit Unit ℂ) (hE : E₁ * E₂ * E₃ = 1)
    (a b : Matrix α Unit ℂ) (ha : a = c * (U * (E₁ * E₂ * E₃))) (hb : b = u) : a = b :=
  real_unit_eq c u U hU hcu E₁ E₂ E₃ hE a b ha hb

/-- `1 * 1 * 1 = 1` for scalars. -/
theorem unit_one_triple : (1 : Matrix Unit Unit ℂ) * 1 * 1 = 1 := by
  simp

/-- For scalars, the adjoint of `1 * 1 * 1` is `1 * (1 * 1)`. -/
theorem unit_read_eq (a b : Matrix Unit Unit ℂ) (ha : a = (1 : Matrix Unit Unit ℂ) * 1 * 1)
    (hb : b = (1 : Matrix Unit Unit ℂ) * ((1 : Matrix Unit Unit ℂ) * 1)) : aᴴ = b := by
  rw [ha, hb]
  simp

/-- **The physical realization of the literal code category**. -/
def PhysicalRule.realization (D : PhysicalRule Kin k x₀) :
    CodeRealization Φ Kin k x₀ where
  J := D.centralFunctor
  J_braided := D.centralBraided
  passage_forward A Z := rfl
  passage_reverse A Z := ((Iso.hom_comp_eq_id _).mp (D.obj_transparent A Z)).symm
  preserves {A A'} f := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    change (D.physHom f)ᴴ = D.phys (litRead f.hom.f)ᴴ (((ordinary k (CodeGen k) (codeGenRead x₀))).adjoint_mem (litRead_mem _))
    exact (D.phys_adjoint (litRead_mem _)).symm
  unitUnitary := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    simp only [centralImage, Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, Center.forget_ε,
      Center.forget_η, Center.forget_map,
      Center.ofBraided_ε_f, Center.ofBraided_η_f, Center.comp_f, Center.ofBraided_map_f]
    exact unit_read_eq _ _ rfl rfl
  tensorUnitary A A' := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    simp only [centralImage, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Center.forget_μ,
      Center.forget_δ, Center.forget_map, Center.ofBraided_μ_f, Center.ofBraided_δ_f, Center.comp_f,
      Center.ofBraided_map_f]
    exact tensor_read_eq (D.proj A ⊗ₖ D.proj A')
      (by rw [Matrix.conjTranspose_kronecker, D.proj_adjoint, D.proj_adjoint]) _ _ rfl rfl
  codeIso := D.codeIso
  codeIso_unitary := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    exact Kin.code_adjoint
  mul_real := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    simp only [centralImage, Functor.LaxMonoidal.comp_μ, Center.forget_μ, Center.forget_map,
      Center.ofBraided_μ_f, Center.comp_f, Center.ofBraided_map_f, Functor.comp_map]
    have hmP : Kin.mul * (Kin.code ⊗ₖ Kin.code) = Kin.mul := by
      conv_lhs => rw [← output Kin]
      exact Kin.mul_support
    exact real_mul_eq Kin.code Kin.mul (D.proj (codeObject k x₀) ⊗ₖ D.proj (codeObject k x₀))
      (D.physHom (codeMul k x₀)) (congrArg (fun c => c ⊗ₖ c) D.proj_code) (D.phys_mul _) Kin.code_idem
      (output Kin) hmP _ _ rfl rfl
  unit_real := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    simp only [centralImage, Functor.LaxMonoidal.comp_ε, Center.forget_ε, Center.forget_map,
      Center.ofBraided_ε_f, Center.comp_f, Center.ofBraided_map_f, Functor.comp_map]
    refine real_unit_eq Kin.code Kin.unit (D.physHom (codeUnit k x₀)) (D.phys_unit _) Kin.unit_support _ _ _ ?_ _ _ rfl rfl
    exact unit_one_triple
  point_real := by
    apply ObjectProperty.hom_ext
    apply Karoubi.hom_ext
    apply Obj.read_injective
    simp only [centralImage, Functor.LaxMonoidal.comp_ε, Center.forget_ε, Center.forget_map,
      Center.ofBraided_ε_f, Center.comp_f, Center.ofBraided_map_f, Functor.comp_map]
    refine real_point_eq Kin.code Kin.point (D.physHom (codePoint k x₀)) (D.phys_point _) Kin.point_support _ _ _ ?_ _ _ rfl rfl
    exact unit_one_triple

end CodeOpeningCoordinates

end SymPlGH.Evaluation.Frames
