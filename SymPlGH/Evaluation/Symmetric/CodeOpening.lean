module

public import SymPlGH.Evaluation.Structural.CodeOpeningInput
public import SymPlGH.Evaluation.Symmetric.Ranges
public import SymPlGH.Literature.CompactOpeningStructuralCoendCompletion
public import SymPlGH.Literature.CompactOpeningTrivialSector
public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Literature.CompactOpeningBounded

/-!
# The first opening: by the code

See Theorem 17.5 and Lemma 17.6.

On the ranges of a typed family (`TypedFamily.Ranges`), the code `K = (V V, P_K)` of a `CodeOpeningInput` is one of its objects (`codeRange`).

The literal code category `CodeCategory n x₀` is the ordinary reading of the code generators
(coordinate product, unit, named point) on `n` points. `CodeRealization` is its physical
realization: a braided central functor into the ranges, unitary for the daggers, with literal
passage, carrying the code letter to `K`.

`CodeOpeningData` records the even symmetric code category of Lemma 17.6 with its central functor
into the ranges and its coordinate fibre, the functions on the points of the code. The first
opened category is the algebraic coend `Opened (centralImage J) fib`; it is braided by the
braiding of the ranges since the code passes literally in both directions. The opened points
`p_a` are the basis vectors of the fibre of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false


namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} (Φ : TypedFamily F₁)

/-- **The code** `K = (V V, P_K)` as a range. -/
def codeRange (Kin : Structural.CodeOpeningInput Φ.passage) : Φ.Ranges :=
  ⟨⟨⟨Structural.pair⟩, ⟨Kin.code, Kin.code_mem⟩,
    Obj.read_injective Kin.code_idem⟩, Obj.read_injective Kin.code_adjoint⟩

/-- The literal generators of a pointed code on `n` points (Lemma 17.6, Section 13): the coordinate
product, the unit (the sum of all points) and the named point, on the letter `true`. -/
inductive CodeGen (n : ℕ) : Word Bool → Word Bool → Type
  | mul : CodeGen n (.tensor (.letter true) (.letter true)) (.letter true)
  | unit : CodeGen n .empty (.letter true)
  | point : CodeGen n .empty (.letter true)

/-- The literal matrices of the code generators, with the named point `x₀`. -/
def codeGenRead {n : ℕ} (x₀ : Fin n) :
    ∀ {X Y : Word Bool}, CodeGen n X Y → Mat (fun _ => n) X Y
  | _, _, .mul => Matrix.of fun i (p : Fin n × Fin n) => if p.1 = i ∧ p.2 = i then 1 else 0
  | _, _, .unit => Matrix.of fun _ _ => 1
  | _, _, .point => Matrix.of fun i _ => if i = x₀ then 1 else 0

/-- **The literal code category** of a pointed code on `n` points: the ranges of the ordinary
reading of the code generators (with cups, caps and flips). -/
abbrev CodeCategory (n : ℕ) (x₀ : Fin n) : Type := Comp n (CodeGen n) (codeGenRead x₀)

/-- The code letter as an object of the literal code category. -/
def codeObject (n : ℕ) (x₀ : Fin n) : CodeCategory n x₀ :=
  ⟨(toKaroubi _).obj ⟨.letter true⟩, (Obj.complexDagger _).adjoint_id _⟩

/-- The coordinate product of the code letter. -/
def codeMul (n : ℕ) (x₀ : Fin n) : codeObject n x₀ ⊗ codeObject n x₀ ⟶ codeObject n x₀ :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.tensor (.letter true) (.letter true)⟩) (Y := ⟨.letter true⟩) _
      ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.given CodeGen.mul))), by
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _ = _
      rw [tensorHom_id, id_whiskerRight]
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The unit of the code letter: the sum of all points. -/
def codeUnit (n : ℕ) (x₀ : Fin n) : 𝟙_ (CodeCategory n x₀) ⟶ codeObject n x₀ :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨.letter true⟩) _
      ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.given CodeGen.unit))), by
      change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The named point of the code letter. -/
def codePoint (n : ℕ) (x₀ : Fin n) : 𝟙_ (CodeCategory n x₀) ⟶ codeObject n x₀ :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨.letter true⟩) _
      ((ordinary n (CodeGen n) (codeGenRead x₀)).read_mem (.gen (Std.given CodeGen.point))), by
      change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
      exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The product `μ_K` of the code as a map of ranges. -/
def mulRange (Kin : Structural.CodeOpeningInput Φ.passage) :
    codeRange Φ Kin ⊗ codeRange Φ Kin ⟶ codeRange Φ Kin :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.tensor Structural.pair Structural.pair⟩) (Y := ⟨Structural.pair⟩) _ Kin.mul_mem,
      Obj.read_injective Kin.mul_support⟩

/-- The unit `η_K` of the code as a map of ranges. -/
def unitRange (Kin : Structural.CodeOpeningInput Φ.passage) : 𝟙_ Φ.Ranges ⟶ codeRange Φ Kin :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨Structural.pair⟩) _ Kin.unit_mem, by
      change 𝟙 _ ≫ _ ≫ _ = _
      rw [Category.id_comp]
      exact Obj.read_injective Kin.unit_support⟩

/-- The vacuum `e₀` of the code as a map of ranges. -/
def pointRange (Kin : Structural.CodeOpeningInput Φ.passage) : 𝟙_ Φ.Ranges ⟶ codeRange Φ Kin :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.empty⟩) (Y := ⟨Structural.pair⟩) _ Kin.point_mem, by
      change 𝟙 _ ≫ _ ≫ _ = _
      rw [Category.id_comp]
      exact Obj.read_injective Kin.point_support⟩

/-- The reader `ρ : K V → V` as a map of ranges Lemma 17.6. -/
def readerRange (Kin : Structural.CodeOpeningInput Φ.passage) :
    codeRange Φ Kin ⊗ Φ.strandRange ⟶ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨.tensor Structural.pair Structural.strand⟩) (Y := ⟨Structural.strand⟩)
      Kin.reader Kin.reader_mem, by
      change ((⟨Kin.code, Kin.code_mem⟩ : (⟨Structural.pair⟩ : Obj F₁) ⟶ ⟨Structural.pair⟩) ⊗ₘ
        𝟙 (⟨Structural.strand⟩ : Obj F₁)) ≫ _ ≫ 𝟙 _ = _
      erw [Category.comp_id]
      apply Obj.read_injective
      erw [Obj.read_comp, Obj.read_tensorHom, Obj.read_id, Obj.read_ofMem]
      exact Kin.reader_support⟩

/-- **The physical realization of the literal code category** (for Theorem 13.16): a braided
central functor into the ranges whose half-braiding is the braiding in both directions, unitary
for the daggers, carrying the code letter to the code `K` by a unitary. -/
structure CodeRealization (Kin : Structural.CodeOpeningInput Φ.passage) (n : ℕ) (x₀ : Fin n) where
  J : CodeCategory n x₀ ⥤ Center Φ.Ranges
  [J_braided : J.Braided]
  passage_forward : ∀ (A : CodeCategory n x₀) (Z : Φ.Ranges),
    (centralPassage J A Z).hom = (β_ ((centralImage J).obj A) Z).hom
  passage_reverse : ∀ (A : CodeCategory n x₀) (Z : Φ.Ranges),
    (centralPassage J A Z).inv = (β_ Z ((centralImage J).obj A)).hom
  preserves : ∀ {A B : CodeCategory n x₀} (f : A ⟶ B),
    Φ.rangeDagger.adjoint ((centralImage J).map f) = (centralImage J).map (compDagger.adjoint f)
  unitUnitary : Φ.rangeDagger.adjoint (Functor.LaxMonoidal.ε (centralImage J)) =
    Functor.OplaxMonoidal.η (centralImage J)
  tensorUnitary : ∀ A B : CodeCategory n x₀, Φ.rangeDagger.adjoint
    (Functor.OplaxMonoidal.δ (centralImage J) A B) = Functor.LaxMonoidal.μ (centralImage J) A B
  codeIso : (centralImage J).obj (codeObject n x₀) ≅ codeRange Φ Kin
  codeIso_unitary : Φ.rangeDagger.adjoint codeIso.hom = codeIso.inv
  /-- The literal product, unit and named point realize the code's product, unit and vacuum. -/
  mul_real : (Functor.LaxMonoidal.μ (centralImage J) (codeObject n x₀) (codeObject n x₀) ≫
      (centralImage J).map (codeMul n x₀)) ≫ codeIso.hom = (codeIso.hom ⊗ₘ codeIso.hom) ≫ mulRange Φ Kin
  unit_real : (Functor.LaxMonoidal.ε (centralImage J) ≫ (centralImage J).map (codeUnit n x₀)) ≫
      codeIso.hom = unitRange Φ Kin
  point_real : (Functor.LaxMonoidal.ε (centralImage J) ≫ (centralImage J).map (codePoint n x₀)) ≫
      codeIso.hom = pointRange Φ Kin

attribute [instance] CodeRealization.J_braided

/-- **The code category and its fibre** (Lemma 17.6, Theorem 17.5; Section 13 for a pointed code): the even
symmetric category of the code, a braided central functor into the ranges whose half-braiding is
the braiding in both directions, its coordinate fibre with a sector decomposition containing the
unit, the code sector realizing `K`, the points of the code as a basis of its fibre with the
coordinate product and unit, and the reader of the strand. -/
structure CodeOpeningData (Kin : Structural.CodeOpeningInput Φ.passage) where
  S : Type
  [cat : Category.{0} S]
  [monoidal : MonoidalCategory S]
  [braided : BraidedCategory S]
  [preadditive : Preadditive S]
  [linear : Linear ℂ S]
  J : S ⥤ Center Φ.Ranges
  [J_braided : J.Braided]
  fib : S ⥤ ModuleCat.{0} ℂ
  [fib_braided : fib.Braided]
  passage_forward : ∀ (A : S) (Z : Φ.Ranges),
    (centralPassage J A Z).hom = (β_ ((centralImage J).obj A) Z).hom
  passage_reverse : ∀ (A : S) (Z : Φ.Ranges),
    (centralPassage J A Z).inv = (β_ Z ((centralImage J).obj A)).hom
  /-- The dagger and the right duals of the code category, with the conjugate fibre and unitary
  comparisons of the central functor (the coend dagger of the opening). -/
  [rigid : RightRigidCategory S]
  daggerS : MonoidalDagger S
  daggerFibre : DaggerFibre daggerS Φ.rangeDagger (centralImage J) fib
  /-- The evaluation of a conjugated vector is nonnegative. -/
  fibrePositive : ∀ (A : S) (x : fib.obj A), ∃ r : ℝ, 0 ≤ r ∧
    fibreCap (F := fib) (ε_ A (Aᘁ)) (daggerFibre.vectors.conjugate A x) x = (r : ℂ)
  Sector : Type
  sector : Sector → S
  decomposition : SectorDecomposition sector
  unitSector : Sector
  unitSector_iso : sector unitSector ≅ 𝟙_ S
  code : S
  codeIso : (centralImage J).obj code ≅ codeRange Φ Kin
  /-- The code iso is unitary. -/
  codeIso_unitary : Φ.rangeDagger.adjoint codeIso.hom = codeIso.inv
  Point : Type
  [pointFintype : Fintype Point]
  [pointDecEq : DecidableEq Point]
  point : Module.Basis Point ℂ (fib.obj code)
  /-- The points are orthonormal for the evaluation of conjugated vectors. -/
  point_cap : ∀ a b, fibreCap (F := fib) (ε_ code (codeᘁ)) (daggerFibre.vectors.conjugate code (point a))
    (point b) = if a = b then 1 else 0
  /-- The unit vector of the fibre has evaluation one against its conjugate. -/
  unit_cap : fibreCap (F := fib) (@ExactPairing.evaluation S _ _ (𝟙_ S) _ (RightRigidCategory.rightDual (𝟙_ S)).exact)
    (daggerFibre.vectors.conjugate (𝟙_ S) ((Functor.LaxMonoidal.ε fib).hom 1))
    ((Functor.LaxMonoidal.ε fib).hom 1) = 1
  mul : code ⊗ code ⟶ code
  mul_point : ∀ a b, (Functor.LaxMonoidal.μ fib code code ≫ fib.map mul).hom
      (TensorProduct.tmul ℂ (point a) (point b)) = if a = b then point a else 0
  unit : 𝟙_ S ⟶ code
  unit_point : (Functor.LaxMonoidal.ε fib ≫ fib.map unit).hom 1 = ∑ a, point a
  /-- The named point of the code sector and its fibre image, the vacuum label. -/
  vac : Point
  pointMap : 𝟙_ S ⟶ code
  pointMap_point : (Functor.LaxMonoidal.ε fib ≫ fib.map pointMap).hom 1 = point vac
  /-- The code sector realizes the code's product, unit and vacuum (Lemma 17.6, Theorem 17.5). -/
  mul_real : (Functor.LaxMonoidal.μ (centralImage J) code code ≫ (centralImage J).map mul) ≫
      codeIso.hom = (codeIso.hom ⊗ₘ codeIso.hom) ≫ mulRange Φ Kin
  unit_real : (Functor.LaxMonoidal.ε (centralImage J) ≫ (centralImage J).map unit) ≫ codeIso.hom =
    unitRange Φ Kin
  point_real : (Functor.LaxMonoidal.ε (centralImage J) ≫ (centralImage J).map pointMap) ≫
      codeIso.hom = pointRange Φ Kin
  reader : (centralImage J).obj code ⊗ Φ.strandRange ⟶ Φ.strandRange
  /-- The reader is the code's reader `ρ` through the code iso. -/
  reader_real : reader = (codeIso.hom ▷ Φ.strandRange) ≫ readerRange Φ Kin

attribute [instance] CodeOpeningData.cat CodeOpeningData.monoidal CodeOpeningData.braided
  CodeOpeningData.preadditive CodeOpeningData.linear CodeOpeningData.rigid CodeOpeningData.J_braided
  CodeOpeningData.fib_braided CodeOpeningData.pointFintype CodeOpeningData.pointDecEq

namespace CodeOpeningData

variable {Φ} {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

/-- The first opened category (Theorem 13.16, `Cat_R^G`). -/
abbrev Opened₁ : Type := Opened (centralImage K.J) K.fib

/-- The monoidal structure of the first opening. -/
@[instance_reducible]
def openedMonoidal : MonoidalCategory K.Opened₁ := monoidalOpened K.J K.fib

/-- The braiding of the first opening. -/
@[instance_reducible]
def openedBraided : @BraidedCategory K.Opened₁ _ K.openedMonoidal :=
  braidedOpened K.J K.fib K.passage_forward K.passage_reverse

/-- The half-braidings of the code sectors are unitary. -/
theorem passage_unitary (A : K.S) (Z : Φ.Ranges) :
    Φ.rangeDagger.adjoint (centralPassage K.J A Z).hom = (centralPassage K.J A Z).inv := by
  have e : centralPassage K.J A Z = β_ ((centralImage K.J).obj A) Z := Iso.ext (K.passage_forward A Z)
  rw [e]
  exact Φ.range_braiding_unitary _ _

/-- The coend dagger of the first opening. -/
def openedDagger : @MonoidalDagger K.Opened₁ _ K.openedMonoidal _ _ :=
  daggerMonoidalOpened K.daggerFibre K.passage_unitary

/-- The opened point `p_a : 1 → K` Theorem 13.16. -/
def openedPoint (a : K.Point) :
    CompactOpening.Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) ((centralImage K.J).obj K.code) :=
  of K.code (ρ_ _).hom (K.point a)

/-- The strand in the first opening. -/
abbrev openedStrand : K.Opened₁ := Φ.strandRange

/-- The opened projector `P̂_a = √d ρ (p_a ⊗ 1)` of the strand Theorem 13.16, for the rank `d`. -/
def openedProjector (d : ℕ) (a : K.Point) : K.openedStrand ⟶ K.openedStrand :=
  letI := K.openedMonoidal
  ((Real.sqrt d : ℝ) : ℂ) • ((λ_ K.openedStrand).inv ≫
    ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ▷
      K.openedStrand) ≫ (inclusion (centralImage K.J) K.fib).map K.reader)

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
