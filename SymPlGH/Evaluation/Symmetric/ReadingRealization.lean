module

public import SymPlGH.Evaluation.Symmetric.ReadingComp
public import SymPlGH.Evaluation.Odd.TypedRealization
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi

/-!
# A reading through a typed realization

Lemma 17.16 and Section 17: the
letters of the palette are ranges of words of the class library, and each generator is a multiple
of a compression of a diagram there. Accordingly, a typed realization `T` of an alphabet `A` in an
alphabet `B` (charts `ι_a` with `ι_a* ι_a = 1`, ranges `ι_a ι_a*` generated, generators compressions)
turns a reading of `B` in a dagger category `Q` into a reading of `A` in the self-adjoint projection
completion of `Q` (`GeneratedReading.ofRealization`). A word `X` of `A` goes to the range of the read
projection `p_X = G(ι_X ι_X*)` on the reading of its realized word, and a generated map `f` to the read
compression `G(ι_Y f ι_X*)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd (TypedRealization)
open scoped Matrix Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable (d : MonoidalDagger Q)

/-- The property `projectionProperty d.toComplexDagger` contains the unit and is closed under the
    tensor product. -/
instance readingRangeMonoidal : (projectionProperty d.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal d

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Evaluation.Odd.TypedRealization

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {L M : Type} {A : Alphabet L} {B : Alphabet M} (T : TypedRealization A B)

/-- The projection of a realized word onto the range of its chart. -/
abbrev rangeProj (X : Word L) : Word.Mat B.dim (T.realize X) (T.realize X) := T.chart X * (T.chart X)ᴴ

/-- The range projections lie in the span. -/
theorem rangeProj_mem (X : Word L) : T.rangeProj X ∈ B.homSpan (T.realize X) (T.realize X) := by
  obtain ⟨F, c, h⟩ := T.chart_range X
  rw [rangeProj, h]
  exact Submodule.smul_mem _ c (B.read_mem F)

/-- The compression of a matrix by the charts. -/
abbrev chartExpand {X Y : Word L} (f : Word.Mat A.dim X Y) : Word.Mat B.dim (T.realize X) (T.realize Y) :=
  T.chart Y * f * (T.chart X)ᴴ

/-- **The chart compressions of generated maps are generated**: the property of a realization used
by the reading through it. -/
def ExpandsGenerated : Prop :=
  ∀ {X Y : Word L} {f : Word.Mat A.dim X Y}, f ∈ A.homSpan X Y →
    T.chartExpand f ∈ B.homSpan (T.realize X) (T.realize Y)

/-- A structural reindexing natural for the charts compresses to a generated map. -/
theorem chartExpand_natural_mem {X Y : Word L} {KA : Word.Mat A.dim X Y} {KB : Word.Mat B.dim (T.realize X) (T.realize Y)}
    (hKB : KB ∈ B.homSpan (T.realize X) (T.realize Y)) (nat : KB * T.chart X = T.chart Y * KA) :
    T.chartExpand KA ∈ B.homSpan (T.realize X) (T.realize Y) := by
  rw [chartExpand, ← nat, Matrix.mul_assoc]
  exact B.comp_mem (T.rangeProj_mem X) hKB

/-- **The chart compression of every diagram is generated** once that of every generator is. -/
theorem chartExpand_diagram_mem
    (hgen : ∀ {X Y : Word L} (g : A.Gen X Y), T.chartExpand (A.read g) ∈ B.homSpan (T.realize X) (T.realize Y)) :
    ∀ {X Y : Word L} (D : Diagram A.Gen X Y), T.chartExpand (A.read' D) ∈ B.homSpan (T.realize X) (T.realize Y)
  | _, _, .gen g => hgen g
  | _, _, .id X => by
    change T.chart X * 1 * (T.chart X)ᴴ ∈ _
    rw [Matrix.mul_one]
    exact T.rangeProj_mem X
  | _, _, .assoc X Y Z => T.chartExpand_natural_mem (B.read_mem (.assoc _ _ _))
      (ofEquiv_assoc_kronecker (T.chart X) (T.chart Y) (T.chart Z))
  | _, _, .unitL X => T.chartExpand_natural_mem (B.read_mem (.unitL _)) (ofEquiv_uniqueProd_kronecker (T.chart X))
  | _, _, .unitR X => T.chartExpand_natural_mem (B.read_mem (.unitR _)) (ofEquiv_prodUnique_kronecker (T.chart X))
  | _, _, .comp (X := X) (Y := Y) (Z := Z) g h => by
    have e : T.chartExpand (A.read' (.comp g h)) = T.chartExpand (A.read' h) * T.chartExpand (A.read' g) := by
      change T.chart Z * (A.read' h * A.read' g) * (T.chart X)ᴴ =
        T.chart Z * A.read' h * (T.chart Y)ᴴ * (T.chart Y * A.read' g * (T.chart X)ᴴ)
      have hY := T.chart_isometry Y
      calc T.chart Z * (A.read' h * A.read' g) * (T.chart X)ᴴ
          = T.chart Z * A.read' h * ((T.chart Y)ᴴ * T.chart Y) * A.read' g * (T.chart X)ᴴ := by
            rw [hY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [e]
    exact B.comp_mem (chartExpand_diagram_mem hgen g) (chartExpand_diagram_mem hgen h)
  | _, _, .tensor (X := X) (Y := Y) (Z := Z) (W := W) g h => by
    have e : T.chartExpand (A.read' (.tensor g h)) = T.chartExpand (A.read' g) ⊗ₖ T.chartExpand (A.read' h) := by
      change (T.chart Y ⊗ₖ T.chart W) * (A.read' g ⊗ₖ A.read' h) * (T.chart X ⊗ₖ T.chart Z)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rw [e]
    exact B.tensor_mem (chartExpand_diagram_mem hgen g) (chartExpand_diagram_mem hgen h)
  | _, _, .adjoint (X := X) (Y := Y) g => by
    have e : T.chartExpand (A.read' (.adjoint g)) = (T.chartExpand (A.read' g))ᴴ := by
      change T.chart X * (A.read' g)ᴴ * (T.chart Y)ᴴ = _
      simp only [chartExpand, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e]
    exact B.adjoint_mem (chartExpand_diagram_mem hgen g)

/-- **A realization expands generated maps to generated maps** once it does so on generators. -/
theorem expandsGenerated_of_gen
    (hgen : ∀ {X Y : Word L} (g : A.Gen X Y), T.chartExpand (A.read g) ∈ B.homSpan (T.realize X) (T.realize Y)) :
    T.ExpandsGenerated := by
  intro X Y f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨D, rfl⟩ := hg
    exact T.chartExpand_diagram_mem hgen D
  | zero => simp [chartExpand]
  | add f g _ _ hf hg =>
    rw [chartExpand, Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    rw [chartExpand, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c hf

/-- The range projection absorbs the chart expansion on the left. -/
theorem rangeProj_mul_chartExpand {X Y : Word L} (f : Word.Mat A.dim X Y) :
    T.rangeProj Y * T.chartExpand f = T.chartExpand f := by
  simp only [rangeProj, chartExpand, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.chart Y)ᴴ (T.chart Y), T.chart_isometry, Matrix.one_mul]

/-- The range projection absorbs the chart expansion on the right. -/
theorem chartExpand_mul_rangeProj {X Y : Word L} (f : Word.Mat A.dim X Y) :
    T.chartExpand f * T.rangeProj X = T.chartExpand f := by
  simp only [rangeProj, chartExpand, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.chart X)ᴴ (T.chart X), T.chart_isometry, Matrix.one_mul]

/-- The chart expansion preserves products of matrices. -/
theorem chartExpand_mul {X Y Z : Word L} (f : Word.Mat A.dim X Y) (g : Word.Mat A.dim Y Z) :
    T.chartExpand (g * f) = T.chartExpand g * T.chartExpand f := by
  simp only [chartExpand, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.chart Y)ᴴ (T.chart Y), T.chart_isometry, Matrix.one_mul]

/-- The chart expansion of the identity is the range projection. -/
theorem chartExpand_one (X : Word L) : T.chartExpand (1 : Word.Mat A.dim X X) = T.rangeProj X := by
  simp only [chartExpand, rangeProj, Matrix.mul_one]

/-- The range projections are idempotent. -/
theorem rangeProj_idem (X : Word L) : T.rangeProj X * T.rangeProj X = T.rangeProj X := by
  rw [← chartExpand_one, ← chartExpand_mul, Matrix.mul_one]

/-- The range projections are self-adjoint. -/
theorem rangeProj_adjoint (X : Word L) : (T.rangeProj X)ᴴ = T.rangeProj X := by
  simp only [rangeProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The chart expansion commutes with conjugate transposes. -/
theorem chartExpand_adjoint {X Y : Word L} (f : Word.Mat A.dim X Y) :
    T.chartExpand fᴴ = (T.chartExpand f)ᴴ := by
  simp only [chartExpand, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The chart expansion preserves Kronecker products. -/
theorem chartExpand_tensor {X Y Z W : Word L} (f : Word.Mat A.dim X Y) (g : Word.Mat A.dim Z W) :
    T.chartExpand (L := L) (X := .tensor X Z) (Y := .tensor Y W) (f ⊗ₖ g) =
      T.chartExpand f ⊗ₖ T.chartExpand g := by
  change (T.chart Y ⊗ₖ T.chart W) * (f ⊗ₖ g) * (T.chart X ⊗ₖ T.chart Z)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- The range projection of a tensor word is the Kronecker product of the range projections. -/
theorem rangeProj_tensor (X Y : Word L) :
    T.rangeProj (.tensor X Y) = T.rangeProj X ⊗ₖ T.rangeProj Y := by
  rw [← chartExpand_one, ← chartExpand_one, ← chartExpand_one, ← chartExpand_tensor]
  congr 1
  exact Matrix.one_kronecker_one.symm

/-- Compressing the chart expansion by the charts recovers the original matrix. -/
theorem chartExpand_compress {X Y : Word L} (f : Word.Mat A.dim X Y) :
    (T.chart Y)ᴴ * T.chartExpand f * T.chart X = f := by
  simp only [chartExpand, Matrix.mul_assoc]
  rw [T.chart_isometry, Matrix.mul_one, ← Matrix.mul_assoc, T.chart_isometry, Matrix.one_mul]

/-- The chart expansion carries the associator of words to the associator of ranges. -/
theorem chartExpand_assoc (X Y Z : Word L) :
    T.chartExpand (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (ofEquiv (Equiv.prodAssoc (Word.Index A.dim X) (Word.Index A.dim Y) (Word.Index A.dim Z))) =
      (ofEquiv (Equiv.prodAssoc (Word.Index B.dim (T.realize X)) (Word.Index B.dim (T.realize Y))
        (Word.Index B.dim (T.realize Z))) :
          Word.Mat B.dim (T.realize (.tensor (.tensor X Y) Z)) (T.realize (.tensor X (.tensor Y Z)))) *
        T.rangeProj (.tensor (.tensor X Y) Z) := by
  have h : T.chart (.tensor X (.tensor Y Z)) *
      (ofEquiv (Equiv.prodAssoc (Word.Index A.dim X) (Word.Index A.dim Y) (Word.Index A.dim Z)) :
        Word.Mat A.dim (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))) =
      (ofEquiv (Equiv.prodAssoc (Word.Index B.dim (T.realize X)) (Word.Index B.dim (T.realize Y))
        (Word.Index B.dim (T.realize Z))) :
          Word.Mat B.dim (T.realize (.tensor (.tensor X Y) Z)) (T.realize (.tensor X (.tensor Y Z)))) *
        T.chart (.tensor (.tensor X Y) Z) :=
    (TypedRealization.ofEquiv_assoc_kronecker (T.chart X) (T.chart Y) (T.chart Z)).symm
  simp only [chartExpand, rangeProj]
  rw [h, Matrix.mul_assoc]

/-- The chart expansion carries the left unitor of words to the left unitor of ranges. -/
theorem chartExpand_unitL (X : Word L) :
    T.chartExpand (X := .tensor .empty X) (Y := X) (ofEquiv (Equiv.uniqueProd (Word.Index A.dim X) Unit)) =
      (ofEquiv (Equiv.uniqueProd (Word.Index B.dim (T.realize X)) Unit) :
          Word.Mat B.dim (T.realize (.tensor .empty X)) (T.realize X)) * T.rangeProj (.tensor .empty X) := by
  have h : T.chart X * (ofEquiv (Equiv.uniqueProd (Word.Index A.dim X) Unit) :
        Word.Mat A.dim (.tensor .empty X) X) =
      (ofEquiv (Equiv.uniqueProd (Word.Index B.dim (T.realize X)) Unit) :
          Word.Mat B.dim (T.realize (.tensor .empty X)) (T.realize X)) * T.chart (.tensor .empty X) :=
    (TypedRealization.ofEquiv_uniqueProd_kronecker (T.chart X)).symm
  simp only [chartExpand, rangeProj]
  rw [h, Matrix.mul_assoc]

/-- The chart expansion carries the right unitor of words to the right unitor of ranges. -/
theorem chartExpand_unitR (X : Word L) :
    T.chartExpand (X := .tensor X .empty) (Y := X) (ofEquiv (Equiv.prodUnique (Word.Index A.dim X) Unit)) =
      (ofEquiv (Equiv.prodUnique (Word.Index B.dim (T.realize X)) Unit) :
          Word.Mat B.dim (T.realize (.tensor X .empty)) (T.realize X)) * T.rangeProj (.tensor X .empty) := by
  have h : T.chart X * (ofEquiv (Equiv.prodUnique (Word.Index A.dim X) Unit) :
        Word.Mat A.dim (.tensor X .empty) X) =
      (ofEquiv (Equiv.prodUnique (Word.Index B.dim (T.realize X)) Unit) :
          Word.Mat B.dim (T.realize (.tensor X .empty)) (T.realize X)) * T.chart (.tensor X .empty) :=
    (TypedRealization.ofEquiv_prodUnique_kronecker (T.chart X)).symm
  simp only [chartExpand, rangeProj]
  rw [h, Matrix.mul_assoc]

/-- The chart expansion of a closed matrix is the matrix itself. -/
theorem chartExpand_empty (z : Word.Mat A.dim .empty .empty) : T.chartExpand z = z := by
  change (1 : Matrix Unit Unit ℂ) * z * (1 : Matrix Unit Unit ℂ)ᴴ = z
  simp

end SymPlGH.Evaluation.Odd.TypedRealization

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd (TypedRealization)
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {L M : Type} {A : Alphabet L} {B : Alphabet M}
  (T : TypedRealization A B) (real : T.ExpandsGenerated) (R : GeneratedReading d B)

/-- The reading depends only on the underlying matrix. -/
theorem G_congr {X Y : Word M} {f g : B.homSpan X Y} (h : f.1 = g.1) : R.G f = R.G g :=
  congrArg R.G (Subtype.ext h)

/-- The read projection onto the range of the chart of a word. -/
abbrev readProj (X : Word L) : R.w (T.realize X) ⟶ R.w (T.realize X) :=
  R.G ⟨T.rangeProj X, T.rangeProj_mem X⟩

/-- The read compression of a generated map. -/
abbrev readExpand {X Y : Word L} (f : A.homSpan X Y) : R.w (T.realize X) ⟶ R.w (T.realize Y) :=
  R.G ⟨T.chartExpand f.1, real f.2⟩

/-- The read projections are idempotent. -/
theorem readProj_idem (X : Word L) : R.readProj T X ≫ R.readProj T X = R.readProj T X :=
  (R.G_comp _ _).symm.trans (R.G_congr (T.rangeProj_idem X))

/-- The read projections are self-adjoint. -/
theorem readProj_adjoint (X : Word L) : d.adjoint (R.readProj T X) = R.readProj T X :=
  (R.G_adjoint _).symm.trans (R.G_congr (T.rangeProj_adjoint X))

/-- The read projection is absorbed on the left of the expansion. -/
theorem readProj_expand {X Y : Word L} (f : A.homSpan X Y) :
    R.readProj T X ≫ R.readExpand T real f = R.readExpand T real f :=
  (R.G_comp _ _).symm.trans (R.G_congr (T.chartExpand_mul_rangeProj f.1))

/-- The read projection is absorbed on the right of the expansion. -/
theorem readExpand_proj {X Y : Word L} (f : A.homSpan X Y) :
    R.readExpand T real f ≫ R.readProj T Y = R.readExpand T real f :=
  (R.G_comp _ _).symm.trans (R.G_congr (T.rangeProj_mul_chartExpand f.1))

/-- The read projection of a tensor word is the tensor of the read projections. -/
theorem readProj_tensor (X Y : Word L) :
    R.readProj T (.tensor X Y) =
      (R.e (T.realize X) (T.realize Y)).hom ≫ (R.readProj T X ⊗ₘ R.readProj T Y) ≫
        (R.e (T.realize X) (T.realize Y)).inv :=
  (R.G_congr (T.rangeProj_tensor X Y)).trans (R.G_tensor _ _)

/-- **The range of a word**, an object of the self-adjoint projection completion. -/
def rangeObj (X : Word L) : DaggerKaroubi d.toComplexDagger :=
  ⟨⟨R.w (T.realize X), R.readProj T X, R.readProj_idem T X⟩, R.readProj_adjoint T X⟩

/-- **The read compression**, an arrow between ranges. -/
def rangeHom {X Y : Word L} (f : A.homSpan X Y) : R.rangeObj T X ⟶ R.rangeObj T Y :=
  ObjectProperty.homMk ⟨R.readExpand T real f, by
    change R.readProj T X ≫ R.readExpand T real f ≫ R.readProj T Y = _
    rw [R.readExpand_proj, R.readProj_expand]⟩


/-- The read projection of a tensor word, followed by the tensorator, is the tensorator followed by
    the tensor of the read projections. -/
theorem readProj_e (X Y : Word L) :
    R.readProj T (.tensor X Y) ≫ (R.e (T.realize X) (T.realize Y)).hom =
      (R.e (T.realize X) (T.realize Y)).hom ≫ (R.readProj T X ⊗ₘ R.readProj T Y) := by
  rw [R.readProj_tensor]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The inverse tensorator followed by the read projection of a tensor word is the tensor of the
    read projections followed by the inverse tensorator. -/
theorem e_inv_readProj (X Y : Word L) :
    (R.e (T.realize X) (T.realize Y)).inv ≫ R.readProj T (.tensor X Y) =
      (R.readProj T X ⊗ₘ R.readProj T Y) ≫ (R.e (T.realize X) (T.realize Y)).inv := by
  rw [R.readProj_tensor]
  erw [Iso.inv_hom_id_assoc]

/-- The read projection of the empty word is the identity. -/
theorem readProj_empty : R.readProj T .empty = 𝟙 _ := by
  refine (R.G_congr ?_).trans (R.G_one _)
  change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
  simp

/-- The tensor comparison of ranges. -/
def rangeE (X Y : Word L) : R.rangeObj T (.tensor X Y) ≅ R.rangeObj T X ⊗ R.rangeObj T Y :=
  (projectionProperty d.toComplexDagger).isoMk (cornerIso (R.e _ _) (R.readProj_e T X Y))

/-- The unit comparison of ranges. -/
def rangeE₀ : R.rangeObj T .empty ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger) :=
  (projectionProperty d.toComplexDagger).isoMk (cornerIso R.e₀ (by
    change R.readProj T .empty ≫ R.e₀.hom = R.e₀.hom ≫ 𝟙 _
    rw [R.readProj_empty]
    erw [Category.id_comp, Category.comp_id]))

omit [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] in
/-- Projections fixed by an arrow are absorbed when it is conjugated by isomorphisms. -/
theorem absorb_corner {a b c e : Q} (e₁ : a ⟶ b) (P : b ⟶ b) (F : b ⟶ c) (P' : c ⟶ c) (e₂ : c ⟶ e)
    (hP : P ≫ F = F) (hP' : F ≫ P' = F) : e₁ ≫ F ≫ e₂ = (e₁ ≫ P) ≫ F ≫ P' ≫ e₂ := by
  rw [Category.assoc, reassoc_of% hP, reassoc_of% hP']


/-- The left unitor is compatible with corners cut by projections on a unit factor. -/
theorem unitL_corner {a u x : Q} (e : a ≅ u ⊗ x) (e₀ : u ≅ 𝟙_ Q) (p : a ⟶ a) (pu : u ⟶ u) (px : x ⟶ x)
    (hpu : pu = 𝟙 u) (hpx : px ≫ px = px) (hp : p ≫ e.hom = e.hom ≫ (pu ⊗ₘ px)) :
    p ≫ (e.hom ≫ (e₀.hom ▷ x) ≫ (λ_ x).hom) =
      (p ≫ e.hom) ≫ ((pu ≫ e₀.hom) ⊗ₘ px) ≫ ((𝟙 (𝟙_ Q) ⊗ₘ px) ≫ (λ_ x).hom) := by
  subst hpu
  rw [← Category.assoc, hp]
  simp only [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, hpx]

/-- The right unitor is compatible with corners cut by projections on a unit factor. -/
theorem unitR_corner {a u x : Q} (e : a ≅ x ⊗ u) (e₀ : u ≅ 𝟙_ Q) (p : a ⟶ a) (pu : u ⟶ u) (px : x ⟶ x)
    (hpu : pu = 𝟙 u) (hpx : px ≫ px = px) (hp : p ≫ e.hom = e.hom ≫ (px ⊗ₘ pu)) :
    p ≫ (e.hom ≫ (x ◁ e₀.hom) ≫ (ρ_ x).hom) =
      (p ≫ e.hom) ≫ (px ⊗ₘ (pu ≫ e₀.hom)) ≫ ((px ⊗ₘ 𝟙 (𝟙_ Q)) ≫ (ρ_ x).hom) := by
  subst hpu
  rw [← Category.assoc, hp]
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id, hpx]

/-- The associator is compatible with corners cut by projections on three factors. -/
theorem assoc_corner {a₁ a₂ xy yz x y z : Q} (e₁ : a₁ ≅ xy ⊗ z) (e₂ : xy ≅ x ⊗ y) (e₃ : yz ≅ y ⊗ z)
    (e₄ : a₂ ≅ x ⊗ yz) (p₁ : a₁ ⟶ a₁) (pxy : xy ⟶ xy) (pyz : yz ⟶ yz) (px : x ⟶ x) (py : y ⟶ y)
    (pz : z ⟶ z) (h₁ : p₁ ≫ e₁.hom = e₁.hom ≫ (pxy ⊗ₘ pz)) (h₂ : pxy ≫ e₂.hom = e₂.hom ≫ (px ⊗ₘ py))
    (h₃ : (py ⊗ₘ pz) ≫ e₃.inv = e₃.inv ≫ pyz) (hp₁ : p₁ ≫ p₁ = p₁)
    (hx : px ≫ px = px) (hy : py ≫ py = py) (hz : pz ≫ pz = pz) :
    p₁ ≫ (e₁.hom ≫ (e₂.hom ▷ z) ≫ (α_ x y z).hom ≫ (x ◁ e₃.inv) ≫ e₄.inv) =
      (p₁ ≫ e₁.hom) ≫ ((pxy ≫ e₂.hom) ⊗ₘ pz) ≫ (((px ⊗ₘ py) ⊗ₘ pz) ≫ (α_ x y z).hom) ≫
        (px ⊗ₘ ((py ⊗ₘ pz) ≫ e₃.inv)) ≫ ((px ⊗ₘ pyz) ≫ e₄.inv) := by
  have hxyz : (px ⊗ₘ py) ≫ (px ⊗ₘ py) = px ⊗ₘ py := by rw [tensorHom_comp_tensorHom, hx, hy]
  have h₂' : pxy ≫ e₂.hom ≫ (px ⊗ₘ py) = pxy ≫ e₂.hom := by
    rw [← Category.assoc, h₂, Category.assoc, hxyz]
  have hq : (py ⊗ₘ pz) ≫ (py ⊗ₘ pz) = py ⊗ₘ pz := by rw [tensorHom_comp_tensorHom, hy, hz]
  have k1 : p₁ ≫ e₁.hom ≫ (e₂.hom ▷ z) = p₁ ≫ e₁.hom ≫ ((pxy ≫ e₂.hom) ⊗ₘ pz) := by
    calc p₁ ≫ e₁.hom ≫ (e₂.hom ▷ z) = p₁ ≫ p₁ ≫ e₁.hom ≫ (e₂.hom ▷ z) := by rw [reassoc_of% hp₁]
      _ = p₁ ≫ e₁.hom ≫ (pxy ⊗ₘ pz) ≫ (e₂.hom ▷ z) := by rw [reassoc_of% h₁]
      _ = _ := by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have k2 : ((pxy ≫ e₂.hom) ⊗ₘ pz) ≫ ((px ⊗ₘ py) ⊗ₘ pz) = (pxy ≫ e₂.hom) ⊗ₘ pz := by
    rw [tensorHom_comp_tensorHom, Category.assoc, h₂', hz]
  have k3 : ((pxy ≫ e₂.hom) ⊗ₘ pz) ≫ (α_ x y z).hom =
      ((pxy ≫ e₂.hom) ⊗ₘ pz) ≫ (α_ x y z).hom ≫ (px ⊗ₘ (py ⊗ₘ pz)) := by
    rw [← associator_naturality, reassoc_of% k2]
  have k4 : (px ⊗ₘ (py ⊗ₘ pz)) ≫ (x ◁ e₃.inv) = px ⊗ₘ ((py ⊗ₘ pz) ≫ e₃.inv) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have k5 : (px ⊗ₘ ((py ⊗ₘ pz) ≫ e₃.inv)) ≫ (px ⊗ₘ pyz) = px ⊗ₘ ((py ⊗ₘ pz) ≫ e₃.inv) := by
    rw [tensorHom_comp_tensorHom, hx, Category.assoc, ← h₃, ← Category.assoc, hq]
  simp only [Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k3, reassoc_of% k4, reassoc_of% k2, reassoc_of% k5]

/-- A scalar multiple of the identity of the unit, conjugated into a corner with trivial
    projection, is the same scalar multiple. -/
theorem closed_corner {u : Q} (e₀ : u ≅ 𝟙_ Q) (p : u ⟶ u) (hp : p = 𝟙 u) (c : ℂ) :
    e₀.hom ≫ (c • 𝟙 (𝟙_ Q)) ≫ e₀.inv = (p ≫ e₀.hom) ≫ (c • 𝟙 (𝟙_ Q)) ≫ (𝟙 (𝟙_ Q) ≫ e₀.inv) := by
  subst hp
  simp only [Category.id_comp]

/-- Arrows of the projection completion with equal underlying arrows are equal. -/
theorem underlying_ext {X Y : DaggerKaroubi d.toComplexDagger} {f g : X ⟶ Y}
    (h : DaggerKaroubi.underlying d.toComplexDagger f = DaggerKaroubi.underlying d.toComplexDagger g) :
    f = g :=
  DaggerKaroubi.underlying_injective _ h

/-- **A reading through a typed realization** (Lemma 17.16 and Section 17): a reading of `B` and a
typed realization of `A` in `B` give a reading of `A` in the self-adjoint projection completion,
each word on the range of its chart. -/
def ofRealization : GeneratedReading (DaggerKaroubi.monoidalDagger d) A where
  w := R.rangeObj T
  e := R.rangeE T
  e₀ := R.rangeE₀ T
  e_unitary X Y := underlying_ext ((d.adjoint_comp _ _).trans
    ((congrArg₂ (· ≫ ·) (R.e_unitary _ _) (R.readProj_adjoint T _)).trans (R.e_inv_readProj T X Y)))
  e₀_unitary := underlying_ext ((d.adjoint_comp _ _).trans
    ((congrArg₂ (· ≫ ·) R.e₀_unitary ((R.readProj_adjoint T _).trans (R.readProj_empty T))).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  G f := R.rangeHom T real f
  G_add f g := underlying_ext ((R.G_congr (by
      change T.chartExpand (f.1 + g.1) = T.chartExpand f.1 + T.chartExpand g.1
      simp only [TypedRealization.chartExpand, Matrix.mul_add, Matrix.add_mul])).trans (R.G_add _ _))
  G_smul r f := underlying_ext ((R.G_congr (by
      change T.chartExpand (r • f.1) = r • T.chartExpand f.1
      simp only [TypedRealization.chartExpand, Matrix.mul_smul, Matrix.smul_mul])).trans (R.G_smul _ _))
  G_one X := underlying_ext (R.G_congr (T.chartExpand_one X))
  G_comp f g := underlying_ext ((R.G_congr (T.chartExpand_mul f.1 g.1)).trans (R.G_comp _ _))
  G_adjoint f := underlying_ext ((R.G_congr (T.chartExpand_adjoint f.1)).trans (R.G_adjoint _))
  G_tensor {X X' Y Y'} f g := underlying_ext (by
    have h1 : R.readExpand T real (X := .tensor X Y) (Y := .tensor X' Y') ⟨f.1 ⊗ₖ g.1, A.tensor_mem f.2 g.2⟩ =
        (R.e (T.realize X) (T.realize Y)).hom ≫ (R.readExpand T real f ⊗ₘ R.readExpand T real g) ≫
          (R.e (T.realize X') (T.realize Y')).inv :=
      (R.G_congr (T.chartExpand_tensor f.1 g.1)).trans
        (R.G_tensor ⟨_, real f.2⟩ ⟨_, real g.2⟩)
    refine h1.trans ?_
    change _ = (R.readProj T (.tensor X Y) ≫ (R.e (T.realize X) (T.realize Y)).hom) ≫
      (R.readExpand T real f ⊗ₘ R.readExpand T real g) ≫
        ((R.readProj T X' ⊗ₘ R.readProj T Y') ≫ (R.e (T.realize X') (T.realize Y')).inv)
    rw [R.readProj_e]
    exact absorb_corner _ _ _ _ _
      (by rw [tensorHom_comp_tensorHom, R.readProj_expand, R.readProj_expand])
      (by rw [tensorHom_comp_tensorHom, R.readExpand_proj, R.readExpand_proj]))
  G_assoc X Y Z := underlying_ext (by
    refine ((R.G_congr (T.chartExpand_assoc X Y Z)).trans
      (R.G_comp ⟨_, T.rangeProj_mem _⟩ ⟨_, B.read_mem (.assoc _ _ _)⟩)).trans ?_
    refine (congrArg (R.readProj T (.tensor (.tensor X Y) Z) ≫ ·) (R.G_assoc _ _ _)).trans ?_
    exact assoc_corner (R.e _ _) (R.e _ _) (R.e _ _) (R.e _ _) (R.readProj T (.tensor (.tensor X Y) Z))
      (R.readProj T (.tensor X Y)) (R.readProj T (.tensor Y Z)) (R.readProj T X) (R.readProj T Y) (R.readProj T Z) (R.readProj_e T (.tensor X Y) Z)
      (R.readProj_e T X Y) (R.e_inv_readProj T Y Z).symm (R.readProj_idem T (.tensor (.tensor X Y) Z))
      (R.readProj_idem T X)
      (R.readProj_idem T Y) (R.readProj_idem T Z))
  G_unitL X := underlying_ext (by
    refine ((R.G_congr (T.chartExpand_unitL X)).trans
      (R.G_comp ⟨_, T.rangeProj_mem _⟩ ⟨_, B.read_mem (.unitL _)⟩)).trans ?_
    refine (congrArg (R.readProj T (.tensor .empty X) ≫ ·) (R.G_unitL _)).trans ?_
    exact unitL_corner (R.e _ _) R.e₀ (R.readProj T (.tensor .empty X)) (R.readProj T .empty) (R.readProj T X)
      (R.readProj_empty T) (R.readProj_idem T X) (R.readProj_e T .empty X))
  G_unitR X := underlying_ext (by
    refine ((R.G_congr (T.chartExpand_unitR X)).trans
      (R.G_comp ⟨_, T.rangeProj_mem _⟩ ⟨_, B.read_mem (.unitR _)⟩)).trans ?_
    refine (congrArg (R.readProj T (.tensor X .empty) ≫ ·) (R.G_unitR _)).trans ?_
    exact unitR_corner (R.e _ _) R.e₀ (R.readProj T (.tensor X .empty)) (R.readProj T .empty) (R.readProj T X)
      (R.readProj_empty T) (R.readProj_idem T X) (R.readProj_e T X .empty))
  G_closed z := underlying_ext (by
    refine ((R.G_congr (T.chartExpand_empty z.1)).trans
      (R.G_closed ⟨z.1, (T.chartExpand_empty z.1) ▸ real z.2⟩)).trans ?_
    exact closed_corner R.e₀ (R.readProj T .empty) (R.readProj_empty T) _)
  G_faithful f h := by
    have h0 : R.readExpand T real f = 0 := congrArg (DaggerKaroubi.underlying d.toComplexDagger) h
    have h1 := R.G_faithful _ h0
    apply Subtype.ext
    rw [← T.chartExpand_compress f.1]
    change (T.chart _)ᴴ * T.chartExpand f.1 * T.chart _ = 0
    rw [show T.chartExpand f.1 = 0 from congrArg Subtype.val h1]
    simp

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
