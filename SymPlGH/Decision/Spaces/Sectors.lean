module

public import SymPlGH.Decision.Spaces.Bases
public import SymPlGH.Decision.Spaces.Spectral
public import SymPlGH.Literature.NeutralReconstructionOrthogonalSectors
public import SymPlGH.Literature.CompactOpeningMatrixRowState

/-!
# Simple summands of the ranges

See Section 43 (sums and ranges) and Lemma 43.1 (the joint calculation: the
category generated with sums and ranges, cut down by minimal projections).
Every range is a finite orthogonal sum of ranges with scalar endomorphisms
(`semisimple`): a non-scalar endomorphism yields a self-adjoint non-scalar one,
whose spectral projections (polynomials in it, hence generated) split the
range; the endomorphism dimension drops. The trace on each range is a faithful
positive state (`rows`). Together these give the orthogonal simple sectors
(`sectors`) with the unit as a sector.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents ComplexDagger CompactOpening NeutralReconstruction
open scoped Matrix Kronecker
open Word Polynomial

section Split

variable {E : Type*} [Category E] [Preadditive E] {I : Type*} {L : I → E}

/-- Two complementary split summands with finite decompositions decompose the
whole object. -/
theorem FiniteDecomposition.split {X Y₁ Y₂ : E} (i₁ : Y₁ ⟶ X) (p₁ : X ⟶ Y₁) (i₂ : Y₂ ⟶ X)
    (p₂ : X ⟶ Y₂) (h₁ : i₁ ≫ p₁ = 𝟙 Y₁) (h₂ : i₂ ≫ p₂ = 𝟙 Y₂) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) {n₁ n₂ : ℕ}
    (D₁ : FiniteDecomposition L Y₁ n₁) (D₂ : FiniteDecomposition L Y₂ n₂) :
    Nonempty (FiniteDecomposition L X (n₁ + n₂)) := by
  classical
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let lab : Fin n₁ ⊕ Fin n₂ → I := Sum.elim D₁.label D₂.label
  let inS : ∀ s, L (lab s) ⟶ X
    | .inl a => D₁.into a ≫ i₁
    | .inr b => D₂.into b ≫ i₂
  let outS : ∀ s, X ⟶ L (lab s)
    | .inl a => p₁ ≫ D₁.out a
    | .inr b => p₂ ≫ D₂.out b
  have diag : ∀ s, inS s ≫ outS s = 𝟙 _
    | .inl a => by
      change (D₁.into a ≫ i₁) ≫ p₁ ≫ D₁.out a = _
      rw [Category.assoc, ← Category.assoc i₁, h₁, Category.id_comp]
      exact D₁.diagonal a
    | .inr b => by
      change (D₂.into b ≫ i₂) ≫ p₂ ≫ D₂.out b = _
      rw [Category.assoc, ← Category.assoc i₂, h₂, Category.id_comp]
      exact D₂.diagonal b
  have off : ∀ s s', s ≠ s' → inS s ≫ outS s' = 0
    | .inl a, .inl a', h => by
      change (D₁.into a ≫ i₁) ≫ p₁ ≫ D₁.out a' = 0
      rw [Category.assoc, ← Category.assoc i₁, h₁, Category.id_comp,
        D₁.offDiagonal a a' (fun eq => h (congrArg Sum.inl eq))]
    | .inr b, .inr b', h => by
      change (D₂.into b ≫ i₂) ≫ p₂ ≫ D₂.out b' = 0
      rw [Category.assoc, ← Category.assoc i₂, h₂, Category.id_comp,
        D₂.offDiagonal b b' (fun eq => h (congrArg Sum.inr eq))]
    | .inl a, .inr b', _ => by
      change (D₁.into a ≫ i₁) ≫ p₂ ≫ D₂.out b' = 0
      rw [Category.assoc, ← Category.assoc i₁, h₁₂, Limits.zero_comp, Limits.comp_zero]
    | .inr b, .inl a', _ => by
      change (D₂.into b ≫ i₂) ≫ p₁ ≫ D₁.out a' = 0
      rw [Category.assoc, ← Category.assoc i₂, h₂₁, Limits.zero_comp, Limits.comp_zero]
  have tot : ∑ s, outS s ≫ inS s = 𝟙 X := by
    rw [Fintype.sum_sum_type]
    change (∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁) + ∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂ = _
    have r₁ : (∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁) = p₁ ≫ i₁ := by
      have e : p₁ ≫ (∑ a, D₁.out a ≫ D₁.into a) ≫ i₁ = ∑ a, (p₁ ≫ D₁.out a) ≫ D₁.into a ≫ i₁ := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [← e, D₁.total, Category.id_comp]
    have r₂ : (∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂) = p₂ ≫ i₂ := by
      have e : p₂ ≫ (∑ b, D₂.out b ≫ D₂.into b) ≫ i₂ = ∑ b, (p₂ ≫ D₂.out b) ≫ D₂.into b ≫ i₂ := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      rw [← e, D₂.total, Category.id_comp]
    rw [r₁, r₂, htot]
  refine ⟨{ label := fun k => lab (e.symm k)
            into := fun k => inS (e.symm k)
            out := fun k => outS (e.symm k)
            diagonal := fun k => diag (e.symm k)
            offDiagonal := fun k k' h => off _ _ (fun eq => h (e.symm.injective eq))
            total := ?_ }⟩
  rw [← tot]
  exact Equiv.sum_comp e.symm (fun s => outS s ≫ inS s)

end Split

section DaggerSplit

variable {D : Type*} [Category D] [Preadditive D] [Linear ℂ D] (d : ComplexDagger D)

local notation "P" => DaggerKaroubi d

local instance : Linear ℂ (Karoubi D) := karoubiLinear ℂ

/-- The range of a self-adjoint idempotent endomorphism. -/
def subRange (X : P) (q : X ⟶ X) (idem : q ≫ q = q) (sa : (DaggerKaroubi.dagger d).adjoint q = q) : P :=
  ⟨⟨X.obj.X, q.hom.f, congrArg (fun g : X ⟶ X => g.hom.f) idem⟩,
    congrArg (fun g : X ⟶ X => g.hom.f) sa⟩

variable {d}

/-- The inclusion of the range. -/
def subIncl (X : P) (q : X ⟶ X) (idem : q ≫ q = q) (sa) : subRange d X q idem sa ⟶ X :=
  ObjectProperty.homMk ⟨q.hom.f, by
    have hq := congrArg (fun g : X ⟶ X => g.hom.f) idem
    change q.hom.f ≫ q.hom.f = q.hom.f at hq
    change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p, hq]⟩

/-- The projection onto the range. -/
def subProj (X : P) (q : X ⟶ X) (idem : q ≫ q = q) (sa) : X ⟶ subRange d X q idem sa :=
  ObjectProperty.homMk ⟨q.hom.f, by
    have hq := congrArg (fun g : X ⟶ X => g.hom.f) idem
    change q.hom.f ≫ q.hom.f = q.hom.f at hq
    change X.obj.p ≫ q.hom.f ≫ q.hom.f = q.hom.f
    rw [hq, Karoubi.p_comp]⟩

/-- The inclusion of a subrange followed by its projection is the identity. -/
theorem subIncl_subProj (X : P) (q : X ⟶ X) (idem : q ≫ q = q) (sa) :
    subIncl X q idem sa ≫ subProj X q idem sa = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective d
  change q.hom.f ≫ q.hom.f = q.hom.f
  exact congrArg (fun g : X ⟶ X => g.hom.f) idem

/-- The projection onto a subrange followed by its inclusion is the projection `q`. -/
theorem subProj_subIncl (X : P) (q : X ⟶ X) (idem : q ≫ q = q) (sa) :
    subProj X q idem sa ≫ subIncl X q idem sa = q := by
  apply DaggerKaroubi.underlying_injective d
  change q.hom.f ≫ q.hom.f = q.hom.f
  exact congrArg (fun g : X ⟶ X => g.hom.f) idem

/-- The complement of an idempotent is idempotent. -/
theorem complement_idem {X : P} (q : X ⟶ X) (idem : q ≫ q = q) :
    (𝟙 X - q) ≫ (𝟙 X - q) = 𝟙 X - q := by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, idem,
    sub_self, sub_zero]

/-- The complement of a self-adjoint map is self-adjoint. -/
theorem complement_sa {X : P} (q : X ⟶ X) (sa : (DaggerKaroubi.dagger d).adjoint q = q) :
    (DaggerKaroubi.dagger d).adjoint (𝟙 X - q) = 𝟙 X - q := by
  rw [map_sub, (DaggerKaroubi.dagger d).adjoint_id, sa]

/-- **Splitting a range** by a self-adjoint idempotent. -/
theorem decomposition_of_projection {I : Type*} {L : I → P} (X : P) (q : X ⟶ X)
    (idem : q ≫ q = q) (sa : (DaggerKaroubi.dagger d).adjoint q = q) {n₁ n₂ : ℕ}
    (D₁ : FiniteDecomposition L (subRange d X q idem sa) n₁)
    (D₂ : FiniteDecomposition L (subRange d X (𝟙 X - q) (complement_idem q idem)
      (complement_sa q sa)) n₂) :
    Nonempty (FiniteDecomposition L X (n₁ + n₂)) := by
  refine FiniteDecomposition.split (subIncl X q idem sa) (subProj X q idem sa)
    (subIncl X _ (complement_idem q idem) (complement_sa q sa))
    (subProj X _ (complement_idem q idem) (complement_sa q sa))
    (subIncl_subProj _ _ _ _) (subIncl_subProj _ _ _ _) ?_ ?_ ?_ D₁ D₂
  · apply DaggerKaroubi.underlying_injective d
    change q.hom.f ≫ (𝟙 X - q).hom.f = (0 : X ⟶ subRange d X _ _ _).hom.f
    have h : q ≫ (𝟙 X - q) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, idem, sub_self]
    exact congrArg (fun g : X ⟶ X => g.hom.f) h
  · apply DaggerKaroubi.underlying_injective d
    change (𝟙 X - q).hom.f ≫ q.hom.f = (0 : X ⟶ subRange d X _ _ _).hom.f
    have h : (𝟙 X - q) ≫ q = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, idem, sub_self]
    exact congrArg (fun g : X ⟶ X => g.hom.f) h
  · rw [subProj_subIncl, subProj_subIncl, add_sub_cancel]

/-- The corner of a range embeds in the endomorphisms of the range, missing
the identity unless the idempotent is the identity. -/
theorem finrank_subRange_lt {X : P} [FiniteDimensional ℂ (X ⟶ X)] (q : X ⟶ X)
    (idem : q ≫ q = q) (sa) (ne : q ≠ 𝟙 X) :
    Module.finrank ℂ (subRange d X q idem sa ⟶ subRange d X q idem sa) <
      Module.finrank ℂ (X ⟶ X) := by
  let Y := subRange d X q idem sa
  let i := subIncl X q idem sa
  let p := subProj X q idem sa
  let φ : (Y ⟶ Y) →ₗ[ℂ] (X ⟶ X) :=
    { toFun := fun g => p ≫ g ≫ i
      map_add' := fun g h => by simp only [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c g => by simp only [Linear.smul_comp, Linear.comp_smul, RingHom.id_apply] }
  have key : ∀ g : Y ⟶ Y, i ≫ (p ≫ g ≫ i) ≫ p = g := by
    intro g
    simp only [Category.assoc]
    rw [subIncl_subProj, Category.comp_id, ← Category.assoc, subIncl_subProj, Category.id_comp]
  have inj : Function.Injective φ := by
    intro g h eq
    rw [← key g, ← key h]
    exact congrArg (fun k => i ≫ k ≫ p) eq
  have notTop : LinearMap.range φ ≠ ⊤ := by
    intro top
    obtain ⟨g, hg⟩ := (LinearMap.range_eq_top.mp top) (𝟙 X)
    apply ne
    have e1 : p ≫ g ≫ i = 𝟙 X := hg
    calc q = p ≫ i := (subProj_subIncl X q idem sa).symm
      _ = (p ≫ g ≫ i) ≫ p ≫ i := by rw [e1, Category.id_comp]
      _ = p ≫ g ≫ (i ≫ p) ≫ i := by simp only [Category.assoc]
      _ = 𝟙 X := by rw [subIncl_subProj, Category.id_comp, e1]
  have : FiniteDimensional ℂ (Y ⟶ Y) := Module.Finite.of_injective φ inj
  rw [← LinearMap.finrank_range_of_inj inj]
  exact Submodule.finrank_lt notTop

end DaggerSplit

variable {n : ℕ} {G : Word Bool → Word Bool → Type}
  {t : ∀ {X Y : Word Bool}, G X Y → Mat (fun _ => n) X Y}

local notation "𝒞" => Comp n G t
local notation "I[" X "]" => Index (fun _ : Bool => n) (Obj.word (Karoubi.X (ObjectProperty.FullSubcategory.obj X)))

/-- The matrix of a morphism of ranges. -/
abbrev mread {X Y : 𝒞} (f : X ⟶ Y) : Matrix I[Y] I[X] ℂ := Obj.read f.hom.f

/-- Reading maps of the range category as matrices is injective. -/
theorem mread_injective {X Y : 𝒞} : Function.Injective (mread (X := X) (Y := Y)) :=
  fun _ _ h => DaggerKaroubi.underlying_injective _ (Obj.read_injective h)

/-- The matrix read as a linear map. -/
def mreadLinear (X Y : 𝒞) : (X ⟶ Y) →ₗ[ℂ] Matrix I[Y] I[X] ℂ where
  toFun := mread
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix of a composite is the product of the matrices in reverse order. -/
theorem mread_comp {X Y Z : 𝒞} (f : X ⟶ Y) (g : Y ⟶ Z) : mread (f ≫ g) = mread g * mread f := rfl

/-- The matrix of an adjoint is the conjugate transpose. -/
theorem mread_adjoint {X Y : 𝒞} (f : X ⟶ Y) :
    mread ((compDagger (n := n) (G := G) (t := t)).adjoint f) = (mread f)ᴴ := rfl

instance (X Y : 𝒞) : FiniteDimensional ℂ (X ⟶ Y) :=
  Module.Finite.of_injective (mreadLinear X Y) mread_injective

/-- The matrix of `c` times the identity is `c` times the projection. -/
theorem mread_smul_id (X : 𝒞) (c : ℂ) : mread (c • 𝟙 X) = c • Obj.read X.obj.p := rfl

/-- Generated matrices are closed under polynomials. -/
theorem aeval_mem (W : Word Bool) (A : Mat (fun _ => n) W W) (hA : A ∈ (ordinary n G t).homSpan W W) (q : ℂ[X]) :
    aeval A q ∈ (ordinary n G t).homSpan W W := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact ((ordinary n G t).homSpan W W).smul_mem c ((ordinary n G t).one_mem W)
  | add p q hp hq => rw [map_add]; exact ((ordinary n G t).homSpan W W).add_mem hp hq
  | monomial k c ih =>
    have e : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e]
    exact (ordinary n G t).comp_mem hA ih

/-- A matrix commuting with `A` commutes with every polynomial in `A`. -/
theorem aeval_commute {ι : Type*} [Fintype ι] [DecidableEq ι] (A Q : Matrix ι ι ℂ)
    (h : Q * A = A * Q) (q : ℂ[X]) : Q * aeval A q = aeval A q * Q := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k c ih =>
    have e : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e, ← mul_assoc, ih, mul_assoc, h, mul_assoc]

/-- A self-adjoint endomorphism that is not scalar has a nontrivial
self-adjoint idempotent among its spectral projections. -/
theorem exists_projection_of_selfAdjoint {X : 𝒞} (a : X ⟶ X)
    (sa : (compDagger (n := n) (G := G) (t := t)).adjoint a = a) (nonscalar : ∀ c : ℂ, a ≠ c • 𝟙 X) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ (compDagger (n := n) (G := G) (t := t)).adjoint q = q ∧ q ≠ 0 ∧ q ≠ 𝟙 X := by
  classical
  let A : Matrix I[X] I[X] ℂ := mread a
  let Pm : Matrix I[X] I[X] ℂ := Obj.read X.obj.p
  have hA : A.IsHermitian := by
    change Aᴴ = A
    rw [← mread_adjoint, sa]
  have hPP : Pm * Pm = Pm := congrArg Obj.read X.obj.idem
  have hPsa : Pmᴴ = Pm := congrArg Obj.read X.property
  have hAP : A * Pm = A := by
    have := congrArg Obj.read (Karoubi.p_comp a.hom)
    exact this
  have hPA : Pm * A = A := by
    have := congrArg Obj.read (Karoubi.comp_p a.hom)
    exact this
  obtain ⟨Λ, E, poly, orth, selfAdj, sum⟩ := exists_spectralProjections A hA
  have commE (μ : ℂ) : Pm * E μ = E μ * Pm := by
    obtain ⟨q, hq⟩ := poly μ
    rw [hq]
    exact aeval_commute A Pm (by rw [hPA, hAP]) q
  have memE (μ : ℂ) : E μ * Pm ∈ (ordinary n G t).homSpan X.obj.X.word X.obj.X.word := by
    obtain ⟨q, hq⟩ := poly μ
    rw [hq]
    exact (ordinary n G t).comp_mem X.obj.p.2 (aeval_mem _ A a.hom.f.2 q)
  let qm (μ : ℂ) : X ⟶ X := ObjectProperty.homMk ⟨Obj.ofMem (E μ * Pm) (memE μ), by
    apply Obj.read_injective
    change (Pm * (E μ * Pm)) * Pm = E μ * Pm
    simp only [← mul_assoc]
    rw [commE]
    simp only [mul_assoc, hPP]⟩
  have read_qm (μ : ℂ) : mread (qm μ) = E μ * Pm := rfl
  by_contra hcon
  push Not at hcon
  have trivial (μ : ℂ) (hμ : μ ∈ Λ) : E μ * Pm = 0 ∨ E μ * Pm = Pm := by
    have idem : qm μ ≫ qm μ = qm μ := by
      apply mread_injective
      rw [mread_comp, read_qm]
      calc E μ * Pm * (E μ * Pm) = E μ * (Pm * E μ) * Pm := by simp only [mul_assoc]
        _ = E μ * E μ * Pm * Pm := by rw [commE]; simp only [mul_assoc]
        _ = E μ * Pm := by rw [orth μ hμ μ hμ]; simp only [↓reduceIte, mul_assoc, hPP]
    have sa' : (compDagger (n := n) (G := G) (t := t)).adjoint (qm μ) = qm μ := by
      apply mread_injective
      rw [mread_adjoint, read_qm, Matrix.conjTranspose_mul, hPsa, selfAdj μ hμ, commE]
    by_cases h0 : qm μ = 0
    · left; rw [← read_qm, h0]; rfl
    · right; rw [← read_qm, hcon (qm μ) idem sa' h0]; rfl
  -- now `A` is a scalar multiple of `Pm`
  apply nonscalar (∑ μ ∈ Λ.filter (fun μ => E μ * Pm = Pm), μ)
  apply mread_injective
  rw [mread_smul_id]
  change A = _
  have hsum : A = ∑ μ ∈ Λ, μ • (E μ * Pm) := by
    conv_lhs => rw [← hAP, sum]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
  rw [hsum, Finset.sum_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Λ (fun μ => E μ * Pm = Pm)]
  have zero : ∑ μ ∈ Λ.filter (fun μ => ¬ E μ * Pm = Pm), μ • (E μ * Pm) = 0 := by
    refine Finset.sum_eq_zero fun μ hμ => ?_
    rw [Finset.mem_filter] at hμ
    rcases trivial μ hμ.1 with h | h
    · rw [h, smul_zero]
    · exact absurd h hμ.2
  rw [zero, add_zero]
  exact Finset.sum_congr rfl fun μ hμ => by simp only [(Finset.mem_filter.mp hμ).2]; rfl

/-- A non-scalar endomorphism gives a non-scalar self-adjoint one. -/
theorem exists_selfAdjoint_nonscalar {X : 𝒞} (f : X ⟶ X) (nonscalar : ∀ c : ℂ, f ≠ c • 𝟙 X) :
    ∃ a : X ⟶ X, (compDagger (n := n) (G := G) (t := t)).adjoint a = a ∧ ∀ c : ℂ, a ≠ c • 𝟙 X := by
  let dg := (compDagger (n := n) (G := G) (t := t)).toComplexDagger
  let a₁ := f + dg.adjoint f
  let a₂ := Complex.I • (f - dg.adjoint f)
  have sa₁ : dg.adjoint a₁ = a₁ := by
    simp only [a₁, map_add, dg.adjoint_adjoint, add_comm]
  have sa₂ : dg.adjoint a₂ = a₂ := by
    simp only [a₂, map_smulₛₗ, map_sub, dg.adjoint_adjoint, Complex.conj_I, neg_smul, smul_sub,
      neg_sub]
    abel
  by_cases h₁ : ∃ c : ℂ, a₁ = c • 𝟙 X
  · by_cases h₂ : ∃ c : ℂ, a₂ = c • 𝟙 X
    · obtain ⟨c₁, hc₁⟩ := h₁
      obtain ⟨c₂, hc₂⟩ := h₂
      exfalso
      apply nonscalar ((c₁ - Complex.I * c₂) / 2)
      have : (2 : ℂ) • f = a₁ - Complex.I • a₂ := by
        simp only [a₁, a₂, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
        rw [two_smul]; abel
      have h2 : (2 : ℂ) • f = (c₁ - Complex.I * c₂) • 𝟙 X := by
        rw [this, hc₁, hc₂, smul_smul, sub_smul]
      calc f = (1 / 2 : ℂ) • ((2 : ℂ) • f) := by rw [smul_smul]; norm_num
        _ = _ := by rw [h2, smul_smul]; ring_nf
    · push Not at h₂
      exact ⟨a₂, sa₂, h₂⟩
  · push Not at h₁
    exact ⟨a₁, sa₁, h₁⟩

/-- **Semisimplicity of the ranges** (Lemma 43.1). -/
theorem semisimple : StructuralGrading.Semisimple (C := 𝒞) := by
  intro X
  induction h : Module.finrank ℂ (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ m ih =>
  by_cases zero : 𝟙 X = 0
  · refine ⟨0, ⟨⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero]
  by_cases scalar : ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X
  · let Y : {Y : 𝒞 // ScalarSimple Y} := ⟨X, ⟨zero, scalar⟩⟩
    refine ⟨1, ⟨⟨fun _ => Y, fun _ => 𝟙 X, fun _ => 𝟙 X, fun _ => Category.id_comp _, ?_, ?_⟩⟩⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · simp
  push Not at scalar
  obtain ⟨f, hf⟩ := scalar
  obtain ⟨a, sa, ha⟩ := exists_selfAdjoint_nonscalar f hf
  obtain ⟨q, idem, qsa, q0, q1⟩ := exists_projection_of_selfAdjoint a sa ha
  let dg := Obj.complexDagger (ordinary n G t)
  have lt₁ := finrank_subRange_lt (d := dg) q idem qsa q1
  have q1' : 𝟙 X - q ≠ 𝟙 X := fun e => q0 (by
    have := congrArg (fun g => 𝟙 X - g) e
    simpa using this)
  have lt₂ := finrank_subRange_lt (d := dg) (𝟙 X - q) (complement_idem q idem) (complement_sa q qsa) q1'
  rw [h] at lt₁ lt₂
  obtain ⟨n₁, ⟨D₁⟩⟩ := ih _ lt₁ _ rfl
  obtain ⟨n₂, ⟨D₂⟩⟩ := ih _ lt₂ _ rfl
  exact ⟨n₁ + n₂, decomposition_of_projection X q idem qsa D₁ D₂⟩

/-- The normalized trace on each range is a faithful positive state. -/
def rows (X : 𝒞) : (compDagger (n := n) (G := G) (t := t)).toComplexDagger.RowState X :=
  RowState.ofMatrixRead (fun Y : 𝒞 => I[Y]) mreadLinear X (fun _ => mread_injective)
    (fun f g => mread_comp f g) (fun f => mread_adjoint f)

/-- **The orthogonal simple sectors of the ranges.** -/
def sectors : OrthogonalSectorDecomposition SimpleSector.obj
    (compDagger (n := n) (G := G) (t := t)).toComplexDagger :=
  OrthogonalSectorDecomposition.ofSemisimpleRows _ rows semisimple

/-- The unit range has scalar endomorphisms. -/
theorem unit_scalarSimple : ScalarSimple (𝟙_ 𝒞) := by
  refine ⟨?_, fun f => ?_⟩
  · intro h
    have := congrArg mread h
    change (1 : Matrix Unit Unit ℂ) = 0 at this
    exact one_ne_zero this
  · refine ⟨mread f () (), mread_injective ?_⟩
    rw [mread_smul_id]
    ext ⟨⟩ ⟨⟩
    change mread f () () = mread f () () * (1 : Matrix Unit Unit ℂ) () ()
    simp

end SymPlGH.Decision.Spaces
