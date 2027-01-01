module

public import SymPlGH.Decision.Spaces.General.Ranges
public import SymPlGH.Decision.Spaces.Sectors

/-!
# Simple summands of the ranges of an alphabet

Section 43 (sums and ranges) and Lemma 43.1 (the joint calculation: the category generated
with sums and ranges, cut down by minimal projections), for a `RangeAlphabet`. Every range is a
finite orthogonal sum of ranges with scalar endomorphisms (`semisimple`): a non-scalar
endomorphism yields a self-adjoint non-scalar one, whose spectral projections (polynomials in it,
hence generated) split the range; the endomorphism dimension drops. The trace on each range is a
faithful positive state (`rows`). Together these give the orthogonal simple sectors (`sectors`)
with the unit as a sector. For `A.F = ordinary n G t` these are the statements of
`Decision.Spaces.Sectors`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.General

open CategoryTheory MonoidalCategory Idempotents ComplexDagger CompactOpening NeutralReconstruction
open scoped Matrix Kronecker
open Word Polynomial

variable {L : Type} {A : RangeAlphabet L}

local notation "𝒞" => Ranges A
local notation "I[" X "]" => Index A.F.dim (Obj.word (Karoubi.X (ObjectProperty.FullSubcategory.obj X)))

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
    mread ((rangeDagger A).adjoint f) = (mread f)ᴴ := rfl

instance (X Y : 𝒞) : FiniteDimensional ℂ (X ⟶ Y) :=
  Module.Finite.of_injective (mreadLinear X Y) mread_injective

/-- The matrix of `c` times the identity is `c` times the projection. -/
theorem mread_smul_id (X : 𝒞) (c : ℂ) : mread (c • 𝟙 X) = c • Obj.read X.obj.p := rfl

/-- Generated matrices are closed under polynomials. -/
theorem aeval_mem (W : Word L) (M : Mat A.F.dim W W) (hM : M ∈ A.F.homSpan W W) (q : ℂ[X]) :
    aeval M q ∈ A.F.homSpan W W := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (A.F.homSpan W W).smul_mem c (A.F.one_mem W)
  | add p q hp hq => rw [map_add]; exact (A.F.homSpan W W).add_mem hp hq
  | monomial k c ih =>
    have e : aeval M (C c * X ^ (k + 1)) = aeval M (C c * X ^ k) * M := by
      simp only [map_mul, aeval_C, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [e]
    exact A.F.comp_mem hM ih

/-- A matrix commuting with `A` commutes with every polynomial in `A`. -/
alias aeval_commute := SymPlGH.Decision.Spaces.aeval_commute

/-- A self-adjoint endomorphism that is not scalar has a nontrivial
self-adjoint idempotent among its spectral projections. -/
theorem exists_projection_of_selfAdjoint {X : 𝒞} (a : X ⟶ X)
    (sa : (rangeDagger A).adjoint a = a) (nonscalar : ∀ c : ℂ, a ≠ c • 𝟙 X) :
    ∃ q : X ⟶ X, q ≫ q = q ∧ (rangeDagger A).adjoint q = q ∧ q ≠ 0 ∧ q ≠ 𝟙 X := by
  classical
  let M : Matrix I[X] I[X] ℂ := mread a
  let Pm : Matrix I[X] I[X] ℂ := Obj.read X.obj.p
  have hA : M.IsHermitian := by
    change Mᴴ = M
    rw [← mread_adjoint, sa]
  have hPP : Pm * Pm = Pm := congrArg Obj.read X.obj.idem
  have hPsa : Pmᴴ = Pm := congrArg Obj.read X.property
  have hAP : M * Pm = M := by
    have := congrArg Obj.read (Karoubi.p_comp a.hom)
    exact this
  have hPA : Pm * M = M := by
    have := congrArg Obj.read (Karoubi.comp_p a.hom)
    exact this
  obtain ⟨Λ, E, poly, orth, selfAdj, sum⟩ := exists_spectralProjections M hA
  have commE (μ : ℂ) : Pm * E μ = E μ * Pm := by
    obtain ⟨q, hq⟩ := poly μ
    rw [hq]
    exact aeval_commute M Pm (by rw [hPA, hAP]) q
  have memE (μ : ℂ) : E μ * Pm ∈ A.F.homSpan X.obj.X.word X.obj.X.word := by
    obtain ⟨q, hq⟩ := poly μ
    rw [hq]
    exact A.F.comp_mem X.obj.p.2 (aeval_mem _ M a.hom.f.2 q)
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
    have sa' : (rangeDagger A).adjoint (qm μ) = qm μ := by
      apply mread_injective
      rw [mread_adjoint, read_qm, Matrix.conjTranspose_mul, hPsa, selfAdj μ hμ, commE]
    by_cases h0 : qm μ = 0
    · left; rw [← read_qm, h0]; rfl
    · right; rw [← read_qm, hcon (qm μ) idem sa' h0]; rfl
  -- now `M` is a scalar multiple of `Pm`
  apply nonscalar (∑ μ ∈ Λ.filter (fun μ => E μ * Pm = Pm), μ)
  apply mread_injective
  rw [mread_smul_id]
  change M = _
  have hsum : M = ∑ μ ∈ Λ, μ • (E μ * Pm) := by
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

/-- M non-scalar endomorphism gives a non-scalar self-adjoint one. -/
theorem exists_selfAdjoint_nonscalar {X : 𝒞} (f : X ⟶ X) (nonscalar : ∀ c : ℂ, f ≠ c • 𝟙 X) :
    ∃ a : X ⟶ X, (rangeDagger A).adjoint a = a ∧ ∀ c : ℂ, a ≠ c • 𝟙 X := by
  let dg := (rangeDagger A).toComplexDagger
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
  let dg := Obj.complexDagger A.F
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
def rows (X : 𝒞) : (rangeDagger A).toComplexDagger.RowState X :=
  RowState.ofMatrixRead (fun Y : 𝒞 => I[Y]) mreadLinear X (fun _ => mread_injective)
    (fun f g => mread_comp f g) (fun f => mread_adjoint f)

/-- **The orthogonal simple sectors of the ranges.** -/
def sectors : OrthogonalSectorDecomposition SimpleSector.obj
    (rangeDagger A).toComplexDagger :=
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

end SymPlGH.Decision.Spaces.General
