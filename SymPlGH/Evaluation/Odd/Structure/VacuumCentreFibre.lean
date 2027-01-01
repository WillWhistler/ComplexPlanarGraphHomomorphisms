module

public import SymPlGH.Evaluation.Odd.Selection.VacuumCentreBlocks
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsCentre
public import SymPlGH.Evaluation.Odd.Record.Support.SupportGram
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Evaluation.Symmetric.SeparabilityOpposite
public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace
public import SymPlGH.Tensor.Symmetry.CurlBalance
public import SymPlGH.Evaluation.Odd.Record.VerLetterDim
public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard

/-!
# The centre identities of a vacuum, from its reading in a super fibre (Lemma 15.17)

Lemma 15.17 (in the super fibre the graded-simple blocks of the vacuum `B = C_0` all have one dimension `d_B`,
and the form of `B` is the standard trace: the squared norm of a unit is its dimension, the centre projection
`Z` and the diagram `G := Z mu (Z ⊗ Z) mu^* Z` are actual, so the serial powers of `G` lie on finitely many
rays, `G` has one nonzero eigenvalue, and every block has one dimension `d_B`), Lemma 15.16 (the super fibre
`ω`).

For a special dagger Frobenius algebra `A` of a symmetric monoidal dagger category with a unitary super fibre
`ω`:

* `fibre_n_tensor`, `fibre_n_ne_zero`: the fibre of `X ⊗ Y` has the product dimension, and an object with a
  nonzero point has a nonzero fibre;
* `unitNorm_of_closure`: when the two positive closures of its Frobenius cup agree, the squared norm of its unit
  is the dimension of its fibre, as an identity of arrows of the unit object (the reading of the unit vector,
  `UnitarySuperFibre.unitNorm_of_closure`, and faithfulness);
* `exists_centre_of_reading`: when moreover the unit has that norm and the fibre is nonzero, and the reading of
  the diagram `G = Z μ (Z ⊗ Z) μ^* Z` (`centreDiagram`) has finite power rays, the separability morphism `Z` is
  self-adjoint and
  the column `μ^* (1 ⊗ Z) μ` is `d_B⁻¹ · 1`, where `d_B` is the dimension of the graded blocks of the reading,
  read together as a `VacuumBlocksRead`. Both identities are read through `ω` and hold by faithfulness;
* `exists_vacuumCentre_of_reading`: for a vacuum passage whose self-passage is the symmetry, this is a
  `VacuumCentre` with the dimension of the `VacuumBlocksRead`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead exists_vacuumBlocksRead)
open scoped Kronecker

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The diagram `G = Z μ (Z ⊗ Z) μ^* Z`** of an algebra object (Lemma 15.17), `Z` its separability
morphism. -/
def centreDiagram (A : FrobeniusAlgebra e) : A.obj ⟶ A.obj :=
  sepMor e A.mul A.unit ≫ e.adjoint A.mul ≫ (sepMor e A.mul A.unit ⊗ₘ sepMor e A.mul A.unit) ≫ A.mul ≫
    sepMor e A.mul A.unit

variable (ω : UnitarySuperFibre S e)

/-- The fibre of a tensor product has the product of the dimensions (the unitary `J`). -/
theorem fibre_n_tensor (X Y : S) : ω.n (X ⊗ Y) = ω.n X * ω.n Y := by
  have h := card_eq_of_unitary (ω.J X Y) (ω.j_unitary X Y).1 (ω.j_unitary X Y).2
  simpa only [Fintype.card_fin, Fintype.card_prod] using h

/-- An object with a nonzero point has a nonzero fibre (the reading is faithful). -/
theorem fibre_n_ne_zero {X : S} {f : 𝟙_ S ⟶ X} (hf : f ≠ 0) : ω.n X ≠ 0 := by
  intro h
  apply hf
  apply ω.injective
  ext i j
  exact absurd i.isLt (by omega)

/-- **Equal positive closures give the standard unit norm** (Lemma 15.17): the squared norm of the unit is the
dimension of the fibre. -/
theorem unitNorm_of_closure (A : FrobeniusAlgebra e)
    (hclos : ∀ f : A.obj ⟶ A.obj, frobeniusCup e A.mul A.unit ≫ (A.obj ◁ f) ≫
      e.adjoint (frobeniusCup e A.mul A.unit) =
        frobeniusCup e A.mul A.unit ≫ (f ▷ A.obj) ≫ e.adjoint (frobeniusCup e A.mul A.unit)) :
    A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S) := by
  have hn := ω.unitNorm_of_closure A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius hclos
  apply ω.injective
  ext i j
  have hi := ω.eq_unitIdx i
  have hj := ω.eq_unitIdx j
  subst hi hj
  rw [ω.map_comp, ω.map_adjoint, map_smul, ω.map_id]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  rw [← hn]
  rfl

/-- **The centre identities of a special Frobenius algebra, read in a super fibre** (Lemma 15.17). -/
theorem exists_centre_of_reading (A : FrobeniusAlgebra e)
    (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n A.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram A))) :
    ∃ W : VacuumBlocksRead,
      e.adjoint (sepMor e A.mul A.unit) = sepMor e A.mul A.unit ∧
      e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul = ((W.dB : ℂ))⁻¹ • 𝟙 A.obj := by
  have hclos := ω.closure_of_unitNorm A.mul_assoc A.unit_mul A.mul_unit A.special A.frobenius hnorm
  obtain ⟨F, hN, hm, hu, hγ⟩ := ω.exists_frobeniusReading_of_closure A.mul A.unit A.mul_assoc A.unit_mul
    A.mul_unit A.special A.frobenius hclos
  have hsep := ω.sep_eq_map_sepMor A.mul A.unit F hN hm hu hγ
  obtain ⟨N, γ, mB, uB, st, γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star,
    star_even, trace, form⟩ := F
  dsimp only at hN hm hu hγ
  subst hN
  simp only [Fin.cast_eq_self] at hm hu hγ hsep
  have em : mB = ω.map A.mul * ω.J A.obj A.obj := by ext k ⟨i, j⟩; exact hm k i j
  have eγ : γ = ω.γ A.obj := by ext k l; exact hγ k l
  subst em eγ
  set F : FinSuperStarAlgebra := ⟨ω.n A.obj, ω.γ A.obj, ω.map A.mul * ω.J A.obj A.obj, uB, st, γ_invol,
    γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star, star_even, trace, form⟩ with hF
  have hJ1 := (ω.j_unitary A.obj A.obj).1
  have hJ2 := (ω.j_unitary A.obj A.obj).2
  have hZ : ω.map (sepMor e A.mul A.unit) = F.sep := by ext k l; exact (hsep k l).symm
  have hmul : ω.map A.mul = F.m * (ω.J A.obj A.obj)ᴴ := by
    change ω.map A.mul = ω.map A.mul * ω.J A.obj A.obj * (ω.J A.obj A.obj)ᴴ
    rw [Matrix.mul_assoc, hJ2, Matrix.mul_one]
  have hadj : ω.map (e.adjoint A.mul) = ω.J A.obj A.obj * F.mᴴ := by
    rw [ω.map_adjoint, hmul, conjTranspose_mul, conjTranspose_conjTranspose]
  have hsp : F.m * F.mᴴ = 1 := by
    change (ω.map A.mul * ω.J A.obj A.obj) * (ω.map A.mul * ω.J A.obj A.obj)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J A.obj A.obj), hJ2, Matrix.one_mul,
      ← ω.map_adjoint, ← ω.map_comp, A.special, ω.map_id]
  have htensor : ∀ f g : A.obj ⟶ A.obj, ω.map (f ⊗ₘ g) =
      ω.J A.obj A.obj * (ω.map f ⊗ₖ ω.map g) * (ω.J A.obj A.obj)ᴴ := fun f g => by
    rw [← ω.j_natural, Matrix.mul_assoc, hJ2, Matrix.mul_one]
  -- the readings of `G` and of the column
  have hGF : ω.map (centreDiagram A) = F.centreG := by
    unfold centreDiagram
    simp only [ω.map_comp, hZ, hmul, hadj, htensor]
    rw [FinSuperStarAlgebra.centreG]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul,
      ← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]
  have hcol : ω.map (e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul) =
      F.m * ((1 : Matrix (Fin F.N) (Fin F.N) ℂ) ⊗ₖ F.sep) * F.mᴴ := by
    simp only [ω.map_comp, ω.map_whiskerLeft_eq, hZ, hmul, hadj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul,
      ← Matrix.mul_assoc (ω.J A.obj A.obj)ᴴ (ω.J A.obj A.obj), hJ1, Matrix.one_mul]
  obtain ⟨W, hW⟩ := exists_vacuumBlocksRead hsp hpos (hGF ▸ hG)
  refine ⟨W, ω.injective ?_, ω.injective ?_⟩
  · rw [ω.map_adjoint, hZ, FinSuperStarAlgebra.sep_conjTranspose]
  · rw [hcol, hW, map_smul, ω.map_id]

/-- **A vacuum with its centre projection, from its reading** (Lemma 15.17): a vacuum passage whose self-passage
is the symmetry, with the standard unit norm, a nonzero fibre and the finite power rays of the reading of `G`, is a
`VacuumCentre` whose dimension is the dimension of a `VacuumBlocksRead` of its blocks. -/
theorem exists_vacuumCentre_of_reading (V : VacuumPassage e) (hself : V.self.map = (β_ V.obj V.obj).hom)
    (hnorm : V.unit ≫ e.adjoint V.unit = (ω.n V.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n V.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram V.toFrobeniusAlgebra))) :
    ∃ (Vc : VacuumCentre e) (W : VacuumBlocksRead), Vc.toVacuumPassage = V ∧ Vc.dB = (W.dB : ℝ) := by
  obtain ⟨W, hadj, hcol⟩ := exists_centre_of_reading ω V.toFrobeniusAlgebra hnorm hpos hG
  have hZ : sepMorW e V.mul V.unit V.self.map = sepMor e V.mul V.unit := by rw [hself]; rfl
  refine ⟨{ toVacuumPassage := V
            dB := W.dB
            dB_pos := Nat.cast_pos.mpr W.dB_pos
            centre_adjoint := by rw [hZ]; exact hadj
            centre_column := by rw [hZ, hcol]; push_cast; rfl }, W, rfl, rfl⟩

/-- **Finite power rays read in the fibre from an ambient reading** (Lemma 15.19): if an injective linear reading
`Φ` of the endomorphisms of `X`, multiplicative for the composition, carries `G` to an arrow whose powers lie on
finitely many rays, the reading of `G` in a super fibre has finite power rays. -/
theorem finitePowerRays_of_reading {X : S} {C₀ : Type*} [Category C₀] [Preadditive C₀] [Linear ℂ C₀] {H : C₀}
    (Φ : (X ⟶ X) →ₗ[ℂ] (H ⟶ H)) (hΦ : Function.Injective Φ)
    (hmul : ∀ f g : X ⟶ X, Φ (f ≫ g) = Φ f ≫ Φ g) (G : X ⟶ X)
    (hG : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of (Φ G) ^ (n + 1)).asHom).Finite) :
    FinitePowerRays (ω.map G) := by
  have hpowΦ : ∀ n : ℕ, Φ (End.of G ^ (n + 1)).asHom = (End.of (Φ G) ^ (n + 1)).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (End.of G) (n + 1), pow_succ (End.of (Φ G)) (n + 1), End.mul_asHom, End.mul_asHom, hmul,
        ih]
  have hpowω : ∀ n : ℕ, ω.map (End.of G ^ (n + 1)).asHom = (ω.map G) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (End.of G) (n + 1), End.mul_asHom, ω.map_comp, ih, pow_succ (ω.map G) (n + 1)]
  have h1 : (projectiveRay ℂ '' Set.range fun n : ℕ => (End.of G ^ (n + 1)).asHom).Finite := by
    apply Set.Finite.of_finite_image (f := Submodule.map Φ)
    · apply hG.subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      show projectiveRay ℂ (End.of (Φ G) ^ (n + 1)).asHom =
        Submodule.map Φ (projectiveRay ℂ (End.of G ^ (n + 1)).asHom)
      rw [← SymPlGH.Evaluation.Frames.projectiveRay_map, hpowΦ]
    · exact (Submodule.map_injective_of_injective hΦ).injOn
  have h2 := finite_rays_image (ω.map (X := X) (Y := X)) h1
  unfold FinitePowerRays
  apply h2.subset
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, ?_⟩
  show projectiveRay ℂ (ω.map (End.of G ^ (n + 1)).asHom) = projectiveRay ℂ (ω.map G ^ (n + 1))
  rw [hpowω]

end SymPlGH.Evaluation.Odd.Structure
