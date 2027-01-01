module

public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre
public import SymPlGH.Evaluation.Odd.Selection.VacuumBlocksCount

/-!
# The centre identities of a vacuum from its reading, with the count of its blocks (Lemma 15.17)

Lemma 15.17 (in the super fibre the graded-simple blocks of the vacuum `B = C_0` all have one dimension `d_B`,
and `Z` is the projection onto the span of the block units).

`exists_centre_of_reading_count`, `exists_vacuumCentre_of_reading_count`: as `exists_centre_of_reading` and
`exists_vacuumCentre_of_reading`, and the number of vacuum blocks `|I|` of the `VacuumBlocksRead` is the trace of
the reading of the separability morphism, `Tr ω(Z) = |I|` (`exists_vacuumBlocksRead_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Selection (VacuumBlocksRead exists_vacuumBlocksRead_count)
open scoped Kronecker

universe u v

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

variable (ω : UnitarySuperFibre S e)

/-- **The centre identities of a special Frobenius algebra, read in a super fibre, with the count of its blocks**
(Lemma 15.17): as `exists_centre_of_reading`, and `Tr ω(Z)` is the number of blocks. -/
theorem exists_centre_of_reading_count (A : FrobeniusAlgebra e)
    (hnorm : A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n A.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram A))) :
    ∃ W : VacuumBlocksRead,
      e.adjoint (sepMor e A.mul A.unit) = sepMor e A.mul A.unit ∧
      e.adjoint A.mul ≫ (A.obj ◁ sepMor e A.mul A.unit) ≫ A.mul = ((W.dB : ℂ))⁻¹ • 𝟙 A.obj ∧
      (ω.map (sepMor e A.mul A.unit)).trace = (W.r : ℂ) := by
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
  obtain ⟨W, hW, hr⟩ := exists_vacuumBlocksRead_count hsp hpos (hGF ▸ hG)
  refine ⟨W, ω.injective ?_, ω.injective ?_, by rw [hZ]; exact hr⟩
  · rw [ω.map_adjoint, hZ, FinSuperStarAlgebra.sep_conjTranspose]
  · rw [hcol, hW, map_smul, ω.map_id]

/-- **A vacuum with its centre projection, from its reading, with the count of its blocks** (Lemma 15.17). -/
theorem exists_vacuumCentre_of_reading_count (V : VacuumPassage e) (hself : V.self.map = (β_ V.obj V.obj).hom)
    (hnorm : V.unit ≫ e.adjoint V.unit = (ω.n V.obj : ℂ) • 𝟙 (𝟙_ S)) (hpos : ω.n V.obj ≠ 0)
    (hG : FinitePowerRays (ω.map (centreDiagram V.toFrobeniusAlgebra))) :
    ∃ (Vc : VacuumCentre e) (W : VacuumBlocksRead), Vc.toVacuumPassage = V ∧ Vc.dB = (W.dB : ℝ) ∧
      (ω.map (sepMor e V.mul V.unit)).trace = (W.r : ℂ) := by
  obtain ⟨W, hadj, hcol, hr⟩ := exists_centre_of_reading_count ω V.toFrobeniusAlgebra hnorm hpos hG
  have hZ : sepMorW e V.mul V.unit V.self.map = sepMor e V.mul V.unit := by rw [hself]; rfl
  refine ⟨{ toVacuumPassage := V
            dB := W.dB
            dB_pos := Nat.cast_pos.mpr W.dB_pos
            centre_adjoint := by rw [hZ]; exact hadj
            centre_column := by rw [hZ, hcol]; push_cast; rfl }, W, rfl, rfl, hr⟩

end SymPlGH.Evaluation.Odd.Structure
