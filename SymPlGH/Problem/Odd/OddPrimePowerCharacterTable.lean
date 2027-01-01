module

public import SymPlGH.Problem.SubgroupStarCubeExclusion

/-!
# Character tables at odd prime-power period

Coordinate characters represent the actual Hadamard rows in a
finite product of root groups. A nonmonomial star with a flat
cube cover contradicts finite binary residue rays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {q N : ℕ}

/-- A common ambient group of the rows of a root-of-unity table. -/
abbrev TorsionRowGroup (q N : ℕ) := Additive (Fin q → rootsOfUnity N ℂ)

namespace TorsionRowGroup

/-- The column at coordinate (j) is the corresponding character. -/
def column (j : Fin q) : AddChar (TorsionRowGroup q N) ℂ where
  toFun g := ((g.toMul j).val : ℂ)
  map_zero_eq_one' := rfl
  map_add_eq_mul' _ _ := rfl

/-- The character table columns separate the torsion row group. -/
theorem separates : Function.Injective (fun g j => column (q := q) (N := N) j g) := by
  intro g h eq
  apply Additive.toMul.injective
  funext j
  apply Subtype.ext
  apply Units.ext
  exact congrFun eq j

/-- Every element of the torsion row group is killed by `N`. -/
theorem period (g : TorsionRowGroup q N) : N • g = 0 := by
  apply Additive.toMul.injective
  funext j
  apply Subtype.ext
  exact (mem_rootsOfUnity N _).mp (g.toMul j).property

variable [NeZero N]

/-- Read a matrix row as its actual vector of root-of-unity entries. -/
def ofRow (H : Matrix (Fin q) (Fin q) ℂ) (torsion : ∀ i j, H i j ^ N = 1) (i : Fin q) :
    TorsionRowGroup q N :=
  Additive.ofMul (fun j => rootsOfUnity.mkOfPowEq (H i j) (torsion i j))

/-- Orthogonal rows are distinct in the ambient root-of-unity group. -/
def rowEmbedding (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (torsion : ∀ i j, H i j ^ N = 1) : Fin q ↪ TorsionRowGroup q N where
  toFun := ofRow H torsion
  inj' := by
    intro i j eq
    have card : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
      simpa only [Fintype.card_fin] using (Nat.cast_ne_zero.mpr i.isLt.pos.ne' : (q : ℂ) ≠ 0)
    apply (H.linearIndependent_rows_of_det_ne_zero (hadamard.det_ne_zero card)).injective
    funext k
    exact congrArg (column k) eq

end TorsionRowGroup

/-- An odd prime-power Hadamard block with finite residue rays and the
flat cube cover is a full abelian character table. -/
theorem exists_oddPrimePowerCharacterTable_of_finite_rays {p k : ℕ} [Fact p.Prime] {P : Presentation q q}
    (R : ResiduePalette P) (oddPrime : Odd p)
    (leftPeriod : R.leftOrder ∣ p ^ (k + 1)) (rightPeriod : R.rightOrder ∣ p ^ (k + 1))
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (entry : ∀ i j, embed (P.block i j) = H i j) (torsion : ∀ i j, H i j ^ (p ^ (k + 1)) = 1)
    (i₀ j₀ : Fin q) (firstRow : ∀ j, H i₀ j = 1) (firstColumn : ∀ i, H i j₀ = 1)
    (cover : FlatStarCube.Covers H) (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∃ (G : Subgroup (Fin q → ℂˣ)) (row : Fin q ≃ G) (column : Fin q ≃ (G →* ℂˣ)),
      Odd q ∧ ∀ i j, H i j = (column j (row i) : ℂ) := by
  let N := p ^ (k + 1)
  have odd : Odd N := oddPrime.pow
  let _ : NeZero N := ⟨odd.pos.ne'⟩
  apply exists_oddCharacterTable_of_universalStars H hadamard N odd torsion i₀ j₀ firstRow firstColumn
  by_contra! unsaturated
  obtain ⟨Q, least⟩ := FlatStarCube.exists_least_of_unsaturated_row hadamard N odd.pos torsion cover unsaturated
  let coord := TorsionRowGroup.rowEmbedding H hadamard torsion
  let column := TorsionRowGroup.column (q := q) (N := N)
  have read (i j : Fin q) : H i j = column j (coord i) := rfl
  obtain ⟨⟨first⟩, ⟨middle⟩, ⟨last⟩⟩ := Q.exists_subgroupSides coord column read
    TorsionRowGroup.separates hadamard N odd TorsionRowGroup.period torsion j₀ firstColumn cover least
  exact FlatStarCube.not_finite_rays_of_subgroupSides R oddPrime leftPeriod rightPeriod embed hadamard entry
    torsion column read TorsionRowGroup.period first middle last finite

end SymPlGH.TwoSorted
