module

public import SymPlGH.Problem.CubeMomentBaseline
public import SymPlGH.Problem.Directed.DirectedTwinPathFiniteQuery
public import SymPlGH.Problem.Source.SourceTypedEntryProducts
public import SymPlGH.Problem.Source.SourceTypedPairedGram

/-!
# Exact field values of the positive cube moment baseline

Entrywise conjugation and multiplication eliminate the original
torsion phases. Two parallel row contractions over the right shore
then realize the symmetric positive baseline on the left.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube tensor)
open PlanarHom.PrescribedDomains
open PlanarHom.FixedRealRootRestrictions
open SymPlGH.TypedIncidence
open scoped BigOperators Classical

variable {d l r : ℕ} {A Y K : Type} [Fintype Y] [Field K]

private theorem sum_indicator_right (f : Fin (l + r) → K) :
    (∑ v : Fin (l + r), indicator (crossDomains l r 1) v * f v) =
      ∑ j : Fin r, f (Fin.natAdd l j) := by
  let g (v : Fin (l + r)) := indicator (crossDomains l r 1) v * f v
  change (∑ v, g v) = _
  rw [Fintype.sum_equiv (finSumFinEquiv (m := l) (n := r)).symm
    g (g ∘ finSumFinEquiv) (by simp), Fintype.sum_sum_type]
  simp [g, indicator, crossDomains, Bipartite.domains]

omit [Fintype Y] in
/-- The normed cross table has exactly the positive tensor entries. -/
theorem torsionTwinCrossNorm_realizes
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (a : Fin l → K) (c : Fin r → K) (Ψ : Cube d → Cube d → K)
    (conj : K →+* K) (embed : K →+* ℂ) (conjugates : ∀ k, embed (conj k) = star (embed k))
    (unitCross : ∀ i j, Complex.normSq (embed (a i * c j * Ψ (left i).1 (right j).1)) = 1)
    (weights : Fin d → ℕ) (t : K) (i : Fin l) (j : Fin r) :
    let M := torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
      (fun x y => t ^ cubeWeightDistance weights x y)
    let ρ := fun j => Complex.normSq (embed t) ^ weights j
    embed (entryNormSquare conj M (Fin.castAdd r i) (Fin.natAdd l j)) =
      (tensor ρ (left i).1 (right j).1 : ℂ) := by
  let M := torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
    (fun x y => t ^ cubeWeightDistance weights x y)
  let ρ := fun j => Complex.normSq (embed t) ^ weights j
  let k := M (Fin.castAdd r i) (Fin.natAdd l j)
  change embed (k * conj k) = (tensor ρ (left i).1 (right j).1 : ℂ)
  rw [map_mul, conjugates, Complex.star_def, Complex.mul_conj]
  apply congrArg Complex.ofReal
  have read : k = (a i * c j * Ψ (left i).1 (right j).1) *
      t ^ cubeWeightDistance weights (left i).1 (right j).1 := by
    simp [k, M, torsionTwinCrossTable, symmetricBlock]
  rw [read, map_mul, Complex.normSq_mul, unitCross, one_mul, map_pow, map_pow Complex.normSq]
  exact (tensor_weightedHamming _ weights _ _).symm

/-- The exact paired Gram reads the positive baseline in the
chosen complex embedding. -/
theorem restrictedCubePairedRowGram_realizes
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (ρ : Fin d → ℝ) (M : Matrix (Fin (l + r)) (Fin (l + r)) K)
    (embed : K →+* ℂ)
    (read : ∀ i j, embed (M (Fin.castAdd r i) (Fin.natAdd l j)) =
      (tensor ρ (left i).1 (right j).1 : ℂ))
    (i j : Fin l) :
    embed (restrictedPairedRowGram M M (crossDomains l r 1) (Fin.castAdd r i) (Fin.castAdd r j)) =
      (cubeMomentBaseline right ρ (left i).1 (left j).1 : ℂ) := by
  let v (i j : Fin l) : K := ∑ z : Fin (l + r), indicator (crossDomains l r 1) z *
    (M (Fin.castAdd r i) z * M (Fin.castAdd r j) z)
  have gram (i j : Fin l) :
      embed (v i j) = ((∑ z : Fin r, tensor ρ (left i).1 (right z).1 *
        tensor ρ (left j).1 (right z).1 : ℝ) : ℂ) := by
    unfold v
    rw [sum_indicator_right]
    simp only [map_sum, map_mul, read, Complex.ofReal_sum, Complex.ofReal_mul]
  have symmetric : v i j = v j i := by
    unfold v
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_comm (M (Fin.castAdd r i) z)]
  change embed (v i j * v j i) = _
  rw [← symmetric, ← pow_two, map_pow, gram, cubeMomentBaseline, Complex.ofReal_pow]

end SymPlGH.TwoSorted
