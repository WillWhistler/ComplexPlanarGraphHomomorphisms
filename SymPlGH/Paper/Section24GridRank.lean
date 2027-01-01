module

public import SymPlGH.Paper.GridRankBound

/-!
# The rank of the modulus (Theorem 24.2)

Theorem 24.2 of the paper: for a symmetric matrix `A` without magnitudes whose
problem is not `#P`-hard, the data of the factorisation can be chosen with one
bit vector, one index and one phase for a colour as a row and as a column and a
symmetric Hadamard factor, and `rank |A| = 2^{e'}`, where `e'` is the number of
couplings `κ_j` with `|κ_j| ≠ 1`.

At a grid the modulus is `|c|` times the pullback, along the word map, of the
tensor product of the matrices `[[1, |κ_j|], [|κ_j|, 1]]`. The factors with
`|κ_j| = 1` are the all-ones matrix and drop out; the others are invertible,
since `|κ_j|² ≠ 1`, and so is their tensor product (`isingModulus_mul_inverse`).
The word map takes every bit vector, so the modulus contains the tensor product
as a submatrix and factors through it (`symmetricGrid_rank_norm_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.GridRank

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Assembly SymPlGH.GHStatement
  PlanarCounting.Statement
open scoped BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The modulus `∏_j |κ_j|^{[s_j ≠ u_j]}` of an Ising product on the bits `S`. -/
def isingModulus (ρ : S → ℝ) : Matrix (S → Fin 2) (S → Fin 2) ℝ :=
  fun s u => ∏ j, if s j = u j then 1 else ρ j

/-- The inverse of `isingModulus` when no `ρ_j` is `±1`. -/
def isingModulusInv (ρ : S → ℝ) : Matrix (S → Fin 2) (S → Fin 2) ℝ :=
  fun s u => ∏ j, (if s j = u j then 1 else -ρ j) / (1 - ρ j ^ 2)

theorem two_by_two (r : ℝ) (hr : 1 - r ^ 2 ≠ 0) (a c : Fin 2) :
    (∑ b : Fin 2, (if a = b then 1 else r) * ((if b = c then 1 else -r) / (1 - r ^ 2))) =
      if a = c then 1 else 0 := by
  rw [Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;> simp <;> field_simp <;> ring

theorem isingModulus_mul_inverse (ρ : S → ℝ) (hρ : ∀ j, 1 - ρ j ^ 2 ≠ 0) :
    isingModulus ρ * isingModulusInv ρ = 1 := by
  ext s t
  simp only [Matrix.mul_apply, isingModulus, isingModulusInv]
  have e : (∑ u : S → Fin 2, (∏ j, if s j = u j then (1 : ℝ) else ρ j) *
      ∏ j, (if u j = t j then 1 else -ρ j) / (1 - ρ j ^ 2)) =
      ∏ j, ∑ b : Fin 2, (if s j = b then (1 : ℝ) else ρ j) *
        ((if b = t j then 1 else -ρ j) / (1 - ρ j ^ 2)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.prod_mul_distrib]
  rw [e]
  simp only [two_by_two _ (hρ _)]
  rw [Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **Theorem 24.2, the rank of the modulus, at a grid**: for a symmetric grid
of `D` on a nonempty set of colours, the rank of the matrix of the absolute
values of the entries of `D` is `2^{e'}`, `e'` the number of couplings whose
absolute value is not `1`. -/
theorem symmetricGrid_rank_norm_eq {q : ℕ} {D : Fin q → Fin q → ℂ} (G : SymmetricGrid D)
    (x0 : Fin q) :
    (Matrix.of fun x y => ‖D x y‖).rank =
      2 ^ (Finset.univ.filter fun j => ‖G.coupling j‖ ≠ 1).card := by
  classical
  let T := {j : Fin G.bits // ‖G.coupling j‖ ≠ 1}
  let ρ : T → ℝ := fun j => ‖G.coupling j.1‖
  let w : Fin q → T → Fin 2 := fun x j => G.word x j.1
  let M : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun x y => ‖D x y‖
  have hcard : Fintype.card (T → Fin 2) =
      2 ^ (Finset.univ.filter fun j => ‖G.coupling j‖ ≠ 1).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype]
  -- the entries of the modulus
  have hentry : ∀ x y, M x y = ‖G.scale‖ * isingModulus ρ (w x) (w y) := by
    intro x y
    simp only [M, Matrix.of_apply, G.entry x y, norm_mul,
      GridRankBound.norm_of_isTorsion (G.phase_torsion x),
      GridRankBound.norm_of_isTorsion (G.phase_torsion y),
      GridRankBound.norm_of_isTorsion (G.core_torsion _ _), mul_one, isingModulus, gridFactor,
      norm_prod]
    congr 1
    have h1 : (∏ j, ‖if G.word x j = G.word y j then (1 : ℂ) else G.coupling j‖) =
        ∏ j, (if G.word x j = G.word y j then (1 : ℝ) else ‖G.coupling j‖) :=
      Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [h1, ← Finset.prod_filter_of_ne (p := fun j => ‖G.coupling j‖ ≠ 1)]
    · exact Finset.prod_subtype _ (fun j => by simp) _
    · intro j _ hj
      by_contra hc
      apply hj
      split_ifs
      · rfl
      · exact hc
  -- the upper bound
  have upper : M.rank ≤ Fintype.card (T → Fin 2) := by
    let Pm : Matrix (Fin q) (T → Fin 2) ℝ := Matrix.of fun x s => if w x = s then 1 else 0
    let N : Matrix (T → Fin 2) (Fin q) ℝ := Matrix.of fun s y => ‖G.scale‖ * isingModulus ρ s (w y)
    have hPN : M = Pm * N := by
      ext x y
      rw [Matrix.mul_apply, hentry]
      simp only [Pm, N, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (w x) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hPN]
    exact (Matrix.rank_mul_le_left Pm N).trans (Matrix.rank_le_card_width Pm)
  -- a section of the word map
  have onto : ∀ s : T → Fin 2, ∃ x, w x = s := by
    intro s
    let full : Fin G.bits → Fin 2 := fun j => if h : ‖G.coupling j‖ ≠ 1 then s ⟨j, h⟩ else 0
    have pos : 0 < Fintype.card {x // G.label x = G.label x0 ∧ G.word x = full} := by
      rw [G.card]; exact G.size_pos
    obtain ⟨⟨x, -, hx⟩⟩ := Fintype.card_pos_iff.mp pos
    refine ⟨x, funext fun j => ?_⟩
    simp only [w, hx, full, dif_pos j.2]
    rfl
  choose σ hσ using onto
  -- the lower bound: the modulus contains `|c|` times `isingModulus`
  have hscale : ‖G.scale‖ ≠ 0 := norm_ne_zero_iff.mpr G.scale_ne_zero
  have hρ : ∀ j, 1 - ρ j ^ 2 ≠ 0 := by
    intro j h
    have hnn : 0 ≤ ρ j := norm_nonneg _
    have : ρ j = 1 := by nlinarith [sq_nonneg (ρ j - 1)]
    exact j.2 this
  let R : Matrix (T → Fin 2) (Fin q) ℝ := Matrix.of fun s x => if x = σ s then 1 else 0
  let C : Matrix (Fin q) (T → Fin 2) ℝ := Matrix.of fun x s => if x = σ s then 1 else 0
  have hsub : R * M * C = ‖G.scale‖ • isingModulus ρ := by
    ext s t
    simp only [Matrix.mul_apply, R, C, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hentry, hσ, hσ, Matrix.smul_apply, smul_eq_mul]
  have hunit : (‖G.scale‖ • isingModulus ρ) * ((‖G.scale‖)⁻¹ • isingModulusInv ρ) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hscale, one_smul,
      isingModulus_mul_inverse ρ hρ]
  have hrank : (‖G.scale‖ • isingModulus ρ).rank = Fintype.card (T → Fin 2) :=
    Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hunit))
  have lower : Fintype.card (T → Fin 2) ≤ M.rank := by
    rw [← hrank, ← hsub]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  change M.rank = _
  rw [← hcard]
  exact le_antisymm upper lower

/-- **Theorem 24.2**: at a lifted ordinary edge whose problem is not `#P`-hard
there is a symmetric grid (one bit vector, one index and one phase for a colour
as a row and as a column, a symmetric root-of-unity Hadamard core, couplings
`≠ 0, ±1`, and the sign law), and `rank |A| = 2^{e'}` with `e'` the number of
its couplings whose absolute value is not `1`. -/
theorem symmetricGrid_and_rank_eq_core {q : ℕ} (P : Presentation q)
    (lifted : (EdgeProblem.ordinary P).Lifted)
    (notHard : ¬ IsTuringHard (EdgeProblem.ordinary P).member.2) :
    ∃ G : SymmetricGrid (EdgeProblem.entry (.ordinary P)),
      (Matrix.of fun x y => ‖EdgeProblem.entry (.ordinary P) x y‖).rank =
        2 ^ (Finset.univ.filter fun j => ‖G.coupling j‖ ≠ 1).card := by
  obtain ⟨G⟩ := SymPlGH.Assembly.gridStructure (.ordinary P) lifted notHard
  exact ⟨G, symmetricGrid_rank_norm_eq G ⟨0, lifted.1⟩⟩

end SymPlGH.Paper.GridRank
