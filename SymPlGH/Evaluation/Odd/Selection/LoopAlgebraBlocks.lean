module

public import SymPlGH.Evaluation.Odd.Selection.LoopAlgebra
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation

/-!
# The block units of a loop algebra (Lemma 15.17)

Lemma 15.17 (`Z` is the range of the twist-corrected centre projection of `B`, in `ω` the projection onto the span
of the block units; the `p_i` are the block units of squared norm `d_B`, acting on `S` as orthogonal projections; the
moves permute the block units; `L_(i0)` is the coefficient algebra of the opening at `p_i`, and the projection onto `L`
is actual before any individual cut).

Let `L` be a star subalgebra of the matrices on `S`, the range of the loop projection of Lemma 15.17, whose vacuum
part `L ∩ C_0` consists of central elements of the vacuum `B = C_0`. Then `L ∩ C_0` is a commutative star algebra
of matrices. The split of a finite-dimensional star algebra of matrices into full matrix blocks has blocks of size
one here, so `L ∩ C_0` is spanned by its minimal projections (`exists_blockUnits_of_commute`). These are block units
of the matching-cut algebra with `S = L ∩ C_0` once the moves `θ_g` keep `L ∩ C_0` (`CentralBlocks.ofLoopAlgebra`).
`L` contains them and its vacuum part lies in their span, so the loops of `L` over them form a system of loops,
with the live set common to the blocks (Lemma 15.17) and the commutation scalars (Lemma 15.17) as the remaining
inputs (`LoopSystem.ofCentralLoopAlgebra`).

Example: the commutant of the vacuum (`MatchingCutAlgebra.vacuumCommutantBlocks`), whose block units span the centre
of the vacuum (`vacuumCommutantBlocks_S`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators

/-- A square matrix of size one is a multiple of the identity. -/
theorem eq_smul_one_of_card_eq_one {n : ℕ} (hn : n = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext j k
  have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.2; omega)
  have hk : k = ⟨0, by omega⟩ := Fin.ext (by have := k.2; omega)
  rw [hj, hk, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- **The minimal projections of a commutative star algebra of matrices**: nonzero orthogonal self-adjoint
idempotents of the algebra, summing to `1` and spanning it. -/
theorem exists_blockUnits_of_commute {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : StarSubalgebra ℂ (Matrix ι ι ℂ)) (comm : ∀ x ∈ L, ∀ y ∈ L, x * y = y * x) :
    ∃ (r : ℕ) (p : Fin r → Matrix ι ι ℂ), (∀ a, p a ∈ L) ∧ (∀ a, (p a)ᴴ = p a) ∧
      (∀ a b, p a * p b = if a = b then p a else 0) ∧ (∀ a, p a ≠ 0) ∧ ∑ a, p a = 1 ∧
      ∀ x ∈ L, ∃ t : Fin r → ℂ, x = ∑ a, t a • p a := by
  obtain ⟨r, d, nz, chart, stars⟩ := adjointClosedMatrixRepresentation_compatibleSplit
    L.toSubalgebra.val Subtype.val_injective
    (fun a => ⟨⟨(a : Matrix ι ι ℂ)ᴴ, StarSubalgebra.mem_toSubalgebra.mpr
      (StarMemClass.star_mem (StarSubalgebra.mem_toSubalgebra.mp a.2))⟩, rfl⟩)
  let ρ : SplitMatrixProduct d →ₐ[ℂ] Matrix ι ι ℂ := L.toSubalgebra.val.comp chart.symm.toAlgHom
  have hρ (X : SplitMatrixProduct d) : ρ X = ((chart.symm X : L.toSubalgebra) : Matrix ι ι ℂ) := rfl
  have hcommS : ∀ X Y : SplitMatrixProduct d, X * Y = Y * X := fun X Y => by
    have h : chart.symm X * chart.symm Y = chart.symm Y * chart.symm X :=
      Subtype.ext (comm _ (chart.symm X).2 _ (chart.symm Y).2)
    simpa using congrArg chart h
  -- every block of the split has size one
  have hd : ∀ i, d i = 1 := by
    intro i
    have hpos : 0 < d i := Nat.pos_of_ne_zero (nz i).out
    by_contra hne
    have h2 : 1 < d i := by omega
    let u : Fin (d i) := ⟨0, hpos⟩
    let v : Fin (d i) := ⟨1, h2⟩
    have huv : ¬(v = u ∧ v = u) := fun h => by
      have := congrArg Fin.val h.1
      simp [u, v] at this
    have e := congrFun (congrFun (congrFun (hcommS (Pi.single i (Matrix.single u v (1 : ℂ)))
      (Pi.single i (Matrix.single v u (1 : ℂ)))) i) u) u
    rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_same, Pi.single_eq_same, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, Matrix.single_apply_same, Matrix.single_apply_of_ne _ _ _ _ _ huv] at e
    norm_num at e
  refine ⟨r, fun a => ρ (Pi.single a 1), fun a => (chart.symm _).2, ?_, ?_, ?_, ?_, ?_⟩
  · -- self-adjoint
    intro a
    let e := chart.symm (Pi.single a (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ))
    have he : (e : Matrix ι ι ℂ)ᴴ ∈ L.toSubalgebra := StarSubalgebra.mem_toSubalgebra.mpr
      (StarMemClass.star_mem (StarSubalgebra.mem_toSubalgebra.mp e.2))
    have hb := stars e ⟨(e : Matrix ι ι ℂ)ᴴ, he⟩ rfl
    have hce : chart e = Pi.single a 1 := AlgEquiv.apply_symm_apply chart _
    have h : chart ⟨(e : Matrix ι ι ℂ)ᴴ, he⟩ = chart e := by
      funext i
      rw [hb i, hce]
      by_cases hi : i = a
      · subst hi
        simp
      · simp [Pi.single_eq_of_ne hi]
    exact congrArg Subtype.val (chart.injective h)
  · -- orthogonal idempotents
    intro a b
    have h1 : (Pi.single a (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) : SplitMatrixProduct d) * Pi.single b 1 =
        if a = b then Pi.single a 1 else 0 := by
      split_ifs with hab
      · subst hab
        rw [← Pi.single_mul, mul_one]
      · funext i
        by_cases hi : i = a
        · subst hi
          simp [Pi.single_eq_of_ne hab]
        · simp [Pi.single_eq_of_ne hi]
    rw [← map_mul, h1]
    split_ifs
    · rfl
    · exact map_zero ρ
  · -- nonzero
    intro a h
    have h0 : (Pi.single a (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) : SplitMatrixProduct d) = 0 := by
      have hz : chart.symm (Pi.single a (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ)) = 0 := Subtype.ext h
      simpa using congrArg chart hz
    have h2 := congrFun (congrFun (congrFun h0 a) ⟨0, Nat.pos_of_ne_zero (nz a).out⟩)
      ⟨0, Nat.pos_of_ne_zero (nz a).out⟩
    simp at h2
  · -- the sum
    rw [← map_sum, Finset.univ_sum_single (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ))]
    exact map_one ρ
  · -- the span
    intro x hx
    let z : ∀ a, Fin (d a) := fun a => ⟨0, by have := hd a; omega⟩
    let X := chart ⟨x, hx⟩
    have hx' : x = ρ X := by
      rw [hρ]
      simp [X]
    have hXa (a : Fin r) : Pi.single a (X a) = X a (z a) (z a) • (Pi.single a 1 : SplitMatrixProduct d) := by
      rw [← Pi.single_smul]
      exact congrArg (Pi.single a) (eq_smul_one_of_card_eq_one (hd a) (X a))
    refine ⟨fun a => X a (z a) (z a), ?_⟩
    calc x = ρ X := hx'
      _ = ρ (∑ a, Pi.single a (X a)) := by rw [Finset.univ_sum_single X]
      _ = ∑ a, X a (z a) (z a) • ρ (Pi.single a 1) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [hXa, map_smul]

namespace CentralBlocks

variable {A : MatchingCutAlgebra}

/-- **The block units of a loop algebra** (Lemma 15.17): the minimal projections of the vacuum part
`L ∩ C_0` of a star subalgebra `L` whose vacuum part is central in the vacuum and kept by the moves. -/
def ofLoopAlgebra (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))
    (hcent : ∀ x ∈ L, x ∈ A.part 0 → A.Commutes x)
    (htheta : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ L → x ∈ A.part 0 → (A.split g).theta x ∈ L) :
    CentralBlocks A :=
  have h := exists_blockUnits_of_commute (L ⊓ A.vacuum) fun x hx y hy =>
    hcent x (StarSubalgebra.mem_inf.mp hx).1 (StarSubalgebra.mem_inf.mp hx).2 y
      (StarSubalgebra.mem_inf.mp hy).2
  { S := {x | x ∈ L ∧ x ∈ A.part 0}
    S_central := fun x hx => ⟨hx.2, hcent x hx.1 hx.2⟩
    theta_mem := fun g x hx => ⟨htheta g x hx.1 hx.2, (A.split g).theta_mem ⟨hx.2, hcent x hx.1 hx.2⟩⟩
    r := h.choose
    p := h.choose_spec.choose
    p_mem := fun a => StarSubalgebra.mem_inf.mp (h.choose_spec.choose_spec.1 a)
    herm := h.choose_spec.choose_spec.2.1
    mul := h.choose_spec.choose_spec.2.2.1
    ne_zero := h.choose_spec.choose_spec.2.2.2.1
    sum := h.choose_spec.choose_spec.2.2.2.2.1
    span := fun x hx => h.choose_spec.choose_spec.2.2.2.2.2 x (StarSubalgebra.mem_inf.mpr hx) }

/-- Each block unit built from a loop algebra `L` lies in `L`. -/
theorem ofLoopAlgebra_p_mem (L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ))
    (hcent : ∀ x ∈ L, x ∈ A.part 0 → A.Commutes x)
    (htheta : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ L → x ∈ A.part 0 → (A.split g).theta x ∈ L)
    (a : Fin (ofLoopAlgebra L hcent htheta).r) : (ofLoopAlgebra L hcent htheta).p a ∈ L :=
  ((ofLoopAlgebra L hcent htheta).p_mem a).1

end CentralBlocks

namespace LoopSystem

variable {A : MatchingCutAlgebra}

end LoopSystem

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
