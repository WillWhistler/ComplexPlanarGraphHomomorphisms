module

public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two facts on matrix algebras: traces and the double commutant

Used in Section 15 to identify the algebra of a selected piece with the full
matrix superalgebra of the piece.

* `exists_trace_eq`: a linear functional `f` on `M_n` with `f(XY) = f(YX)` is a multiple of the
  trace.
* `eq_top_of_commutant_trivial`: a star subalgebra of `M_n` whose commutant is the scalars is all
  of `M_n`. Proof: in the split coordinates of the Wedderburn chart
  (`adjointClosedMatrixRepresentation_compatibleSplit`, `exists_splitBlockUnitaryCoordinates`) the
  algebra is `W (⊕_a M_{d_a} ⊗ 1_{m_a}) Wᴴ`; the operators `W (⊕_a 1 ⊗ Y_a) Wᴴ` commute with it, so
  there is one block and its multiplicity is one; then `dim = d² = n²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A star subalgebra of `M_n` with trivial commutant is all of `M_n`. -/
theorem eq_top_of_commutant_trivial (S : StarSubalgebra ℂ (Matrix n n ℂ))
    (h : ∀ T : Matrix n n ℂ, (∀ X ∈ S, T * X = X * T) → ∃ c : ℂ, T = c • 1) :
    ∀ X, X ∈ S := by
  let incl : S →ₐ[ℂ] Matrix n n ℂ := S.toSubalgebra.val
  obtain ⟨r, d, nonzero, chart, stars⟩ :=
    adjointClosedMatrixRepresentation_compatibleSplit incl Subtype.val_injective
      (fun X => ⟨star X, rfl⟩)
  let rho := incl.comp chart.symm.toAlgHom
  have d_pos (a : Fin r) : 0 < d a := Nat.pos_of_ne_zero (nonzero a).out
  have starLaw (X : SplitMatrixProduct d) : rho (fun a => (X a)ᴴ) = (rho X)ᴴ := by
    let Y := chart.symm X
    have ar : chart (star Y) = fun a => (X a)ᴴ := by
      funext a
      rw [stars Y (star Y) rfl a]
      change (chart (chart.symm X) a)ᴴ = _
      rw [chart.apply_symm_apply]
    rw [← ar]
    change incl (chart.symm (chart (star Y))) = (incl Y)ᴴ
    rw [chart.symm_apply_apply]
    rfl
  have inj : Function.Injective rho := Subtype.val_injective.comp chart.symm.injective
  obtain ⟨m, W, m_pos, iso, coiso, split⟩ := exists_splitBlockUnitaryCoordinates d rho starLaw d_pos inj
  -- the operators `W (⊕ 1 ⊗ Y_a) Wᴴ` lie in the commutant
  have commutant (Y : (a : Fin r) → Matrix (Fin (m a)) (Fin (m a)) ℂ) :
      ∃ c : ℂ, Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ Y a) =
        c • (1 : Matrix _ _ ℂ) := by
    obtain ⟨c, hc⟩ := h (W * Matrix.blockDiagonal' (fun a => (1 : Matrix (Fin (d a)) (Fin (d a)) ℂ) ⊗ₖ Y a) * Wᴴ)
      (by
        intro X hX
        obtain ⟨Z, rfl⟩ : ∃ Z, rho Z = X := ⟨chart ⟨X, hX⟩, by
          change incl (chart.symm (chart ⟨X, hX⟩)) = X
          rw [chart.symm_apply_apply]; rfl⟩
        rw [split Z]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, iso, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.blockDiagonal' _), ← Matrix.mul_assoc (Matrix.blockDiagonal' _),
          ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
        congr 3
        funext a
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_one])
    refine ⟨c, ?_⟩
    have := congrArg (fun T => Wᴴ * T * W) hc
    simp only [Matrix.mul_assoc] at this
    rwa [iso, Matrix.mul_one, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, iso] at this
  -- one block
  have oneBlock (a b : Fin r) : b = a := by
    by_contra hba
    obtain ⟨c, hc⟩ := commutant (fun b' => if b' = a then 1 else 0)
    have e1 := congrFun (congrFun hc ⟨a, (⟨0, d_pos a⟩, ⟨0, m_pos a⟩)⟩) ⟨a, (⟨0, d_pos a⟩, ⟨0, m_pos a⟩)⟩
    have e2 := congrFun (congrFun hc ⟨b, (⟨0, d_pos b⟩, ⟨0, m_pos b⟩)⟩) ⟨b, (⟨0, d_pos b⟩, ⟨0, m_pos b⟩)⟩
    simp [blockDiagonal'_apply_eq, hba] at e1 e2
    rw [← e1] at e2
    exact one_ne_zero e2.symm
  -- multiplicity one
  have multOne (b : Fin r) : m b = 1 := by
    by_contra hb
    have h1 : 1 < m b := by have := m_pos b; omega
    obtain ⟨c, hc⟩ := commutant (fun b' => if h : 1 < m b' then single ⟨0, by omega⟩ ⟨1, h⟩ 1 else 0)
    have e1 := congrFun (congrFun hc ⟨b, (⟨0, d_pos b⟩, ⟨0, m_pos b⟩)⟩) ⟨b, (⟨0, d_pos b⟩, ⟨0, m_pos b⟩)⟩
    have e2 := congrFun (congrFun hc ⟨b, (⟨0, d_pos b⟩, ⟨0, m_pos b⟩)⟩) ⟨b, (⟨0, d_pos b⟩, ⟨1, h1⟩)⟩
    simp [blockDiagonal'_apply_eq, h1] at e1 e2
  -- dimensions
  have cardEq : Fintype.card n = Fintype.card (SplitBlockCarrier d m) := by
    apply le_antisymm
    · calc Fintype.card n = (W * Wᴴ).rank := by rw [coiso, rank_one]
        _ ≤ W.rank := rank_mul_le_left _ _
        _ ≤ _ := rank_le_card_width _
    · calc Fintype.card (SplitBlockCarrier d m) = (Wᴴ * W).rank := by rw [iso, rank_one]
        _ ≤ Wᴴ.rank := rank_mul_le_left _ _
        _ ≤ _ := rank_le_card_width _
  have finS : Module.finrank ℂ S = ∑ a, d a * d a := by
    rw [chart.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix]
  have cardCarrier : Fintype.card (SplitBlockCarrier d m) = ∑ a, d a * m a := by
    simp [SplitBlockCarrier, Fintype.card_sigma, Fintype.card_prod]
  intro X
  by_cases hr : r = 0
  · have : IsEmpty n := by
      rw [← Fintype.card_eq_zero_iff, cardEq, cardCarrier]
      subst hr; simp
    have : X = 0 := Subsingleton.elim _ _
    rw [this]; exact S.zero_mem
  obtain ⟨a₀⟩ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩
  have sumOne (f : Fin r → ℕ) : ∑ a, f a = f a₀ :=
    Finset.sum_eq_single a₀ (fun b _ hb => absurd (oneBlock a₀ b) hb) (by simp)
  have top : Subalgebra.toSubmodule S.toSubalgebra = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_matrix]
    change Module.finrank ℂ S = _
    rw [finS, sumOne, cardEq, cardCarrier, sumOne, multOne, mul_one, Module.finrank_self, mul_one]
  have : X ∈ Subalgebra.toSubmodule S.toSubalgebra := top ▸ Submodule.mem_top
  exact this

end SymPlGH.Algebra.SuperStar
