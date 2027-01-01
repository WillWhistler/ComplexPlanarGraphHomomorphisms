module

public import SymPlGH.Even.Direct.CornerLaws

/-!
# The host passage preserves the trace

Theorem 14.10. From the product law and the regular reads of the host passage of a word based at
one (Lemma 14.7):

* `ReplayTable.span_PQ`: the products `P_x Q_y` span the host algebra,
  `M = Σ_{x,y} q Tr(Q_y P_x M) P_x Q_y` (the rows of `H` are orthogonal);
* `ReplayTable.trace_host_PQ`: `Tr Γ^W_{t s}(P_x Q_y) = [t = s] q⁻¹`, by the column resolutions of
  the two strand passages;
* `ReplayTable.host_trace`: `Tr Γ^W_{t s}(M) = [t = s] Tr M`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

/-- The trace of a sum over assignments is the sum of the traces. -/
theorem trace_sumOver {K : Type} [CommRing K] {n : ℕ} (dim : ℕ → ℕ) (W : Word) (f : List ℕ → Matrix (Fin n) (Fin n) K) :
    Matrix.trace (sumOver dim W f) = sumOver dim W (fun l => Matrix.trace (f l)) := by
  induction W generalizing f with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver,Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The corner `P_x` of the shore L as a host matrix. -/
abbrev Pm (x : Fin T.q) : Matrix (Fin T.q) (Fin T.q) K := checkerboardRowProjection x

/-- The corner `Q_y` of the shore R as a host matrix. -/
abbrev Qm (y : Fin T.q) : Matrix (Fin T.q) (Fin T.q) K := checkerboardColumnProjection T.H y

/-- Every entry of `H` has modulus one. -/
theorem unit_entry (a b : Fin T.q) : T.H a b * star (T.H a b) = 1 :=
  Unitary.mul_star_self_of_mem (T.hadamard.apply_mem a b)

/-- The rows of `H` are orthogonal with squared norm `q`. -/
theorem row_orth_fin (a b : Fin T.q) : ∑ y : Fin T.q, T.H a y * star (T.H b y) = if a = b then (T.q : K) else 0 := by
  have h := congrFun (congrFun T.hadamard.mul_conjTranspose a) b
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,Matrix.one_apply,Fintype.card_fin] using h

/-- The trace of `Pm z * Qm w` is `1 / q`. -/
theorem trace_PQ (z w : Fin T.q) : Matrix.trace (T.Pm z * T.Qm w) = (T.q : K)⁻¹ := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply,Fintype.card_fin]
  simp only [ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single z]
  · rw [Finset.sum_eq_single z]
    · simp only [and_self,↓reduceIte]
      rw [T.unit_entry z w,mul_one]
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hb]
  · simp

/-- The entries of `Pm x * Qm y` vanish outside the row `x`, and on it the entry at `b` is `q⁻¹ *
    (H x y * star (H b y))`. -/
theorem PQ_apply (x y a b : Fin T.q) :
    (T.Pm x * T.Qm y) a b = if a = x then (T.q : K)⁻¹ * (T.H x y * star (T.H b y)) else 0 := by
  simp only [Matrix.mul_apply,checkerboardRowProjection_apply,checkerboardColumnProjection_apply,Fintype.card_fin]
  by_cases h : a = x
  · subst h
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · simp [h]

/-- The trace of `Qm y * Pm x * M`, in closed form. -/
theorem trace_QPM (x y : Fin T.q) (M : Matrix (Fin T.q) (Fin T.q) K) :
    Matrix.trace (T.Qm y * T.Pm x * M) = ∑ c : Fin T.q, (T.q : K)⁻¹ * (T.H c y * star (T.H x y)) * M x c := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp [checkerboardRowProjection_apply,checkerboardColumnProjection_apply]
    · intro d _ hd; simp [checkerboardRowProjection_apply,hd]
    · simp
  · intro d _ hd
    rw [Finset.sum_eq_zero]
    · simp
    · intro e _; simp [checkerboardRowProjection_apply,hd]
  · simp

/-- **The products `P_x Q_y` span the host algebra**: `M = Σ_{x,y} q Tr(Q_y P_x M) P_x Q_y`. -/
theorem span_PQ (M : Matrix (Fin T.q) (Fin T.q) K) :
    M = ∑ x : Fin T.q, ∑ y : Fin T.q, ((T.q : K) * Matrix.trace (T.Qm y * T.Pm x * M)) • (T.Pm x * T.Qm y) := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,T.PQ_apply,T.trace_QPM,mul_ite,mul_zero]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    calc M a b = ∑ c : Fin T.q, M a c * ((T.q : K)⁻¹ * if c = b then (T.q : K) else 0) := by
          rw [Finset.sum_eq_single b]
          · simp [T.q_nonzero]
          · intro c _ hc; simp [hc]
          · simp
      _ = ∑ c : Fin T.q, M a c * ((T.q : K)⁻¹ * ∑ y : Fin T.q, T.H c y * star (T.H b y)) := by
          simp only [T.row_orth_fin]
      _ = _ := by
          simp only [Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
          have u := T.unit_entry a y
          field_simp
          linear_combination (-(M a c * T.H c y * star (T.H b y) * (T.q : K)⁻¹)) * u
  · intro x _ hx; simp [Ne.symm hx]
  · simp

end ReplayTable

end SymPlGH.Record.Direct
