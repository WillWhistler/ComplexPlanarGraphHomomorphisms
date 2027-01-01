module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapRootStates
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.SelectedTransport
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjointTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The traces of the reduced operators at the root are squared norms in the record field

See Section 15. The trace of
the reduced operator of a state is its squared norm. The passage through the letters on the left of a cap is
unitary (`wordPassage_cinv_eq_adj`), so it keeps the norm, and the norm of a vector over the record field read
in `ℂ` is the image of `Σ_q v_q · conj v_q` (`normSqL`), the conjugation of the field being complex conjugation
under the embedding (`laws.conj_embedding`). So the trace of the reduced operator before the `j`-th cap is the
image of the squared norm of the state of the spine before that cap (`spineState`, `trace_spineM`), and the
trace of `M_z` at the root (`capMH`) is the image of the sum over the columns of `L_h` of these norms
(`trace_capMH`): the squared norm `Tr(t_j(z) L_h t_j(z)^*)` of Lemma 15.23.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.States SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation

section Traces

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

/-- The trace of the reduced operator of a tripartite state is its squared norm. -/
theorem trace_reducedOperator (t : A × B × C → ℂ) :
    (reducedOperator t).trace = ∑ a, ∑ b, ∑ c, t (a, b, c) * star (t (a, b, c)) := by
  simp only [Matrix.trace, Matrix.diag_apply, reducedOperator, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- Keying a state keeps the trace of its reduced operator. -/
theorem trace_reducedOperator_keyState_self {Κ Λ : Type} [Fintype Κ] [DecidableEq Κ] [Fintype Λ]
    [DecidableEq Λ] (key : Κ) (lab₀ : Λ) (t : A × B × C → ℂ) :
    (reducedOperator (keyState key lab₀ t)).trace = (reducedOperator t).trace := by
  rw [trace_reducedOperator, trace_reducedOperator]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type, keyState]
  rw [Finset.sum_eq_single key (fun κ _ hκ => by simp [hκ]) (by simp)]
  rw [Finset.sum_eq_single lab₀ (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- Padding a state keeps the trace of its reduced operator. -/
theorem trace_reducedOperator_padState_self {N : ℕ} (e : B ↪ Fin N) (t : A × B × C → ℂ) :
    (reducedOperator (padState e t)).trace = (reducedOperator t).trace := by
  classical
  rw [trace_reducedOperator, trace_reducedOperator]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (f := fun b c => t (a, b, c) * star (t (a, b, c)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : ∑ i : Fin N, padState e t (a, i, c) * star (padState e t (a, i, c)) =
      ∑ b, padState e t (a, e b, c) * star (padState e t (a, e b, c)) := by
    rw [← Finset.sum_map Finset.univ e (fun i => padState e t (a, i, c) * star (padState e t (a, i, c)))]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
    have h0 : padState e t (a, i, c) = 0 := by
      simp only [padState]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : e b ≠ i := fun h => hi (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, h⟩)
      simp [this]
    rw [h0, zero_mul]
  rw [h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [padState_apply]

end Traces

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The squared norm of a vector over the record field**: `Σ_q v_q · conj v_q`. -/
def normSqL {V : Type} [Fintype V] (v : V → L.K) : L.K := ∑ q, v q * R.conj (v q)

variable {R}

include laws in
/-- The complex embedding of a squared norm in the record field is the sum of squared absolute values. -/
theorem emb_normSqL {V : Type} [Fintype V] (v : V → L.K) :
    L.complexEmbedding (R.normSqL v) = ∑ q, L.complexEmbedding (v q) * Star.star (L.complexEmbedding (v q)) := by
  simp only [normSqL, map_sum, map_mul, laws.conj_embedding]
  rfl

/-- A matrix whose adjoint is a left inverse keeps the squared norm. -/
theorem normSqL_mulVec {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] (U : Matrix W V L.K)
    (hU : R.adj U * U = 1) (v : V → L.K) : R.normSqL (U *ᵥ v) = R.normSqL v := by
  simp only [normSqL, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ a, ∑ b, v b * R.conj (v a) * ∑ p, R.conj (U p a) * U p b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ a, v a * R.conj (v a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · have h := congrFun (congrFun hU a) a
          simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
            Matrix.one_apply_eq] at h
          rw [h, mul_one]
        · intro b _ hb
          have h := congrFun (congrFun hU a) b
          simp only [Matrix.mul_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply,
            Matrix.one_apply_ne (Ne.symm hb)] at h
          rw [h, mul_zero]
        · simp

/-- **The passed state has the squared norm of the state.** -/
theorem trace_reducedOperator_passedState (l u r : List (Fin R.letters))
    (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K) :
    (reducedOperator (R.passedState laws l u r v)).trace = L.complexEmbedding (R.normSqL v) := by
  classical
  rw [trace_reducedOperator, emb_normSqL laws]
  have hU : R.adj (passFirst (wordPassage (R.refPassage laws) l) (WordIdx R.letterDim u)) *
      passFirst (wordPassage (R.refPassage laws) l) (WordIdx R.letterDim u) = 1 := by
    rw [R.adj_passFirst _ (R.unitary_word laws l), passFirstInv_mul]
  set w : WordIdx R.letterDim r → R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u) → L.K :=
    fun z q => v (q.1, (appendEquiv R.letterDim (l ++ u) r).symm ((appendEquiv R.letterDim l u).symm q.2, z))
    with hw
  have key : ∀ z : WordIdx R.letterDim r,
      ∑ a, ∑ b, R.passedState laws l u r v (a, b, z) * Star.star (R.passedState laws l u r v (a, b, z)) =
        L.complexEmbedding (R.normSqL (w z)) := by
    intro z
    rw [← normSqL_mulVec _ hU, emb_normSqL laws, Fintype.sum_prod_type]
    rfl
  let e : (R.Reg × (WordIdx R.letterDim l × WordIdx R.letterDim u)) × WordIdx R.letterDim r ≃
      R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) :=
    { toFun := fun p => (p.1.1, (appendEquiv R.letterDim (l ++ u) r).symm ((appendEquiv R.letterDim l u).symm p.1.2, p.2))
      invFun := fun q => ((q.1, appendEquiv R.letterDim l u ((appendEquiv R.letterDim (l ++ u) r) q.2).1),
        ((appendEquiv R.letterDim (l ++ u) r) q.2).2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  calc _ = ∑ c, ∑ a, ∑ b, R.passedState laws l u r v (a, b, c) * Star.star (R.passedState laws l u r v (a, b, c)) := by
        conv_lhs => enter [2, a]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ c, L.complexEmbedding (R.normSqL (w c)) := Finset.sum_congr rfl fun c _ => key c
    _ = ∑ q, L.complexEmbedding (v q) * Star.star (L.complexEmbedding (v q)) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [emb_normSqL laws]
        rfl

variable (R) in
/-- **The state of the spine before its `j`-th layer.** -/
def spineState : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v),
    Expr.Labels R.Perms R.readerCount c → (R.Reg × WordIdx R.letterDim u → L.K) → ℕ →
      Σ w : List (Fin R.letters), (R.Reg × WordIdx R.letterDim w → L.K)
  | u, _, _, _, x, 0 => ⟨u, x⟩
  | _, _, .comp m rest, ℓ, x, j + 1 => spineState rest ℓ.2.2 (R.spineNext laws m rest ℓ x) j
  | u, _, _, _, x, _ + 1 => ⟨u, x⟩

section Tuples

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

end Tuples

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
