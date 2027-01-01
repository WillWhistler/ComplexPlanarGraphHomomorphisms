module

public import SymPlGH.Paper.Section15StepsGrades
public import SymPlGH.Paper.Section15StepsHostChannelCurrents

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.27(ii) at a wire with currents

`fine_transportedProjectionC`: the statement of `fine_transportedProjection` for a wire `U` whose boundary carries
currents `p`; the projection `V (1 ⊗ q) V^*` transported from a realisable projection `q` of `U` lies in
`End(U) ⊗ 𝒜`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Paper.StepsNumbering
  SymPlGH.Evaluation.Odd.Structure MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Fine

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

theorem fine_transportedProjectionC (i : Bool) {k : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    (wU : Fin k → Bool) (pU : Fin k → X.palette.PortCurrent) (K : Matrix (Fin k → (Fin q ⊕ Fin q)) Z ℂ) (isoK : Kᴴ * K = 1)
    (wireK : (1 : Matrix Z Z ℂ) ∈ X.palette.currentCodeMapBank wU wU pU pU K K)
    {V : Matrix (Z × fineWire d i) (fineWire d i × Z) ℂ}
    (actual : V ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore i) wU)
      (Fin.append wU (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 pU) (Fin.append pU 0) (orderedProductChart (d.F.chart i) K)
      (orderedProductChart K (d.F.chart i)))
    (source : Vᴴ * V = 1) (target : V * Vᴴ = 1)
    (carry : ∀ c : Z → ℂ, V *ᵥ (fun p => c p.2) = fun p => c p.1)
    {qU : Matrix Z Z ℂ} (hq : qU ∈ X.palette.currentCodeMapBank wU wU pU pU K K) (qherm : qUᴴ = qU)
    (qidem : qU * qU = qU) (qne : qU ≠ 0) :
    ∀ s t : Z, (Matrix.of fun x y => (V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ) (s, x) (t, y))
      ∈ fineAlgebra d i := by
  have : Nonempty (fineWire d i) := d.nonempty i
  set J := d.F.chart i
  set Q := V * ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) * Vᴴ with hQdef
  have isoJK := orderedProductChart_isometry J K (d.F.isometry i) isoK
  have h1q := X.palette.currentCodeMapBank_parallel (d.F.wire i) hq
  have h1 := X.palette.currentCodeMapBank_series (by convert isoJK) h1q actual
  have adjV := X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep actual
  have hQ := X.palette.currentCodeMapBank_series (by convert isoJK) adjV h1
  have one_q_herm : ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU)ᴴ = 1 ⊗ₖ qU := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, qherm]
  have herm : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      one_q_herm, Matrix.mul_assoc]
  have idem : Q * Q = Q := by
    rw [hQdef]
    calc V * (1 ⊗ₖ qU) * Vᴴ * (V * (1 ⊗ₖ qU) * Vᴴ) = V * ((1 ⊗ₖ qU) * (Vᴴ * V) * (1 ⊗ₖ qU)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [source, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, qidem]
  have back : ∀ c : Z → ℂ, Vᴴ *ᵥ (fun p => c p.1) = fun p => c p.2 := by
    intro c
    calc Vᴴ *ᵥ (fun p => c p.1) = Vᴴ *ᵥ (V *ᵥ fun p => c p.2) := by rw [carry]
      _ = _ := by rw [Matrix.mulVec_mulVec, source, Matrix.one_mulVec]
  have oneq : ∀ c : Z → ℂ, ((1 : Matrix (fineWire d i) (fineWire d i) ℂ) ⊗ₖ qU) *ᵥ (fun p => c p.2) =
      fun p => (qU *ᵥ c) p.2 := by
    intro c
    funext ⟨x, z⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp
  have carryQ : ∀ c : Z → ℂ, Q *ᵥ (fun p => c p.1) = fun p => (qU *ᵥ c) p.1 := by
    intro c
    rw [hQdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, back, oneq, carry]
  have tr : Q.trace = (Fintype.card (fineWire d i) : ℂ) * qU.trace := by
    rw [hQdef, Matrix.trace_mul_cycle, source, Matrix.one_mul, Matrix.trace_kronecker,
      Matrix.trace_one]
  have anchored := anchored_of_transportedProjectionC wU pU J K X.mirror X.conj X.keep X.edge X.left X.right
    (d.real i) (d.F.isometry i) isoK (d.F.wire i) wireK hQ herm idem qU qherm qidem qne carryQ tr
    (X.finite _) (X.finite _)
  intro s t
  have mpos : 0 < qU.rank := by
    rcases Nat.eq_zero_or_pos qU.rank with h | h
    · exfalso
      have t0 : (qUᴴ * qU).trace = 0 := by
        rw [qherm, qidem, trace_eq_rank_of_proj qidem, h]; simp
      rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at t0
      exact qne t0
    · exact h
  exact SupportedAnchoredExpectation.kraus_mem_commonCode (d.D i) (fun B hB => (d.common i B hB).2)
    (blockKraus Q) mpos anchored (s, t)

end Fine

end SymPlGH.Paper.Section15Steps
