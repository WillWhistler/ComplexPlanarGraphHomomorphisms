module

public import SymPlGH.Evaluation.Ordinary.ProbeChargeGroup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport is a unitary of the aggregate probe, on pair coordinates

Lemma 17.8: `T_w` is unitary. On the pair the transport is the
matrix `T = transportMatrix c t`; its adjoint acts as `X ↦ Σ_y W_yᵀ X conj(W_y)`
(`transportMatrix_adj_mulVec`), which also preserves the aggregate probe (`probeTransportAdj_mem`,
from the code charge of the blocks). With the pinching `P`: `T P = P T P`, `T* P = P T* P`,
`T* T P = P` and `T T* P = P` (`transport_pinch_laws`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural
open Matrix ChannelProjection
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}

/-- The adjoint of the transport, `X ↦ Σ_y W_yᵀ X conj(W_y)`. -/
def probeTransportAdj (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ y, (cableBlock c t y)ᵀ * X * (cableBlock c t y).map star

/-- The adjoint transport matrix acts on entry vectors as the adjoint probe transport. -/
theorem transportMatrix_adj_mulVec (X : Matrix (Fin n) (Fin n) ℂ) :
    (transportMatrix c t)ᴴ *ᵥ entries X = entries (probeTransportAdj c t X) := by
  funext p
  obtain ⟨a', b'⟩ := p
  simp only [transportMatrix, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Prod.swap, cableChannel_apply, entries, probeTransportAdj,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, cableBlock,
    Matrix.of_apply, star_sum, star_mul', star_star, Fintype.sum_prod_type, Finset.sum_mul]
  rw [sum_rot3 (fun i j y => star (cableW c t (y, j) b') * cableW c t (y, i) a' * X i j)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The adjoint transport preserves the aggregate probe.** -/
theorem probeTransportAdj_mem (hK : KrausProbeLaws C (cableBlock c t))
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : probeTransportAdj c t X ∈ probeComm C := by
  obtain ⟨σ, hσ⟩ := hK.perm
  -- the transpose is `Σ_y W_y* Xᵀ W_y`
  have e : (probeTransportAdj c t X)ᵀ = ∑ y, (cableBlock c t y)ᴴ * Xᵀ * cableBlock c t y := by
    simp only [probeTransportAdj, Matrix.transpose_sum, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : ((cableBlock c t y).map star)ᵀ = (cableBlock c t y)ᴴ := rfl
    rw [h, Matrix.mul_assoc]
  have hXt := probeComm_transpose transpose hX
  have hmem : ∑ y, (cableBlock c t y)ᴴ * Xᵀ * cableBlock c t y ∈ probeComm C := by
    intro b
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    have adj : (cableBlock c t y)ᴴ * C.P (σ b) = C.P b * (cableBlock c t y)ᴴ := by
      have := congrArg Matrix.conjTranspose (hσ y b)
      simp only [Matrix.conjTranspose_mul, C.herm] at this
      exact this.symm
    calc C.P b * ((cableBlock c t y)ᴴ * Xᵀ * cableBlock c t y)
        = (C.P b * (cableBlock c t y)ᴴ) * Xᵀ * cableBlock c t y := by simp only [Matrix.mul_assoc]
      _ = (cableBlock c t y)ᴴ * (C.P (σ b) * Xᵀ) * cableBlock c t y := by
          rw [← adj]; simp only [Matrix.mul_assoc]
      _ = (cableBlock c t y)ᴴ * Xᵀ * (C.P (σ b) * cableBlock c t y) := by
          rw [hXt (σ b)]; simp only [Matrix.mul_assoc]
      _ = (cableBlock c t y)ᴴ * Xᵀ * cableBlock c t y * C.P b := by
          rw [← hσ y b]; simp only [Matrix.mul_assoc]
  have h2 := probeComm_transpose transpose hmem
  rw [← e, Matrix.transpose_transpose] at h2
  exact h2

/-- A matrix with zero Hilbert–Schmidt norm is zero. -/
theorem entries_eq_zero_of_inner {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∑ a, ∑ b, star (X a b) * X a b = 0) : X = 0 := by
  have hn : ∀ a b, star (X a b) * X a b = ((Complex.normSq (X a b) : ℝ) : ℂ) := fun a b => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn] at h
  have h' : (∑ a, ∑ b, Complex.normSq (X a b) : ℝ) = 0 := by exact_mod_cast h
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun a => ∑ b, Complex.normSq (X a b))
    (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)).mp h' a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun b => Complex.normSq (X a b)) (fun b _ => Complex.normSq_nonneg _)).mp h1 b
    (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp h2

/-- The inner product of entry vectors is the Hilbert–Schmidt inner product. -/
theorem inner_entries (X Z : Matrix (Fin n) (Fin n) ℂ) :
    star (entries X) ⬝ᵥ entries Z = ∑ a, ∑ b, star (X a b) * Z a b := by
  simp only [dotProduct, entries, Pi.star_apply, Fintype.sum_prod_type]

/-- **The adjoint transport inverts the transport on the aggregate probe.** -/
theorem probeTransportAdj_transport (hK : KrausProbeLaws C (cableBlock c t))
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : probeTransportAdj c t (probeTransport c t X) = X := by
  set d := probeTransportAdj c t (probeTransport c t X) - X with hd
  have hdmem : d ∈ probeComm C :=
    Submodule.sub_mem _ (probeTransportAdj_mem hK transpose (probeTransport_mem hK transpose hX)) hX
  have hadj : ∀ Z W : Matrix (Fin n) (Fin n) ℂ,
      ∑ a, ∑ b, star (Z a b) * probeTransportAdj c t W a b =
        ∑ a, ∑ b, star (probeTransport c t Z a b) * W a b := by
    intro Z W
    rw [← inner_entries, ← inner_entries, ← transportMatrix_adj_mulVec, ← transportMatrix_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  have h0 : ∑ a, ∑ b, star (d a b) * d a b = 0 := by
    have e1 := hadj d (probeTransport c t X)
    rw [probeTransport_inner hK transpose d hX] at e1
    have e2 : ∀ a b, star (d a b) * d a b = star (d a b) *
        probeTransportAdj c t (probeTransport c t X) a b - star (d a b) * X a b := fun a b => by
      rw [hd, Matrix.sub_apply, mul_sub]
    simp only [e2, Finset.sum_sub_distrib, e1, sub_self]
  exact sub_eq_zero.mp (entries_eq_zero_of_inner h0)

/-- **The transport inverts the adjoint transport on the aggregate probe.** -/
theorem probeTransport_transportAdj (hK : KrausProbeLaws C (cableBlock c t))
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : probeTransport c t (probeTransportAdj c t X) = X := by
  have hmem : ∀ X ∈ probeComm C, probeTransportₗ c t X ∈ probeComm C :=
    fun X hX => probeTransport_mem hK transpose hX
  have hinj : ∀ X ∈ probeComm C, probeTransportₗ c t X = 0 → X = 0 :=
    fun X hX h0 => probeTransport_inj hK transpose hX h0
  obtain ⟨⟨Z, hZ⟩, hZX⟩ := (probeCharge (probeTransportₗ c t) hmem hinj).surjective ⟨X, hX⟩
  have hTZ : probeTransport c t Z = X := congrArg Subtype.val hZX
  rw [← hTZ, probeTransportAdj_transport hK transpose hZ]

/-- Two operators of the pair agree when they agree on the vectors of all matrices. -/
theorem pair_ext {A B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (h : ∀ V : Matrix (Fin n) (Fin n) ℂ, A *ᵥ entries V = B *ᵥ entries V) : A = B := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact h (Matrix.of fun i j => v (i, j))

/-- **The laws of the transport with the aggregate probe on pair coordinates.** -/
theorem transport_pinch_laws (hK : KrausProbeLaws C (cableBlock c t))
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) :
    transportMatrix c t * pinchChannel C = pinchChannel C * transportMatrix c t * pinchChannel C ∧
    (transportMatrix c t)ᴴ * pinchChannel C =
      pinchChannel C * (transportMatrix c t)ᴴ * pinchChannel C ∧
    (transportMatrix c t)ᴴ * transportMatrix c t * pinchChannel C = pinchChannel C ∧
    transportMatrix c t * (transportMatrix c t)ᴴ * pinchChannel C = pinchChannel C := by
  have hY : ∀ V : Matrix (Fin n) (Fin n) ℂ, ∑ a, C.P a * V * C.P a ∈ probeComm C :=
    fun V => pinch_mem_probeComm V
  refine ⟨pair_ext fun V => ?_, pair_ext fun V => ?_, pair_ext fun V => ?_, pair_ext fun V => ?_⟩
  · simp only [← Matrix.mulVec_mulVec, pinch_mulVec, transportMatrix_mulVec]
    rw [pinch_fix (probeTransport_mem hK transpose (hY V))]
  · simp only [← Matrix.mulVec_mulVec, pinch_mulVec, transportMatrix_adj_mulVec]
    rw [pinch_fix (probeTransportAdj_mem hK transpose (hY V))]
  · simp only [← Matrix.mulVec_mulVec, pinch_mulVec, transportMatrix_mulVec,
      transportMatrix_adj_mulVec]
    rw [probeTransportAdj_transport hK transpose (hY V)]
  · simp only [← Matrix.mulVec_mulVec, pinch_mulVec, transportMatrix_mulVec,
      transportMatrix_adj_mulVec]
    rw [probeTransport_transportAdj hK transpose (hY V)]

end SymPlGH.Evaluation.Ordinary
