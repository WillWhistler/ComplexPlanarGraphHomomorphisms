module

public import SymPlGH.Evaluation.Ordinary.ProbeLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code charge as the restriction of the probe transport

See Section 17. The code `K` lies in the
aggregate probe (`codeColumn_mem`), and on it the transport of a state is its code charge: if the
pair moves `vec P_bᵀ ⊗ t` to `t ⊗ vec P_(σ b)ᵀ` for every atom `b`, then `T_t P_bᵀ = P_(σ b)ᵀ`
(`probeTransport_atom`). So transports that commute on the code have commuting code charges
(`charges_commute_of_transports`), and a core passed by the aggregate probe is passed by the code:
`P_zero P_K = P_K` (`pinch_mul_codePK`) and passing is linear in the columns of the projection
(`ProjPasses.mul_right`, `codePasses_of_pinchPasses`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- **Passing is linear in the columns of the projection.** -/
theorem ProjPasses.mul_right {E F : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} {X Y : Word Unit}
    {g : Matrix (cI D PK Y) (cI D PK X) ℂ} (hg : ProjPasses D PK E g) :
    ProjPasses D PK (E * F) g := by
  intro y x' q x₀
  have h := fun m => hg y x' m x₀
  calc ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * (E * F) k q * g y₀ x₀
      = ∑ m : Fin n × Fin n, (∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y,
          cpair D PK Y (y, x') (k, y₀) * E k m * g y₀ x₀) * F m q := by
        have e1 : ∀ (k : Fin n × Fin n) (y₀ : cI D PK Y),
            cpair D PK Y (y, x') (k, y₀) * (E * F) k q * g y₀ x₀ =
              ∑ m : Fin n × Fin n, cpair D PK Y (y, x') (k, y₀) * E k m * g y₀ x₀ * F m q := by
          intro k y₀
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by ring
        rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y₀ _ => e1 k y₀]
        simp only [Finset.sum_mul]
        exact sum_rot3 (fun k y₀ m => cpair D PK Y (y, x') (k, y₀) * E k m * g y₀ x₀ * F m q)
    _ = ∑ m : Fin n × Fin n, (∑ x₁ : cI D PK X, g y x₁ * ∑ k : Fin n × Fin n,
          cpair D PK X (x₁, x') (k, x₀) * E k m) * F m q := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [h m]
    _ = _ := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        ring

variable {C : CodeAtoms (Fin n)}

/-- The entries of the pinching. -/
theorem pinch_entry (i j : Fin n) (m : Fin n × Fin n) :
    pinchChannel C (i, j) m = ∑ a, C.P a i m.1 * C.P a m.2 j := by
  simp only [pinchChannel, normalizedGramChannel, adjacentChoiOperator,
    Matrix.smul_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, pinchKraus,
    Nat.cast_one, inv_one, one_smul, smul_eq_mul, one_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [atom_conj]

/-- The pinching fixes every matrix on the pair whose columns lie in the aggregate probe. -/
theorem pinch_mul_of_columns {F : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hF : ∀ q, pairColumn F q ∈ probeComm C) : pinchChannel C * F = F := by
  ext ⟨k₁, k₂⟩ q
  have hfix := congrFun (congrFun (pinch_fix (hF q)) k₁) k₂
  have hk : (pinchChannel C * F) (k₁, k₂) q =
      (∑ a, C.P a * pairColumn F q * C.P a) k₁ k₂ := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    simp only [pinch_entry, Matrix.mul_apply, pairColumn, Matrix.of_apply, Finset.sum_mul]
    rw [sum_rot3 (fun j l a => C.P a k₁ j * C.P a l k₂ * F (j, l) q)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hk, hfix]
  rfl

/-- The pinching fixes the code projection: `P_zero P_K = P_K`. -/
theorem pinch_mul_codePK : pinchChannel C * codePK C = codePK C :=
  pinch_mul_of_columns (codeColumn_mem C)

/-- **A map passed by the aggregate probe is passed by the code.** -/
theorem codePasses_of_pinchPasses {X Y : Word Unit} {g : Matrix (cI D (codePK C) Y) (cI D (codePK C) X) ℂ}
    (hg : ProjPasses D (codePK C) (pinchChannel C) g) : CodePasses D (codePK C) g := by
  have h := hg.mul_right (F := codePK C)
  rwa [pinch_mul_codePK] at h

/-- **On the code the transport is the code charge**: if the pair moves `vec P_bᵀ ⊗ t` to
`t ⊗ vec P_(σ b)ᵀ`, then `T_t P_bᵀ = P_(σ b)ᵀ`. -/
theorem probeTransport_atom {Y : Word Unit} {t : cI D PK Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    {σ : Equiv.Perm C.A}
    (hpass : ∀ (b : C.A) (y : cI D PK Y) (x' : Fin n × Fin n),
      ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y,
          cpair D PK Y (y, x') (k, y₀) * (C.P b)ᵀ k.1 k.2 * t y₀ =
        t y * (C.P (σ b))ᵀ x'.1 x'.2) (b : C.A) :
    probeTransport (wordCable D PK Y) t (C.P b)ᵀ = (C.P (σ b))ᵀ := by
  ext a' b'
  rw [← probeTransport_apply (wordCable_laws D PK Y) t _ a' b']
  have e : ∀ z, ∑ a, ∑ b₁, ∑ z₀, pairPass (wordCable D PK Y) (z, (a', b')) ((a, b₁), z₀) *
      (C.P b)ᵀ a b₁ * t z₀ = t z * (C.P (σ b))ᵀ a' b' := by
    intro z
    rw [← hpass b z (a', b'), Fintype.sum_prod_type]
    rfl
  simp only [e, ← mul_assoc, ← Finset.sum_mul, ht, one_mul]

/-- Distinct atoms have distinct transposes. -/
theorem atom_transpose_injective {a b : C.A} (h : (C.P a)ᵀ = (C.P b)ᵀ) : a = b := by
  by_contra hab
  have hP : C.P a = C.P b := by
    have := congrArg Matrix.transpose h
    simpa using this
  have h0 : C.P a = 0 := by rw [← C.idem a]; nth_rewrite 2 [hP]; exact C.orth hab
  have htr := C.rank a
  rw [h0, Matrix.trace_zero] at htr
  exact (Nat.cast_ne_zero.mpr C.d_pos.ne') htr.symm

/-- **The transport in the coordinates of the code**: `T_t X = Σ_z conj(W_z) X W_zᵀ`. -/
theorem probeTransport_eq_sum {Y : Type} [Fintype Y] [DecidableEq Y]
    (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    probeTransport c t X = ∑ z, (cableBlock c t z).map star * X * (cableBlock c t z)ᵀ := by
  simp only [probeTransport, krausAct, Matrix.transpose_sum, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : ((cableBlock c t z)ᴴ)ᵀ = (cableBlock c t z).map star := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [e, Matrix.mul_assoc]

end SymPlGH.Evaluation.Ordinary
