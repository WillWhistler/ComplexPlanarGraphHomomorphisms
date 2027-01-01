module

public import SymPlGH.Evaluation.Ordinary.ClassCodePasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# The aggregate probe and the transports of states

See Section 17. The aggregate probe
`P_zero = Σ_a P_a ⊗ P_aᵀ` acts on `vec X` as the pinching `X ↦ Σ_a P_a X P_a`; its range is the
commutant `D'` of the code (`probeComm`), the block diagonal matrices, which contains the cup
`vec 1` and the code itself.

For a family `K` of operators with `Σ K K* = 1`, `Σ K* K = 1`, every `K_y* K_z` in the code and
every `K_y` moving the atoms by one permutation (`KrausProbeLaws`), the map
`Φ(X) = Σ_y K_y X K_y*` preserves `D'` (`krausAct_mem`), is unital, multiplicative and
Hilbert–Schmidt isometric on `D'` (`krausAct_one`, `krausAct_mul`, `krausAct_inner`).

For a unit state `t` of a word with cable `c`, the passage blocks `W_y` of `t` satisfy these laws
whenever they permute the atoms and `W_y* W_z` lies in the code (`cable_probe_laws`). The transport
`T_t X = (Φ(Xᵀ))ᵀ = Σ_y conj(W_y) X W_yᵀ` (`probeTransport`) is the reading of the passage of the
pair past `t` at the costate `t*` (`probeTransport_apply`), and for `X` in `D'` the passage of the
pair moves `vec X ⊗ t` to `t ⊗ vec (T_t X)` (`probe_passage`): the field projection is natural
through the aggregate probe, Lemma 17.8, proved from the two code laws of the blocks of `t` alone.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural
open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Commutant

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- **The aggregate probe**: the commutant `D'` of the code, the range of the pinching
`Σ_a P_a (·) P_a` Lemma 17.8. -/
def probeComm : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | ∀ a, C.P a * X = X * C.P a}
  add_mem' {X Y} hX hY a := by rw [Matrix.mul_add, Matrix.add_mul, hX a, hY a]
  zero_mem' a := by simp
  smul_mem' r X hX a := by rw [Matrix.mul_smul, Matrix.smul_mul, hX a]

variable {C}

/-- An element of `D'` commutes with every element of the code. -/
theorem probeComm_comm {X Q : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C)
    (hQ : Q ∈ C.code) : Q * X = X * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact hX a
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.add_mul, Matrix.mul_add, hy, hz]
  | smul r y _ hy => rw [Matrix.smul_mul, Matrix.mul_smul, hy]

/-- The code lies in the aggregate probe. -/
theorem code_le_probeComm {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ C.code) : Q ∈ probeComm C :=
  fun a => (code_mul_comm C (C.atom_mem a) hQ)

/-- The cup `vec 1` lies in the aggregate probe. -/
theorem one_mem_probeComm : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ probeComm C := fun a => by simp

/-- The aggregate probe is closed under products. -/
theorem probeComm_mul {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C)
    (hY : Y ∈ probeComm C) : X * Y ∈ probeComm C := fun a => by
  rw [← Matrix.mul_assoc, hX a, Matrix.mul_assoc, hY a, Matrix.mul_assoc]

/-- The aggregate probe is closed under the adjoint. -/
theorem probeComm_conjTranspose {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    Xᴴ ∈ probeComm C := fun a => by
  have := congrArg Matrix.conjTranspose (hX a)
  simp only [Matrix.conjTranspose_mul, C.herm] at this
  exact this.symm

/-- The aggregate probe is transpose-closed when the code is. -/
theorem probeComm_transpose (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : Xᵀ ∈ probeComm C := fun a => by
  have h := probeComm_comm hX (transpose a)
  have := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
  exact this.symm

/-- The pinching onto the atoms lands in the aggregate probe and fixes it. -/
theorem pinch_mem_probeComm (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, C.P a * X * C.P a ∈ probeComm C := fun b => by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show C.P b * (C.P a * X * C.P a) = (C.P b * C.P a) * X * C.P a by simp only [Matrix.mul_assoc],
    show C.P a * X * C.P a * C.P b = C.P a * X * (C.P a * C.P b) by simp only [Matrix.mul_assoc],
    C.atom_mul, C.atom_mul]
  by_cases hab : b = a
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- The pinching fixes every member of the probe commutant. -/
theorem pinch_fix {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    ∑ a, C.P a * X * C.P a = X := by
  have e : ∀ a, C.P a * X * C.P a = X * C.P a := fun a => by
    rw [hX a, Matrix.mul_assoc, C.idem]
  simp only [e, ← Matrix.mul_sum, C.total, Matrix.mul_one]

end Commutant

section Kraus

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The map `X ↦ Σ_y K_y X K_y*`. -/
def krausAct (K : Y → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ y, K y * X * (K y)ᴴ

/-- **The laws of the transport of a state** (Lemma 17.8): the blocks are a unital and trace
preserving Kraus family, `K_y* K_z` lies in the code, and every block moves the atoms by one
permutation. -/
structure KrausProbeLaws (C : CodeAtoms (Fin n)) (K : Y → Matrix (Fin n) (Fin n) ℂ) : Prop where
  unital : ∑ y, K y * (K y)ᴴ = 1
  trace : ∑ y, (K y)ᴴ * K y = 1
  ret : ∀ y z, (K y)ᴴ * K z ∈ C.code
  perm : ∃ σ : C.A ≃ C.A, ∀ y b, K y * C.P b = C.P (σ b) * K y

variable {K : Y → Matrix (Fin n) (Fin n) ℂ} (h : KrausProbeLaws C K)
include h

/-- The Kraus action of a unital family fixes the identity. -/
theorem krausAct_one : krausAct K 1 = 1 := by
  simp only [krausAct, Matrix.mul_one]
  exact h.unital

/-- **The transport preserves the aggregate probe.** -/
theorem krausAct_mem {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    krausAct K X ∈ probeComm C := by
  obtain ⟨σ, hσ⟩ := h.perm
  intro a
  obtain ⟨b, rfl⟩ := σ.surjective a
  simp only [krausAct, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have adj : (K y)ᴴ * C.P (σ b) = C.P b * (K y)ᴴ := by
    have := congrArg Matrix.conjTranspose (hσ y b)
    simp only [Matrix.conjTranspose_mul, C.herm] at this
    exact this.symm
  calc C.P (σ b) * (K y * X * (K y)ᴴ) = (C.P (σ b) * K y) * X * (K y)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = K y * (C.P b * X) * (K y)ᴴ := by rw [← hσ y b]; simp only [Matrix.mul_assoc]
    _ = K y * X * (C.P b * (K y)ᴴ) := by rw [hX b]; simp only [Matrix.mul_assoc]
    _ = K y * X * (K y)ᴴ * C.P (σ b) := by rw [← adj]; simp only [Matrix.mul_assoc]
/-- **The transport is multiplicative on the aggregate probe.** -/
theorem krausAct_mul {X Z : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    krausAct K X * krausAct K Z = krausAct K (X * Z) := by
  unfold krausAct
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e : ∀ f, K f * X * (K f)ᴴ * (K g * Z * (K g)ᴴ) =
      K f * (K f)ᴴ * (K g * (X * Z) * (K g)ᴴ) := fun f => by
    have c := probeComm_comm hX (h.ret f g)
    calc K f * X * (K f)ᴴ * (K g * Z * (K g)ᴴ)
        = K f * (X * ((K f)ᴴ * K g)) * Z * (K g)ᴴ := by simp only [Matrix.mul_assoc]
      _ = K f * (((K f)ᴴ * K g) * X) * Z * (K g)ᴴ := by rw [c]
      _ = K f * (K f)ᴴ * (K g * (X * Z) * (K g)ᴴ) := by simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun f _ => e f, ← Finset.sum_mul, h.unital, Matrix.one_mul]


/-- The Kraus action commutes with adjoints. -/
theorem krausAct_conjTranspose (X : Matrix (Fin n) (Fin n) ℂ) :
    (krausAct K X)ᴴ = krausAct K Xᴴ := by
  unfold krausAct
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **The transport is Hilbert–Schmidt isometric on the aggregate probe.** -/
theorem krausAct_inner {X Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) :
    ((krausAct K X)ᴴ * krausAct K Z).trace = (Xᴴ * Z).trace := by
  rw [krausAct_conjTranspose h]
  unfold krausAct
  rw [Finset.sum_mul_sum, Matrix.trace_sum]
  have e : ∀ f g, (K f * Xᴴ * (K f)ᴴ * (K g * Z * (K g)ᴴ)).trace =
      (Xᴴ * ((K f)ᴴ * K g * ((K g)ᴴ * K f)) * Z).trace := fun f g => by
    have c := probeComm_comm hZ (h.ret g f)
    rw [show K f * Xᴴ * (K f)ᴴ * (K g * Z * (K g)ᴴ) =
      K f * (Xᴴ * (K f)ᴴ * K g * Z * (K g)ᴴ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    congr 1
    calc Xᴴ * (K f)ᴴ * K g * Z * (K g)ᴴ * K f = Xᴴ * (K f)ᴴ * K g * (Z * ((K g)ᴴ * K f)) := by
          simp only [Matrix.mul_assoc]
      _ = Xᴴ * (K f)ᴴ * K g * ((K g)ᴴ * K f * Z) := by rw [c]
      _ = _ := by simp only [Matrix.mul_assoc]
  have e' : ∀ f, (∑ g, K f * Xᴴ * (K f)ᴴ * (K g * Z * (K g)ᴴ)).trace =
      ∑ g, (Xᴴ * ((K f)ᴴ * K g * ((K g)ᴴ * K f)) * Z).trace := fun f => by
    rw [Matrix.trace_sum]
    exact Finset.sum_congr rfl fun g _ => e f g
  rw [Finset.sum_congr rfl fun f _ => e' f]
  have s : ∑ f, ∑ g, (K f)ᴴ * K g * ((K g)ᴴ * K f) = 1 := by
    have inner : ∀ f, ∑ g, (K f)ᴴ * K g * ((K g)ᴴ * K f) = (K f)ᴴ * K f := fun f => by
      have : ∀ g, (K f)ᴴ * K g * ((K g)ᴴ * K f) = (K f)ᴴ * (K g * (K g)ᴴ) * K f := fun g => by
        simp only [Matrix.mul_assoc]
      simp only [this, ← Finset.sum_mul, ← Matrix.mul_sum, h.unital, Matrix.mul_one]
    simp only [inner, h.trace]
  have t : ∀ f, ∑ g, (Xᴴ * ((K f)ᴴ * K g * ((K g)ᴴ * K f)) * Z).trace =
      (Xᴴ * (∑ g, (K f)ᴴ * K g * ((K g)ᴴ * K f)) * Z).trace := fun f => by
    rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_congr rfl fun f _ => t f]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum, s, Matrix.mul_one]

end Kraus


section Cable

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ}

/-- The blocks of the passage of a unit state satisfy the laws of a transport, given that they
permute the atoms and that `W_y* W_z` lies in the code. -/
theorem cable_probe_laws (h : CableLaws c) {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (perm : ∃ σ : C.A ≃ C.A, ∀ y b, cableBlock c t y * C.P b = C.P (σ b) * cableBlock c t y)
    (ret : ∀ y z, (cableBlock c t y)ᴴ * cableBlock c t z ∈ C.code) :
    KrausProbeLaws C (cableBlock c t) where
  unital := by
    ext e' e''
    have := cableW_unital h ht e' e''
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableBlock,
      Matrix.of_apply, Matrix.one_apply]
    rw [← this]
  trace := by
    ext e₁ e₂
    have := cableW_isometry h ht e₁ e₂
    rw [Fintype.sum_prod_type] at this
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableBlock,
      Matrix.of_apply, Matrix.one_apply]
    rw [← this]
  ret := ret
  perm := perm

/-- Reordering a fivefold sum. -/
theorem probe_sum5_swap {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    (F : α → β → γ → δ → ε → ℂ) :
    ∑ z, ∑ a, ∑ b, ∑ w, ∑ y, F z a b w y = ∑ y, ∑ a, ∑ b, ∑ z, ∑ w, F z a b w y := by
  calc _ = ∑ z, ∑ a, ∑ b, ∑ y, ∑ w, F z a b w y :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ z, ∑ a, ∑ y, ∑ b, ∑ w, F z a b w y :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ a, ∑ b, ∑ w, F z a b w y := Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ a, ∑ b, ∑ w, F z a b w y := Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ z, ∑ b, ∑ w, F z a b w y := Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ a, ∑ b, ∑ z, ∑ w, F z a b w y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- The passage of the pair past a word, built from the cable: the second strand of the pair passes
first, then the first (`crossing_pair_apply`). -/
def pairPass (c : Y × Fin n → Fin n × Y → ℂ) : Y × (Fin n × Fin n) → (Fin n × Fin n) × Y → ℂ :=
  fun o i => ∑ z, c (o.1, o.2.1) (i.1.1, z) * c (z, o.2.2) (i.1.2, i.2)

/-- **The transport of a state through the aggregate probe**, `T_t X = Σ_y conj(W_y) X W_yᵀ`. -/
def probeTransport (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (krausAct (cableBlock c t) Xᵀ)ᵀ

/-- Entrywise formula for the probe transport of `X` by a state. -/
theorem probeTransport_entry (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (a' b' : Fin n) :
    probeTransport c t X a' b' =
      ∑ y, ∑ a, ∑ b, star (cableW c t (y, a') a) * X a b * cableW c t (y, b') b := by
  simp only [probeTransport, krausAct, Matrix.transpose_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, cableBlock, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The transport is the reading of the passage of the pair past `t` at the costate `t*`**
(for Lemma 17.8). -/
theorem probeTransport_apply (h : CableLaws c) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (a' b' : Fin n) :
    ∑ z, star (t z) * ∑ a, ∑ b, ∑ z₀, pairPass c (z, (a', b')) ((a, b), z₀) * X a b * t z₀ =
      probeTransport c t X a' b' := by
  rw [probeTransport_entry]
  have left : ∀ y a, ∑ z, star (t z) * c (z, a') (a, y) = star (cableW c t (y, a') a) := by
    intro y a
    simp only [cableW, star_sum, star_mul']
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [h.symm y a' a z, mul_comm]
  calc ∑ z, star (t z) * ∑ a, ∑ b, ∑ z₀, pairPass c (z, (a', b')) ((a, b), z₀) * X a b * t z₀
      = ∑ y, ∑ a, ∑ b, (∑ z, star (t z) * c (z, a') (a, y)) * X a b *
          (∑ z₀, c (y, b') (b, z₀) * t z₀) := by
        simp only [pairPass, Finset.mul_sum, Finset.sum_mul]
        rw [probe_sum5_swap]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z₀ _ => ?_
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        rw [left]
        rfl

end Cable

end SymPlGH.Evaluation.Ordinary
