module

public import SymPlGH.Evaluation.Ordinary.ProbeExchange
public import SymPlGH.Evaluation.Ordinary.ProbeOddRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# A state passed by the aggregate probe has its blocks in the code

See Section 17. Two matrix facts:

* **Fixed points of a unital Kraus family** (`comm_of_krausAct_fixed`). If `Σ_y K_y K_y* = 1` and
  `X ↦ Σ_y K_y X K_y*` fixes every element of the aggregate probe `D'` (a *-algebra), then every
  `K_y` commutes with `D'`: for `X ∈ D'`,
  `Σ_y [K_y, X] [K_y, X]* = Σ K XX* K* − (Σ K X K*) X* − X (Σ K X* K*) + X (Σ K K*) X* = 0`.
* **The commutant of `D'` is the code** (`mem_code_of_comm_probe`). With
  `X_ij = Σ_b P_b E_ij P_b ∈ D'`, `Σ_ij X_ij K X_ji = Σ_b tr(P_b K P_b) P_b` for every `K`, and
  `Σ_ij X_ij X_ji = d · 1`; so a `K` commuting with `D'` is `d⁻¹ Σ_b tr(K P_b) P_b`.

A unit state of a word passed by the aggregate probe has trivial transport on `D'`
(`stateTransport_of_pinchPasses`), so its blocks commute with `D'` and lie in the code
(`stateBlocks_of_pinchPasses`): the converse of `probeTransport_eq_self_of_code`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {C : CodeAtoms (Fin n)}

/-- The matrix unit `E_ij`. -/
def matUnit (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r s => if r = i ∧ s = j then 1 else 0

/-- Summing the conjugations of `A` by the matrix units gives the trace of `A` times the identity. -/
theorem sum_matUnit_conj (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, matUnit i j * A * matUnit j i = A.trace • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, matUnit, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.trace, Matrix.diag, smul_eq_mul]
  simp only [ite_and, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- The pinched matrix unit `X_ij = Σ_b P_b E_ij P_b`. -/
def pinchUnit (C : CodeAtoms (Fin n)) (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ b, C.P b * matUnit i j * C.P b

/-- The pinched matrix units lie in the probe commutant. -/
theorem pinchUnit_mem (i j : Fin n) : pinchUnit C i j ∈ probeComm C := pinch_mem_probeComm _

/-- A fourfold sum of pinched matrices can be reordered. -/
theorem pinchSum_four_comm {α β : Type} [Fintype α] [Fintype β] (f : α → α → β → β → Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, ∑ b, ∑ c, f i j b c = ∑ b, ∑ c, ∑ i, ∑ j, f i j b c := by
  calc ∑ i, ∑ j, ∑ b, ∑ c, f i j b c = ∑ i, ∑ b, ∑ j, ∑ c, f i j b c :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ c, f i j b c := Finset.sum_comm
    _ = ∑ b, ∑ i, ∑ c, ∑ j, f i j b c :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ i, ∑ j, f i j b c := Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- `Σ_ij X_ij K X_ji = Σ_b tr(P_b K P_b) P_b`. -/
theorem sum_pinchUnit_conj (K : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, ∑ j, pinchUnit C i j * K * pinchUnit C j i = ∑ b, (C.P b * K * C.P b).trace • C.P b := by
  have e1 : ∀ i j, pinchUnit C i j * K * pinchUnit C j i =
      ∑ b, ∑ c, C.P b * (matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c := by
    intro i j
    simp only [pinchUnit, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
    rw [Finset.sum_comm]
  have e2 : ∀ b c, ∑ i, ∑ j, C.P b * (matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c =
      (C.P b * K * C.P c).trace • (C.P b * C.P c) := by
    intro b c
    have h0 : ∑ i, ∑ j, C.P b * (matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c =
        C.P b * (∑ i, ∑ j, matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    rw [h0, sum_matUnit_conj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  calc ∑ i, ∑ j, pinchUnit C i j * K * pinchUnit C j i
      = ∑ i, ∑ j, ∑ b, ∑ c, C.P b * (matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c := by
        simp only [e1]
    _ = ∑ b, ∑ c, ∑ i, ∑ j, C.P b * (matUnit i j * (C.P b * K * C.P c) * matUnit j i) * C.P c :=
        pinchSum_four_comm _
    _ = ∑ b, ∑ c, (C.P b * K * C.P c).trace • (C.P b * C.P c) := by simp only [e2]
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [C.atom_mul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `Σ_ij X_ij X_ji = d · 1`. -/
theorem sum_pinchUnit_sq : ∑ i, ∑ j, pinchUnit C i j * pinchUnit C j i = (C.d : ℂ) • 1 := by
  have h := sum_pinchUnit_conj (C := C) 1
  simp only [Matrix.mul_one] at h
  rw [h]
  have e : ∀ b, (C.P b * C.P b).trace • C.P b = (C.d : ℂ) • C.P b := fun b => by
    rw [C.idem, C.rank]
  simp only [e, ← Finset.smul_sum, C.total]

/-- **The commutant of the aggregate probe is the code.** -/
theorem mem_code_of_comm_probe {K : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ X ∈ probeComm C, K * X = X * K) : K ∈ C.code := by
  have e : (C.d : ℂ) • K = ∑ b, (C.P b * K * C.P b).trace • C.P b := by
    rw [← sum_pinchUnit_conj]
    have : ∀ i j, pinchUnit C i j * K * pinchUnit C j i = K * (pinchUnit C i j * pinchUnit C j i) := by
      intro i j
      rw [← h _ (pinchUnit_mem i j), Matrix.mul_assoc]
    simp only [this, ← Finset.mul_sum, sum_pinchUnit_sq, Matrix.mul_smul, Matrix.mul_one]
  have hK : K = (C.d : ℂ)⁻¹ • ∑ b, (C.P b * K * C.P b).trace • C.P b := by
    rw [← e, smul_smul, inv_mul_cancel₀ C.d_ne_zero, one_smul]
  rw [hK]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (C.atom_mem b))

/-- **The fixed points of a unital Kraus family on the aggregate probe**: if `X ↦ Σ K X K*` fixes
the aggregate probe, every `K_y` commutes with it. -/
theorem comm_of_krausAct_fixed {Y : Type} [Fintype Y] {K : Y → Matrix (Fin n) (Fin n) ℂ}
    (unital : ∑ y, K y * (K y)ᴴ = 1) (hfix : ∀ X ∈ probeComm C, krausAct K X = X)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) (y : Y) : K y * X = X * K y := by
  set Mm : Y → Matrix (Fin n) (Fin n) ℂ := fun y => K y * X - X * K y
  have hsum : ∑ y, Mm y * (Mm y)ᴴ = 0 := by
    have e : ∀ y, Mm y * (Mm y)ᴴ = K y * (X * Xᴴ) * (K y)ᴴ - K y * X * (K y)ᴴ * Xᴴ -
        X * (K y * Xᴴ * (K y)ᴴ) + X * (K y * (K y)ᴴ) * Xᴴ := by
      intro y
      simp only [Mm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 := hfix _ (probeComm_mul hX (probeComm_conjTranspose hX))
    have h2 := hfix _ hX
    have h3 := hfix _ (probeComm_conjTranspose hX)
    simp only [krausAct] at h1 h2 h3
    rw [h1, h2, h3, unital, Matrix.mul_one]
    abel
  have htr : ∑ y, ((Mm y)ᴴ * Mm y).trace = 0 := by
    have := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at this
    simpa only [Matrix.trace_mul_comm (Mm _)] using this
  have hnn : ∀ y, 0 ≤ ((Mm y)ᴴ * Mm y).trace.re := fun y => by
    rw [trace_conjTranspose_mul_entries, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun j _ => by
        rw [show star (Mm y i j) * Mm y i j = ((Complex.normSq (Mm y i j) : ℝ) : ℂ) from by
          rw [Complex.normSq_eq_conj_mul_self]; rfl]
        simp [Complex.normSq_nonneg]
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn y)).mp hre y (Finset.mem_univ y)
  have hz : Mm y = 0 := by
    refine entries_eq_zero_of_inner ?_
    rw [← trace_conjTranspose_mul_entries]
    apply Complex.ext
    · exact hy
    · rw [trace_conjTranspose_mul_entries, Complex.im_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show star (Mm y i j) * Mm y i j = ((Complex.normSq (Mm y i j) : ℝ) : ℂ) from by
        rw [Complex.normSq_eq_conj_mul_self]; rfl]
      simp
  exact sub_eq_zero.mp hz

variable {D : TriangleData n}

/-- **A unit state passed by the aggregate probe has trivial transport on it.** -/
theorem stateTransport_of_pinchPasses {Z : Word Unit} {t : cI D (codePK C) Z → ℂ}
    (ht : ∑ x, star (t x) * t x = 1)
    (hp : ProjPasses D (codePK C) (pinchChannel C) (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    probeTransport (wordCable D (codePK C) Z) t X = X := by
  ext a' b'
  rw [← probeTransport_apply (wordCable_laws D (codePK C) Z)]
  have inner : ∀ z, ∑ a, ∑ b, ∑ z₀, pairPass (wordCable D (codePK C) Z) (z, (a', b')) ((a, b), z₀) *
      X a b * t z₀ = t z * X a' b' := by
    intro z
    have h := pinchPasses_probe hp hX z (a', b') ()
    have e0 : ∀ (x₁ : cI D (codePK C) .empty) (k : Fin n × Fin n),
        cpair D (codePK C) .empty (x₁, (a', b')) (k, ()) = if (a', b') = k then 1 else 0 :=
      fun x₁ k => crossing_right_empty_apply _ _ pair x₁ (a', b') k ()
    simp only [e0, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Fintype.sum_unique] at h
    rw [← Finset.sum_product', ← h]
    simp only [Finset.univ_product_univ, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
      fun z₀ _ => rfl
  simp only [inner]
  calc ∑ z, star (t z) * (t z * X a' b') = (∑ z, star (t z) * t z) * X a' b' := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm
    _ = X a' b' := by rw [ht, one_mul]

/-- **The blocks of a unit state passed by the aggregate probe lie in the code** (the converse of
`probeTransport_eq_self_of_code`). -/
theorem stateBlocks_of_pinchPasses (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {Z : Word Unit}
    {t : cI D (codePK C) Z → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hp : ProjPasses D (codePK C) (pinchChannel C) (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z))
    (y : cI D (codePK C) Z) : cableBlock (wordCable D (codePK C) Z) t y ∈ C.code := by
  have h := wordCable_laws D (codePK C) Z
  have unital : ∑ y, cableBlock (wordCable D (codePK C) Z) t y *
      (cableBlock (wordCable D (codePK C) Z) t y)ᴴ = 1 := by
    ext e' e''
    have := cableW_unital h ht e' e''
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cableBlock,
      Matrix.of_apply, Matrix.one_apply]
    rw [← this]
  have hfix : ∀ X ∈ probeComm C, krausAct (cableBlock (wordCable D (codePK C) Z) t) X = X := by
    intro X hX
    have h1 := stateTransport_of_pinchPasses ht hp (probeComm_transpose transpose hX)
    unfold probeTransport at h1
    rw [Matrix.transpose_transpose] at h1
    exact Matrix.transpose_injective h1
  exact mem_code_of_comm_probe fun X hX => comm_of_krausAct_fixed unital hfix hX y

end SymPlGH.Evaluation.Ordinary
