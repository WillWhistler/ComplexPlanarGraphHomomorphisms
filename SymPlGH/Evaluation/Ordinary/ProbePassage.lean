module

public import SymPlGH.Evaluation.Ordinary.ProbeTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the aggregate probe past a state

See Lemma 17.8. For a unit state `t` of a word whose passage blocks
satisfy the transport laws (`KrausProbeLaws`), the transport `T_t` is a unital Hilbert–Schmidt
isometry of the aggregate probe `D'` (`probeTransport_mem`, `probeTransport_one`,
`probeTransport_inner`), and for `X` in `D'` the passage of the pair moves `vec X ⊗ t` to
`t ⊗ vec (T_t X)` (`probe_passage`). The proof compares norms: the passage is unitary
(`passVec_norm`), its reading at `t*` is `T_t X` (`probeTransport_apply`), and `T_t X` has the norm of
`X`; so the passage has no component orthogonal to `t`.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural
open Matrix
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {C : CodeAtoms (Fin n)} {Y : Type} [Fintype Y] [DecidableEq Y]
  {c : Y × Fin n → Fin n × Y → ℂ}

/-- The Hilbert–Schmidt pairing in entries. -/
theorem trace_conjTranspose_mul_entries (A B : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * B).trace = ∑ i, ∑ j, star (A i j) * B i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

section Transport

variable {t : Y → ℂ} (hK : KrausProbeLaws C (cableBlock c t))
include hK

/-- **The transport preserves the aggregate probe.** -/
theorem probeTransport_mem (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) : probeTransport c t X ∈ probeComm C :=
  probeComm_transpose transpose (krausAct_mem hK (probeComm_transpose transpose hX))

/-- **The transport fixes the cup.** -/
theorem probeTransport_one : probeTransport c t 1 = 1 := by
  simp only [probeTransport, Matrix.transpose_one, krausAct_one hK]

/-- **The transport is Hilbert–Schmidt isometric on the aggregate probe.** -/
theorem probeTransport_inner (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (X : Matrix (Fin n) (Fin n) ℂ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ probeComm C) :
    ∑ a, ∑ b, star (probeTransport c t X a b) * probeTransport c t Z a b =
      ∑ a, ∑ b, star (X a b) * Z a b := by
  have e := krausAct_inner hK (X := Xᵀ) (probeComm_transpose transpose hZ)
  rw [trace_conjTranspose_mul_entries, trace_conjTranspose_mul_entries] at e
  simp only [probeTransport, Matrix.transpose_apply]
  rw [Finset.sum_comm, e, Finset.sum_comm]
  rfl
/-- **The transport is multiplicative on the aggregate probe.** -/
theorem probeTransport_mul (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {X Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ probeComm C) :
    probeTransport c t X * probeTransport c t Z = probeTransport c t (X * Z) := by
  simp only [probeTransport]
  rw [← Matrix.transpose_mul, krausAct_mul hK (probeComm_transpose transpose hZ),
    Matrix.transpose_mul]


end Transport

section Norm

/-- A unitary matrix preserves the pairing of vectors. -/
theorem unitary_mulVec_inner {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix κ ι ℂ)
    (hM : Mᴴ * M = 1) (F : ι → ℂ) :
    ∑ o, star ((M *ᵥ F) o) * (M *ᵥ F) o = ∑ i, star (F i) * F i := by
  have e : ∑ o, star ((M *ᵥ F) o) * (M *ᵥ F) o = star (M *ᵥ F) ⬝ᵥ (M *ᵥ F) := rfl
  rw [e, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM,
    Matrix.one_mulVec]
  rfl

/-- The passage of the pair past `t`, applied to `vec X ⊗ t`. -/
def passVec (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Y × (Fin n × Fin n) → ℂ :=
  fun o => ∑ a, ∑ b, ∑ z₀, pairPass c o ((a, b), z₀) * X a b * t z₀

variable (h : CableLaws c)
include h

/-- **The passage of the pair is unitary**: `‖c (vec X ⊗ t)‖² = ‖X‖² ‖t‖²`. -/
theorem passVec_norm (t : Y → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    ∑ o, star (passVec c t X o) * passVec c t X o =
      (∑ a, ∑ b, star (X a b) * X a b) * ∑ z, star (t z) * t z := by
  let G : Fin n → Fin n × Y → ℂ := fun a p => X a p.1 * t p.2
  let F : Fin n → Fin n × Y → ℂ := fun b' p => (Matrix.of c *ᵥ G p.1) (p.2, b')
  have hv : ∀ z a' b', passVec c t X (z, (a', b')) = (Matrix.of c *ᵥ F b') (z, a') := by
    intro z a' b'
    simp only [passVec, pairPass, F, G, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_rot3 (fun b z₀ z'' => c (z, a') (a, z'') * c (z'', b') (b, z₀) * X a b * t z₀)]
    refine Finset.sum_congr rfl fun z'' _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun z₀ _ => ?_
    ring
  have hu := h.unitary
  calc ∑ o, star (passVec c t X o) * passVec c t X o
      = ∑ z, ∑ a', ∑ b', star ((Matrix.of c *ᵥ F b') (z, a')) * (Matrix.of c *ᵥ F b') (z, a') := by
        simp only [Fintype.sum_prod_type, hv]
    _ = ∑ b', ∑ z, ∑ a', star ((Matrix.of c *ᵥ F b') (z, a')) * (Matrix.of c *ᵥ F b') (z, a') :=
        sum_rot3 (fun z a' b' => star ((Matrix.of c *ᵥ F b') (z, a')) * (Matrix.of c *ᵥ F b') (z, a'))
    _ = ∑ b', ∑ o : Y × Fin n, star ((Matrix.of c *ᵥ F b') o) * (Matrix.of c *ᵥ F b') o := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ b', ∑ p : Fin n × Y, star (F b' p) * F b' p := by
        refine Finset.sum_congr rfl fun b' _ => unitary_mulVec_inner _ hu _
    _ = ∑ b', ∑ a, ∑ z'', star ((Matrix.of c *ᵥ G a) (z'', b')) * (Matrix.of c *ᵥ G a) (z'', b') := by
        simp only [Fintype.sum_prod_type, F]
    _ = ∑ a, ∑ z'', ∑ b', star ((Matrix.of c *ᵥ G a) (z'', b')) * (Matrix.of c *ᵥ G a) (z'', b') :=
        (sum_rot3 (fun a z'' b' =>
          star ((Matrix.of c *ᵥ G a) (z'', b')) * (Matrix.of c *ᵥ G a) (z'', b'))).symm
    _ = ∑ a, ∑ o : Y × Fin n, star ((Matrix.of c *ᵥ G a) o) * (Matrix.of c *ᵥ G a) o := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ a, ∑ p : Fin n × Y, star (G a p) * G a p := by
        refine Finset.sum_congr rfl fun a _ => unitary_mulVec_inner _ hu _
    _ = _ := by
        simp only [Fintype.sum_prod_type, G]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [star_mul']
        ring

/-- **The passage of the aggregate probe past a state** (Lemma 17.8): for `X` in `D'`,
`c (vec X ⊗ t) = t ⊗ vec (T_t X)`. -/
theorem probe_passage {t : Y → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hK : KrausProbeLaws C (cableBlock c t)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) (z : Y) (a' b' : Fin n) :
    passVec c t X (z, (a', b')) = t z * probeTransport c t X a' b' := by
  let T := probeTransport c t X
  let v : Y → Fin n → Fin n → ℂ := fun z a b => passVec c t X (z, (a, b))
  let D : Y → Fin n → Fin n → ℂ := fun z a b => v z a b - t z * T a b
  let S := ∑ a, ∑ b, star (X a b) * X a b
  have hS : star S = S := by
    simp only [S, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hvv : ∑ z, ∑ a, ∑ b, star (v z a b) * v z a b = S := by
    have := passVec_norm h t X
    simp only [Fintype.sum_prod_type, ht, mul_one] at this
    exact this
  have hTT : ∑ a, ∑ b, star (T a b) * T a b = S := probeTransport_inner hK transpose X hX
  have hcross : ∑ z, ∑ a, ∑ b, star (t z * T a b) * v z a b = S := by
    rw [← hTT, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    show ∑ x, star (t x * probeTransport c t X a b) * passVec c t X (x, (a, b)) =
      star (probeTransport c t X a b) * probeTransport c t X a b
    nth_rewrite 3 [← probeTransport_apply h t X a b]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [v, passVec, star_mul']
    ring
  have hcross' : ∑ z, ∑ a, ∑ b, star (v z a b) * (t z * T a b) = S := by
    rw [← hS, ← hcross]
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring
  have hpp : ∑ z, ∑ a, ∑ b, star (t z * T a b) * (t z * T a b) = S := by
    rw [← hTT, ← one_mul (∑ a, ∑ b, star (T a b) * T a b), ← ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul']
    ring
  have hd : ∑ z, ∑ a, ∑ b, star (D z a b) * D z a b = 0 := by
    have e : ∀ z a b, star (D z a b) * D z a b = star (v z a b) * v z a b -
        star (v z a b) * (t z * T a b) - star (t z * T a b) * v z a b +
        star (t z * T a b) * (t z * T a b) := fun z a b => by
      simp only [D, star_sub]
      ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, hvv, hcross, hcross', hpp]
    ring
  have hn : ∀ z a b, star (D z a b) * D z a b = ((Complex.normSq (D z a b) : ℝ) : ℂ) := by
    intro z a b
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  simp only [hn] at hd
  simp only [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hd
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)] at hd
  have h1 := hd z (Finset.mem_univ z)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ =>
    Complex.normSq_nonneg _)] at h1
  have h2 := h1 a' (Finset.mem_univ a')
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)] at h2
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (h2 b' (Finset.mem_univ b')))

end Norm

/-- The transport as a linear map. -/
def probeTransportₗ (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := probeTransport c t
  map_add' X Z := by
    simp only [probeTransport, krausAct, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib]
  map_smul' r X := by
    simp only [probeTransport, krausAct, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.smul_sum, RingHom.id_apply]

end SymPlGH.Evaluation.Ordinary
