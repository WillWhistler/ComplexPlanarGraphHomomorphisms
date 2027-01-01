module

public import SymPlGH.Evaluation.Ordinary.ClassCoreturnPinch

/-!
# The passage blocks permute the code atoms

See Section 17. Let `W_y` be operators on the strand with
`Σ W_y* W_y = I`, `Σ W_y W_y* = I`, `W_y* W_z ∈ D` and `W_y P_a W_z* ∈ D` (the returns and
coreturns through the pinching). Then `Φ(P_b) = Σ_y W_y P_b W_y*` is an idempotent of the code of
trace `d` (`phi_atom_mem`, `phi_atom_idem`, `phi_atom_trace`), hence an atom
(`eq_atom_of_idem`); distinct atoms go to orthogonal atoms (`phi_atom_orth`), so
`Φ(P_b) = P_{σ b}` for a permutation `σ` of the atoms, and every block intertwines:
`W_y P_b = P_{σ b} W_y` (`exists_atom_perm`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Structural
open scoped BigOperators Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- **An idempotent of the code of trace `d` is an atom.** -/
theorem eq_atom_of_idem {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) (hidem : X * X = X)
    (htr : X.trace = C.d) : ∃ a, X = C.P a := by
  have hsum : X = ∑ a, C.coef X a • C.P a := by
    conv_lhs => rw [← Matrix.mul_one X, ← C.total, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (C.coefficient_mul_atom hX a).1
  have hP : ∀ a, C.P a ≠ 0 := fun a h => by
    have := C.rank a
    rw [h, Matrix.trace_zero] at this
    exact C.d_ne_zero this.symm
  -- the coefficients are idempotent
  have hc : ∀ a, C.coef X a * C.coef X a = C.coef X a := by
    intro a
    have h1 : X * X * C.P a = C.coef X a • (C.coef X a • C.P a) := by
      rw [Matrix.mul_assoc, (C.coefficient_mul_atom hX a).1, Matrix.mul_smul,
        (C.coefficient_mul_atom hX a).1]
    rw [hidem, (C.coefficient_mul_atom hX a).1, smul_smul] at h1
    by_contra hne
    apply hP a
    have h2 : (C.coef X a * C.coef X a - C.coef X a) • C.P a = 0 := by
      rw [sub_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
  have h01 : ∀ a, C.coef X a = 0 ∨ C.coef X a = 1 := fun a => by
    have := hc a
    have h' : C.coef X a * (C.coef X a - 1) = 0 := by rw [mul_sub, this, mul_one, sub_self]
    rcases mul_eq_zero.mp h' with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have htrace : ∑ a, C.coef X a = 1 := by
    have := htr
    rw [hsum, Matrix.trace_sum] at this
    simp only [Matrix.trace_smul, C.rank, smul_eq_mul] at this
    rw [← Finset.sum_mul] at this
    exact (mul_eq_right₀ C.d_ne_zero).mp this
  obtain ⟨a, ha⟩ : ∃ a, C.coef X a ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    simp [h] at htrace
  have ha1 : C.coef X a = 1 := (h01 a).resolve_left ha
  refine ⟨a, ?_⟩
  have hS : ∑ c ∈ Finset.univ.erase a, C.coef X c = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun c => C.coef X c) (Finset.mem_univ a)
    rw [htrace, ha1] at this
    linear_combination this
  have hre : ∀ c, 0 ≤ (C.coef X c).re := fun c => by
    rcases h01 c with h | h <;> simp [h]
  have hrest : ∀ b ≠ a, C.coef X b = 0 := by
    intro b hb
    have h0 := congrArg Complex.re hS
    rw [Complex.re_sum, Complex.zero_re] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hre c)).mp h0 b
      (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
    rcases h01 b with h | h
    · exact h
    · rw [h] at this
      simp at this
  rw [hsum, Finset.sum_eq_single a (fun b _ hb => by rw [hrest b hb, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), ha1, one_smul]


section Perm

variable {Y : Type} [Fintype Y] (W : Y → Matrix (Fin n) (Fin n) ℂ)

/-- The image of an operator under the channel of the blocks. -/
def blockPhi (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ y, W y * X * (W y)ᴴ

variable {C W}
variable (iso : ∑ y, (W y)ᴴ * W y = 1) (coiso : ∑ y, W y * (W y)ᴴ = 1)
  (hR : ∀ y z, (W y)ᴴ * W z ∈ C.code) (hC : ∀ y a z, W y * (C.P a * (W z)ᴴ) ∈ C.code)

include hC in
/-- The image of an atom under the block map lies in the code. -/
theorem phi_atom_mem (b : C.A) : blockPhi W (C.P b) ∈ C.code :=
  Submodule.sum_mem _ fun y _ => by
    rw [Matrix.mul_assoc]
    exact hC y b y

include coiso hR in
/-- `W_y* W_z` commutes with the atoms, so `Φ(P_b) W_y = W_y P_b`. -/
theorem phi_atom_mul (b : C.A) (y : Y) : blockPhi W (C.P b) * W y = W y * C.P b := by
  simp only [blockPhi, Finset.sum_mul]
  have e : ∀ z, W z * C.P b * (W z)ᴴ * W y = W z * (W z)ᴴ * (W y * C.P b) := fun z => by
    have hc := code_mul_comm C (hR z y) (C.atom_mem b)
    calc W z * C.P b * (W z)ᴴ * W y = W z * (C.P b * ((W z)ᴴ * W y)) := by
          simp only [Matrix.mul_assoc]
      _ = W z * ((W z)ᴴ * W y * C.P b) := by rw [hc]
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [e, ← Finset.sum_mul, coiso, Matrix.one_mul]

include coiso hR in
/-- The image of an atom under the block map is idempotent. -/
theorem phi_atom_idem (b : C.A) : blockPhi W (C.P b) * blockPhi W (C.P b) = blockPhi W (C.P b) := by
  show blockPhi W (C.P b) * (∑ y, W y * C.P b * (W y)ᴴ) = ∑ y, W y * C.P b * (W y)ᴴ
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, phi_atom_mul coiso hR, Matrix.mul_assoc (W y),
    C.idem]

include iso in
/-- The image of an atom under the block map has trace `d`. -/
theorem phi_atom_trace (b : C.A) : (blockPhi W (C.P b)).trace = C.d := by
  simp only [blockPhi, Matrix.trace_sum]
  have e : ∀ y, (W y * C.P b * (W y)ᴴ).trace = (C.P b * ((W y)ᴴ * W y)).trace := fun y => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [e, ← Matrix.trace_sum, ← Matrix.mul_sum, iso, Matrix.mul_one, C.rank]

include coiso hR in
/-- The images of distinct atoms under the block map are orthogonal. -/
theorem phi_atom_orth {b b' : C.A} (h : b ≠ b') :
    blockPhi W (C.P b) * blockPhi W (C.P b') = 0 := by
  conv_lhs => rw [blockPhi]
  simp only [Finset.sum_mul]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc]
  have hc : (W y)ᴴ * blockPhi W (C.P b') = C.P b' * (W y)ᴴ := by
    have := congrArg Matrix.conjTranspose (phi_atom_mul coiso hR b' y)
    simp only [Matrix.conjTranspose_mul, C.herm] at this
    have hs : (blockPhi W (C.P b'))ᴴ = blockPhi W (C.P b') := by
      simp only [blockPhi, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, C.herm, Matrix.mul_assoc]
    rw [hs] at this
    exact this
  rw [hc, ← Matrix.mul_assoc (C.P b), C.orth h, Matrix.zero_mul, Matrix.mul_zero]

include iso coiso hR hC in
/-- **(for Lemma 17.8) for the code at matrix level**: the blocks permute the atoms of the code,
`W_y P_b = P_{σ b} W_y` for a permutation `σ`. -/
theorem exists_atom_perm : ∃ σ : C.A ≃ C.A, ∀ y b, W y * C.P b = C.P (σ b) * W y := by
  have hex : ∀ b, ∃ a, blockPhi W (C.P b) = C.P a := fun b =>
    eq_atom_of_idem C (phi_atom_mem hC b) (phi_atom_idem coiso hR b) (phi_atom_trace iso b)
  choose f hf using hex
  have hP : ∀ a, C.P a ≠ 0 := fun a h => by
    have := C.rank a
    rw [h, Matrix.trace_zero] at this
    exact C.d_ne_zero this.symm
  have inj : Function.Injective f := by
    intro b b' hbb
    by_contra hne
    have := phi_atom_orth coiso hR hne
    rw [hf, hf, hbb, C.idem] at this
    exact hP _ this
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ, fun y b => ?_⟩
  change W y * C.P b = C.P (f b) * W y
  rw [← hf, phi_atom_mul coiso hR]

end Perm

end SymPlGH.Evaluation.Ordinary
