module

public import SymPlGH.Evaluation.Ordinary.ProbeCodeCommute
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeCommute

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of a state permutes the code points

Lemma 17.6: every nonzero actual unary `w` has a code permutation `Pi_w`, `e_a ↦ e_(pi_w(a))`, with
`Pi_w e_0 = e_0`. For a unit state with the transport laws, the transport sends each transposed atom to a
transposed atom (`codeTransport_atom`); the transpose of an atom is an atom (`atom_transpose_atom`,
`atomTranspose`), so the transport permutes the basis `e_a` of the code: `T U = U Π`
(`transport_codeIso`). The vacuum is fixed, because the blocks of the passage fix
the line of `η` (the unit flip of the cable) and the vacuum atom is the one fixing `η`
(`statePerm_vac`, `atomTranspose_vac`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} {C : CodeAtoms (Fin n)}

/-- The code atoms are nonzero. -/
theorem atom_ne_zero (a : C.A) : C.P a ≠ 0 := by
  intro h
  have := C.rank a
  rw [h, Matrix.trace_zero] at this
  exact C.d_ne_zero this.symm

/-- **The transpose of an atom is an atom**, when the code is transpose-closed. -/
theorem atom_transpose_atom (htr : ∀ a, (C.P a)ᵀ ∈ C.code) (b : C.A) :
    ∃ a, (C.P b)ᵀ = C.P a := by
  set X := (C.P b)ᵀ
  have hX : X ∈ C.code := htr b
  have hidem : X * X = X := by
    show (C.P b)ᵀ * (C.P b)ᵀ = (C.P b)ᵀ
    rw [← Matrix.transpose_mul, C.idem]
  have hcoef : ∀ a, C.coef X a = 0 ∨ C.coef X a = 1 := by
    intro a
    obtain ⟨h1, -⟩ := C.coefficient_mul_atom hX a
    have h2 : X * X * C.P a = (C.coef X a * C.coef X a) • C.P a := by
      rw [Matrix.mul_assoc, h1, Matrix.mul_smul, h1, smul_smul]
    rw [hidem, h1] at h2
    have h3 : (C.coef X a - C.coef X a * C.coef X a) • C.P a = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have : C.coef X a * (1 - C.coef X a) = 0 := by rw [mul_sub, mul_one]; exact h
      rcases mul_eq_zero.mp this with h' | h'
      · exact .inl h'
      · exact .inr (sub_eq_zero.mp h').symm
    · exact absurd h (atom_ne_zero a)
  have hsum : X = ∑ a, C.coef X a • C.P a := by
    calc X = X * ∑ a, C.P a := by rw [C.total, Matrix.mul_one]
      _ = ∑ a, C.coef X a • C.P a := by
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (C.coefficient_mul_atom hX a).1
  have htrace : ∑ a, C.coef X a = 1 := by
    have h := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, C.rank, smul_eq_mul] at h
    have hXt : X.trace = C.d := by
      show (C.P b)ᵀ.trace = C.d
      rw [Matrix.trace_transpose, C.rank]
    rw [hXt, ← Finset.sum_mul] at h
    have := mul_right_cancel₀ C.d_ne_zero (h.symm.trans (one_mul _).symm)
    exact this
  obtain ⟨a, ha⟩ : ∃ a, C.coef X a = 1 := by
    by_contra hall
    push Not at hall
    have : ∀ a, C.coef X a = 0 := fun a => (hcoef a).resolve_right (hall a)
    simp [this] at htrace
  refine ⟨a, ?_⟩
  rw [hsum, Finset.sum_eq_single a]
  · rw [ha, one_smul]
  · intro c _ hc
    rcases hcoef c with h | h
    · rw [h, zero_smul]
    · exfalso
      have e : ∀ x, C.coef X x = if C.coef X x = 1 then 1 else 0 := by
        intro x; rcases hcoef x with h' | h' <;> simp [h']
      rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_boole] at htrace
      have hcard : (Finset.univ.filter fun x => C.coef X x = 1).card = 1 := by exact_mod_cast htrace
      have hsub : ({a, c} : Finset C.A) ⊆ Finset.univ.filter fun x => C.coef X x = 1 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [ha]
        · rw [Finset.mem_singleton] at hx; subst hx; simp [h]
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hc), hcard] at this
      omega
  · simp

variable (htr : ∀ a, (C.P a)ᵀ ∈ C.code)
include htr

/-- Transposing atoms is injective. -/
theorem atomTranspose_inj : Function.Injective fun b => Classical.choose (atom_transpose_atom htr b) := by
  intro b b' h
  have e1 := Classical.choose_spec (atom_transpose_atom htr b)
  have e2 := Classical.choose_spec (atom_transpose_atom htr b')
  simp only at h
  rw [h] at e1
  exact atom_transpose_injective (e1.trans e2.symm)

/-- **The transposition of the atoms**, a permutation of the code points. -/
def atomTranspose : Equiv.Perm C.A :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (atomTranspose_inj htr))

/-- The transpose of a code atom is the atom at its transposed index. -/
theorem atomTranspose_spec (b : C.A) : (C.P b)ᵀ = C.P (atomTranspose htr b) :=
  Classical.choose_spec (atom_transpose_atom htr b)

omit htr in
/-- Code atoms with equal projections are equal. -/
theorem atom_eq_of_P {a b : C.A} (h : C.P a = C.P b) : a = b :=
  atom_transpose_injective (congrArg Matrix.transpose h)

/-- Transposing atoms is an involution. -/
theorem atomTranspose_invol (a : C.A) : atomTranspose htr (atomTranspose htr a) = a := by
  have h1 := atomTranspose_spec htr a
  have h2 := atomTranspose_spec htr (atomTranspose htr a)
  rw [← h1, Matrix.transpose_transpose] at h2
  exact (atom_eq_of_P h2).symm

/-- Each code atom is the transpose of the atom at its transposed index. -/
theorem atom_eq_transpose (a : C.A) : C.P a = (C.P (atomTranspose htr a))ᵀ := by
  rw [atomTranspose_spec htr, atomTranspose_invol htr]

omit htr

variable {Y : Type} [Fintype Y] [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}

variable {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The code permutation of a state with the transport laws. -/
def statePerm (hK : KrausProbeLaws C (cableBlock c t)) : Equiv.Perm C.A :=
  ((atomTranspose htr).trans (Classical.choose hK.perm)).trans (atomTranspose htr)

include htr in
/-- **The transport sends each atom to an atom.** -/
theorem probeTransport_atom_perm (hK : KrausProbeLaws C (cableBlock c t)) (a : C.A) :
    probeTransport c t (C.P a) = C.P (statePerm htr hK a) := by
  rw [atom_eq_transpose htr a, probeTransport_eq_sum]
  refine (codeTransport_atom C (Classical.choose_spec hK.perm) hK.unital _).trans ?_
  rw [atomTranspose_spec htr]
  rfl

include htr in
/-- **The transport permutes the basis of the code**: `T U = U Π`. -/
theorem transport_codeIso (hK : KrausProbeLaws C (cableBlock c t)) :
    transportMatrix c t * codeIso C = codeIso C * probePermMat C (statePerm htr hK) := by
  have hd := sqrt_d_ne_zero C
  ext p a
  have col : (fun q => codeIso C q a) = ((Real.sqrt C.d : ℂ))⁻¹ • entries (C.P a) := by
    funext q
    simp only [codeIso, Pi.smul_apply, entries, smul_eq_mul]
    rw [div_eq_inv_mul]
  have lhs : (transportMatrix c t * codeIso C) p a =
      ((Real.sqrt C.d : ℂ))⁻¹ * entries (probeTransport c t (C.P a)) p := by
    have h := congrFun (transportMatrix_mulVec c t (C.P a)) p
    rw [Matrix.mul_apply]
    have e : ∑ q, transportMatrix c t p q * codeIso C q a =
        ((Real.sqrt C.d : ℂ))⁻¹ * (transportMatrix c t *ᵥ entries (C.P a)) p := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := congrFun col q
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    rw [e, h]
  rw [lhs, probeTransport_atom_perm htr hK, Matrix.mul_apply, Finset.sum_eq_single (statePerm htr hK a)]
  · simp only [probePermMat, ite_true, mul_one, codeIso, entries]
    rw [div_eq_inv_mul]
  · intro b _ hb; simp [probePermMat, hb]
  · simp

end SymPlGH.Evaluation.Ordinary
