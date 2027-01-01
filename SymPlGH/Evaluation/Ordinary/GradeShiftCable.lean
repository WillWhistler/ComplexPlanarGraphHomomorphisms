module

public import SymPlGH.Evaluation.Ordinary.ClassWordCable
public import SymPlGH.Evaluation.Structural.FusionGroup

/-!
# The grade shifts of a state passed by the strand

See Section 17. Let `c` be a cabled passage of the strand past a
word `Y` and `t` a state of `Y` whose passage `W = c (1 ⊗ t)` has its blocks `W_z` in the
code `D`. Expanding the blocks on the atoms, `W_z = Σ_k τ_k(z) P_k` (`cableW_eq_shift`), defines
the states `τ_k` of `Y` (`shiftState`), with `τ_0 = t` by the unit flip (`shiftState_vac`).

When the cable is natural for the COPY product of the strand (`CopyCable`, the coordinate form of
`c (m ⊗ 1) = (1 ⊗ m) c_(A A, Y)`), the atoms carry an abelian law for which the pointwise product
maps `V_b ⊗ V_g` into `V_(b + g)` (`FusionRange`) and every atom has nonzero diagonal, the passage
of the strand shifts the index of the states by the grade of the strand (`cable_shift`):

    c (x ⊗ τ_g) = τ_(b + g) ⊗ x   for x in V_b.

The proof is the one of the text, at the level of matrices: the COPY naturality applied to
`x ⊗ y ⊗ t` with `y ∈ V_g`, the fusion of `x ⊙ y` into `V_(b + g)`, and cancellation of `y` by a
coordinate where `V_g` does not vanish. `fusionRange_of_input` derives the fusion law from the fusion input of
the atoms (Lemma 17.15).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Coeff

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- The coefficient of a matrix on an atom: `tr (P_a X) / d`. -/
def atomCoeff (X : Matrix (Fin n) (Fin n) ℂ) (a : C.A) : ℂ := (C.P a * X).trace / C.d

/-- The code atoms are orthogonal idempotents. -/
theorem atom_mul_atom (a b : C.A) : C.P a * C.P b = if a = b then C.P a else 0 := by
  split_ifs with h
  · subst h; exact C.idem a
  · exact C.orth h

/-- The coefficient of atom `a` in atom `b` is the indicator of `a = b`. -/
theorem atomCoeff_atom (a b : C.A) : atomCoeff C (C.P b) a = if a = b then 1 else 0 := by
  unfold atomCoeff
  rw [atom_mul_atom]
  split_ifs with h
  · rw [C.rank, div_self C.d_ne_zero]
  · rw [Matrix.trace_zero, zero_div]

/-- Atom coefficients are additive. -/
theorem atomCoeff_add (X Y : Matrix (Fin n) (Fin n) ℂ) (a : C.A) :
    atomCoeff C (X + Y) a = atomCoeff C X a + atomCoeff C Y a := by
  unfold atomCoeff
  rw [Matrix.mul_add, Matrix.trace_add, add_div]

/-- Atom coefficients are homogeneous. -/
theorem atomCoeff_smul (r : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (a : C.A) :
    atomCoeff C (r • X) a = r * atomCoeff C X a := by
  unfold atomCoeff
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- **Expansion of an element of the code on the atoms.** -/
theorem eq_sum_atomCoeff {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ C.code) :
    X = ∑ a, atomCoeff C X a • C.P a := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    simp only [atomCoeff_atom, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  | zero =>
    simp [atomCoeff]
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [atomCoeff_add, add_smul, Finset.sum_add_distrib]
  | smul r x _ hx =>
    conv_lhs => rw [hx]
    simp only [atomCoeff_smul, Finset.smul_sum, smul_smul]

/-- The atoms on the unit `η`: the rows of `P_k` sum to `[k = vac]`. -/
theorem atom_row_sum (k : C.A) (e' : Fin n) :
    ∑ e, C.P k e' e = if k = C.vac then 1 else 0 := by
  have hv : C.P C.vac *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := C.unit
  have row : ∀ a, ∑ e, C.P a e' e = (C.P a *ᵥ (fun _ => (1 : ℂ))) e' := fun a => by
    simp [Matrix.mulVec, dotProduct]
  rw [row]
  split_ifs with h
  · subst h; rw [hv]
  · rw [← hv, Matrix.mulVec_mulVec, C.orth h, Matrix.zero_mulVec]; rfl

include C in
/-- A code with atoms has positive order. -/
theorem atoms_order_pos : 0 < n := by
  have h := C.dim
  have ha : 0 < Fintype.card C.A := Fintype.card_pos_iff.mpr ⟨C.vac⟩
  rw [Fintype.card_fin] at h
  rw [← h]
  exact Nat.mul_pos ha C.d_pos

end Coeff

section Fusion

variable {n : ℕ} (C : CodeAtoms (Fin n)) [AddCommGroup C.A]

/-- **The fusion law of the atoms** in coordinates: the pointwise product of a column of `P_b` and
a column of `P_g` lies in `V_(b + g)`. -/
def FusionRange : Prop :=
  ∀ (b g k : C.A) (j j' e' : Fin n),
    ∑ e, C.P k e' e * (C.P b e j * C.P g e j') =
      if k = b + g then C.P b e' j * C.P g e' j' else 0

end Fusion

section FusionInput

variable {n : ℕ} (C : CodeAtoms (Fin n)) (h : C.FusionInput)

/-- The product of two atom blocks, `m (P_b ⊗ P_g)`. -/
theorem copy_adj_kron_apply (b g : C.A) (e j j' : Fin n) :
    ((copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g)) e (j, j') = C.P b e j * C.P g e j' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [copyMatrix, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ite_and,
    apply_ite (starRingEnd ℂ), ite_mul]

/-- `(1 - P_f) m (P_b ⊗ P_g) = 0` for `f = fuse b g`. -/
theorem fuse_range (b g : C.A) :
    C.P (C.fuse h b g) * ((copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g)) =
      (copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g) := by
  set f := C.fuse h b g
  set B := (copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g)
  have gram : B * Bᴴ = (1 / (C.s : ℂ)) • C.P f := by
    have hf := C.fuse_spec h b g
    have hs := C.s_ne_zero h
    have e1 : B * Bᴴ = (C.factor b g)ᴴ * C.factor b g := by
      simp only [B, CodeAtoms.factor, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, C.herm, Matrix.mul_assoc]
    rw [e1, C.factor_gram, ← hf, smul_smul, one_div, inv_mul_cancel₀ hs, one_smul]
  set Q := (1 : Matrix (Fin n) (Fin n) ℂ) - C.P f
  have hQ : Q * C.P f = 0 := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, C.idem, sub_self]
  have hQh : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, C.herm]
  have zero : (Q * B) * (Q * B)ᴴ = 0 := by
    rw [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, ← Matrix.mul_assoc B, gram,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hQ, Matrix.zero_mul, smul_zero]
  have hz : Q * B = 0 := by
    have := (Matrix.conjTranspose_mul_self_eq_zero (A := (Q * B)ᴴ)).mp
    rw [Matrix.conjTranspose_conjTranspose] at this
    have h2 := this zero
    rw [← Matrix.conjTranspose_conjTranspose (Q * B), h2, Matrix.conjTranspose_zero]
  have : B - C.P f * B = 0 := by
    rw [← hz]; simp only [Q, Matrix.sub_mul, Matrix.one_mul]
  exact (sub_eq_zero.mp this).symm

/-- **The fusion law from the fusion input** (for Lemma 17.7), for the group of the atoms. -/
theorem fusionRange_of_input :
    letI := C.fusionGroup h
    FusionRange C := by
  let _ : AddCommGroup C.A := C.fusionGroup h
  intro b g k j j' e'
  have hk : C.P k * ((copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g)) =
      if k = C.fuse h b g then (copyMatrix (Fin n))ᴴ * (C.P b ⊗ₖ C.P g) else 0 := by
    conv_lhs => rw [← fuse_range C h b g]
    rw [← Matrix.mul_assoc, atom_mul_atom]
    split_ifs with hkf
    · rw [hkf, fuse_range]
    · rw [Matrix.zero_mul]
  change _ = if k = C.fuse h b g then _ else _
  have := congrFun (congrFun hk e') (j, j')
  rw [Matrix.mul_apply] at this
  simp only [copy_adj_kron_apply] at this
  rw [this]
  split_ifs
  · exact copy_adj_kron_apply C b g e' j j'
  · rfl

end FusionInput

section Shift

variable {n : ℕ} (C : CodeAtoms (Fin n)) {Y : Type} [Fintype Y] [DecidableEq Y]
  (c : Y × Fin n → Fin n × Y → ℂ)

/-- **The shifted states** `τ_k` of a state passed by the strand: `W_z = Σ_k τ_k(z) P_k`. -/
def shiftState (t : Y → ℂ) (k : C.A) (z : Y) : ℂ := atomCoeff C (cableBlock c t z) k

/-- If the cable blocks of a state lie in the code, the cable passage shifts the atoms of the
    colours. -/
theorem cableW_eq_shift {t : Y → ℂ} (hW : ∀ z, cableBlock c t z ∈ C.code) (z : Y) (e' e : Fin n) :
    cableW c t (z, e') e = ∑ k, shiftState C c t k z * C.P k e' e := by
  have h := congrFun (congrFun (eq_sum_atomCoeff C (hW z)) e') e
  simp only [cableBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  exact h

/-- `τ_vac = t`, by the unit flip of the strand. -/
theorem shiftState_vac (laws : CableLaws c) {t : Y → ℂ} (hW : ∀ z, cableBlock c t z ∈ C.code)
    (z : Y) : shiftState C c t C.vac z = t z := by
  have e0 : Fin n := ⟨0, atoms_order_pos C⟩
  have lhs : ∑ e, cableW c t (z, e0) e = t z := by
    simp only [cableW]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, laws.anchorIn, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have rhs : ∑ e, cableW c t (z, e0) e = shiftState C c t C.vac z := by
    simp only [cableW_eq_shift C c hW]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, atom_row_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [← rhs, lhs]

/-- **The cable is natural for the COPY product of the strand**, in coordinates:
`[e₁ = e₂] c((z, e'), (e₁, z₀)) = Σ_z'' c((z, e'), (e₁, z'')) c((z'', e'), (e₂, z₀))`. -/
def CopyCable : Prop :=
  ∀ (z : Y) (e' e₁ e₂ : Fin n) (z₀ : Y),
    (if e₁ = e₂ then c (z, e') (e₁, z₀) else 0) =
      ∑ z'', c (z, e') (e₁, z'') * c (z'', e') (e₂, z₀)

variable [AddCommGroup C.A]

/-- **The grade shift of the states**: `c (x ⊗ τ_g) = τ_(b + g) ⊗ x` for every column `x` of `P_b`. -/
theorem cable_shift (copy : CopyCable c) (fusion : FusionRange C)
    (diag : ∀ a x, C.P a x x ≠ 0) {t : Y → ℂ} (hW : ∀ z, cableBlock c t z ∈ C.code)
    (b g : C.A) (z : Y) (e' j : Fin n) :
    ∑ e, ∑ x, c (z, e') (e, x) * C.P b e j * shiftState C c t g x =
      shiftState C c t (b + g) z * C.P b e' j := by
  -- the cable identity `N'` contracted with `t`
  have N' : ∀ e₁ e₂, (if e₁ = e₂ then cableW c t (z, e') e₁ else 0) =
      ∑ z'', c (z, e') (e₁, z'') * cableW c t (z'', e') e₂ := by
    intro e₁ e₂
    have hc : ∀ z₀, (if e₁ = e₂ then c (z, e') (e₁, z₀) else 0) * t z₀ =
        ∑ z'', c (z, e') (e₁, z'') * c (z'', e') (e₂, z₀) * t z₀ := by
      intro z₀; rw [copy z e' e₁ e₂ z₀, Finset.sum_mul]
    have l : (if e₁ = e₂ then cableW c t (z, e') e₁ else 0) =
        ∑ z₀, (if e₁ = e₂ then c (z, e') (e₁, z₀) else 0) * t z₀ := by
      split_ifs <;> simp [cableW]
    rw [l]
    simp only [hc, cableW, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  -- contract with a column of `P_g`
  have star1 : ∀ e₁ j', cableW c t (z, e') e₁ * C.P g e₁ j' =
      C.P g e' j' * ∑ z'', c (z, e') (e₁, z'') * shiftState C c t g z'' := by
    intro e₁ j'
    have h1 : cableW c t (z, e') e₁ * C.P g e₁ j' =
        ∑ e₂, (if e₁ = e₂ then cableW c t (z, e') e₁ else 0) * C.P g e₂ j' := by
      simp
    have h2 : ∀ z'', ∑ e₂, cableW c t (z'', e') e₂ * C.P g e₂ j' =
        shiftState C c t g z'' * C.P g e' j' := by
      intro z''
      calc ∑ e₂, cableW c t (z'', e') e₂ * C.P g e₂ j'
          = ∑ e₂, (∑ k, shiftState C c t k z'' * C.P k e' e₂) * C.P g e₂ j' := by
            simp only [cableW_eq_shift C c hW]
        _ = ∑ k, shiftState C c t k z'' * (C.P k * C.P g) e' j' := by
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = shiftState C c t g z'' * C.P g e' j' := by
            rw [Finset.sum_eq_single g]
            · rw [C.idem]
            · intro k _ hk; rw [C.orth hk, Matrix.zero_apply, mul_zero]
            · simp
    rw [h1]
    simp only [N', Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h2]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- contract with a column of `P_b`
  have key : ∀ j', C.P g e' j' *
      (∑ e, ∑ x, c (z, e') (e, x) * C.P b e j * shiftState C c t g x - shiftState C c t (b + g) z * C.P b e' j) = 0 := by
    intro j'
    have lhs : ∑ e₁, cableW c t (z, e') e₁ * (C.P b e₁ j * C.P g e₁ j') =
        shiftState C c t (b + g) z * (C.P b e' j * C.P g e' j') := by
      simp only [cableW_eq_shift C c hW, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, fusion b g _ j j' e', mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have rhs : ∑ e₁, cableW c t (z, e') e₁ * (C.P b e₁ j * C.P g e₁ j') =
        C.P g e' j' * ∑ e, ∑ x, c (z, e') (e, x) * C.P b e j * shiftState C c t g x := by
      have : ∀ e₁, cableW c t (z, e') e₁ * (C.P b e₁ j * C.P g e₁ j') =
          C.P b e₁ j * (cableW c t (z, e') e₁ * C.P g e₁ j') := fun _ => by ring
      simp only [this, star1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [mul_sub, ← rhs, lhs]
    ring
  have := key e'
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 (diag g e')
  · exact sub_eq_zero.mp h0

end Shift

end SymPlGH.Evaluation.Ordinary
