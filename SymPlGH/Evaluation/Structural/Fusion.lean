module

public import SymPlGH.Evaluation.Structural.Atoms
public import SymPlGH.Evaluation.Structural.PowerRays
public import SymPlGH.Evaluation.Frames.Point
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Strong abelian fusion of the atoms

Theorem 17.5 and Lemma 17.15 (the opened labels have an abelian law Γ, the products `√s μ_ab` are coisometries
onto `V_(a+b)`).

The calculation is made on the atoms of the code themselves. With `μ = Δ†` the COPY product,
`μ (X ⊗ Y) μ† = X ∘ Y` is the Schur product. Put
`t(a, b, c) = (s / d) Tr(P_c (P_a ∘ P_b))`. It is nonnegative, `∑_c t(a, b, c) = 1` by the
flat diagonal `P_a(x, x) = 1 / s` (Theorem 17.5(d)), and `t(0, b, c) = [b = c]` by `P_0 ∘ P_b = P_b / s`
(Theorem 17.5(d)). If the pointwise powers of `t` lie on finitely many rays, then `t` is `0`–`1` with one
`c = f(a, b)` for every pair, and `s P_a ∘ P_b = P_f(a,b)`. Associativity and commutativity of
the Schur product make `f` an abelian group law with identity `0`; no Perron–Frobenius step is
needed at the level of the atoms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The COPY product reads the Schur product: `μ (X ⊗ Y) μ† = X ∘ Y`. -/
theorem copy_kron_copy (X Y : Matrix ι ι ℂ) :
    (copyMatrix ι)ᴴ * (X ⊗ₖ Y) * copyMatrix ι = X ⊙ Y := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, copyMatrix, Fintype.sum_prod_type,
    kroneckerMap_apply, hadamard_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp only [and_self, ite_true]
      rw [sum_sum_ite_and (fun x y => X x j * Y y j)]
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

namespace CodeAtoms

variable (C : CodeAtoms ι)

/-- The number of atoms. -/
abbrev s : ℕ := Fintype.card C.A

/-- The fusion table `t(a, b, c) = (s / d) Tr(P_c (P_a ∘ P_b))` Lemma 17.15. -/
def fusionTable (t : C.A × C.A × C.A) : ℂ :=
  ((C.s : ℂ) / C.d) * (C.P t.2.2 * (C.P t.1 ⊙ C.P t.2.1)).trace

/-- **The inputs of the fusion calculation**: the flat diagonal and the vacuum product of Theorem 17.5, and
finite type of the pointwise powers of the fusion table (the table is read by an actual tensor at the boundary
`K K K`, its pointwise powers by merging with the COPY of the code). -/
structure FusionInput : Prop where
  diag : ∀ a x, C.P a x x = 1 / C.s
  vacuum : ∀ b, C.P C.vac ⊙ C.P b = (1 / C.s : ℂ) • C.P b
  rays : FinitePointwiseRays C.fusionTable

/-- The factor `B = (P_a ⊗ P_b) Δ` with `B† B = P_a ∘ P_b`. -/
def factor (a b : C.A) : Matrix (ι × ι) ι ℂ := (C.P a ⊗ₖ C.P b) * copyMatrix ι

/-- The Gram matrix of a fusion factor is the Schur product of the atoms. -/
theorem factor_gram (a b : C.A) : (C.factor a b)ᴴ * C.factor a b = C.P a ⊙ C.P b := by
  unfold factor
  rw [conjTranspose_mul, conjTranspose_kronecker, C.herm, C.herm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (C.P a ⊗ₖ C.P b), ← mul_kronecker_mul, C.idem, C.idem,
    ← Matrix.mul_assoc, copy_kron_copy]

/-- The size `s` is nonzero. -/
theorem s_ne_zero (_h : FusionInput C) : (C.s : ℂ) ≠ 0 := by
  have : 0 < C.s := Fintype.card_pos_iff.mpr ⟨C.vac⟩
  exact_mod_cast this.ne'

/-- The trace of an atom times a Schur product, as a Gram trace. -/
theorem trace_mul_schur (a b c : C.A) :
    (C.P c * (C.P a ⊙ C.P b)).trace =
      ((C.factor a b * C.P c)ᴴ * (C.factor a b * C.P c)).trace := by
  have e : (C.factor a b * C.P c)ᴴ * (C.factor a b * C.P c) =
      C.P c * (C.P a ⊙ C.P b) * C.P c := by
    rw [conjTranspose_mul, C.herm, Matrix.mul_assoc, ← Matrix.mul_assoc (C.factor a b)ᴴ,
      factor_gram, Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, trace_mul_comm (C.P c), trace_mul_comm (C.P c), Matrix.mul_assoc, C.idem]

/-- The fusion table entries are nonnegative. -/
theorem fusionTable_nonneg (t : C.A × C.A × C.A) : 0 ≤ C.fusionTable t := by
  unfold fusionTable
  rw [trace_mul_schur]
  refine mul_nonneg ?_ (posSemidef_conjTranspose_mul_self _).trace_nonneg
  exact div_nonneg (by exact_mod_cast Nat.zero_le _) (by exact_mod_cast Nat.zero_le _)

/-- The trace of the Schur product of two atoms is `d / s`. -/
theorem trace_schur (h : FusionInput C) (a b : C.A) :
    (C.P a ⊙ C.P b).trace = C.d / C.s := by
  simp only [trace, diag, hadamard_apply, h.diag, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hn : (Fintype.card ι : ℂ) = C.s * C.d := by exact_mod_cast C.dim.symm
  rw [hn]
  have := C.s_ne_zero h
  field_simp

/-- The fusion table entries over the third atom sum to `1`. -/
theorem sum_fusionTable (h : FusionInput C) (a b : C.A) :
    ∑ c, C.fusionTable (a, b, c) = 1 := by
  simp only [fusionTable, ← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul, C.total,
    Matrix.one_mul, trace_schur C h]
  have := C.s_ne_zero h
  have := C.d_ne_zero
  field_simp

/-- Fusing with the vacuum gives the indicator of the identity fusion. -/
theorem fusionTable_vacuum (h : FusionInput C) (b c : C.A) :
    C.fusionTable (C.vac, b, c) = if c = b then 1 else 0 := by
  simp only [fusionTable, h.vacuum, Matrix.mul_smul, trace_smul, atom_mul, smul_eq_mul]
  have := C.s_ne_zero h
  have := C.d_ne_zero
  split_ifs
  · rw [C.rank]; field_simp
  · simp

/-- The fusion table entries are `0` or `1`. -/
theorem fusionTable_zero_or_one (h : FusionInput C) (t : C.A × C.A × C.A) :
    C.fusionTable t = 0 ∨ C.fusionTable t = 1 := by
  by_cases ht : C.fusionTable t = 0
  · exact Or.inl ht
  · right
    have pos : 0 < C.fusionTable t := lt_of_le_of_ne (C.fusionTable_nonneg t) (Ne.symm ht)
    have one : C.fusionTable (C.vac, t.1, t.1) = 1 := by rw [fusionTable_vacuum C h]; simp
    have pos1 : 0 < C.fusionTable (C.vac, t.1, t.1) := by rw [one]; exact zero_lt_one
    rw [eq_of_finitePointwiseRays h.rays pos pos1, one]

/-- Each pair of atoms fuses into some atom. -/
theorem exists_fusion (h : FusionInput C) (a b : C.A) : ∃ f, C.fusionTable (a, b, f) = 1 := by
  by_contra hne
  push Not at hne
  have : ∑ c, C.fusionTable (a, b, c) = 0 := Finset.sum_eq_zero fun c _ =>
    (C.fusionTable_zero_or_one h (a, b, c)).resolve_right (hne c)
  rw [sum_fusionTable C h] at this
  exact one_ne_zero this

/-- Each pair of atoms fuses into exactly one atom. -/
theorem fusionTable_other (h : FusionInput C) {a b f : C.A} (hf : C.fusionTable (a, b, f) = 1)
    {c : C.A} (hc : c ≠ f) : C.fusionTable (a, b, c) = 0 := by
  have sum := sum_fusionTable C h a b
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f), hf, add_eq_left] at sum
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => C.fusionTable_nonneg (a, b, x))).mp sum c
    (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)

/-- The Schur product of two atoms is orthogonal to the atoms they do not fuse into. -/
theorem schur_mul_other (h : FusionInput C) {a b c : C.A} (hc : C.fusionTable (a, b, c) = 0) :
    (C.P a ⊙ C.P b) * C.P c = 0 := by
  have hs := C.s_ne_zero h
  have hd := C.d_ne_zero
  have htr : ((C.factor a b * C.P c)ᴴ * (C.factor a b * C.P c)).trace = 0 := by
    unfold fusionTable at hc
    rw [trace_mul_schur] at hc
    rcases mul_eq_zero.mp hc with h0 | h0
    · exact absurd h0 (div_ne_zero hs hd)
    · exact h0
  have hG := trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  rw [← factor_gram, Matrix.mul_assoc, hG, Matrix.mul_zero]

/-- The Schur product of two atoms is self-adjoint. -/
theorem schur_hermitian (a b : C.A) : (C.P a ⊙ C.P b)ᴴ = C.P a ⊙ C.P b := by
  rw [← factor_gram, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Summing the Schur products of an atom with all atoms gives `1 / s`. -/
theorem sum_schur (h : FusionInput C) (a : C.A) : ∑ b, C.P a ⊙ C.P b = (1 / C.s : ℂ) • 1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [hadamard_apply]
  rw [← Finset.mul_sum, ← Matrix.sum_apply, C.total]
  by_cases hij : i = j
  · subst hij; simp [h.diag]
  · simp [hij]

/-- **Strong fusion** (Lemma 17.15): `s P_a ∘ P_b` is the atom `P_f`. -/
theorem schur_eq_atom (h : FusionInput C) {a b f : C.A} (hf : C.fusionTable (a, b, f) = 1) :
    (C.s : ℂ) • (C.P a ⊙ C.P b) = C.P f := by
  have hs := C.s_ne_zero h
  set S := C.P a ⊙ C.P b with hS
  have right : S * C.P f = S := by
    have : S = ∑ c, S * C.P c := by rw [← Matrix.mul_sum, C.total, Matrix.mul_one]
    conv_rhs => rw [this]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f), Finset.sum_eq_zero, add_zero]
    intro c hc
    exact C.schur_mul_other h (C.fusionTable_other h hf (Finset.mem_erase.mp hc).1)
  have left : C.P f * S = S := by
    have := congrArg conjTranspose right
    rwa [conjTranspose_mul, C.herm, hS, C.schur_hermitian] at this
  -- `P_f (∑_b S_ab) P_f - S = ∑_{b' ≠ b} P_f S_ab' P_f` is positive with trace zero.
  set X : C.A → Matrix ι ι ℂ := fun b' => C.P f * (C.P a ⊙ C.P b') * C.P f with hX
  have Xpsd : ∀ b', (X b').PosSemidef := by
    intro b'
    have : X b' = (C.factor a b' * C.P f)ᴴ * (C.factor a b' * C.P f) := by
      show C.P f * (C.P a ⊙ C.P b') * C.P f = _
      rw [conjTranspose_mul, C.herm, Matrix.mul_assoc (C.P f) (C.factor a b')ᴴ,
        ← Matrix.mul_assoc (C.factor a b')ᴴ, factor_gram, Matrix.mul_assoc]
    rw [this]; exact posSemidef_conjTranspose_mul_self _
  have Xb : X b = S := by
    show C.P f * S * C.P f = S
    rw [Matrix.mul_assoc, right, left]
  have total : ∑ b', X b' = (1 / C.s : ℂ) • C.P f := by
    simp only [hX, ← Finset.sum_mul, ← Finset.mul_sum, sum_schur C h, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, C.idem]
  have rest : (∑ b' ∈ Finset.univ.erase b, X b').PosSemidef :=
    posSemidef_sum _ fun b' _ => Xpsd b'
  have split : (1 / C.s : ℂ) • C.P f = S + ∑ b' ∈ Finset.univ.erase b, X b' := by
    rw [← total, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), Xb]
  have trzero : (∑ b' ∈ Finset.univ.erase b, X b').trace = 0 := by
    have := congrArg trace split
    rw [trace_add, trace_smul, C.rank, hS, trace_schur C h, smul_eq_mul] at this
    have hd := C.d_ne_zero
    have : (∑ b' ∈ Finset.univ.erase b, X b').trace = 1 / C.s * C.d - C.d / C.s := by
      rw [this]; ring
    rw [this]; ring
  have zero := (rest.trace_eq_zero_iff).mp trzero
  rw [zero, add_zero] at split
  rw [← split, smul_smul, mul_one_div_cancel hs, one_smul]

/-- Distinct atom indices give distinct atoms. -/
theorem atom_injective : Function.Injective C.P := by
  intro a b hab
  by_contra hne
  have h0 : C.P a * C.P b = 0 := C.orth hne
  rw [← hab, C.idem] at h0
  have := C.rank a
  rw [h0, trace_zero] at this
  exact C.d_ne_zero this.symm

end CodeAtoms

end SymPlGH.Evaluation.Structural
