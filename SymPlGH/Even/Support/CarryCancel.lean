module

public import SymPlGH.Even.Support.SquareCup

@[expose] public section

attribute [local simp] Function.swap

/-!
# A carry and a mirror carry cancel into the two class carriers

Theorem 42.2 (the first of the three native moves, `W V ≃ D_R D_L` with
`V = W_(L,-1)`, unitary since the bases are orthonormal and every coefficient has modulus one), Section 14.

Let `W` be the right carry of power one, `D_R` the right carry of power zero, and `V^∨`, `D_L` the mirrors of the
right carries of powers one and zero of the transposed datum (one left site each). The class carrier `D_R` acts on `W`
from the left and `D_L` acts on `V^∨` from the right (`actR_mem`, `actL_mem`): `e_J ⊗ v_K ↦ [J = K] v_K`. Inserting
the coupling vector `ξ` of the bent square source between them gives the native map
`Φ = (act_R ⊗ act_L)(1 ⊗ ξ ⊗ 1) : D_R D_L → W V^∨`, which is diagonal in the class bases with the entries `ξ_(J,I)`
(`cancel0_apply`). All entries have the same modulus `√(t_R t_L)`, so `Φ / √(t_R t_L)` is a native unitary
(`exists_carryCancel`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}
  (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "FineR" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)
local notation "FineL" =>
  FieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) DR'.control.conjugate 2)

section Generic

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The left unit `B → 1 ⊗ B` in coordinates. -/
def genLunit : Matrix (Unit × B) B ℂ := (1 : Matrix B B ℂ).submatrix (Equiv.uniqueProd B Unit) id

/-- The associator `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)` in coordinates. -/
def genAssoc (X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] :
    Matrix (X × (Y × Z)) ((X × Y) × Z) ℂ :=
  (1 : Matrix ((X × Y) × Z) ((X × Y) × Z) ℂ).submatrix (Equiv.prodAssoc X Y Z).symm id

/-- The coupling of `B` into `A ⊗ B` by the coefficients `ξ` and the right coordinate action. -/
def genCouple (ξ : A × B → ℂ) : Matrix (A × B) B ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ (coordinateCopy (C := B))ᴴ) *
    (genAssoc A B B * ((Matrix.of (fun p (_ : Unit) => ξ p) ⊗ₖ (1 : Matrix B B ℂ)) *
      (genLunit (B := B) : Matrix (Unit × B) B ℂ)))

/-- The cancellation map in coordinates: `(act ⊗ 1)(assoc*)(1 ⊗ couple)`. -/
def genCancel (ξ : A × B → ℂ) : Matrix (A × B) (A × B) ℂ :=
  ((coordinateCopy (C := A))ᴴ ⊗ₖ (1 : Matrix B B ℂ)) * ((genAssoc A A B)ᴴ * ((1 : Matrix A A ℂ) ⊗ₖ genCouple ξ))

/-- The entry of the generic coupling at `(j, i)` and `i₀` is `ξ (j, i)` when `i = i₀`, and zero
    otherwise. -/
theorem genCouple_apply (ξ : A × B → ℂ) (j : A) (i i₀ : B) :
    genCouple ξ (j, i) i₀ = if i = i₀ then ξ (j, i) else 0 := by
  by_cases h : i = i₀
  · subst h
    simp [genCouple, genAssoc, genLunit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, ite_and, Finset.sum_ite_eq']
  · simp [genCouple, genAssoc, genLunit, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, ite_and, Finset.sum_ite_eq', h, Ne.symm h]

/-- The entry of the generic cancellation at `(j, i)` and `(j₀, i₀)` is `ξ (j, i)` when the two
    pairs agree, and zero otherwise. -/
theorem genCancel_apply (ξ : A × B → ℂ) (j j₀ : A) (i i₀ : B) :
    genCancel ξ (j, i) (j₀, i₀) = if j = j₀ ∧ i = i₀ then ξ (j, i) else 0 := by
  by_cases h : j = j₀ <;> by_cases h' : i = i₀
  · subst h h'
    simp [genCancel, genAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, genCouple_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel]
  · simp [genCancel, genAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, genCouple_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, h']
  · simp [genCancel, genAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, genCouple_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, h]
  · simp [genCancel, genAssoc, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, coordinateCopy, genCouple_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel, h]

/-- **A diagonal map whose entries have one modulus `c` is `c` times a unitary.** -/
theorem genCancel_unitary (ξ : A × B → ℂ) (c : ℝ) (pos : 0 < c) (norm : ∀ p, ‖ξ p‖ = c) :
    ((c : ℂ)⁻¹ • genCancel ξ)ᴴ * ((c : ℂ)⁻¹ • genCancel ξ) = 1 ∧
      ((c : ℂ)⁻¹ • genCancel ξ) * ((c : ℂ)⁻¹ • genCancel ξ)ᴴ = 1 := by
  have cne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  have sq (p : A × B) : star (ξ p) * ξ p = (c : ℂ) * c := by
    have h := Complex.conj_mul' (ξ p)
    rw [norm p] at h
    rw [show star (ξ p) = (starRingEnd ℂ) (ξ p) from rfl, h]
    ring
  have sq' (p : A × B) : ξ p * star (ξ p) = (c : ℂ) * c := by
    rw [mul_comm, sq]
  have cst : star ((c : ℂ)⁻¹) = (c : ℂ)⁻¹ := by simp
  have key : (c : ℂ)⁻¹ * (c : ℂ)⁻¹ * ((c : ℂ) * c) = 1 := by field_simp
  constructor
  · ext ⟨j, i⟩ ⟨j₀, i₀⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : j = j₀ <;> by_cases h' : i = i₀
    · subst h h'
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, genCancel_apply, smul_eq_mul, and_self,
          ite_true, Matrix.one_apply_eq, star_mul', cst]
        rw [← key, ← sq (j, i)]
        ring
      · intro b _ hb
        simp [genCancel_apply, hb]
      · simp
      · intro b _ hb
        simp [genCancel_apply, hb]
      · simp
    · simp [genCancel_apply, h', Ne.symm h', ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel]
    · simp [genCancel_apply, h, Ne.symm h, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel]
    · simp [genCancel_apply, h, Ne.symm h, ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel]
  · ext ⟨j, i⟩ ⟨j₀, i₀⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases h : j = j₀ <;> by_cases h' : i = i₀
    · subst h h'
      rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, genCancel_apply, smul_eq_mul, and_self,
          ite_true, Matrix.one_apply_eq, star_mul', cst]
        rw [← key, ← sq' (j, i)]
        ring
      · intro b _ hb
        simp [genCancel_apply, Ne.symm hb]
      · simp
      · intro b _ hb
        simp [genCancel_apply, Ne.symm hb]
      · simp
    · simp [genCancel_apply, h', Ne.symm h', ite_and, Finset.sum_ite_irrel]
    · simp [genCancel_apply, h, Ne.symm h, ite_and, Finset.sum_ite_irrel]
    · simp [genCancel_apply, h, Ne.symm h, ite_and, Finset.sum_ite_irrel]


end Generic

/-- The right class carrier `D_R`: the right carry of power zero. -/
abbrev classR : NativeObject D.residuePalette := carryObj C (degreePower C divides twoPower 0)

/-- The right carry `W = W_(R,-1)`: the right carry of power one. -/
abbrev carryW : NativeObject D.residuePalette := carryObj C (degreePower C divides twoPower 1)

/-- The left class carrier `D_L`: the mirror of the right carry of power zero of the transposed datum. -/
abbrev classL : NativeObject D.residuePalette := unmirrorObj D (carryObj C' (degreePower C' divides twoPower 0))

/-- The mirror carrier `V^∨`: the mirror of the right carry of power one of the transposed datum. -/
abbrev carryV : NativeObject D.residuePalette := unmirrorObj D (carryObj C' (degreePower C' divides twoPower 1))

/-- The left action of `D_R` on `W`. -/
def actR : Matrix (carryW C divides twoPower).X
    ((classR C divides twoPower).tensor (carryW C divides twoPower)).X ℂ :=
  (coordinateCopy (C := FineR))ᴴ

/-- The right action of `D_L` on `V^∨`. -/
def actL : Matrix (carryV C' divides twoPower).X
    ((carryV C' divides twoPower).tensor (classL C' divides twoPower)).X ℂ :=
  (coordinateCopy (C := FineL))ᴴ

variable (DL) in
include DL in
/-- The right action is a native map. -/
theorem actR_mem : actR C divides twoPower ∈
    ((classR C divides twoPower).tensor (carryW C divides twoPower)).Hom (carryW C divides twoPower) :=
  classAct_left_mem DL C divides twoPower 1

variable (DL') in
include DL' in
/-- The left action is a native map. -/
theorem actL_mem : actL C' divides twoPower ∈
    ((carryV C' divides twoPower).tensor (classL C' divides twoPower)).Hom (carryV C' divides twoPower) := by
  have h := unmirror_mem D (classAct_right_mem DL' C' divides twoPower 1)
  have t := unmirror_tensor_mem' D (carryObj C' (degreePower C' divides twoPower 1))
    (carryObj C' (degreePower C' divides twoPower 0))
  have c := comp_mem t h
  exact (congrArg (· ∈ ((carryV C' divides twoPower).tensor (classL C' divides twoPower)).Hom
    (carryV C' divides twoPower)) (Matrix.mul_one (coordinateCopy (C := FineL))ᴴ)).mp c

/-- The coupling vector of `W V^∨` on the objects. -/
def coupling : Matrix ((carryW C divides twoPower).tensor (carryV C' divides twoPower)).X
    (unitObj D.residuePalette).X ℂ :=
  squareCupVector C C'

/-- The coupling is a native map. -/
theorem coupling_mem : coupling C C' divides twoPower ∈
    (unitObj D.residuePalette).Hom ((carryW C divides twoPower).tensor (carryV C' divides twoPower)) :=
  squareCup_mem C C' divides twoPower

/-- **`D_L` coupled into `W V^∨`**: `e_I ↦ ∑_J ξ_(J,I) v_J ⊗ v^∨_I`, the coupling vector followed by the right action
of `D_L` on `V^∨`. -/
def coupleL : Matrix ((carryW C divides twoPower).tensor (carryV C' divides twoPower)).X
    (classL C' divides twoPower).X ℂ :=
  ((1 : Matrix (carryW C divides twoPower).X (carryW C divides twoPower).X ℂ) ⊗ₖ actL C' divides twoPower) *
    (assocMat (carryW C divides twoPower) (carryV C' divides twoPower) (classL C' divides twoPower) *
      ((coupling C C' divides twoPower ⊗ₖ
          (1 : Matrix (classL C' divides twoPower).X (classL C' divides twoPower).X ℂ)) *
        lunit (classL C' divides twoPower)))

variable (DL') in
include DL' in
/-- The left coupling is a native map. -/
theorem coupleL_mem : coupleL C C' divides twoPower ∈
    (classL C' divides twoPower).Hom ((carryW C divides twoPower).tensor (carryV C' divides twoPower)) := by
  have h1 := lunit_mem (classL C' divides twoPower)
  have h2 := tensor_mem (coupling_mem C C' divides twoPower) (one_mem (classL C' divides twoPower))
  have h3 := assocMat_mem (carryW C divides twoPower) (carryV C' divides twoPower) (classL C' divides twoPower)
  have h4 := tensor_mem (one_mem (carryW C divides twoPower)) (actL_mem DL' C' divides twoPower)
  exact comp_mem (comp_mem (comp_mem h1 h2) h3) h4

/-- **The cancellation map** `(act_R ⊗ 1)(assoc)(1 ⊗ coupleL) : D_R D_L → W V^∨`. -/
def cancel0 : Matrix ((carryW C divides twoPower).tensor (carryV C' divides twoPower)).X
    ((classR C divides twoPower).tensor (classL C' divides twoPower)).X ℂ :=
  (actR C divides twoPower ⊗ₖ (1 : Matrix (carryV C' divides twoPower).X (carryV C' divides twoPower).X ℂ)) *
    ((assocMat (classR C divides twoPower) (carryW C divides twoPower) (carryV C' divides twoPower))ᴴ *
      ((1 : Matrix (classR C divides twoPower).X (classR C divides twoPower).X ℂ) ⊗ₖ coupleL C C' divides twoPower))

variable (DL DL') in
include DL DL' in
/-- The cancellation is a native map. -/
theorem cancel0_mem : cancel0 C C' divides twoPower ∈
    ((classR C divides twoPower).tensor (classL C' divides twoPower)).Hom
      ((carryW C divides twoPower).tensor (carryV C' divides twoPower)) := by
  have h5 := tensor_mem (one_mem (classR C divides twoPower)) (coupleL_mem C DL' C' divides twoPower)
  have h6 := adjoint_mem (MirrorData.ofControl DR.control)
    (assocMat_mem (classR C divides twoPower) (carryW C divides twoPower) (carryV C' divides twoPower))
  have h7 := tensor_mem (actR_mem DL C divides twoPower) (one_mem (carryV C' divides twoPower))
  exact comp_mem (comp_mem h5 h6) h7

/-- **The cancellation unitary** `Φ / √(t_R t_L) : D_R D_L → W V^∨`. -/
def cancelU : Matrix ((carryW C divides twoPower).tensor (carryV C' divides twoPower)).X
    ((classR C divides twoPower).tensor (classL C' divides twoPower)).X ℂ :=
  ((Real.sqrt C.fine.width * Real.sqrt C'.fine.width : ℝ) : ℂ)⁻¹ • cancel0 C C' divides twoPower

variable (DL DL') in
include DL DL' in
/-- **The opposite carries cancel into the class carriers** (Theorem 42.2, `W W^∨ ≃ D_R D_L`): `cancelU` is a native
unitary `D_R D_L → W V^∨`. -/
theorem cancelU_mem : cancelU C C' divides twoPower ∈
    ((classR C divides twoPower).tensor (classL C' divides twoPower)).Hom
      ((carryW C divides twoPower).tensor (carryV C' divides twoPower)) :=
  Submodule.smul_mem _ _ (cancel0_mem DL C DL' C' divides twoPower)

variable (DL DL') in
include DL DL' in
/-- **A carry followed by a mirror carry is dominated by the two class carriers** (Theorem 42.2, `W W^∨ ≃ D_R D_L`):
the adjoint of the cancellation unitary is a native isometry `W V^∨ → D_R D_L`. -/
theorem carryCancel_dominated :
    Dominated ((carryW C divides twoPower).tensor (carryV C' divides twoPower))
      (fun _ : Unit => (classR C divides twoPower).tensor (classL C' divides twoPower)) := by
  have pos : 0 < Real.sqrt C.fine.width * Real.sqrt C'.fine.width :=
    mul_pos (Real.sqrt_pos.2 (by exact_mod_cast C.fine.width_pos))
      (Real.sqrt_pos.2 (by exact_mod_cast C'.fine.width_pos))
  refine Dominated.of_isometry () (cancelU C C' divides twoPower)ᴴ
    (adjoint_mem (MirrorData.ofControl DR.control) (cancelU_mem DL C DL' C' divides twoPower)) ?_
  rw [Matrix.conjTranspose_conjTranspose]
  exact (genCancel_unitary (A := FineR) (B := FineL) (fun p => squareCupVector C C' p ()) _ pos
    (fun p => squareCup_norm C C' p.1 p.2)).2

end SymPlGH.Even.Support
