module

public import SymPlGH.Paper.Section14StepsChannel
public import SymPlGH.Evaluation.Frames.Projections

/-!
# Channels: `Φ^*Φ` is a projection at finite type, and `Φ = Φ Ψ` (Section 14.6, Step 4)

A map in Kraus form acts on the vectors of entries `vec X` of matrices by its matrix `sop K` on `ι × ι`
(`sop_mulVec`). For `Ψ = Φ^*Φ` this matrix is `(sop G)^* (sop G)`, positive semidefinite (`sop_psi`).

* `psi_idem` (the step `Two projections'): if `Φ` is unital and preserves the trace and the positive powers of
  `sop Ψ` lie on finitely many lines, then `Ψ` is an orthogonal projection: `Ψ ∘ Ψ = Ψ`.
* `kraus_eq_kraus_psi` (the step `A conjugation', end): then `Φ` vanishes on the orthogonal complement of the
  range of `Ψ`, so `Φ = Φ ∘ Ψ`.
* `rangeAlg`, `rangeHom`: the range of `Ψ` is a unital star subalgebra of the matrices, and `Φ` restricted to it is
  an injective star-algebra map that preserves the trace.
* `kraus_eq_conj` : if that restriction is the conjugation by a unitary `W`, then `Φ(X) = W Ψ(X) W^*` for all `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannel

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι J L : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

/-- The vector of entries of a matrix. -/
def vecE (X : Matrix ι ι ℂ) : ι × ι → ℂ := fun p => X p.1 p.2

/-- **The matrix of a map in Kraus form** on the vectors of entries. -/
def sop (K : J → Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun p q => ∑ j, K j p.1 q.1 * conj (K j p.2 q.2)

theorem sop_mulVec (K : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : sop K *ᵥ vecE X = vecE (kraus K X) := by
  funext ⟨a, b⟩
  have l : (sop K *ᵥ vecE X) (a, b) = ∑ c, ∑ e, ∑ j, K j a c * X c e * conj (K j b e) := by
    simp only [mulVec, dotProduct, sop, vecE, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have r : vecE (kraus K X) (a, b) = ∑ j, ∑ e, ∑ c, K j a c * X c e * conj (K j b e) := by
    simp only [vecE, kraus, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rfl
  rw [l, r]
  calc ∑ c, ∑ e, ∑ j, K j a c * X c e * conj (K j b e)
      = ∑ c, ∑ j, ∑ e, K j a c * X c e * conj (K j b e) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ c, ∑ e, K j a c * X c e * conj (K j b e) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem vec_injective : Function.Injective (vecE : Matrix ι ι ℂ → ι × ι → ℂ) := by
  intro X Y h
  ext a b
  exact congrFun h (a, b)

theorem sop_krausAdj (G : L → Matrix ι ι ℂ) : sop (fun l => (G l)ᴴ) = (sop G)ᴴ := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [sop, Matrix.of_apply, conjTranspose_apply, star_sum, star_mul', Complex.star_def,
    Complex.conj_conj]
  try exact Finset.sum_congr rfl fun _ _ => by ring

variable (G : L → Matrix ι ι ℂ)

/-- **The matrix of `Ψ = Φ^*Φ`** on the vectors of entries, `(sop G)^* (sop G)`. -/
def sopPsi : Matrix (ι × ι) (ι × ι) ℂ := (sop G)ᴴ * sop G

theorem sopPsi_mulVec (X : Matrix ι ι ℂ) : sopPsi G *ᵥ vecE X = vecE (psi G X) := by
  rw [sopPsi, ← mulVec_mulVec, sop_mulVec, ← sop_krausAdj, sop_mulVec, psi, krausAdj_eq]

theorem psi_one (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) : psi G 1 = 1 := by
  simp only [psi, kraus, krausAdj, Matrix.mul_one, unital]
  simpa only [Matrix.mul_one] using tp

/-- **`Ψ = Φ^*Φ` is an orthogonal projection** at finite type (the step `Two projections'). -/
theorem psi_idem (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (X : Matrix ι ι ℂ) :
    psi G (psi G X) = psi G X := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  rw [not_isEmpty_iff] at hι
  obtain ⟨x⟩ := hι
  have psd : (sopPsi G).PosSemidef := posSemidef_conjTranspose_mul_self (sop G)
  have fix : sopPsi G *ᵥ vecE 1 = vecE 1 := by rw [sopPsi_mulVec, psi_one G tp unital]
  have v0 : vecE (1 : Matrix ι ι ℂ) ≠ 0 := fun h => by
    have := congrFun h (x, x)
    simp [vecE] at this
  have idem : sopPsi G * sopPsi G = sopPsi G := by
    rcases SymPlGH.Evaluation.Frames.powers_rule psd finite with h0 | ⟨c, hc, P, hP, hT⟩
    · exact absurd (by rw [← fix, h0, zero_mulVec]) v0
    · have hcv : (c : ℂ) • (P *ᵥ vecE 1) = vecE 1 := by rw [← smul_mulVec, ← hT, fix]
      have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hPv : P *ᵥ vecE 1 = (c : ℂ)⁻¹ • vecE 1 := by
        calc P *ᵥ vecE 1 = (c : ℂ)⁻¹ • ((c : ℂ) • (P *ᵥ vecE 1)) := by
              rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = _ := by rw [hcv]
      have hPP : P *ᵥ (P *ᵥ vecE 1) = P *ᵥ vecE 1 := by rw [mulVec_mulVec, hP.idempotent]
      rw [hPv, mulVec_smul, hPv, smul_smul] at hPP
      have hcc : (c : ℂ)⁻¹ * (c : ℂ)⁻¹ = (c : ℂ)⁻¹ := by
        by_contra hne
        apply v0
        have := sub_eq_zero.mpr hPP
        rw [← sub_smul] at this
        exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      have c1 : (c : ℂ) = 1 := by
        have := mul_right_cancel₀ (inv_ne_zero hc0) (hcc.trans (one_mul _).symm)
        exact inv_eq_one.mp this
      rw [hT, c1, one_smul, hP.idempotent]
  apply vec_injective
  rw [← sopPsi_mulVec, ← sopPsi_mulVec, mulVec_mulVec, idem]

/-- **`Φ` vanishes on the orthogonal complement of the range of `Ψ`**: `Φ = Φ ∘ Ψ`. -/
theorem kraus_eq_kraus_psi (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) (X : Matrix ι ι ℂ) :
    kraus G X = kraus G (psi G X) := by
  set Y := X - psi G X
  have hY : psi G Y = 0 := by
    have : psi G Y = psi G X + (-1 : ℂ) • psi G (psi G X) := by
      rw [show Y = X + (-1 : ℂ) • psi G X by simp [Y, sub_eq_add_neg], psi_add, psi_smul]
    rw [this, psi_idem G tp unital finite]; simp
  have tr0 : trace ((kraus G Y)ᴴ * kraus G Y) = 0 := by
    rw [trace_kraus_adj, ← psi, hY, Matrix.mul_zero, trace_zero]
  have z := trace_conjTranspose_mul_self_eq_zero_iff.mp tr0
  have : kraus G X = kraus G (psi G X) + kraus G Y := by
    rw [← kraus_add]; simp [Y]
  rw [this, z, add_zero]

/-- **The range of `Ψ`** as a unital star subalgebra of the matrices. -/
def rangeAlg (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) :
    StarSubalgebra ℂ (Matrix ι ι ℂ) where
  carrier := {X | psi G X = X}
  mul_mem' := fun hX hY => range_mul G tp unital hX hY
  add_mem' := fun hX hY => by simp only [Set.mem_setOf_eq, psi_add] at *; rw [hX, hY]
  algebraMap_mem' := fun c => by
    simp only [Set.mem_setOf_eq, Algebra.algebraMap_eq_smul_one]
    rw [psi_smul, psi_one G tp unital]
  star_mem' := fun hX => by
    simp only [Set.mem_setOf_eq, star_eq_conjTranspose] at *
    exact range_star G hX

theorem kraus_one (unital : ∑ l, G l * (G l)ᴴ = 1) : kraus G 1 = 1 := by
  simp only [kraus, Matrix.mul_one, unital]

/-- **`Φ` on the range of `Ψ`**, a star-algebra map. -/
def rangeHom (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) :
    rangeAlg G tp unital →⋆ₐ[ℂ] Matrix ι ι ℂ where
  toFun X := kraus G X
  map_one' := kraus_one G unital
  map_mul' X Y := (hom_on_range G tp unital X.2 Y.2).1
  map_zero' := by simp [kraus]
  map_add' X Y := kraus_add G X Y
  commutes' c := by
    show kraus G (algebraMap ℂ (Matrix ι ι ℂ) c) = algebraMap ℂ (Matrix ι ι ℂ) c
    rw [Algebra.algebraMap_eq_smul_one, kraus_smul, kraus_one G unital]
  map_star' X := by
    show kraus G (star (X : Matrix ι ι ℂ)) = star (kraus G X)
    rw [star_eq_conjTranspose, star_eq_conjTranspose]
    exact kraus_conjTranspose G X

theorem rangeHom_injective (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1) :
    Function.Injective (rangeHom G tp unital) := by
  intro X Y h
  have h' : kraus G ((X : Matrix ι ι ℂ) + (-1 : ℂ) • Y) = 0 := by
    rw [kraus_add, kraus_smul]
    change kraus G X = kraus G Y at h
    rw [h]; simp
  have mem : psi G ((X : Matrix ι ι ℂ) + (-1 : ℂ) • Y) = (X : Matrix ι ι ℂ) + (-1 : ℂ) • Y := by
    rw [psi_add, psi_smul, X.2, Y.2]
  have := (hom_on_range G tp unital mem mem).2.2 h'
  apply Subtype.ext
  have : (X : Matrix ι ι ℂ) = Y := by
    have e := this
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at e
    exact e
  exact this

theorem rangeHom_trace (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (X : rangeAlg G tp unital) : trace (rangeHom G tp unital X) = trace (X : Matrix ι ι ℂ) :=
  trace_kraus G tp X

/-- **The conjugation** (the step `A conjugation'): if `Φ` on the range of `Ψ` is the conjugation by `W`, then
`Φ(X) = W Ψ(X) W^*` for every matrix `X`. -/
theorem kraus_eq_conj (tp : ∑ l, (G l)ᴴ * G l = 1) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G)) {W : Matrix ι ι ℂ}
    (hW : ∀ X : rangeAlg G tp unital, rangeHom G tp unital X = W * X * Wᴴ) (X : Matrix ι ι ℂ) :
    kraus G X = W * psi G X * Wᴴ := by
  rw [kraus_eq_kraus_psi G tp unital finite X]
  exact hW ⟨psi G X, psi_idem G tp unital finite X⟩

end SymPlGH.Paper.StepsChannel
