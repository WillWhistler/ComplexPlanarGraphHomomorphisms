module

public import SymPlGH.Paper.Section15StepsSymmetryCalculusAssoc

/-!
# Section 15.11, Lemma 15.44(iii): the identities of the words, cut by `e`

The identity of a word `U` is the projection `idw U = e ⊗ P_{U₁} ⊗ ⋯ ⊗ P_{U_k}`: the central projection `e` of `𝒩`
on the first factor and the projections of the objects on their strings (`idw`). It is a self-adjoint idempotent map
of bimodules (`idw_herm`, `idw_idem`, `bimod_idw`); the balanced tensor of two identities is the identity of the
joined word (`tens_idw`), and the identity of the empty word, `e` itself, is a unit for the balanced tensor
(`tens_nil_left`, `tens_nil_right`): here `e` acts alike from the left and from the right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

variable (D : Data)

/-- The central projection `e`, as left multiplication on `𝒩`. -/
def ecut : Matrix D.G D.G ℂ := ∑ x, D.e x • Lb D.m x

/-- The projections of the objects along a word. -/
def projW : (U : List D.ι) → Matrix (wordOf D.X U) (wordOf D.X U) ℂ
  | [] => 1
  | a :: U => D.proj a ⊗ₖ projW U

/-- **The identity of a word**: `e ⊗ P_{U₁} ⊗ ⋯ ⊗ P_{U_k}`. -/
def idw (U : List D.ι) : Matrix (wordSpace D U) (wordSpace D U) ℂ := ecut D ⊗ₖ projW D U

variable {D}

theorem projW_herm : ∀ U : List D.ι, (projW D U)ᴴ = projW D U
  | [] => Matrix.conjTranspose_one
  | a :: U => by
    show (D.proj a ⊗ₖ projW D U)ᴴ = D.proj a ⊗ₖ projW D U
    rw [Matrix.conjTranspose_kronecker, D.proj_herm, projW_herm U]

theorem projW_idem : ∀ U : List D.ι, projW D U * projW D U = projW D U
  | [] => Matrix.one_mul _
  | a :: U => by
    show (D.proj a ⊗ₖ projW D U) * (D.proj a ⊗ₖ projW D U) = D.proj a ⊗ₖ projW D U
    rw [← Matrix.mul_kronecker_mul, D.proj_idem, projW_idem U]

theorem idw_herm (U : List D.ι) : (idw D U)ᴴ = idw D U := by
  simp only [idw, Matrix.conjTranspose_kronecker, projW_herm, ecut]
  rw [D.e_herm]

theorem idw_idem (U : List D.ι) : idw D U * idw D U = idw D U := by
  rw [idw, ← Matrix.mul_kronecker_mul, projW_idem]
  rw [show ecut D * ecut D = ecut D from D.e_idem]

/-- `∑_y (A L_x)_{x'y} 1_y = A_{x'x}` (the right unit law). -/
theorem mul_Lb_one (A : Matrix D.G D.G ℂ) (x x' : D.G) :
    ∑ y, (A * Lb D.m x) x' y * D.one y = A x' x := by
  simp only [Matrix.mul_apply, Lb, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, D.alg.runit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- `∑_y (ecut)_{zy} 1_y = e_z`. -/
theorem ecut_one (z : D.G) : ∑ y, ecut D z y * D.one y = D.e z := by
  simp only [ecut, Matrix.sum_apply, Matrix.smul_apply, Lb, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, D.alg.runit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The central projection `e` multiplies on the right as on the left. -/
theorem sum_e_Rb : ∑ k, D.e k • Rb D.m k = ecut D := by
  ext x' x
  have key : ∑ y, (ecut D * Lb D.m x) x' y * D.one y = ∑ y, (Lb D.m x * ecut D) x' y * D.one y := by
    rw [show ecut D * Lb D.m x = Lb D.m x * ecut D from D.e_central x]
  rw [mul_Lb_one] at key
  simp only [Matrix.mul_apply, Finset.sum_mul] at key
  rw [Finset.sum_comm] at key
  simp only [mul_assoc, ← Finset.mul_sum, ecut_one] at key
  rw [key]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Rb, Lb, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


section Coeff

variable {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

theorem coeff_ecut_kron (k : D.G) (P : Matrix B' B ℂ) : nCoeff D.one k (ecut D ⊗ₖ P) = D.e k • P := by
  ext v u
  simp only [nCoeff, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← ecut_one k, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem coeff_mul_oneKron (k : D.G) (h : Matrix (D.G × B') (D.G × B) ℂ) (P : Matrix B B ℂ) :
    nCoeff D.one k (h * ((1 : Matrix D.G D.G ℂ) ⊗ₖ P)) = nCoeff D.one k h * P := by
  ext v u
  simp only [nCoeff, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coeff_oneKron_mul (k : D.G) (h : Matrix (D.G × B') (D.G × B) ℂ) (P : Matrix B' B' ℂ) :
    nCoeff D.one k (((1 : Matrix D.G D.G ℂ) ⊗ₖ P) * h) = P * nCoeff D.one k h := by
  ext v u
  simp only [nCoeff, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Coeff

theorem asc_one_kron {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (P : Matrix A A ℂ)
    (Q : Matrix B B ℂ) : asc (((1 : Matrix D.G D.G ℂ) ⊗ₖ P) ⊗ₖ Q) = (1 : Matrix D.G D.G ℂ) ⊗ₖ (P ⊗ₖ Q) := by
  ext ⟨g, a, b⟩ ⟨g', a', b'⟩
  simp [asc, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_assoc]

/-- **`e` acts on a word from the right as from the left.** -/
theorem wordR_e : ∀ U : List D.ι, ∑ k, D.e k • wordR D U k = ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)
  | [] => by
    show ∑ k, D.e k • (Rb D.m k ⊗ₖ (1 : Matrix (wordOf D.X []) (wordOf D.X []) ℂ)) = _
    simp only [← Matrix.smul_kronecker, ← nSum_kron, sum_e_Rb]
  | a :: U => by
    show ∑ k, D.e k • nCarry D.one (D.rAct a) (wordR D U k) = _
    simp only [← carry_smul, ← carry_sum, wordR_e U]
    rw [show ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ) =
      ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ) from rfl]
    simp only [nCarry, coeff_ecut_kron, Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← nSum_kron, D.e_alike]
    rw [asc_kron_one]
    rfl

/-- Carrying a map `e ⊗ P` past a word. -/
theorem carry_ecut {U : List D.ι} {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (P : Matrix B' B ℂ) :
    nCarry D.one (wordR D U) (ecut D ⊗ₖ P) = asc ((ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) ⊗ₖ P) := by
  simp only [nCarry, coeff_ecut_kron, Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← nSum_kron, wordR_e]

/-- The right action on a word commutes with the projections of its objects. -/
theorem wordR_projW : ∀ (U : List D.ι) (n : D.G),
    wordR D U n * ((1 : Matrix D.G D.G ℂ) ⊗ₖ projW D U) = ((1 : Matrix D.G D.G ℂ) ⊗ₖ projW D U) * wordR D U n
  | [], n => by
    simp only [projW, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  | a :: U, n => by
    show nCarry D.one (D.rAct a) (wordR D U n) * ((1 : Matrix D.G D.G ℂ) ⊗ₖ (D.proj a ⊗ₖ projW D U)) =
      ((1 : Matrix D.G D.G ℂ) ⊗ₖ (D.proj a ⊗ₖ projW D U)) * nCarry D.one (D.rAct a) (wordR D U n)
    have hc : ∀ k, nCoeff D.one k (wordR D U n) * projW D U = projW D U * nCoeff D.one k (wordR D U n) := by
      intro k
      rw [← coeff_mul_oneKron, ← coeff_oneKron_mul, wordR_projW U n]
    rw [← asc_one_kron, nCarry, asc_mul, asc_mul]
    congr 1
    simp only [Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul, D.proj_rAct, hc]

/-- **The identity of a word is a map of bimodules.** -/
theorem bimod_idw (U : List D.ι) : Bimod D (idw D U) := by
  refine ⟨fun x => ?_, fun n => ?_⟩
  · rw [idw, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [show ecut D * Lb D.m x = Lb D.m x * ecut D from D.e_central x]
  · have he : (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) * wordR D U n =
        wordR D U n * (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) := by
      simp only [ecut, nSum_kron, Matrix.smul_kronecker, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
        Matrix.mul_smul, (wordR_isRAct D U).left]
    have hsplit : idw D U = (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) *
        ((1 : Matrix D.G D.G ℂ) ⊗ₖ projW D U) := by
      rw [idw, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hsplit, Matrix.mul_assoc, ← wordR_projW, ← Matrix.mul_assoc, he, Matrix.mul_assoc]


theorem projW_append : ∀ U U' : List D.ι,
    projW D (U ++ U') = (projW D U ⊗ₖ projW D U').submatrix (wordAppend D.X U U') (wordAppend D.X U U')
  | [], U' => by
    ext w w'
    simp [projW, wordAppend, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [if_pos (Subsingleton.elim _ _)]
    rfl
  | a :: U, U' => by
    ext ⟨x, w⟩ ⟨x', w'⟩
    show (D.proj a ⊗ₖ projW D (U ++ U')) (x, w) (x', w') = _
    rw [projW_append U U']
    show D.proj a x x' * (projW D U ((wordAppend D.X U U') w).1 ((wordAppend D.X U U') w').1 *
        projW D U' ((wordAppend D.X U U') w).2 ((wordAppend D.X U U') w').2) =
      (D.proj a x x' * projW D U ((wordAppend D.X U U') w).1 ((wordAppend D.X U U') w').1) *
        projW D U' ((wordAppend D.X U U') w).2 ((wordAppend D.X U U') w').2
    ring

theorem ecut_idem : ecut D * ecut D = ecut D := D.e_idem

/-- **The balanced tensor of two identities is the identity of the joined word.** -/
theorem tens_idw (U U' : List D.ι) : bTens D (idw D U) (idw D U') = idw D (U ++ U') := by
  unfold bTens
  rw [show idw D U' = ecut D ⊗ₖ projW D U' from rfl, carry_ecut, asc_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, idw, ← Matrix.mul_kronecker_mul, ecut_idem, Matrix.mul_one]
  ext ⟨g, w⟩ ⟨g', w'⟩
  simp [wordJoin, splitEq, asc, idw, projW_append, Matrix.kroneckerMap_apply, mul_assoc]

/-- **The identity of the empty word is a left unit** for maps absorbing the identities. -/
theorem tens_nil_left {U' V' : List D.ι} {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} (hg : LeftLin D.m g)
    (hcut : idw D V' * g = g) : bTens D (idw D []) g = g := by
  unfold bTens
  rw [← join_mul]
  have h1 : wordJoin D (U := []) (V := []) (U' := V') (V' := V')
      (asc (idw D [] ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ))) =
      ecut D ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ) := by
    ext ⟨g₀, w⟩ ⟨g₁, w'⟩
    simp [wordJoin, splitEq, asc, idw, projW, wordAppend, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg Prod.snd h1) h2
    · subst h2; exact absurd rfl h1
    · rfl
  rw [h1, show nCarry D.one (wordR D []) g = nCarry D.one (baseR D) g from rfl, join_carry_base hg]
  have hsplit : idw D V' = (ecut D ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) *
      ((1 : Matrix D.G D.G ℂ) ⊗ₖ projW D V') := by
    rw [idw, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (ecut D ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) * g
      = (ecut D ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) * (idw D V' * g) := by rw [hcut]
    _ = idw D V' * g := by
        rw [← Matrix.mul_assoc, idw, ← Matrix.mul_kronecker_mul, ecut_idem, Matrix.one_mul]
    _ = g := hcut

/-- **The identity of the empty word is a right unit** for maps of bimodules absorbing the identities, up to the
removal of the empty word. -/
theorem tens_nil_right {U V : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    (hcut : f * idw D U = f) :
    bTens D f (idw D []) = f.submatrix (Equiv.prodCongr (Equiv.refl D.G) (wordNil D.X V))
      (Equiv.prodCongr (Equiv.refl D.G) (wordNil D.X U)) := by
  unfold bTens
  rw [show idw D [] = ecut D ⊗ₖ projW D [] from rfl, carry_ecut, asc_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  have hf : f * (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) = f := by
    calc f * (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ))
        = f * idw D U * (ecut D ⊗ₖ (1 : Matrix (wordOf D.X U) (wordOf D.X U) ℂ)) := by rw [hcut]
      _ = f * idw D U := by
          rw [Matrix.mul_assoc, idw, ← Matrix.mul_kronecker_mul, ecut_idem, Matrix.mul_one]
      _ = f := hcut
  rw [hf]
  ext ⟨g, w⟩ ⟨g', w'⟩
  simp [wordJoin, splitEq, asc, projW, Matrix.kroneckerMap_apply, Equiv.prodCongr_apply, Matrix.one_apply]
  rw [if_pos (Subsingleton.elim _ _), wordAppend_nil, wordAppend_nil]

end SymPlGH.Paper.Section15Steps.NumberedCalculus
