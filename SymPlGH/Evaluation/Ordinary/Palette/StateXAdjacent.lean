module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXLeftAct

/-!
# The adjacent action on an odd strand and the total grade reader

Theorem 17.23. The class strand of `X` is the first strand of its pair and the class strand of its oriented dual the
second, so the product on the class strand commutes with the read projection: the chart is carried by that product to
the chart after COPY's product (`leftActTilde_oddIso`, `rightActTilde_oddDualIso` and their adjoint forms). Hence the
read projections into and back from the pair are maps of left actions on `X` and of right actions on its dual
(`pairClose_leftAct_route`, `leftAct_pairOpen_route`, `pairClose_split_route`, `split_pairOpen_route`), the adjoint
split of the dual is its product on the second strand between the read projections (`pairRight_route`), and the read
projection is idempotent (`pairOpen_idem_route`).

At every reading the total grade reader pinned at a tag, routed through the pair, therefore commutes with the left
action on `X` (`pinned_readX_comm_leftActX`) and with the right action on the dual (`pinned_readX_comm_splitActX`) of
every state whose multiplication commutes with the pinned grade readers of the strand.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open SymPlGH.Evaluation.Parity (TriangleData)
open scoped Matrix Kronecker

/-! ## The products on one strand of the pair in class coordinates -/

section Host

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The COPY product on the second strand of the pair, `((b, c), a) ↦ [c = a] (b, c)`. -/
def rightActTilde : Matrix (Fin n × Fin n) ((Fin n × Fin n) × Fin n) ℂ :=
  fun o p => if p.1.1 = o.1 ∧ p.1.2 = o.2 ∧ p.2 = o.2 then 1 else 0

/-- The right action tilde in class coordinates. -/
theorem rightActTilde_eq : rightActTilde (n := n) = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) := by
  rw [mul_ofEquiv]
  ext ⟨b', c'⟩ ⟨⟨b, c⟩, a⟩
  simp only [rightActTilde, submatrix_apply, id, kroneckerMap_apply, conjTranspose_apply, classCopy, Matrix.one_apply,
    Equiv.prodAssoc_apply]
  by_cases h1 : b = b' <;> by_cases h2 : c = c' <;> by_cases h3 : a = c' <;> simp_all [eq_comm]

/-- The product on the first strand of the pair carries the chart of `X` to the chart after COPY's product. -/
theorem leftActTilde_oddIso :
    leftActTilde (n := n) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ oddIso D φ) = oddIso D φ * classLeftAct (n := n) := by
  ext ⟨x, y⟩ ⟨a, C⟩
  odd_simp [oddIso, leftActTilde, classLeftAct]
  by_cases h1 : x = a <;> by_cases h2 : a = C <;> simp_all [eq_comm]

/-- The adjoint odd embedding against the left action tilde. -/
theorem oddIso_leftActTilde :
    (oddIso D φ)ᴴ * leftActTilde (n := n) =
      classLeftAct (n := n) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (oddIso D φ)ᴴ) := by
  ext C ⟨a, b, c⟩
  odd_simp [oddIso, leftActTilde, classLeftAct]
  by_cases h1 : b = a <;> by_cases h2 : a = C <;> simp_all [eq_comm]

/-- The product on the second strand of the pair carries the chart of the dual to the chart after COPY's product. -/
theorem rightActTilde_oddDualIso :
    rightActTilde (n := n) * (oddDualIso D φ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      oddDualIso D φ * classLeftAct (n := n) := by
  ext ⟨x, y⟩ ⟨C, a⟩
  odd_simp [oddDualIso, rightActTilde, classLeftAct]
  by_cases h1 : y = a <;> by_cases h2 : a = C <;> simp_all [eq_comm]

/-- The adjoint dual odd embedding against the right action tilde. -/
theorem oddDualIso_rightActTilde :
    (oddDualIso D φ)ᴴ * rightActTilde (n := n) =
      classLeftAct (n := n) * ((oddDualIso D φ)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  ext C ⟨⟨b, c⟩, a⟩
  odd_simp [oddDualIso, rightActTilde, classLeftAct]
  by_cases h1 : c = a <;> by_cases h2 : a = C <;> simp_all [eq_comm]

end Host

/-! ## The read projection and the products on one strand in host coordinates -/

section HostLaws

variable {n : ℕ}

local notation "I1" => (1 : Matrix (Fin n) (Fin n) ℂ)
local notation "I2" => (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The read projection is idempotent, in host coordinates. -/
theorem pairOpen_idem_host (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) :
    (I1 ⊗ₖ I1) * (J * Jᴴ) * I2 * (I2 * (J * Jᴴ) * (I1 ⊗ₖ I1)) * ((I1 ⊗ₖ I1) * (J * Jᴴ) * I2) =
      (I1 ⊗ₖ I1) * (J * Jᴴ) * I2 := by
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- **The read projection back from the pair is a map of left actions**, in host coordinates. -/
theorem pairClose_leftAct_host (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (h2 : Jᴴ * leftActTilde (n := n) = classLeftAct (n := n) * (I1 ⊗ₖ Jᴴ)) :
    J * (classCopy (n := n))ᴴ * (I1 ⊗ₖ J)ᴴ * (I1 ⊗ₖ (I2 * (J * Jᴴ) * (I1 ⊗ₖ I1))) =
      I2 * (J * Jᴴ) * (I1 ⊗ₖ I1) *
        (((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1)) ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1))ᴴ) := by
  have hT : ((classCopy (n := n))ᴴ ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ =
      leftActTilde (n := n) :=
    leftActTilde_eq.symm
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [hT, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc J Jᴴ, h2, classLeftAct_eq,
    Matrix.mul_assoc (J * _), ← mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul,
    Matrix.mul_assoc]

/-- **The read projection into the pair is a map of left actions**, in host coordinates. -/
theorem leftAct_pairOpen_host (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (h1 : leftActTilde (n := n) * (I1 ⊗ₖ J) = J * classLeftAct (n := n)) :
    (I1 ⊗ₖ I1) * (J * Jᴴ) * I2 * (J * (classCopy (n := n))ᴴ * (I1 ⊗ₖ J)ᴴ) =
      ((I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1)) ⊗ₖ I1) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1))ᴴ *
        (I1 ⊗ₖ ((I1 ⊗ₖ I1) * (J * Jᴴ) * I2)) := by
  have hT : ((classCopy (n := n))ᴴ ⊗ₖ I1) * (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ =
      leftActTilde (n := n) :=
    leftActTilde_eq.symm
  have hk : I1 ⊗ₖ (J * Jᴴ) = (I1 ⊗ₖ J) * (I1 ⊗ₖ Jᴴ) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [hT, hk, ← Matrix.mul_assoc (leftActTilde (n := n)), h1, classLeftAct_eq, conjTranspose_kronecker,
    conjTranspose_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

/-- **The read projection back from the pair is a map of right actions**, in host coordinates. -/
theorem pairClose_split_host (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (h2 : Jᴴ * rightActTilde (n := n) = classLeftAct (n := n) * (Jᴴ ⊗ₖ I1)) :
    ((J ⊗ₖ I1) * classCopy (n := n) * Jᴴ)ᴴ * ((I2 * (J * Jᴴ) * (I1 ⊗ₖ I1)) ⊗ₖ I1) =
      I2 * (J * Jᴴ) * (I1 ⊗ₖ I1) *
        ((I1 ⊗ₖ (I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1))) := by
  have hT : (I1 ⊗ₖ (classCopy (n := n))ᴴ) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) =
      rightActTilde (n := n) :=
    rightActTilde_eq.symm
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [splitHost_adj, hT, Matrix.mul_assoc J Jᴴ, h2, classLeftAct_eq, Matrix.mul_assoc (J * _), ← mul_kronecker_mul,
    Matrix.one_mul, ← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul, Matrix.mul_assoc]

/-- **The read projection into the pair is a map of right actions**, in host coordinates. -/
theorem split_pairOpen_host (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1)
    (h1 : rightActTilde (n := n) * (J ⊗ₖ I1) = J * classLeftAct (n := n)) :
    (I1 ⊗ₖ I1) * (J * Jᴴ) * I2 * ((J ⊗ₖ I1) * classCopy (n := n) * Jᴴ)ᴴ =
      (I1 ⊗ₖ (I1 * (classCopy (n := n))ᴴ * (I1 ⊗ₖ I1))) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * ((I1 ⊗ₖ I1) ⊗ₖ I1)) *
        (((I1 ⊗ₖ I1) * (J * Jᴴ) * I2) ⊗ₖ I1) := by
  have hT : (I1 ⊗ₖ (classCopy (n := n))ᴴ) * ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) =
      rightActTilde (n := n) :=
    rightActTilde_eq.symm
  have hk : (J * Jᴴ) ⊗ₖ I1 = (J ⊗ₖ I1) * (Jᴴ ⊗ₖ I1) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.one_kronecker_one]
  rw [splitHost_adj, hT, hk, ← Matrix.mul_assoc (rightActTilde (n := n)), h1, classLeftAct_eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᴴ J, hJ, Matrix.one_mul]

end HostLaws

/-! ## The products on one strand of the pair in the palette -/

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The read projection of an odd strand on its pair**: back from the pair and into it. -/
def pairProjDiag (o : Bool) : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA αA) :=
  .comp (.gen (pairCloseG P words o)) (.gen (pairOpenG P words o))

/-- **The product on the first strand of the pair**, `A ⊗ (A ⊗ A) → A ⊗ A`. -/
def pairMulLDiag : Diagram (statePalette P words).Gen (.tensor αA (.tensor αA αA)) (.tensor αA αA) :=
  .comp (.adjoint (.assoc αA αA αA)) (.tensor (.gen (mulAGen P words)) (.id αA))

/-- **The product on the second strand of the pair**, `(A ⊗ A) ⊗ A → A ⊗ A`. -/
def pairMulRDiag : Diagram (statePalette P words).Gen (.tensor (.tensor αA αA) αA) (.tensor αA αA) :=
  .comp (.assoc αA αA αA) (.tensor (.id αA) (.gen (mulAGen P words)))

/-- Opening the pair twice reads as opening it once. -/
theorem pairOpen_idem_route (o : Bool) :
    (statePalette P words).read' (.comp (.gen (pairOpenG P words o)) (pairProjDiag P words o)) =
      (statePalette P words).read' (.gen (pairOpenG P words o)) := by
  apply stateExp_injective
  simp only [pairProjDiag, stateExp_read'_comp, stateExp_read'_gen, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val', pairCloseG_val']
  exact pairOpen_idem_host (oddChartOf P o) (oddChartOf_iso P o)

/-- **The read projection back from the pair is a map of left actions** on `X`. -/
theorem pairClose_leftAct_route :
    (statePalette P words).read'
        (.comp (.tensor (.id αA) (.gen (pairCloseG P words true))) (leftActDiag P words true)) =
      (statePalette P words).read' (.comp (pairMulLDiag P words) (.gen (pairCloseG P words true))) := by
  apply stateExp_injective
  simp only [pairMulLDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_leftActDiag, stateRange_tensor, stateRange_even,
    stateRange_odd, mulAGen_val, pairCloseG_val']
  exact pairClose_leftAct_host (oddChartOf P true) (oddChartOf_iso P true) (oddIso_leftActTilde P.tri P.φ₀)

/-- **The read projection into the pair is a map of left actions** on `X`. -/
theorem leftAct_pairOpen_route :
    (statePalette P words).read' (.comp (leftActDiag P words true) (.gen (pairOpenG P words true))) =
      (statePalette P words).read'
        (.comp (.tensor (.id αA) (.gen (pairOpenG P words true))) (pairMulLDiag P words)) := by
  apply stateExp_injective
  simp only [pairMulLDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_leftActDiag, stateRange_tensor, stateRange_even,
    stateRange_odd, mulAGen_val, pairOpenG_val']
  exact leftAct_pairOpen_host (oddChartOf P true) (oddChartOf_iso P true) (leftActTilde_oddIso P.tri P.φ₀)

/-- **The read projection back from the pair is a map of right actions** on the dual. -/
theorem pairClose_split_route :
    (statePalette P words).read' (.comp (.tensor (.gen (pairCloseG P words false)) (.id αA))
        (.adjoint (splitDiagS P words false))) =
      (statePalette P words).read' (.comp (pairMulRDiag P words) (.gen (pairCloseG P words false))) := by
  apply stateExp_injective
  simp only [pairMulRDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_splitDiagS, stateRange_tensor, stateRange_even,
    stateRange_odd, mulAGen_val, pairCloseG_val']
  exact pairClose_split_host (oddChartOf P false) (oddChartOf_iso P false) (oddDualIso_rightActTilde P.tri P.φ₀)

/-- **The read projection into the pair is a map of right actions** on the dual. -/
theorem split_pairOpen_route :
    (statePalette P words).read' (.comp (.adjoint (splitDiagS P words false)) (.gen (pairOpenG P words false))) =
      (statePalette P words).read'
        (.comp (.tensor (.gen (pairOpenG P words false)) (.id αA)) (pairMulRDiag P words)) := by
  apply stateExp_injective
  simp only [pairMulRDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_adjoint,
    stateExp_read'_assoc, stateExp_read'_gen, stateExp_splitDiagS, stateRange_tensor, stateRange_even,
    stateRange_odd, mulAGen_val, pairOpenG_val']
  exact split_pairOpen_host (oddChartOf P false) (oddChartOf_iso P false) (rightActTilde_oddDualIso P.tri P.φ₀)

/-! ## The adjacent action and the total grade reader at a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The read projection of an odd strand is idempotent** at every reading. -/
theorem pairOpenR_idem (o : Bool) :
    pairOpenR P words R o ≫ pairCloseR P words R o ≫ pairOpenR P words R o = pairOpenR P words R o := by
  have h := diag_eq_of_read' P words R (pairOpen_idem_route P words o)
  simp only [pairProjDiag, GeneratedReading.diag] at h
  simp only [pairOpenR, pairCloseR, Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]

/-- **The read projection back from the pair is a map of left actions** on `X`, at a reading. -/
theorem pairCloseR_leftReadX :
    (R.w αA ◁ pairCloseR P words R true) ≫ leftReadX P words R true =
      (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w αA) ≫ pairCloseR P words R true := by
  have h := diag_eq_of_read' P words R (pairClose_leftAct_route P words)
  simp only [pairMulLDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, GeneratedReading.adjoint_e_inv,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_id, id_tensorHom] at h
  have h' := (cancel_epi (R.e αA (.tensor αA αA)).hom).1 h
  rw [leftReadX, pairCloseR, mulReadA, stateMulA_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, h',
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    comp_whiskerRight, Category.assoc]

/-- **The read projection into the pair is a map of left actions** on `X`, at a reading. -/
theorem leftReadX_pairOpenR :
    leftReadX P words R true ≫ pairOpenR P words R true =
      (R.w αA ◁ pairOpenR P words R true) ≫ (α_ _ _ _).inv ≫ (mulReadA P words R ▷ R.w αA) := by
  have h := diag_eq_of_read' P words R (leftAct_pairOpen_route P words)
  simp only [pairMulLDiag, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, GeneratedReading.adjoint_e_inv,
    d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_id, id_tensorHom] at h
  rw [leftReadX, pairOpenR, mulReadA, stateMulA_eq, Category.assoc, reassoc_of% h]
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **The read projection back from the pair is a map of right actions** on the dual, at a reading. -/
theorem pairCloseR_splitReadX :
    (pairCloseR P words R false ▷ R.w αA) ≫ d.adjoint (splitReadX P words R false) =
      (α_ _ _ _).hom ≫ (R.w αA ◁ mulReadA P words R) ≫ pairCloseR P words R false := by
  have h := diag_eq_of_read' P words R (pairClose_split_route P words)
  simp only [pairMulRDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  have h' := (cancel_epi (R.e (.tensor αA αA) αA).hom).1 h
  rw [splitReadX, pairCloseR, mulReadA, stateMulA_eq, d.adjoint_comp, R.e_unitary, comp_whiskerRight, Category.assoc,
    h', ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The read projection into the pair is a map of right actions** on the dual, at a reading. -/
theorem splitReadX_pairOpenR :
    d.adjoint (splitReadX P words R false) ≫ pairOpenR P words R false =
      (pairOpenR P words R false ▷ R.w αA) ≫ (α_ _ _ _).hom ≫ (R.w αA ◁ mulReadA P words R) := by
  have h := diag_eq_of_read' P words R (split_pairOpen_route P words)
  simp only [pairMulRDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id,
    id_tensorHom] at h
  rw [splitReadX, pairOpenR, mulReadA, stateMulA_eq, d.adjoint_comp, R.e_unitary, Category.assoc, reassoc_of% h]
  simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The read projection back from the pair carries the product on the first strand to the left action. -/
theorem pairCloseR_leftActX (x : 𝟙_ Q ⟶ R.w αA) :
    pairCloseR P words R true ≫ leftActX P words R true x =
      (lmulA P words R x ▷ R.w αA) ≫ pairCloseR P words R true := by
  rw [leftActX_eq, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, pairCloseR_leftReadX]
  unfold lmulA
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- The read projection into the pair carries the left action to the product on the first strand. -/
theorem leftActX_pairOpenR (x : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R true x ≫ pairOpenR P words R true =
      pairOpenR P words R true ≫ (lmulA P words R x ▷ R.w αA) := by
  rw [leftActX_eq, Category.assoc, Category.assoc, leftReadX_pairOpenR, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  unfold lmulA
  simp only [comp_whiskerRight]
  monoidal

/-- The read projection back from the pair of the dual carries the product on the second strand to the split's
right action. -/
theorem pairCloseR_splitActX (x : 𝟙_ Q ⟶ R.w αA) :
    pairCloseR P words R false ≫ splitActX P words R false x =
      (R.w αA ◁ rmulA P words R x) ≫ pairCloseR P words R false := by
  rw [splitActX_eq, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, pairCloseR_splitReadX]
  unfold rmulA
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- The read projection into the pair of the dual carries the split's right action to the product on the second
strand. -/
theorem splitActX_pairOpenR (x : 𝟙_ Q ⟶ R.w αA) :
    splitActX P words R false x ≫ pairOpenR P words R false =
      pairOpenR P words R false ≫ (R.w αA ◁ rmulA P words R x) := by
  rw [splitActX_eq, Category.assoc, Category.assoc, splitReadX_pairOpenR, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  unfold rmulA
  simp only [MonoidalCategory.whiskerLeft_comp]
  monoidal

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D)

/-- **The total grade reader of `X` commutes with the left action of a state commuting with the grade readers of the
strand** Theorem 17.23. -/
theorem pinned_readX_comm_leftActX (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (x : 𝟙_ Q ⟶ R.w αA)
    (hx : ∀ g, R.pinned O (stateReadA P words) g ≫ lmulA P words R x =
      lmulA P words R x ≫ R.pinned O (stateReadA P words) g) (k : Fin D) :
    R.pinned O (stateReadX P words true) k ≫ leftActX P words R true x =
      leftActX P words R true x ≫ R.pinned O (stateReadX P words true) k := by
  have hT : (∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
      R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2) ≫
        (lmulA P words R x ▷ R.w αA) =
      (lmulA P words R x ▷ R.w αA) ≫ ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
        R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2 := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hx, Category.comp_id, Category.id_comp]
  rw [stateReadX_pinned_routed P words R O true hpass hc hadd k, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [pairCloseR_leftActX, reassoc_of% (leftActX_pairOpenR P words R x), reassoc_of% hT]

/-- **The total grade reader of the dual commutes with the split's right action of a state commuting with the grade
readers of the strand.** -/
theorem pinned_readX_comm_splitActX (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (x : 𝟙_ Q ⟶ R.w αA)
    (hx : ∀ g, R.pinned O (stateReadA P words) g ≫ rmulA P words R x =
      rmulA P words R x ≫ R.pinned O (stateReadA P words) g) (k : Fin D) :
    R.pinned O (stateReadX P words false) k ≫ splitActX P words R false x =
      splitActX P words R false x ≫ R.pinned O (stateReadX P words false) k := by
  have hT : (∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
      R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2) ≫
        (R.w αA ◁ rmulA P words R x) =
      (R.w αA ◁ rmulA P words R x) ≫ ∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
        R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2 := by
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun gh _ => ?_
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hx, Category.comp_id, Category.id_comp]
  rw [stateReadX_pinned_routed P words R O false hpass hc hadd k, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [pairCloseR_splitActX, reassoc_of% (splitActX_pairOpenR P words R x), reassoc_of% hT]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
