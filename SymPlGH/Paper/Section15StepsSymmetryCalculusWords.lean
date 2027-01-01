module

public import SymPlGH.Paper.Section15StepsSymmetryCalculus
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagCat

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.44(iii): words in objects of grade zero with the numbering adjoined

A family of objects `X a` (the letters) with the numbering adjoined: on `𝒩 ⊗ X_a` the algebra `𝒩` acts from the left
by multiplication and from the right by `rAct a` (`Data`). A word `U` in the letters has the space
`𝒩 ⊗ X_{U₁} ⊗ ⋯ ⊗ X_{U_k}` (`wordSpace`), the balanced product of the letters, with the right action carried
letter by letter (`wordR`). The balanced tensor of two maps `f : U → V`, `g : U' → V'` of bimodules is
`bTens f g = (f ⊗ 1) (1_U ⊗_𝒩 g)` on `U U'` (`bTens`); it is functorial (`bTens_mul`), compatible with the adjoint
(`tens_adj`), and maps of bimodules have maps of bimodules as balanced tensors (`Bimod.bTens`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.NumberedCalculus

open Matrix SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

/-- **A family of objects with the numbering adjoined**: the letters `X a`, the algebra `𝒩` of the numberings
(coordinates `G`, product `m`, unit `one`, with its laws), and the right actions of `𝒩` on `𝒩 ⊗ X_a`. -/
structure Data where
  ι : Type
  X : ι → Type
  [fX : ∀ a, Fintype (X a)]
  [dX : ∀ a, DecidableEq (X a)]
  G : Type
  [fG : Fintype G]
  [dG : DecidableEq G]
  m : Matrix G (G × G) ℂ
  one : G → ℂ
  alg : NAlg m one
  rAct : ∀ a, G → Matrix (G × X a) (G × X a) ℂ
  rAct_isRAct : ∀ a, IsRAct alg (rAct a)
  /-- The projection of the object on the string of the letter (its part of grade zero). -/
  proj : ∀ a, Matrix (X a) (X a) ℂ
  proj_herm : ∀ a, (proj a)ᴴ = proj a
  proj_idem : ∀ a, proj a * proj a = proj a
  proj_rAct : ∀ a n, rAct a n * ((1 : Matrix G G ℂ) ⊗ₖ proj a) = ((1 : Matrix G G ℂ) ⊗ₖ proj a) * rAct a n
  /-- The central projection `e` of `𝒩`, acting alike from the left and from the right on every letter. -/
  e : G → ℂ
  e_herm : (∑ x, e x • Lb m x)ᴴ = ∑ x, e x • Lb m x
  e_idem : (∑ x, e x • Lb m x) * (∑ x, e x • Lb m x) = ∑ x, e x • Lb m x
  e_central : ∀ x, (∑ y, e y • Lb m y) * Lb m x = Lb m x * (∑ y, e y • Lb m y)
  e_alike : ∀ a, ∑ x, e x • rAct a x = (∑ x, e x • Lb m x) ⊗ₖ (1 : Matrix (X a) (X a) ℂ)

attribute [instance] Data.fX Data.dX Data.fG Data.dG

variable (D : Data)

/-- **The space of a word**: `𝒩 ⊗ X_{U₁} ⊗ ⋯ ⊗ X_{U_k}`. -/
abbrev wordSpace (U : List D.ι) : Type := D.G × wordOf D.X U

/-- The right action of `𝒩` on `𝒩` itself. -/
def baseR (n : D.G) : Matrix (wordSpace D []) (wordSpace D []) ℂ :=
  Rb D.m n ⊗ₖ (1 : Matrix (wordOf D.X []) (wordOf D.X []) ℂ)

theorem baseR_isRAct : IsRAct D.alg (baseR D) where
  mul k n := by
    simp only [baseR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Rb_mul D.alg, nSum_kron, Matrix.smul_kronecker]
  left x n := by
    simp only [baseR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Lb_Rb D.alg]
  unit := by
    have e : ∑ n, D.one n • Rb D.m n = 1 := by
      ext x' x
      simp only [Matrix.sum_apply, Matrix.smul_apply, Rb, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
      rw [← D.alg.runit x' x]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [baseR, ← Matrix.smul_kronecker, ← nSum_kron, e, Matrix.one_kronecker_one]
  adj n := by
    simp only [baseR, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, D.alg.adjR, nSum_kron,
      Matrix.smul_kronecker]

/-- **The right action of `𝒩` on a word**, carried letter by letter. -/
def wordR : (U : List D.ι) → D.G → Matrix (wordSpace D U) (wordSpace D U) ℂ
  | [] => baseR D
  | a :: U => fun n => nCarry D.one (D.rAct a) (wordR U n)

theorem wordR_isRAct : ∀ U : List D.ι, IsRAct D.alg (wordR D U)
  | [] => baseR_isRAct D
  | a :: U => carry_isRAct D.alg (D.rAct_isRAct a) (wordR_isRAct U)

/-- **A map of bimodules** between two words. -/
def Bimod {U V : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ) : Prop :=
  LeftLin D.m f ∧ ∀ n, f * wordR D U n = wordR D V n * f

/-- The coordinates of a joined word, split. -/
def splitEq (U U' : List D.ι) : wordSpace D (U ++ U') ≃ D.G × (wordOf D.X U × wordOf D.X U') :=
  Equiv.prodCongr (Equiv.refl _) (wordAppend D.X U U')

/-- A map on split coordinates, read on the joined word. -/
def wordJoin {U U' V V' : List D.ι} (M : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ) :
    Matrix (wordSpace D (V ++ V')) (wordSpace D (U ++ U')) ℂ :=
  M.submatrix (splitEq D V V') (splitEq D U U')

theorem join_mul {U U' V V' W W' : List D.ι}
    (M : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ)
    (M' : Matrix (D.G × (wordOf D.X W × wordOf D.X W')) (D.G × (wordOf D.X V × wordOf D.X V')) ℂ) :
    wordJoin D M' * wordJoin D M = wordJoin D (M' * M) := by
  simp only [wordJoin, Matrix.submatrix_mul_equiv]

theorem join_adj {U U' V V' : List D.ι}
    (M : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ) :
    (wordJoin D M)ᴴ = wordJoin D Mᴴ := by
  simp only [wordJoin, Matrix.conjTranspose_submatrix]

theorem join_add {U U' V V' : List D.ι}
    (M M' : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ) :
    wordJoin D (M + M') = wordJoin D M + wordJoin D M' := rfl

theorem join_smul {U U' V V' : List D.ι} (c : ℂ)
    (M : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ) :
    wordJoin D (c • M) = c • wordJoin D M := rfl

/-- **The balanced tensor of two maps of words**: `(f ⊗ 1)(1_U ⊗_𝒩 g)`. -/
def bTens {U U' V V' : List D.ι} (f : Matrix (wordSpace D V) (wordSpace D U) ℂ)
    (g : Matrix (wordSpace D V') (wordSpace D U') ℂ) : Matrix (wordSpace D (V ++ V')) (wordSpace D (U ++ U')) ℂ :=
  wordJoin D (asc (f ⊗ₖ (1 : Matrix (wordOf D.X V') (wordOf D.X V') ℂ)) * nCarry D.one (wordR D U) g)

variable {D}

theorem leftLin_asc_kron {A A' B : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] {f : Matrix (D.G × A') (D.G × A) ℂ} (hf : LeftLin D.m f) :
    LeftLin D.m (asc (f ⊗ₖ (1 : Matrix B B ℂ))) := by
  intro x
  rw [← asc_kron_one, ← asc_kron_one, asc_mul, asc_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hf x]

theorem leftLin_join {U U' V V' : List D.ι}
    {M : Matrix (D.G × (wordOf D.X V × wordOf D.X V')) (D.G × (wordOf D.X U × wordOf D.X U')) ℂ}
    (hM : LeftLin D.m M) : LeftLin D.m (wordJoin D M) := by
  intro x
  have e : ∀ W W' : List D.ι, (Lb D.m x ⊗ₖ (1 : Matrix (wordOf D.X (W ++ W')) (wordOf D.X (W ++ W')) ℂ)) =
      wordJoin D (Lb D.m x ⊗ₖ (1 : Matrix (wordOf D.X W × wordOf D.X W') (wordOf D.X W × wordOf D.X W') ℂ)) := by
    intro W W'
    ext ⟨g, w⟩ ⟨g', w'⟩
    simp only [wordJoin, splitEq, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
      id, Matrix.kroneckerMap_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [e, e, join_mul, join_mul, hM x]

/-- The balanced tensor of two maps commuting with the left action commutes with the left action. -/
theorem leftLin_tens {U U' V V' : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} (hf : LeftLin D.m f) : LeftLin D.m (bTens D f g) :=
  leftLin_join (leftLin_mul (carry_left D.alg (wordR_isRAct D U) g) (leftLin_asc_kron hf))

/-- **The balanced tensor is functorial** on maps of bimodules. -/
theorem bTens_mul {U U' V V' W W' : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} {f' : Matrix (wordSpace D W) (wordSpace D V) ℂ}
    {g' : Matrix (wordSpace D W') (wordSpace D V') ℂ} (hf : Bimod D f) (hg : LeftLin D.m g)
    (hg' : LeftLin D.m g') : bTens D f' g' * bTens D f g = bTens D (f' * f) (g' * g) := by
  simp only [bTens, join_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (nCarry D.one (wordR D V) g'),
    ← carry_comm f hf.2 g', Matrix.mul_assoc, nCarry_mul D.alg (wordR_isRAct D U) hg hg', ← Matrix.mul_assoc,
    asc_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **The balanced tensor is compatible with the adjoint** on maps of bimodules. -/
theorem tens_adj {U U' V V' : List D.ι} {f : Matrix (wordSpace D V) (wordSpace D U) ℂ}
    {g : Matrix (wordSpace D V') (wordSpace D U') ℂ} (hf : Bimod D f) (hg : LeftLin D.m g) :
    (bTens D f g)ᴴ = bTens D fᴴ gᴴ := by
  have hfR : ∀ n, fᴴ * wordR D V n = wordR D U n * fᴴ := by
    intro n
    have e := congrArg Matrix.conjTranspose (hf.2 n)
    simp only [Matrix.conjTranspose_mul] at e
    -- `R n` is the adjoint of a combination of the `R j`
    have hn : wordR D V n = ∑ j, star (D.alg.sR n j) • (wordR D V j)ᴴ := by
      have := congrArg Matrix.conjTranspose ((wordR_isRAct D V).adj n)
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at this
      rw [this]; simp only [Matrix.conjTranspose_smul]
    have hn' : wordR D U n = ∑ j, star (D.alg.sR n j) • (wordR D U j)ᴴ := by
      have := congrArg Matrix.conjTranspose ((wordR_isRAct D U).adj n)
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum] at this
      rw [this]; simp only [Matrix.conjTranspose_smul]
    have ej : ∀ j, fᴴ * (wordR D V j)ᴴ = (wordR D U j)ᴴ * fᴴ := by
      intro j
      have := congrArg Matrix.conjTranspose (hf.2 j)
      simpa only [Matrix.conjTranspose_mul] using this.symm
    rw [hn, hn']
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ej]
  simp only [bTens, join_adj, Matrix.conjTranspose_mul, carry_adj D.alg (wordR_isRAct D U) hg, asc_adj,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  congr 1
  exact (carry_comm fᴴ hfR gᴴ).symm

end SymPlGH.Paper.Section15Steps.NumberedCalculus
