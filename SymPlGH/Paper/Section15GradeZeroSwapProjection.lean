module

public import SymPlGH.Paper.Section15GradeZeroSwapLetters
public import SymPlGH.Paper.Section15GradeZeroProjectionStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31, letters of both sides: the exchange carries the part of grade zero

The exchange `σ` of a letter of `F_L` and a following letter of `F_R` (`letterSwapAt`) carries the projection of each side
of the string to that of the exchanged string, `σ P_b σ^* = P'_b`, and so `σ P_X σ^* = P_{X'}`
(`swap_gradeZeroProj`). With the numbering adjoined at a component, `σ` carries the numbered label read at every
letter to the numbered label read at the same letter of the exchanged string: the labels of the letters before the
exchanged pair are untouched, the labels of the later letters are led across the pair by the passages of the label
wire, which satisfy the Yang–Baxter relation with the passage of Step 1 (`pass_braid`), and the label of the letter of
the side that is moved is carried across the other letter by Lemma 15.27 (`finePass_passing`, `finePass_passed`), a
dual letter having on the component the parts of the letter at the negative number (`letterTheta_dual_cut`). The
numbered parts of total grade zero are therefore carried to each other on the component, and compressing them gives
the claim.

* `gradeSumM_onP`: numbered sums agree after a projection commuting with all their letters if the letters do.
* `pass_pair_braid`: the label wire passes the exchanged pair (the Yang–Baxter relation of `pass_braid`).
* `swap_placeRead_lt`, `swap_placeRead_ge`: the labels before and after the pair; `swap_midF`, `swap_midT`: the
  numbered label of the moved letter, on the component.
* `swap_numPartsOn`: the numbered parts of total grade zero are carried to each other on the component.
* `swap_sideZeroProj`, `swap_gradeZeroProj`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Sums

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup ι] [Fintype κ] [DecidableEq κ]
  {r Y : Type} [Fintype r] [DecidableEq r] [Fintype Y] [DecidableEq Y]

/-- **Numbered sums after a projection**: if `p` is idempotent and commutes with the numbered parts of the letters of
two words, which agree after `p`, and with two initial functions that agree after `p`, then the numbered sums agree
after `p`. -/
theorem gradeSumM_onP (u : ι → κ → Matrix r r ℂ) (p : Matrix (r × Y) (r × Y) ℂ) (hp : p * p = p) :
    ∀ (w₁ w₂ : List (Bool × (κ → Matrix Y Y ℂ))),
      List.Forall₂ (fun l l' => l.1 = l'.1 ∧ ∀ h, p * numLetter u l.2 h = p * numLetter u l'.2 h ∧
        p * numLetter u l.2 h = numLetter u l.2 h * p ∧ p * numLetter u l'.2 h = numLetter u l'.2 h * p) w₁ w₂ →
      ∀ (F₁ F₂ : ι → Matrix (r × Y) (r × Y) ℂ), (∀ g, p * F₁ g = p * F₂ g) → (∀ g, p * F₁ g = F₁ g * p) →
        (∀ g, p * F₂ g = F₂ g * p) → ∀ γ, p * gradeSumM u w₁ F₁ γ = p * gradeSumM u w₂ F₂ γ
  | [], [], _, F₁, F₂, hF, _, _, γ => hF γ
  | l :: w, l' :: w', List.Forall₂.cons ⟨h1, h2⟩ hw, F₁, F₂, hF, c1, c2, γ => by
    show p * gradeSumM u w _ γ = p * gradeSumM u w' _ γ
    have absorb : ∀ (N A : Matrix (r × Y) (r × Y) ℂ), p * N = N * p → p * (N * A) = (p * N) * (p * A) := by
      intro N A hN
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc p N p, ← hN, ← Matrix.mul_assoc, hp]
    refine gradeSumM_onP u p hp w w' hw _ _ (fun g => ?_) (fun g => ?_) (fun g => ?_) γ
    · rw [Matrix.mul_sum, Matrix.mul_sum, h1]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [absorb _ _ (h2 h).2.1, absorb _ _ (h2 h).2.2, (h2 h).1, hF]
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mul_assoc, (h2 h).2.1, Matrix.mul_assoc, c1, Matrix.mul_assoc]
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Matrix.mul_assoc, (h2 h).2.2, Matrix.mul_assoc, c2, Matrix.mul_assoc]

/-- The conjugate of a numbered part by a map of the second factor. -/
theorem numLetter_conj {Y' : Type} [Fintype Y'] [DecidableEq Y'] (u : ι → κ → Matrix r r ℂ) (M : κ → Matrix Y Y ℂ)
    (σ : Matrix Y' Y ℂ) (h : ι) :
    ((1 : Matrix r r ℂ) ⊗ₖ σ) * numLetter u M h * ((1 : Matrix r r ℂ) ⊗ₖ σ)ᴴ =
      numLetter u (fun x => σ * M x * σᴴ) h := by
  unfold numLetter
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Sums

section Kron

variable {A₁ A₂ C C' : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype C] [DecidableEq C]
  [Fintype C'] [DecidableEq C']

theorem conj_one_kron {A : Type} [Fintype A] [DecidableEq A] (σ : Matrix C' C ℂ) (M : Matrix A A ℂ)
    (N : Matrix C C ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ σ) * (M ⊗ₖ N) * ((1 : Matrix A A ℂ) ⊗ₖ σ)ᴴ = M ⊗ₖ (σ * N * σᴴ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem kron_reassoc (M₁ : Matrix A₁ A₁ ℂ) (M₂ : Matrix A₂ A₂ ℂ) (R : Matrix C C ℂ) :
    M₁ ⊗ₖ (M₂ ⊗ₖ R) =
      ((M₁ ⊗ₖ M₂) ⊗ₖ R).submatrix (Equiv.prodAssoc A₁ A₂ C).symm (Equiv.prodAssoc A₁ A₂ C).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, mul_assoc]

theorem kron_reassoc_one (M₁ : Matrix A₁ A₁ ℂ) :
    M₁ ⊗ₖ (1 : Matrix (A₂ × C) (A₂ × C) ℂ) =
      ((M₁ ⊗ₖ (1 : Matrix A₂ A₂ ℂ)) ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₁ A₂ C).symm
        (Equiv.prodAssoc A₁ A₂ C).symm := by
  rw [← kron_reassoc, Matrix.one_kronecker_one]

theorem kron_reassoc_sum {α : Type} [Fintype α] (M₁ : α → Matrix A₁ A₁ ℂ) (M₂ : α → Matrix A₂ A₂ ℂ)
    (R : Matrix C C ℂ) :
    ∑ y, M₁ y ⊗ₖ (M₂ y ⊗ₖ R) =
      ((∑ y, M₁ y ⊗ₖ M₂ y) ⊗ₖ R).submatrix (Equiv.prodAssoc A₁ A₂ C).symm (Equiv.prodAssoc A₁ A₂ C).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem kron_reassoc_sum₂ {α β : Type} [Fintype α] [Fintype β] (M₁ : α → Matrix A₁ A₁ ℂ)
    (M₂ : β → α → Matrix A₂ A₂ ℂ) (R : β → Matrix C C ℂ) :
    ∑ y, M₁ y ⊗ₖ ∑ z, (M₂ z y ⊗ₖ R z) =
      ∑ z, ((∑ y, M₁ y ⊗ₖ M₂ z y) ⊗ₖ R z).submatrix (Equiv.prodAssoc A₁ A₂ C).symm
        (Equiv.prodAssoc A₁ A₂ C).symm := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The conjugate of a reassociated product by the reassociated passage. -/
theorem reassoc_conj (τ : Matrix (A₂ × A₁) (A₁ × A₂) ℂ) (K : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) (R : Matrix C C ℂ) :
    (τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm *
        (K ⊗ₖ R).submatrix (Equiv.prodAssoc A₁ A₂ C).symm (Equiv.prodAssoc A₁ A₂ C).symm *
        ((τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm)ᴴ =
      ((τ * K * τᴴ) ⊗ₖ R).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₂ A₁ C).symm := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem reassoc_conj_sum {α : Type} [Fintype α] (τ : Matrix (A₂ × A₁) (A₁ × A₂) ℂ)
    (K : α → Matrix (A₁ × A₂) (A₁ × A₂) ℂ) (R : α → Matrix C C ℂ) :
    (τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm *
        (∑ z, (K z ⊗ₖ R z).submatrix (Equiv.prodAssoc A₁ A₂ C).symm (Equiv.prodAssoc A₁ A₂ C).symm) *
        ((τ ⊗ₖ (1 : Matrix C C ℂ)).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₁ A₂ C).symm)ᴴ =
      ∑ z, ((τ * K z * τᴴ) ⊗ₖ R z).submatrix (Equiv.prodAssoc A₂ A₁ C).symm (Equiv.prodAssoc A₂ A₁ C).symm := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun z _ => reassoc_conj τ (K z) (R z)

end Kron

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

theorem labelCross_pass_eq (l : FineLetter) (b : Bool) : labelCross d l b = d.pass b l.1 := by
  unfold labelCross
  split_ifs
  · exact labelPassDual_pass (d := d) (b := l.1) b
  · rfl

/-- **The label wire passes the pair of letters**: the passage of Step 1 carries the label of the side `b` led across
a letter of `F_L` and then a letter of `F_R` to the label led across the two letters in the other order (the
Yang–Baxter relation of the label wire with the two fine wires). -/
theorem pass_pair_braid (b : Bool) (x z : Fin (fineCount d b)) :
    finePass d false true * (∑ y, passageBlock (d.pass b false) y x ⊗ₖ passageBlock (d.pass b true) z y) =
      (∑ y, passageBlock (d.pass b true) y x ⊗ₖ passageBlock (d.pass b false) z y) * finePass d false true := by
  have br := d.pass_braid b false true
  rw [show finePass d false true = d.exch false true from rfl]
  ext ⟨t, f⟩ ⟨f', t'⟩
  have h := congrFun (congrFun (br x z f' f) t) t'
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, passageBlock, smul_eq_mul,
    Fintype.sum_prod_type, kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul] at h ⊢
  refine (Finset.sum_congr rfl fun f₀ _ => ?_).trans (h.symm.trans ?_)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · conv_lhs => enter [2, y]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, t₀]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section Exact

variable (du₁ du₂ : Bool) (B : List FineLetter)

/-- **The labels of the letters before the exchanged pair are untouched.** -/
theorem swap_placeRead_lt : ∀ (A : List FineLetter) (i : ℕ), i < A.length → ∀ (b : Bool) (x : Fin (fineCount d b)),
    letterSwapAt d du₁ du₂ B A * placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) i b x * (letterSwapAt d du₁ du₂ B A)ᴴ =
      placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) i b x
  | [], i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | a :: A, 0, _, b, x => by
    show ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
        (letterRead d a b x ⊗ₖ (1 : Matrix (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B))
          (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ)) *
        ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ =
      letterRead d a b x ⊗ₖ (1 : Matrix (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
          (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ)
    rw [conj_one_kron, Matrix.mul_one, (letterSwapAt_unitary d du₁ du₂ B A).2]
  | a :: A, i + 1, hi, b, x => by
    show ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
        (∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) i b y) *
        ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ =
      ∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) i b y
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conj_one_kron, swap_placeRead_lt A i (by simp at hi; omega) b y]

theorem pass_pair_braid_adj (b : Bool) (x z : Fin (fineCount d b)) :
    finePass d false true * (∑ y, (passageBlock (d.pass b false) y x)ᴴ ⊗ₖ (passageBlock (d.pass b true) z y)ᴴ) *
        (finePass d false true)ᴴ =
      ∑ y, (passageBlock (d.pass b true) y x)ᴴ ⊗ₖ (passageBlock (d.pass b false) z y)ᴴ := by
  have hu := finePass_unitary d false true
  have e := pass_pair_braid (d := d) b x z
  have e2 : finePass d false true * (∑ y, passageBlock (d.pass b false) y x ⊗ₖ passageBlock (d.pass b true) z y) *
      (finePass d false true)ᴴ = ∑ y, passageBlock (d.pass b true) y x ⊗ₖ passageBlock (d.pass b false) z y := by
    rw [e, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  have e3 := congrArg Matrix.conjTranspose e2
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_kronecker] at e3
  rw [← e3, Matrix.mul_assoc]

/-- **The labels of the letters after the exchanged pair** are led across the pair in either order. -/
theorem swap_placeRead_ge : ∀ (A : List FineLetter) (j : ℕ) (b : Bool) (x : Fin (fineCount d b)),
    letterSwapAt d du₁ du₂ B A * placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 2 + j) b x *
        (letterSwapAt d du₁ du₂ B A)ᴴ =
      placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 2 + j) b x
  | [], j, b, x => by
    rw [show ([] : List FineLetter).length + 2 + j = j + 1 + 1 by simp; omega]
    show (finePass d false true ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
        (Equiv.prodAssoc (fineWire d true) (fineWire d false) (stringWire d B)).symm
        (Equiv.prodAssoc (fineWire d false) (fineWire d true) (stringWire d B)).symm *
        (∑ y, (passageBlock (labelCross d (false, du₁) b) y x)ᴴ ⊗ₖ
          ∑ z, (passageBlock (labelCross d (true, du₂) b) z y)ᴴ ⊗ₖ placeRead d B j b z) *
        ((finePass d false true ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
        (Equiv.prodAssoc (fineWire d true) (fineWire d false) (stringWire d B)).symm
        (Equiv.prodAssoc (fineWire d false) (fineWire d true) (stringWire d B)).symm)ᴴ =
      ∑ y, (passageBlock (labelCross d (true, du₂) b) y x)ᴴ ⊗ₖ
          ∑ z, (passageBlock (labelCross d (false, du₁) b) z y)ᴴ ⊗ₖ placeRead d B j b z
    rw [labelCross_pass_eq, labelCross_pass_eq, kron_reassoc_sum₂, kron_reassoc_sum₂, reassoc_conj_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [pass_pair_braid_adj]
  | a :: A, j, b, x => by
    rw [show (a :: A).length + 2 + j = (A.length + 2 + j) + 1 by simp; omega]
    show ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
        (∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ
          placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 2 + j) b y) *
        ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ =
      ∑ y, (passageBlock (labelCross d a b) y x)ᴴ ⊗ₖ
          placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 2 + j) b y
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conj_one_kron, swap_placeRead_ge A j b y]

/-- The exchange of the first two letters, on the products. -/
abbrev letterSwapP : Matrix (fineWire d true × (fineWire d false × stringWire d B))
    (fineWire d false × (fineWire d true × stringWire d B)) ℂ :=
  (finePass d false true ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)).submatrix
    (Equiv.prodAssoc (fineWire d true) (fineWire d false) (stringWire d B)).symm
    (Equiv.prodAssoc (fineWire d false) (fineWire d true) (stringWire d B)).symm

/-- The exchange of the first two letters, on the strings. -/
abbrev swapL : Matrix (stringWire d ((true, du₂) :: (false, du₁) :: B))
    (stringWire d ((false, du₁) :: (true, du₂) :: B)) ℂ :=
  letterSwapP (d := d) B

/-- **The label of the moved letter of `F_L`**, carried across the letter of `F_R` (Lemma 15.27). -/
theorem swap_movedF (x : Fin (fineCount d false)) :
    letterSwapP (d := d) B * (fineLabel d false x ⊗ₖ (1 : Matrix (fineWire d true × stringWire d B)
        (fineWire d true × stringWire d B) ℂ)) * (letterSwapP (d := d) B)ᴴ =
      ∑ y, (passageBlock (d.pass false true) y x)ᴴ ⊗ₖ
        (fineLabel d false y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) := by
  have hu := finePass_unitary d false true
  have hc : finePass d false true * (fineLabel d false x ⊗ₖ (1 : Matrix (fineWire d true) (fineWire d true) ℂ)) *
      (finePass d false true)ᴴ = secondLabel d true false x := by
    rw [finePass_passing d false true x, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  rw [kron_reassoc_one, kron_reassoc_sum, reassoc_conj, hc]
  rfl

/-- **The label of the moved letter of `F_R`**, carried back across the letter of `F_L` (Lemma 15.27). -/
theorem swap_movedT (x : Fin (fineCount d true)) :
    letterSwapP (d := d) B * (∑ y, (passageBlock (d.pass true false) y x)ᴴ ⊗ₖ
        (fineLabel d true y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) * (letterSwapP (d := d) B)ᴴ =
      fineLabel d true x ⊗ₖ (1 : Matrix (fineWire d false × stringWire d B) (fineWire d false × stringWire d B) ℂ) := by
  have hu := finePass_unitary d false true
  have hc : finePass d false true * secondLabel d false true x * (finePass d false true)ᴴ =
      fineLabel d true x ⊗ₖ (1 : Matrix (fineWire d false) (fineWire d false) ℂ) := by
    rw [finePass_passed d false true x, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  rw [kron_reassoc_sum, kron_reassoc_one]
  exact (reassoc_conj _ _ _).trans (by rw [← hc]; rfl)

end Exact

section CarryConj

variable {K Z T T' : Type} [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
  [Fintype T'] [DecidableEq T']

/-- The matrix unit of the tail. -/
def unitAt (u u' : T) : Matrix T T ℂ := Matrix.of fun a b => if a = u ∧ b = u' then 1 else 0

theorem tail_decomp (A : Matrix (K × T) (K × T) ℂ) : A = ∑ u, ∑ u', tailBlock A u u' ⊗ₖ unitAt u u' := by
  ext ⟨k, a⟩ ⟨k', b⟩
  simp [Matrix.sum_apply, kroneckerMap_apply, tailBlock, unitAt, ite_and]

theorem liftY_eq (M : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) :
    liftY M Y = (M ⊗ₖ Y).submatrix (Equiv.prodAssoc K Z T).symm (Equiv.prodAssoc K Z T).symm := by
  ext ⟨k, z, u⟩ ⟨k', z', u'⟩
  rfl

theorem one_one_kron (σ : Matrix T' T ℂ) :
    (1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ) =
      ((1 : Matrix (K × Z) (K × Z) ℂ) ⊗ₖ σ).submatrix (Equiv.prodAssoc K Z T').symm (Equiv.prodAssoc K Z T).symm := by
  ext ⟨k, z, u⟩ ⟨k', z', u'⟩
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases h1 : k = k' <;> by_cases h2 : z = z' <;> simp [h1, h2]

theorem liftY_conj (M : Matrix (K × Z) (K × Z) ℂ) (Y : Matrix T T ℂ) (σ : Matrix T' T ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ)) * liftY M Y * ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ))ᴴ =
      liftY M (σ * Y * σᴴ) := by
  rw [one_one_kron, liftY_eq, liftY_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, conj_one_kron]

/-- **The conjugate of a map carried across a letter** by a map of the tail is the carried conjugate. -/
theorem carryAcross_conj (Pn : Matrix (Z × K) (K × Z) ℂ) (σ : Matrix T' T ℂ) (A : Matrix (K × T) (K × T) ℂ) :
    ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ)) * carryAcross Pn A *
        ((1 : Matrix K K ℂ) ⊗ₖ ((1 : Matrix Z Z ℂ) ⊗ₖ σ))ᴴ =
      carryAcross Pn (((1 : Matrix K K ℂ) ⊗ₖ σ) * A * ((1 : Matrix K K ℂ) ⊗ₖ σ)ᴴ) := by
  conv_lhs => rw [tail_decomp A]
  conv_rhs => rw [tail_decomp A]
  simp only [carryAcross_sum, Matrix.mul_sum, Matrix.sum_mul, carryAcross_kron, liftY_conj, conj_one_kron]

theorem liftTail_numLetter {ι κ r : Type} [Fintype ι] [Fintype κ] [Fintype r] [DecidableEq r]
    (u : ι → κ → Matrix r r ℂ) (M : κ → Matrix Z Z ℂ) (h : ι) :
    (liftTail (numLetter u M h) : Matrix (r × (Z × T)) (r × (Z × T)) ℂ) =
      numLetter u (fun x => M x ⊗ₖ (1 : Matrix T T ℂ)) h := by
  unfold numLetter
  show liftY (∑ x, u h x ⊗ₖ M x) (1 : Matrix T T ℂ) = _
  rw [← liftY_sum]
  exact Finset.sum_congr rfl fun x _ => liftTail_kron _ _

theorem liftTail_mul' (A B : Matrix (K × Z) (K × Z) ℂ) :
    (liftTail A : Matrix (K × (Z × T)) (K × (Z × T)) ℂ) * liftTail B = liftTail (A * B) := by
  rw [liftY_mul, Matrix.mul_one]

end CarryConj

section Numbered

variable (c : FineCut d)

theorem pkron (Z T : Type) [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T] :
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ) = liftTail ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  rw [liftTail_kron, Matrix.one_kronecker_one]

/-- On the component a dual letter has the parts of the letter at the negative number. -/
theorem p_letterTheta (b du : Bool) (T : Type) [Fintype T] [DecidableEq T] (h : CutNum c b) :
    (liftTail (T := T) (cutP₁ c b)) * liftTail (letterTheta c b du h) =
      liftTail (cutP₁ c b) * liftTail (letterTheta c b false (if du then -h else h)) := by
  cases du
  · rfl
  · rw [liftTail_mul', liftTail_mul', if_pos rfl, letterTheta_dual_cut]

theorem pΦ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (σ : Matrix Y' Y ℂ)
    (A : Matrix (Fin c.k × Y) (Fin c.k × Y) ℂ) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ) * A * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ)ᴴ) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ) * (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * A) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ)ᴴ := by
  have e : ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ) =
      ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ) * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  simp only [← Matrix.mul_assoc]
  rw [e]

theorem carry_p (b du : Bool) {T : Type} [Fintype T] [DecidableEq T] (A : Matrix (Fin c.k × T) (Fin c.k × T) ℂ) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × T) (fineWire d b × T) ℂ)) * carryAcross (letterPnOn c (b, du)) A =
      carryAcross (letterPnOn c (b, du)) (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * A) := by
  have e : carryAcross (letterPnOn c (b, du)) ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix T T ℂ)) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d b × T) (fineWire d b × T) ℂ) := by
    rw [carryAcross_kron, (letterShiftAt_all c b du).passV]
    show liftTail (cutP₁ c b) = _
    rw [cutP₁, liftTail_kron, Matrix.one_kronecker_one]
  rw [← e, carryAcross_mul (letterPnOn_unitary c (b, du)).2]

theorem carry_pl (l : FineLetter) {T : Type} [Fintype T] [DecidableEq T] (A : Matrix (Fin c.k × T) (Fin c.k × T) ℂ) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d l.1 × T) (fineWire d l.1 × T) ℂ)) * carryAcross (letterPnOn c l) A =
      carryAcross (letterPnOn c l) (((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix T T ℂ)) * A) :=
  carry_p c l.1 l.2 A

theorem numLetter_comm_cut (b : Bool) {Y : Type} [Fintype Y] [DecidableEq Y] (M : Fin (fineCount d b) → Matrix Y Y ℂ)
    (h : CutNum c b) :
    ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * numLetter (cutΓ c b) M h =
      numLetter (cutΓ c b) M h * ((c.V * c.Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold numLetter
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, cutΓ_comm, Matrix.one_mul, Matrix.mul_one]

variable (du₁ du₂ : Bool) (B : List FineLetter)

/-- The label of the letter of `F_L` passes the letter of `F_R` (Lemma 15.27), with the numbering adjoined. -/
theorem swap_exactF (g : CutNum c false) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B) *
        liftTail (T := fineWire d true × stringWire d B) (letterTheta c false false g) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B)ᴴ =
      carryAcross (letterPnOn c (true, du₂)) (liftTail (T := stringWire d B) (letterTheta c false false g)) := by
  have h1 := carry_numLetterOn c false (true, du₂) ((false, false) :: B) 0 g
  change carryAcross (letterPnOn c (true, du₂)) (numLetter (cutΓ c false)
      (fun x => letterRead d (false, false) false x ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) g) =
    numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d (true, du₂) false) y x)ᴴ ⊗ₖ
      (fineLabel d false y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) g at h1
  simp only [labelCross_pass_eq] at h1
  rw [liftTail_numLetter, liftTail_numLetter, h1, numLetter_conj]
  exact congrArg (fun M => numLetter (cutΓ c false) M g) (funext fun x => swap_movedF B x)

/-- The label of the letter of `F_R` passes back the letter of `F_L` (Lemma 15.27), with the numbering adjoined. -/
theorem swap_exactT (g : CutNum c true) :
    ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B) *
        carryAcross (letterPnOn c (false, du₁)) (liftTail (T := stringWire d B) (letterTheta c true false g)) *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B)ᴴ =
      liftTail (T := fineWire d false × stringWire d B) (letterTheta c true false g) := by
  have h1 := carry_numLetterOn c true (false, du₁) ((true, false) :: B) 0 g
  change carryAcross (letterPnOn c (false, du₁)) (numLetter (cutΓ c true)
      (fun x => letterRead d (true, false) true x ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) g) =
    numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d (false, du₁) true) y x)ᴴ ⊗ₖ
      (fineLabel d true y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) g at h1
  simp only [labelCross_pass_eq] at h1
  rw [liftTail_numLetter, liftTail_numLetter, h1, numLetter_conj]
  exact congrArg (fun M => numLetter (cutΓ c true) M g) (funext fun x => swap_movedT B x)

/-- **The numbered label of the moved letter of `F_L`**, on the component, at the first two letters. -/
theorem swap_midF₀ (h : CutNum c false) :
    cutPk c ((true, du₂) :: (false, du₁) :: B) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ swapL (d := d) du₁ du₂ B) *
          numLetter (cutΓ c false) (placeRead d ((false, du₁) :: (true, du₂) :: B) 0 false) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ swapL (d := d) du₁ du₂ B)ᴴ) =
      cutPk c ((true, du₂) :: (false, du₁) :: B) *
        numLetter (cutΓ c false) (placeRead d ((true, du₂) :: (false, du₁) :: B) 1 false) h := by
  have h1 := carry_numLetterOn c false (true, du₂) ((false, du₁) :: B) 0 h
  change carryAcross (letterPnOn c (true, du₂)) (numLetter (cutΓ c false)
      (fun x => letterRead d (false, du₁) false x ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) h) =
    numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d (true, du₂) false) y x)ᴴ ⊗ₖ
      (letterRead d (false, du₁) false y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) h at h1
  show (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d true × (fineWire d false × stringWire d B))
        (fineWire d true × (fineWire d false × stringWire d B)) ℂ) *
      (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B) *
        numLetter (cutΓ c false) (fun x => letterRead d (false, du₁) false x ⊗ₖ
          (1 : Matrix (fineWire d true × stringWire d B) (fineWire d true × stringWire d B) ℂ)) h *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B)ᴴ) =
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d true × (fineWire d false × stringWire d B))
        (fineWire d true × (fineWire d false × stringWire d B)) ℂ) *
      numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d (true, du₂) false) y x)ᴴ ⊗ₖ
        (letterRead d (false, du₁) false y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) h
  rw [← h1, ← liftTail_numLetter, ← liftTail_numLetter, pΦ, pkron, p_letterTheta, ← pkron, ← pΦ,
    swap_exactF c du₂ B, carry_p, pkron, ← p_letterTheta c false du₁, ← pkron, ← carry_p]

/-- **The numbered label of the moved letter of `F_R`**, on the component, at the first two letters. -/
theorem swap_midT₀ (h : CutNum c true) :
    cutPk c ((true, du₂) :: (false, du₁) :: B) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ swapL (d := d) du₁ du₂ B) *
          numLetter (cutΓ c true) (placeRead d ((false, du₁) :: (true, du₂) :: B) 1 true) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ swapL (d := d) du₁ du₂ B)ᴴ) =
      cutPk c ((true, du₂) :: (false, du₁) :: B) *
        numLetter (cutΓ c true) (placeRead d ((true, du₂) :: (false, du₁) :: B) 0 true) h := by
  have h1 := carry_numLetterOn c true (false, du₁) ((true, du₂) :: B) 0 h
  change carryAcross (letterPnOn c (false, du₁)) (numLetter (cutΓ c true)
      (fun x => letterRead d (true, du₂) true x ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ)) h) =
    numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d (false, du₁) true) y x)ᴴ ⊗ₖ
      (letterRead d (true, du₂) true y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) h at h1
  show (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d true × (fineWire d false × stringWire d B))
        (fineWire d true × (fineWire d false × stringWire d B)) ℂ) *
      (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B) *
        numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d (false, du₁) true) y x)ᴴ ⊗ₖ
          (letterRead d (true, du₂) true y ⊗ₖ (1 : Matrix (stringWire d B) (stringWire d B) ℂ))) h *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapP (d := d) B)ᴴ) =
    (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d true × (fineWire d false × stringWire d B))
        (fineWire d true × (fineWire d false × stringWire d B)) ℂ) *
      numLetter (cutΓ c true) (fun x => letterRead d (true, du₂) true x ⊗ₖ
        (1 : Matrix (fineWire d false × stringWire d B) (fineWire d false × stringWire d B) ℂ)) h
  rw [← h1, ← liftTail_numLetter, ← liftTail_numLetter, pΦ, carry_p, pkron, p_letterTheta, ← pkron, ← carry_p,
    ← pΦ, swap_exactT c du₁ B, pkron, ← p_letterTheta c true du₂, ← pkron]

/-- **The numbered label of the moved letter of `F_L`**, on the component, behind any letters. -/
theorem swap_midF : ∀ (A : List FineLetter) (h : CutNum c false),
    cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
          numLetter (cutΓ c false) (placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) A.length false) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ) =
      cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
        numLetter (cutΓ c false) (placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 1) false) h
  | [], h => swap_midF₀ c du₁ du₂ B h
  | a :: A, h => by
    have ih := swap_midF A h
    have h1 := carry_numLetterOn c false a (A ++ (false, du₁) :: (true, du₂) :: B) A.length h
    have h2 := carry_numLetterOn c false a (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 1) h
    change carryAcross (letterPnOn c a) (numLetter (cutΓ c false)
        (placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) A.length false) h) =
      numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d a false) y x)ᴴ ⊗ₖ
        placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) A.length false y) h at h1
    change carryAcross (letterPnOn c a) (numLetter (cutΓ c false)
        (placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 1) false) h) =
      numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d a false) y x)ᴴ ⊗ₖ
        placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 1) false y) h at h2
    show (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
          (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
            ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)) *
          numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d a false) y x)ᴴ ⊗ₖ
            placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) A.length false y) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
            ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A))ᴴ) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
          (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ) *
        numLetter (cutΓ c false) (fun x => ∑ y, (passageBlock (labelCross d a false) y x)ᴴ ⊗ₖ
          placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (A.length + 1) false y) h
    rw [← h1, ← h2, carryAcross_conj, carry_pl, carry_pl, ih]

/-- **The numbered label of the moved letter of `F_R`**, on the component, behind any letters. -/
theorem swap_midT : ∀ (A : List FineLetter) (h : CutNum c true),
    cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
          numLetter (cutΓ c true) (placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 1) true) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ) =
      cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
        numLetter (cutΓ c true) (placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) A.length true) h
  | [], h => swap_midT₀ c du₁ du₂ B h
  | a :: A, h => by
    have ih := swap_midT A h
    have h1 := carry_numLetterOn c true a (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 1) h
    have h2 := carry_numLetterOn c true a (A ++ (true, du₂) :: (false, du₁) :: B) A.length h
    change carryAcross (letterPnOn c a) (numLetter (cutΓ c true)
        (placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 1) true) h) =
      numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d a true) y x)ᴴ ⊗ₖ
        placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 1) true y) h at h1
    change carryAcross (letterPnOn c a) (numLetter (cutΓ c true)
        (placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) A.length true) h) =
      numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d a true) y x)ᴴ ⊗ₖ
        placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) A.length true y) h at h2
    show (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
          (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
            ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)) *
          numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d a true) y x)ᴴ ⊗ₖ
            placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (A.length + 1) true y) h *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ
            ((1 : Matrix (fineWire d a.1) (fineWire d a.1) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A))ᴴ) =
      (c.V * c.Vᴴ) ⊗ₖ (1 : Matrix (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
          (fineWire d a.1 × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ) *
        numLetter (cutΓ c true) (fun x => ∑ y, (passageBlock (labelCross d a true) y x)ᴴ ⊗ₖ
          placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) A.length true y) h
    rw [← h1, ← h2, carryAcross_conj, carry_pl, carry_pl, ih]

/-- The relation of the letters of the two words: equal flags, and numbered parts that agree on the component after
the exchange. -/
def SwapRel (b : Bool) (A : List FineLetter)
    (e : Bool × (Fin (fineCount d b) → Matrix (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B))
      (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ))
    (e' : Bool × (Fin (fineCount d b) → Matrix (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
      (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ)) : Prop :=
  e.1 = e'.1 ∧ ∀ h, cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
      (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) * numLetter (cutΓ c b) e.2 h *
        ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ) =
    cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) * numLetter (cutΓ c b) e'.2 h

theorem forall₂_exact (b : Bool) (A : List FineLetter) : ∀ (C : List FineLetter) (off : ℕ),
    (∀ j < C.length, ∀ x : Fin (fineCount d b),
      letterSwapAt d du₁ du₂ B A * placeRead d (A ++ (false, du₁) :: (true, du₂) :: B) (off + j) b x *
        (letterSwapAt d du₁ du₂ B A)ᴴ = placeRead d (A ++ (true, du₂) :: (false, du₁) :: B) (off + j) b x) →
    List.Forall₂ (SwapRel c du₁ du₂ B b A) (readWordOn d (A ++ (false, du₁) :: (true, du₂) :: B) b C off)
      (readWordOn d (A ++ (true, du₂) :: (false, du₁) :: B) b C off)
  | [], _, _ => List.Forall₂.nil
  | l :: C, off, hex => by
    have ih := forall₂_exact b A C (off + 1) (fun j hj x => by
      have := hex (j + 1) (by simp; omega) x
      rwa [show off + (j + 1) = off + 1 + j by omega] at this)
    unfold readWordOn
    split_ifs
    · refine List.Forall₂.cons ⟨rfl, fun h => ?_⟩ ih
      rw [numLetter_conj]
      congr 2
      funext x
      have := hex 0 (by simp) x
      rwa [Nat.add_zero] at this
    · exact ih

theorem readWordOn_append_split (Lf : List FineLetter) (b : Bool) : ∀ (A C : List FineLetter) (off : ℕ),
    readWordOn d Lf b (A ++ C) off = readWordOn d Lf b A off ++ readWordOn d Lf b C (off + A.length)
  | [], C, off => by simp [readWordOn]
  | l :: A, C, off => by
    have e : off + 1 + A.length = off + (l :: A).length := by simp; omega
    simp only [List.cons_append, readWordOn]
    split_ifs <;> rw [readWordOn_append_split Lf b A C (off + 1), e] <;> rfl

theorem forall₂_side (b : Bool) (A : List FineLetter) :
    List.Forall₂ (SwapRel c du₁ du₂ B b A) (sideWordOn d b (A ++ (false, du₁) :: (true, du₂) :: B))
      (sideWordOn d b (A ++ (true, du₂) :: (false, du₁) :: B)) := by
  unfold sideWordOn
  rw [readWordOn_append_split, readWordOn_append_split, Nat.zero_add]
  refine List.rel_append (forall₂_exact c du₁ du₂ B b A A 0 fun j hj x => by
    rw [Nat.zero_add]; exact swap_placeRead_lt du₁ du₂ B A j hj b x) ?_
  have suff := forall₂_exact c du₁ du₂ B b A B (A.length + 1 + 1) fun j _ x => by
    rw [show A.length + 1 + 1 + j = A.length + 2 + j by omega]
    exact swap_placeRead_ge du₁ du₂ B A j b x
  cases b
  · simp only [readWordOn, if_true, Bool.true_eq_false, if_false]
    exact List.Forall₂.cons ⟨rfl, swap_midF c du₁ du₂ B A⟩ suff
  · simp only [readWordOn, if_true, Bool.false_eq_true, if_false]
    exact List.Forall₂.cons ⟨rfl, swap_midT c du₁ du₂ B A⟩ suff

/-- **The exchange carries the numbered parts of total grade zero** of a side, on the component. -/
theorem swap_numPartsOn (b : Bool) (A : List FineLetter) :
    cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) *
        (((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A) *
          numPartsOn c b (A ++ (false, du₁) :: (true, du₂) :: B) 0 *
          ((1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ letterSwapAt d du₁ du₂ B A)ᴴ) =
      cutPk c (A ++ (true, du₂) :: (false, du₁) :: B) * numPartsOn c b (A ++ (true, du₂) :: (false, du₁) :: B) 0 := by
  set σ := letterSwapAt d du₁ du₂ B A with hσ
  have hu := one_kron_unitary (A := Fin c.k) σ (letterSwapAt_unitary d du₁ du₂ B A).1 (letterSwapAt_unitary d du₁ du₂ B A).2
  set S := (1 : Matrix (Fin c.k) (Fin c.k) ℂ) ⊗ₖ σ with hS
  set Φ : Matrix (Fin c.k × stringWire d (A ++ (false, du₁) :: (true, du₂) :: B))
      (Fin c.k × stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ →
      Matrix (Fin c.k × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
        (Fin c.k × stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ := fun M => S * M * Sᴴ with hΦ
  have hmul : ∀ M N, Φ (M * N) = Φ M * Φ N := fun M N => by
    simp only [hΦ]
    calc S * (M * N) * Sᴴ = S * M * (Sᴴ * S) * N * Sᴴ := by rw [hu.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hadd : ∀ M N, Φ (M + N) = Φ M + Φ N := fun M N => by
    simp only [hΦ, Matrix.mul_add, Matrix.add_mul]
  have hzero : Φ 0 = 0 := by simp only [hΦ, Matrix.mul_zero, Matrix.zero_mul]
  set conjE : (Bool × (Fin (fineCount d b) → Matrix (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B))
      (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ)) →
      Bool × (Fin (fineCount d b) → Matrix (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B))
        (stringWire d (A ++ (true, du₂) :: (false, du₁) :: B)) ℂ) :=
    fun e => (e.1, fun x => σ * e.2 x * σᴴ) with hconjE
  set w := sideWordOn d b (A ++ (false, du₁) :: (true, du₂) :: B) with hw
  have hrel : ∀ w' : List (Bool × (Fin (fineCount d b) → Matrix (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B))
      (stringWire d (A ++ (false, du₁) :: (true, du₂) :: B)) ℂ)),
      List.Forall₂ (fun l l' => l.1 = l'.1 ∧ ∀ h, Φ (numLetter (cutΓ c b) l.2 h) = numLetter (cutΓ c b) l'.2 h)
        w' (w'.map conjE) := by
    intro w'
    induction w' with
    | nil => exact List.Forall₂.nil
    | cons e w' ih => exact List.Forall₂.cons ⟨rfl, fun h => numLetter_conj _ _ _ _⟩ ih
  have e1 := gradeSumM_hom (cutΓ c b) Φ hmul hadd hzero w (w.map conjE) (hrel w) (fun g => if g = 0 then 1 else 0) 0
  unfold numPartsOn
  change _ * Φ (gradeSumM (cutΓ c b) w _ 0) = _
  rw [← e1]
  have side := forall₂_side c du₁ du₂ B b A
  rw [← hw] at side
  refine gradeSumM_onP (cutΓ c b) _ (cutPk_idem c _) (w.map conjE) _ ?_ _ _ (fun g => ?_) (fun g => ?_) (fun g => ?_) 0
  · rw [List.forall₂_map_left_iff]
    refine side.imp fun l l' hl => ⟨hl.1, fun h => ?_⟩
    have ec : numLetter (cutΓ c b) (conjE l).2 h = S * numLetter (cutΓ c b) l.2 h * Sᴴ :=
      (numLetter_conj _ _ _ _).symm
    rw [ec]
    refine ⟨hl.2 h, ?_, numLetter_comm_cut c b _ h⟩
    rw [← ec]
    exact numLetter_comm_cut c b _ h
  · simp only [hΦ]
    split_ifs
    · rw [Matrix.mul_one, hu.2]
    · rw [Matrix.mul_zero, Matrix.zero_mul]
  · simp only [hΦ]
    split_ifs
    · rw [Matrix.mul_one, hu.2, Matrix.mul_one, Matrix.one_mul]
    · simp
  · split_ifs <;> simp

theorem pN (b : Bool) (L : List FineLetter) :
    cutPk c L * numPartsOn c b L 0 = (c.V * c.Vᴴ) ⊗ₖ sideZeroProj d b L := by
  have hc := (numPartsOn_cutParts c b L).comm 0
  have hcomp := numPartsOn_compress c b L
  unfold compressY at hcomp
  have hp : cutPk c L = (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
      (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc cutPk c L * numPartsOn c b L 0 = cutPk c L * numPartsOn c b L 0 * cutPk c L := by
        rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, cutPk_idem]
    _ = (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
          ((c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * numPartsOn c b L 0 *
            (c.V ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ))) *
          (c.Vᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
        rw [hp]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hcomp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
        simp only [Matrix.mul_one, Matrix.one_mul]

theorem kron_cancel {L : List FineLetter} {M N : Matrix (stringWire d L) (stringWire d L) ℂ}
    (h : (c.V * c.Vᴴ) ⊗ₖ M = (c.V * c.Vᴴ) ⊗ₖ N) : M = N := by
  have e := congrArg (compressY c.V) h
  rw [compressY_kron, compressY_kron] at e
  have iso := c.hV.iso
  have k : c.Vᴴ * (c.V * c.Vᴴ) * c.V = 1 := by rw [← Matrix.mul_assoc, iso, Matrix.one_mul, iso]
  rw [k] at e
  ext a a'
  have := congrFun (congrFun e (⟨0, cut_r_pos c⟩, a)) (⟨0, cut_r_pos c⟩, a')
  simpa [kroneckerMap_apply] using this

end Numbered

variable (du₁ du₂ : Bool) (B : List FineLetter)

/-- **The exchange carries the projection of each side** to that of the exchanged string. -/
theorem swap_sideZeroProj (b : Bool) (A : List FineLetter) :
    letterSwapAt d du₁ du₂ B A * sideZeroProj d b (A ++ (false, du₁) :: (true, du₂) :: B) * (letterSwapAt d du₁ du₂ B A)ᴴ =
      sideZeroProj d b (A ++ (true, du₂) :: (false, du₁) :: B) := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have k := swap_numPartsOn c du₁ du₂ B b A
  rw [pΦ, pN, pN, conj_one_kron] at k
  exact kron_cancel c k

/-- **The exchange carries the part of grade zero** to that of the exchanged string. -/
theorem swap_gradeZeroProj (A : List FineLetter) :
    letterSwapAt d du₁ du₂ B A * gradeZeroProj d (A ++ (false, du₁) :: (true, du₂) :: B) * (letterSwapAt d du₁ du₂ B A)ᴴ =
      gradeZeroProj d (A ++ (true, du₂) :: (false, du₁) :: B) := by
  have hu := letterSwapAt_unitary d du₁ du₂ B A
  unfold gradeZeroProj
  rw [← swap_sideZeroProj du₁ du₂ B false A, ← swap_sideZeroProj du₁ du₂ B true A]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (letterSwapAt d du₁ du₂ B A)ᴴ (letterSwapAt d du₁ du₂ B A), hu.1, Matrix.one_mul]

end SymPlGH.Paper.Section15Steps
