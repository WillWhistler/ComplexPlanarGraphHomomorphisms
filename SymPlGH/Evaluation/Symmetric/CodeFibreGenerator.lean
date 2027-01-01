module

public import SymPlGH.Evaluation.Symmetric.CodeSectors
public import SymPlGH.Evaluation.Symmetric.OpenedFinite
public import SymPlGH.Evaluation.Symmetric.KroneckerSingle

/-!
# The point tuple generates the coordinate fibre of the literal code category

See Theorem 13.16. In the literal words of a pointed code on `n` points,
the word `pw n` of `n` code letters carries the point tuple `P = e₀ ⊗ ⋯ ⊗ e_{n-1}`. Every coordinate
vector of every word is the image of `P` under a generated map (`exists_mem_mulVec_tuple`): the
diagonal copy (`dupM`, from the adjoint of the coordinate product, rebracketed), the erasure
(`eraseM`, the adjoint of the unit) and the selections of one factor (`selM`) are generated, and the
conjugate letter is the code letter by the identity. Hence every fibre vector of every object of the
literal code category is the image of `P` (`codeFibre_generator`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {n : ℕ} {x₀ : Fin n}

local notation "CA" => ordinary n (CodeGen n) (codeGenRead x₀)
local notation "I[" W "]" => Word.Index (fun _ : Bool => n) W

namespace CodeGenerator

/-- The diagonal copy of the coordinates of a word. -/
def dupM (W : Word Bool) : Matrix (I[W] × I[W]) I[W] ℂ :=
  Matrix.of fun p k => if p.1 = k ∧ p.2 = k then 1 else 0

/-- The erasure of the coordinates of a word. -/
def eraseM (W : Word Bool) : Matrix Unit I[W] ℂ := Matrix.of fun _ _ => 1

/-- Left multiplication by the matrix of an equivalence reindexes the rows. -/
theorem ofEquiv_mul_apply {α β γ : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β)
    (M : Matrix α γ ℂ) (y : β) (z : γ) : (ofEquiv e * M) y z = M (e.symm y) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
  · rw [ofEquiv_apply, e.apply_symm_apply, ite_eq_left rfl, one_mul]
  · intro a _ off
    rw [ofEquiv_apply, ite_eq_right (fun eq => off (e.symm_apply_eq.mpr eq).symm), zero_mul]
  · simp

variable (x₀) in
/-- The identity from the bar letter to the letter lies in the span. -/
theorem one_bar_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ (CA).homSpan (.letter false) (.letter true) := by
  have h := (barToCode (x₀ := x₀)).2
  have e : (barToCode (x₀ := x₀)).1 = (1 : Matrix (Fin n) (Fin n) ℂ) := read_barToCode
  rw [e] at h
  exact h

variable (x₀) in
/-- The identity from the letter to the bar letter lies in the span. -/
theorem one_bar_mem' : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ (CA).homSpan (.letter true) (.letter false) := by
  have h := (CA).adjoint_mem (one_bar_mem x₀)
  have e : (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := Matrix.conjTranspose_one
  exact e ▸ h

variable (x₀) in
/-- The erase map of a letter lies in the span. -/
theorem eraseM_true_mem : eraseM (n := n) (.letter true) ∈ (CA).homSpan (.letter true) .empty := by
  have e : eraseM (n := n) (.letter true) = (codeGenRead x₀ CodeGen.unit)ᴴ := by
    ext i j
    simp [eraseM, codeGenRead]
  rw [e]
  exact (CA).adjoint_mem (given_mem CodeGen.unit)

variable (x₀) in
/-- The erase map of every word lies in the span. -/
theorem eraseM_mem : ∀ W : Word Bool, eraseM W ∈ (CA).homSpan W .empty
  | .empty => by
    have e : eraseM (n := n) .empty = 1 := by
      ext i j
      cases i; cases j
      rfl
    rw [e]
    exact (CA).one_mem _
  | .letter true => eraseM_true_mem x₀
  | .letter false => by
    have e : eraseM (n := n) (.letter false) =
        eraseM (n := n) (.letter true) * (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.mul_one]
      rfl
    rw [e]
    exact (CA).comp_mem (one_bar_mem x₀) (eraseM_true_mem x₀)
  | .tensor A B => by
    have e : eraseM (n := n) (.tensor A B) =
        ofEquiv (Equiv.prodUnique I[.empty] Unit) * (eraseM A ⊗ₖ eraseM B) := by
      ext i j
      erw [ofEquiv_mul_apply]
      simp [eraseM, Matrix.kroneckerMap_apply]
    rw [e]
    exact (CA).comp_mem ((CA).tensor_mem (eraseM_mem A) (eraseM_mem B)) ((CA).unitR_mem _)

variable (x₀) in
/-- The shuffle of two doubled words lies in the span. -/
theorem shuffle_mem (A B : Word Bool) :
    ofEquiv (Equiv.prodProdProdComm I[A] I[A] I[B] I[B]) ∈
      (CA).homSpan (.tensor (.tensor A A) (.tensor B B)) (.tensor (.tensor A B) (.tensor A B)) := by
  have e : Equiv.prodProdProdComm I[A] I[A] I[B] I[B] =
      (((Equiv.prodAssoc I[A] I[A] (I[B] × I[B])).trans
        ((Equiv.refl I[A]).prodCongr
          (((Equiv.prodAssoc I[A] I[B] I[B]).symm.trans
            ((Equiv.prodComm I[A] I[B]).prodCongr (Equiv.refl I[B]))).trans
            (Equiv.prodAssoc I[B] I[A] I[B])))).trans
        (Equiv.prodAssoc I[A] I[B] (I[A] × I[B])).symm) := by
    exact Equiv.ext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  rw [e]
  exact (CA).ofEquiv_mem_trans ((CA).ofEquiv_mem_trans ((CA).assoc_mem _ _ _)
    ((CA).ofEquiv_mem_prod ((CA).ofEquiv_refl_mem _)
      ((CA).ofEquiv_mem_trans ((CA).ofEquiv_mem_trans ((CA).ofEquiv_mem_symm ((CA).assoc_mem _ _ _))
        ((CA).ofEquiv_mem_prod (Alphabet.flip_mem ordinary_flips A B) ((CA).ofEquiv_refl_mem _)))
        ((CA).assoc_mem _ _ _))))
    ((CA).ofEquiv_mem_symm ((CA).assoc_mem _ _ _))

variable (x₀) in
/-- The duplication of a letter lies in the span. -/
theorem dupM_true_mem : dupM (n := n) (.letter true) ∈
    (CA).homSpan (.letter true) (.tensor (.letter true) (.letter true)) := by
  have e : dupM (n := n) (.letter true) = (codeGenRead x₀ CodeGen.mul)ᴴ := by
    ext ⟨i, j⟩ k
    simp only [dupM, codeGenRead, Matrix.conjTranspose_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [e]
  exact (CA).adjoint_mem (given_mem CodeGen.mul)

variable (x₀) in
/-- The duplication of every word lies in the span. -/
theorem dupM_mem : ∀ W : Word Bool, dupM W ∈ (CA).homSpan W (.tensor W W)
  | .empty => by
    have e : dupM (n := n) .empty = ofEquiv (Equiv.prodUnique I[.empty] Unit).symm := by
      ext ⟨i, j⟩ k
      cases i; cases j; cases k
      simp [dupM, ofEquiv_apply]
    rw [e]
    exact (CA).ofEquiv_mem_symm ((CA).unitR_mem _)
  | .letter true => dupM_true_mem x₀
  | .letter false => by
    have e : dupM (n := n) (.letter false) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (dupM (n := n) (.letter true) * (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
      rfl
    rw [e]
    exact (CA).comp_mem ((CA).comp_mem (one_bar_mem x₀) (dupM_true_mem x₀))
      ((CA).tensor_mem (one_bar_mem' x₀) (one_bar_mem' x₀))
  | .tensor A B => by
    have e : dupM (n := n) (.tensor A B) =
        ofEquiv (Equiv.prodProdProdComm I[A] I[A] I[B] I[B]) * (dupM A ⊗ₖ dupM B) := by
      ext ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨a, b⟩
      erw [ofEquiv_mul_apply]
      simp only [dupM, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [e]
    exact (CA).comp_mem ((CA).tensor_mem (dupM_mem A) (dupM_mem B)) (shuffle_mem x₀ A B)

/-- The word of `m` code letters. -/
def pw : ℕ → Word Bool
  | 0 => .empty
  | m + 1 => .tensor (pw m) (.letter true)

/-- The point tuple `(0, 1, …, m - 1)` as a coordinate of `pw m`. -/
def tup : (m : ℕ) → m ≤ n → I[pw m]
  | 0, _ => ()
  | m + 1, h => (tup m (Nat.le_of_succ_le h), ⟨m, h⟩)

/-- The selection of factor `a` of `pw m`, erasing the others. -/
def selM : (m : ℕ) → ℕ → Matrix (Fin n) I[pw m] ℂ
  | 0, _ => 0
  | m + 1, a =>
    if a = m then ofEquiv (Equiv.uniqueProd (Fin n) Unit) * (eraseM (pw m) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
    else ofEquiv (Equiv.prodUnique (Fin n) Unit) * (selM m a ⊗ₖ eraseM (n := n) (.letter true))

variable (x₀) in
/-- The selection maps lie in the span. -/
theorem selM_mem : ∀ (m a : ℕ), selM (n := n) m a ∈ (CA).homSpan (pw m) (.letter true)
  | 0, _ => Submodule.zero_mem _
  | m + 1, a => by
    by_cases h : a = m
    · have e : selM (n := n) (m + 1) a = ofEquiv (Equiv.uniqueProd (Fin n) Unit) *
          (eraseM (pw m) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        simp only [selM, h, ↓reduceIte]
        rfl
      rw [e]
      exact (CA).comp_mem ((CA).tensor_mem (eraseM_mem x₀ (pw m)) ((CA).one_mem (.letter true)))
        ((CA).unitL_mem (.letter true))
    · have e : selM (n := n) (m + 1) a = ofEquiv (Equiv.prodUnique (Fin n) Unit) *
          (selM m a ⊗ₖ eraseM (n := n) (.letter true)) := by
        simp only [selM, h, ↓reduceIte]
        rfl
      rw [e]
      exact (CA).comp_mem ((CA).tensor_mem (selM_mem m a) (eraseM_mem x₀ (.letter true)))
        ((CA).unitR_mem (.letter true))

/-- The selection map picks the `a`th entry of the point tuple. -/
theorem selM_tup : ∀ (m : ℕ) (h : m ≤ n) (a : ℕ) (ha : a < m),
    selM m a *ᵥ Pi.single (tup m h) 1 = Pi.single (⟨a, by omega⟩ : Fin n) 1
  | 0, _, _, ha => absurd ha (Nat.not_lt_zero _)
  | m + 1, h, a, ha => by
    funext i
    rw [mulVec_single_one_apply]
    by_cases e : a = m
    · subst e
      simp only [selM, ↓reduceIte]
      erw [ofEquiv_mul_apply]
      simp [eraseM, Matrix.kroneckerMap_apply, Matrix.one_apply, Pi.single_apply, tup]
    · have ih := congrFun (selM_tup m (Nat.le_of_succ_le h) a (by omega)) i
      rw [mulVec_single_one_apply] at ih
      simp only [selM, e, ↓reduceIte]
      erw [ofEquiv_mul_apply]
      simp only [Matrix.kroneckerMap_apply, eraseM, Matrix.of_apply, mul_one, tup]
      exact ih

/-- The point tuple of `pw n`. -/
def tupleVec (n : ℕ) : Word.Index (fun _ : Bool => n) (pw n) → ℂ := Pi.single (tup n le_rfl) 1

/-- The duplication sends a basis vector to its pair. -/
theorem dupM_single (W : Word Bool) (s : I[W]) :
    dupM W *ᵥ Pi.single s 1 = Pi.single (s, s) 1 := by
  funext ⟨i, j⟩
  rw [mulVec_single_one_apply]
  simp only [dupM, Matrix.of_apply, Pi.single_apply, Prod.mk.injEq]

variable (x₀) in
/-- **Every coordinate vector of a word is the image of the point tuple** under a generated map. -/
theorem exists_mem_mulVec_tuple : ∀ (W : Word Bool) (t : I[W]),
    ∃ M : Matrix I[W] I[pw n] ℂ, M ∈ (CA).homSpan (pw n) W ∧ M *ᵥ tupleVec n = Pi.single t 1
  | .empty, () => ⟨eraseM (pw n), eraseM_mem x₀ _, by
      funext u
      cases u
      exact (mulVec_single_one_apply (eraseM (pw n)) (tup n le_rfl) ()).trans rfl⟩
  | .letter true, a => ⟨selM (n := n) n a, selM_mem x₀ n a, selM_tup n le_rfl a a.isLt⟩
  | .letter false, a => ⟨(1 : Matrix (Fin n) (Fin n) ℂ) * selM (n := n) n a,
      (CA).comp_mem (selM_mem x₀ n a) (one_bar_mem' x₀), by
      rw [Matrix.one_mul]
      exact selM_tup n le_rfl a a.isLt⟩
  | .tensor A B, (s, t) => by
    obtain ⟨M, hM, eM⟩ := exists_mem_mulVec_tuple A s
    obtain ⟨N, hN, eN⟩ := exists_mem_mulVec_tuple B t
    refine ⟨(M ⊗ₖ N) * dupM (n := n) (pw n), (CA).comp_mem (dupM_mem x₀ _) ((CA).tensor_mem hM hN), ?_⟩
    erw [← Matrix.mulVec_mulVec]
    rw [tupleVec, dupM_single, kron_mulVec_single, ← tupleVec, eM, eN]
    funext ⟨i, j⟩
    simp only [Pi.single_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

variable (x₀) in
/-- Every vector of a word is the image of the point tuple under a generated map. -/
theorem exists_mem_mulVec (W : Word Bool) (v : I[W] → ℂ) :
    ∃ M : Matrix I[W] I[pw n] ℂ, M ∈ (CA).homSpan (pw n) W ∧ M *ᵥ tupleVec n = v := by
  classical
  choose M hM eM using exists_mem_mulVec_tuple x₀ W
  refine ⟨∑ t, v t • M t, Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hM t), ?_⟩
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, eM]
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

end CodeGenerator

end SymPlGH.Evaluation.Symmetric
