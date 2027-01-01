module

public import SymPlGH.Decision.Compile.FMat

/-!
# Flat matrices between letter lists

See Lemma 43.2. For maps between words the flat sizes are products
of letter dimensions. Writing the sizes through the letter lists (`szL`), the
product, Kronecker product and identities between letter lists (`kL`, `mL`,
`iL`) satisfy associativity and the mixed-product law with the lists
concatenated (`kL_assoc`, `mL_kL`, `kL_iL`), so that calculations with cabled
passages and encodings can be done on lists.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile

variable (dim : ℕ → ℕ)

/-- The size of a letter list. -/
def szL (l : List ℕ) : ℕ := (l.map dim).prod

/-- Kronecker product of `A : l₁ → l₁'` and `B : l₂ → l₂'`. -/
def kL (l₁ l₁' l₂ l₂' : List ℕ) (A B : FM) : FM := fkron (szL dim l₁') (szL dim l₁) (szL dim l₂') (szL dim l₂) A B

/-- Product `A B` of `B : l → l'` and `A : l' → l''`. -/
def mL (l l' l'' : List ℕ) (A B : FM) : FM := fmul (szL dim l'') (szL dim l') (szL dim l) A B

/-- Identity of a letter list. -/
def iL (l : List ℕ) : FM := fid (szL dim l)

/-- Adjoint of `A : l → l'`. -/
def aL (l l' : List ℕ) (A : FM) : FM := fadj (szL dim l') (szL dim l) A

/-- `A : l → l'` vanishes outside its box. -/
def BoxL (l l' : List ℕ) (A : FM) : Prop := Boxed (szL dim l') (szL dim l) A

variable {dim}

/-- The empty letter list has size one. -/
@[simp] theorem szL_nil : szL dim [] = 1 := rfl
/-- The size of `a :: l` is the dimension of `a` times the size of `l`. -/
@[simp] theorem szL_cons (a : ℕ) (l : List ℕ) : szL dim (a :: l) = dim a * szL dim l := by
  simp [szL]
/-- The size of a concatenation of letter lists is the product of the sizes. -/
theorem szL_append (l₁ l₂ : List ℕ) : szL dim (l₁ ++ l₂) = szL dim l₁ * szL dim l₂ := by
  simp [szL]

/-- The list identity is boxed. -/
theorem boxL_iL (l : List ℕ) : BoxL dim l l (iL dim l) := boxed_fid _

/-- The product of matrices on letter lists is associative. -/
theorem mL_assoc (l l' l'' l''' : List ℕ) (A B C : FM) :
    mL dim l l'' l''' (mL dim l'' l' l''' A B) C =
      mL dim l l' l''' A (mL dim l l'' l' B C) := by
  unfold mL; exact fmul_assoc _ _ _ _ _ _ _

/-- Mixed product. -/
theorem mL_kL (l₁ l₁' l₁'' l₂ l₂' l₂'' : List ℕ) (A B C D : FM) :
    mL dim (l₁ ++ l₂) (l₁' ++ l₂') (l₁'' ++ l₂'') (kL dim l₁' l₁'' l₂' l₂'' A B)
        (kL dim l₁ l₁' l₂ l₂' C D) =
      kL dim l₁ l₁'' l₂ l₂'' (mL dim l₁ l₁' l₁'' A C) (mL dim l₂ l₂' l₂'' B D) := by
  unfold mL kL; simp only [szL_append]; exact fmul_fkron _ _ _ _ _ _ _ _ _ _

/-- The identity on the target letter list is a left unit for boxed matrices. -/
theorem mL_iL_left {l l' : List ℕ} {A : FM} (h : BoxL dim l l' A) : mL dim l l' l' (iL dim l') A = A :=
  fmul_fid_left h

/-- The identity on the source letter list is a right unit for boxed matrices. -/
theorem mL_iL_right {l l' : List ℕ} {A : FM} (h : BoxL dim l l' A) : mL dim l l l' A (iL dim l) = A :=
  fmul_fid_right h

/-- Whiskering a product on the left by an identity. -/
theorem kL_iL_mL (l₀ l l' l'' : List ℕ) (A B : FM) :
    kL dim l₀ l₀ l l'' (iL dim l₀) (mL dim l l' l'' A B) =
      mL dim (l₀ ++ l) (l₀ ++ l') (l₀ ++ l'') (kL dim l₀ l₀ l' l'' (iL dim l₀) A)
        (kL dim l₀ l₀ l l' (iL dim l₀) B) := by
  rw [mL_kL, mL_iL_left (boxL_iL _)]

/-! ### The laws with sizes given by equations -/

section Sized

variable {A B C D : FM}

/-- The flat Kronecker product is associative, with the dimensions given by equalities. -/
theorem fkron_assoc' {r₁ c₁ r₂ c₂ r₃ c₃ R C' : ℕ} (h₁ : R = r₂ * r₃) (h₂ : C' = c₂ * c₃) :
    fkron r₁ c₁ R C' A (fkron r₂ c₂ r₃ c₃ B C) =
      fkron (r₁ * r₂) (c₁ * c₂) r₃ c₃ (fkron r₁ c₁ r₂ c₂ A B) C := by
  subst h₁ h₂; exact fkron_assoc _ _ _ _ _ _ _ _ _

/-- The flat Kronecker product of identities is the identity, with the dimensions given by
    equalities. -/
theorem fkron_fid' {r₁ c₁ r₂ c₂ n m : ℕ} (h₁ : r₁ = n) (h₂ : c₁ = n) (h₃ : r₂ = m) (h₄ : c₂ = m) :
    fkron r₁ c₁ r₂ c₂ (fid n) (fid m) = fid (n * m) := by
  subst h₁ h₂ h₃ h₄; exact fkron_fid _ _

/-- The flat identity is a right unit for boxed matrices, with the dimensions given by equalities. -/
theorem fmul_fid_right' {r n c m : ℕ} (hn : n = c) (hm : m = c) (h : Boxed r c A) :
    fmul r n c A (fid m) = A := by
  subst hn hm; exact fmul_fid_right h

/-- The flat product respects equalities of the dimensions. -/
theorem fmul_congr_size {r n c r' n' c' : ℕ} (h₁ : r = r') (h₂ : n = n') (h₃ : c = c') :
    fmul r n c A B = fmul r' n' c' A B := by subst h₁ h₂ h₃; rfl

/-- Being boxed respects equalities of the dimensions. -/
theorem Boxed.of_eq {r c r' c' : ℕ} (h : Boxed r c A) (h₁ : r = r') (h₂ : c = c') : Boxed r' c' A :=
  h₁ ▸ h₂ ▸ h

end Sized

/-! ### Conditional rewriting forms (side conditions are size equations) -/

section Cond

variable {A B : FM}

/-- Boxing the left factor of a product to its sizes does nothing. -/
theorem fmul_fbox_left_b {r n c r' c' : ℕ} (h₁ : r' = r) (h₂ : c' = n) :
    fmul r n c (fbox r' c' A) B = fmul r n c A B := by
  subst h₁ h₂; exact fmul_fbox_left _ _ _ _ _

/-- Boxing the right factor of a product to its sizes does nothing. -/
theorem fmul_fbox_right_b {r n c r' c' : ℕ} (h₁ : r' = n) (h₂ : c' = c) :
    fmul r n c A (fbox r' c' B) = fmul r n c A B := by
  subst h₁ h₂; exact fmul_fbox_right _ _ _ _ _

end Cond

end SymPlGH.Decision.Compile
