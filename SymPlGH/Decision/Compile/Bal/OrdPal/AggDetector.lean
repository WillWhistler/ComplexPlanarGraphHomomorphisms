module

public import SymPlGH.Decision.Spaces.Pair.BalOrdinary
public import SymPlGH.Evaluation.Odd.Fine.BalDetector
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural
public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc

/-!
# The scalar line and the aggregate detector

Section 43 (the aggregate `Z ⊂ A A` of Section 17 is the sole detector of the table of columns; its projection
is actual and its passage is the restricted structural cable; the case `K = ℂ`).

* **The scalar line.** The balanced word category over the complex numbers with one letter `A` of dimension `n` is the
  category of matrices on words in `A`: a map is read in the coordinates of the matrices on words (`sflat`, a linear
  equivalence onto all matrices), with products, Kronecker products, adjoints, the associator and the unitors read as
  the corresponding operations on matrices (`sflat_comp`, `sflat_tensor`, `sflat_adjoint`, `sflat_associator`, …).
* **Split passages.** A passage `c (E ⊗ 1) + s ((1 − E) ⊗ 1)` of an object, by a unitary passage `c` on the range of a
  self-adjoint idempotent `E` and a unitary passage `s` off it, is unitary when `E` commutes with both
  (`splitM_unitary`), and the cable of split passages is the split passage of the cables (`cableM_splitM`).
* **The aggregate passage.** For a projection `E` on the pair natural for the code crossing of the pair past every word,
  the passage of the pair past a word by the code crossing on the range of `E` and by the swap off it is unitary
  (`aggPassM_unitary`) and cables over products (`aggPassM_tensor`).
* **The aggregate detector** (`aggDetector`): the pair `A A` of the scalar line with these passages, cabled from the
  letter (`wordDetector`), read on every word as the aggregate passage (`sflat_aggDetector_pass`). A map between words
  is natural for it exactly when the cut crossing of the pair passes its flat reading (`aggDetector_natural_iff`,
  `ProjPasses` with `E`): off the range of `E` the swap is natural for every map. At an ordinary lift `E` is the
  aggregate probe of the code (`liftAggDetector`, `liftAggDetector_natural_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix
open scoped Kronecker

/-! ### The scalar line -/

section Ambient

variable (n : ℕ)

/-- **The letter of the scalar line**: the trivial bimodule over the complex numbers on `Fin n`. -/
abbrev scalarLetter : Unit → BimCat refFrobeniusC := fun _ => trivBim n

/-- The coordinates of a word in the letter of the scalar line are the coordinates of the matrices on words, with
`Fin 1` in place of `Unit` at the empty words. -/
def scalarIdx : (W : Word Unit) → Word.Index (fun _ : Unit => n) W ≃ BalObj.balIx (scalarLetter n) W
  | .empty => show Unit ≃ Fin refFrobeniusC.k from
      ⟨fun _ => ⟨0, Nat.one_pos⟩, fun _ => (), fun _ => rfl, fun x => Fin.ext (by
        have h := x.isLt
        change x.val < 1 at h
        change 0 = x.val
        omega)⟩
  | .letter _ => Equiv.refl _
  | .tensor X Y => (scalarIdx X).prodCongr (scalarIdx Y)

variable {n}

/-- **The flat reading of a map of the scalar line** in the coordinates of the matrices on words. -/
def sflat {X Y : BalObj (scalarLetter n)} (f : X ⟶ Y) :
    Matrix (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) X.word) ℂ :=
  (BalObj.bflat f).submatrix (scalarIdx n Y.word) (scalarIdx n X.word)

/-- The flat reading as a linear equivalence onto all matrices. -/
def sflatEquiv (X Y : BalObj (scalarLetter n)) :
    (X ⟶ Y) ≃ₗ[ℂ] Matrix (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) X.word) ℂ :=
  (BalObj.bflatEquivC X Y).trans (reindexLinearEquiv ℂ ℂ (scalarIdx n Y.word).symm (scalarIdx n X.word).symm)

/-- The flat matrix of maps between balanced objects over the scalar letter is injective. -/
theorem sflat_injective {X Y : BalObj (scalarLetter n)} : Function.Injective (sflat (X := X) (Y := Y)) :=
  (sflatEquiv X Y).injective

/-- The map of the scalar line with a given flat reading. -/
def ofSflat {X Y : BalObj (scalarLetter n)}
    (M : Matrix (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) X.word) ℂ) : X ⟶ Y :=
  (sflatEquiv X Y).symm M

/-- Building a map from a matrix and flattening it gives the matrix back. -/
theorem sflat_ofSflat {X Y : BalObj (scalarLetter n)}
    (M : Matrix (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) X.word) ℂ) :
    sflat (ofSflat M) = M :=
  (sflatEquiv X Y).apply_symm_apply M

/-- Flattening commutes with scalar multiplication. -/
theorem sflat_smul {X Y : BalObj (scalarLetter n)} (c : ℂ) (f : X ⟶ Y) : sflat (c • f) = c • sflat f :=
  map_smul (sflatEquiv X Y) c f

/-- The flat matrix of zero is zero. -/
theorem sflat_zero {X Y : BalObj (scalarLetter n)} : sflat (0 : X ⟶ Y) = 0 :=
  map_zero (sflatEquiv X Y)

/-- The flat matrix of an identity is the identity matrix. -/
theorem sflat_id (X : BalObj (scalarLetter n)) : sflat (𝟙 X) = 1 := by
  rw [sflat, BalObj.bflat_id, BalObj.bP_C, submatrix_one_equiv]

/-- The flat matrix of a composite is the product of the flat matrices in reverse order. -/
theorem sflat_comp {X Y Z : BalObj (scalarLetter n)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    sflat (f ≫ g) = sflat g * sflat f := by
  rw [sflat, BalObj.bflat_comp, submatrix_mul _ _ _ (scalarIdx n Y.word) _ (scalarIdx n Y.word).bijective]
  rfl

/-- The flat matrix of the adjoint is the conjugate transpose. -/
theorem sflat_adjoint {X Y : BalObj (scalarLetter n)} (f : X ⟶ Y) :
    sflat ((BalObj.monoidalDagger (scalarLetter n)).adjoint f) = (sflat f)ᴴ := by
  simp only [sflat, BalObj.bflat_adjoint, conjTranspose_submatrix]

/-- Reindexing a Kronecker product by product equivalences is the Kronecker product of the
    reindexed factors. -/
theorem submatrix_kronecker_prodCongr {a b c d a' b' c' d' : Type*} (M : Matrix a b ℂ) (N : Matrix c d ℂ)
    (e₁ : a' ≃ a) (e₂ : b' ≃ b) (e₃ : c' ≃ c) (e₄ : d' ≃ d) :
    (M ⊗ₖ N).submatrix (e₁.prodCongr e₃) (e₂.prodCongr e₄) = M.submatrix e₁ e₂ ⊗ₖ N.submatrix e₃ e₄ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rfl

/-- The flat matrix of a tensor of maps is the Kronecker product. -/
theorem sflat_tensor {X Y X' Y' : BalObj (scalarLetter n)} (f : X ⟶ Y) (g : X' ⟶ Y') :
    sflat (f ⊗ₘ g) = sflat f ⊗ₖ sflat g := by
  rw [sflat, BalObj.bflat_tensor_C]
  exact submatrix_kronecker_prodCongr _ _ _ _ _ _

/-- The flat matrix of `X ◁ f` is the identity Kronecker the flat matrix of `f`. -/
theorem sflat_whiskerLeft (X : BalObj (scalarLetter n)) {Y Y' : BalObj (scalarLetter n)} (f : Y ⟶ Y') :
    sflat (X ◁ f) = (1 : Matrix (Word.Index (fun _ : Unit => n) X.word) (Word.Index (fun _ : Unit => n) X.word) ℂ)
      ⊗ₖ sflat f := by
  rw [← MonoidalCategory.id_tensorHom, sflat_tensor, sflat_id]

/-- The flat matrix of `f ▷ Y` is the flat matrix of `f` Kronecker the identity. -/
theorem sflat_whiskerRight {X X' : BalObj (scalarLetter n)} (f : X ⟶ X') (Y : BalObj (scalarLetter n)) :
    sflat (f ▷ Y) = sflat f ⊗ₖ
      (1 : Matrix (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) Y.word) ℂ) := by
  rw [← MonoidalCategory.tensorHom_id, sflat_tensor, sflat_id]

/-- The flat matrix of an associator over the scalar letter is the matrix of the associativity
    equivalence. -/
theorem sflat_associator (X Y Z : BalObj (scalarLetter n)) :
    sflat (α_ X Y Z).hom = ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Unit => n) X.word)
      (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) Z.word)) := by
  rw [sflat, BalObj.bflat_associator_C]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [submatrix_apply, ofEquiv_apply, Equiv.prodAssoc_apply]
  change (if ((scalarIdx n X.word) a, (scalarIdx n Y.word) b, (scalarIdx n Z.word) c) =
      ((scalarIdx n X.word) a', (scalarIdx n Y.word) b', (scalarIdx n Z.word) c') then (1 : ℂ) else 0) =
    if (a, b, c) = (a', b', c') then 1 else 0
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]

/-- The flat matrix of an inverse associator over the scalar letter is the adjoint of the matrix of
    the associativity equivalence. -/
theorem sflat_associator_inv (X Y Z : BalObj (scalarLetter n)) :
    sflat (α_ X Y Z).inv = (ofEquiv (Equiv.prodAssoc (Word.Index (fun _ : Unit => n) X.word)
      (Word.Index (fun _ : Unit => n) Y.word) (Word.Index (fun _ : Unit => n) Z.word)))ᴴ := by
  rw [← (BalObj.monoidalDagger (scalarLetter n)).adjoint_associator, sflat_adjoint, sflat_associator]

/-- The flat matrix of a left unitor over the scalar letter is the matrix of the unit product
    equivalence. -/
theorem sflat_leftUnitor (X : BalObj (scalarLetter n)) :
    sflat (λ_ X).hom = ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Unit => n) X.word) Unit) := by
  rw [sflat, BalObj.bflat_leftUnitor_C]
  ext a ⟨u, b⟩
  simp only [ofEquiv_apply, Equiv.uniqueProd_apply]
  change (if (scalarIdx n X.word) a = (scalarIdx n X.word) b then (1 : ℂ) else 0) = if a = b then 1 else 0
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The flat matrix of a right unitor over the scalar letter is the matrix of the unit product
    equivalence. -/
theorem sflat_rightUnitor (X : BalObj (scalarLetter n)) :
    sflat (ρ_ X).hom = ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Unit => n) X.word) Unit) := by
  rw [sflat, BalObj.bflat_rightUnitor_C]
  ext a ⟨b, u⟩
  simp only [ofEquiv_apply, Equiv.prodUnique_apply]
  change (if (scalarIdx n X.word) a = (scalarIdx n X.word) b then (1 : ℂ) else 0) = if a = b then 1 else 0
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The flat matrix of the inverse left unitor is the adjoint of the permutation matrix of `Unit ×
    X ≃ X`. -/
theorem sflat_leftUnitor_inv (X : BalObj (scalarLetter n)) :
    sflat (λ_ X).inv = (ofEquiv (Equiv.uniqueProd (Word.Index (fun _ : Unit => n) X.word) Unit))ᴴ := by
  rw [← (BalObj.monoidalDagger (scalarLetter n)).adjoint_leftUnitor, sflat_adjoint, sflat_leftUnitor]

/-- The flat matrix of the inverse right unitor is the adjoint of the permutation matrix of `X ×
    Unit ≃ X`. -/
theorem sflat_rightUnitor_inv (X : BalObj (scalarLetter n)) :
    sflat (ρ_ X).inv = (ofEquiv (Equiv.prodUnique (Word.Index (fun _ : Unit => n) X.word) Unit))ᴴ := by
  rw [← (BalObj.monoidalDagger (scalarLetter n)).adjoint_rightUnitor, sflat_adjoint, sflat_rightUnitor]

end Ambient

/-! ### Passages split by a projection -/

section Split

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

/-- **The cable of two passages** of `α`, past `β` and then past `γ`, in coordinates. -/
def cableM (a : Matrix (β × α) (α × β) ℂ) (b : Matrix (γ × α) (α × γ) ℂ) : Matrix ((β × γ) × α) (α × (β × γ)) ℂ :=
  (ofEquiv (Equiv.prodAssoc β γ α))ᴴ *
    (((1 : Matrix β β ℂ) ⊗ₖ b) * ofEquiv (Equiv.prodAssoc β α γ) * (a ⊗ₖ (1 : Matrix γ γ ℂ))) *
    (ofEquiv (Equiv.prodAssoc α β γ))ᴴ

/-- The cable matrix is additive in its first argument. -/
theorem cableM_add_left (a a' : Matrix (β × α) (α × β) ℂ) (b : Matrix (γ × α) (α × γ) ℂ) :
    cableM (a + a') b = cableM a b + cableM a' b := by
  simp only [cableM, add_kronecker, Matrix.mul_add, Matrix.add_mul]

/-- The associator carries a projection on the second factor of the first pair to the first factor of the second
pair. -/
theorem ofEquiv_assoc_kron_one {Q : Matrix α α ℂ} :
    ofEquiv (Equiv.prodAssoc β α γ) * (((1 : Matrix β β ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix γ γ ℂ)) =
      ((1 : Matrix β β ℂ) ⊗ₖ (Q ⊗ₖ (1 : Matrix γ γ ℂ))) * ofEquiv (Equiv.prodAssoc β α γ) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨b, a, c⟩ ⟨⟨b', a'⟩, c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, id, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply]
  ring

/-- The inverse associator carries a projection on the first factor to the first factor of the product. -/
theorem kron_one_ofEquiv_assoc_adj {Q : Matrix α α ℂ} :
    ((Q ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ)) * (ofEquiv (Equiv.prodAssoc α β γ))ᴴ =
      (ofEquiv (Equiv.prodAssoc α β γ))ᴴ * (Q ⊗ₖ (1 : Matrix (β × γ) (β × γ) ℂ)) := by
  rw [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [submatrix_apply, kroneckerMap_apply, id, Equiv.prodAssoc_symm_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc]

/-- **The cable of a passage cut by an idempotent `Q`** on the passing object: when `a` commutes with `Q` and `B`
agrees with `b` on the range of `Q`, the cable of `a (Q ⊗ 1)` and `B` is the cable of `a` and `b` cut by `Q`. -/
theorem cableM_cut {Q : Matrix α α ℂ} {a : Matrix (β × α) (α × β) ℂ}
    (ha : a * (Q ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ Q) * a) {b B : Matrix (γ × α) (α × γ) ℂ}
    (hB : B * (Q ⊗ₖ (1 : Matrix γ γ ℂ)) = b * (Q ⊗ₖ (1 : Matrix γ γ ℂ))) :
    cableM (a * (Q ⊗ₖ (1 : Matrix β β ℂ))) B = cableM a b * (Q ⊗ₖ (1 : Matrix (β × γ) (β × γ) ℂ)) := by
  have e1 : ∀ (M : Matrix ((α × β) × γ) (α × (β × γ)) ℂ),
      ((a * (Q ⊗ₖ (1 : Matrix β β ℂ))) ⊗ₖ (1 : Matrix γ γ ℂ)) * M =
        (((1 : Matrix β β ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix γ γ ℂ)) * ((a ⊗ₖ (1 : Matrix γ γ ℂ)) * M) := by
    intro M
    rw [ha, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have l1 : ∀ (M : Matrix ((β × α) × γ) (α × (β × γ)) ℂ),
      ofEquiv (Equiv.prodAssoc β α γ) * ((((1 : Matrix β β ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix γ γ ℂ)) * M) =
        ((1 : Matrix β β ℂ) ⊗ₖ (Q ⊗ₖ (1 : Matrix γ γ ℂ))) * (ofEquiv (Equiv.prodAssoc β α γ) * M) := by
    intro M
    rw [← Matrix.mul_assoc, ofEquiv_assoc_kron_one, Matrix.mul_assoc]
  have e3 : ∀ (M : Matrix (β × (α × γ)) (α × (β × γ)) ℂ),
      ((1 : Matrix β β ℂ) ⊗ₖ B) * (((1 : Matrix β β ℂ) ⊗ₖ (Q ⊗ₖ (1 : Matrix γ γ ℂ))) * M) =
        ((1 : Matrix β β ℂ) ⊗ₖ b) * (((1 : Matrix β β ℂ) ⊗ₖ (Q ⊗ₖ (1 : Matrix γ γ ℂ))) * M) := by
    intro M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hB]
  have e5 : ∀ (M : Matrix ((α × β) × γ) (α × (β × γ)) ℂ),
      (((1 : Matrix β β ℂ) ⊗ₖ Q) ⊗ₖ (1 : Matrix γ γ ℂ)) * ((a ⊗ₖ (1 : Matrix γ γ ℂ)) * M) =
        (a ⊗ₖ (1 : Matrix γ γ ℂ)) * (((Q ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix γ γ ℂ)) * M) := by
    intro M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, ← ha]
  simp only [cableM, Matrix.mul_assoc]
  rw [e1, l1, e3, ← l1, e5, kron_one_ofEquiv_assoc_adj]

/-- **A passage split by a projection**: `c` on the range of `E`, `s` off it. -/
def splitM (E : Matrix α α ℂ) (c s : Matrix (β × α) (α × β) ℂ) : Matrix (β × α) (α × β) ℂ :=
  c * (E ⊗ₖ (1 : Matrix β β ℂ)) + s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ))

/-- `(1 - E) ⊗ 1 = 1 - E ⊗ 1`. -/
theorem sub_kron_one (E : Matrix α α ℂ) :
    (1 - E) ⊗ₖ (1 : Matrix β β ℂ) = 1 - E ⊗ₖ (1 : Matrix β β ℂ) := by
  rw [eq_sub_iff_add_eq, ← add_kronecker, sub_add_cancel, one_kronecker_one]

/-- `1 ⊗ (1 - E) = 1 - 1 ⊗ E`. -/
theorem one_kron_sub (E : Matrix α α ℂ) :
    (1 : Matrix β β ℂ) ⊗ₖ (1 - E) = 1 - (1 : Matrix β β ℂ) ⊗ₖ E := by
  rw [eq_sub_iff_add_eq, ← kronecker_add, sub_add_cancel, one_kronecker_one]

/-- The Kronecker product of an idempotent with an identity is idempotent. -/
theorem kron_one_idem {E : Matrix α α ℂ} (hE : E * E = E) :
    (E ⊗ₖ (1 : Matrix β β ℂ)) * (E ⊗ₖ (1 : Matrix β β ℂ)) = E ⊗ₖ (1 : Matrix β β ℂ) := by
  rw [← mul_kronecker_mul, hE, Matrix.one_mul]

/-- For an idempotent `E`, `((1 - E) ⊗ 1)(E ⊗ 1) = 0`. -/
theorem kron_one_orth {E : Matrix α α ℂ} (hE : E * E = E) :
    ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * (E ⊗ₖ (1 : Matrix β β ℂ)) = 0 := by
  rw [← mul_kronecker_mul, Matrix.sub_mul, hE, Matrix.one_mul, sub_self, zero_kronecker]

/-- For an idempotent `E`, `(E ⊗ 1)((1 - E) ⊗ 1) = 0`. -/
theorem kron_one_orth' {E : Matrix α α ℂ} (hE : E * E = E) :
    (E ⊗ₖ (1 : Matrix β β ℂ)) * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) = 0 := by
  rw [← mul_kronecker_mul, Matrix.mul_sub, hE, Matrix.mul_one, sub_self, zero_kronecker]

/-- For an idempotent `E`, `(1 - E) ⊗ 1` is idempotent. -/
theorem kron_one_idem' {E : Matrix α α ℂ} (hE : E * E = E) :
    ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) = (1 - E) ⊗ₖ (1 : Matrix β β ℂ) := by
  rw [← mul_kronecker_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hE, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, sub_self, sub_zero, Matrix.one_mul]

/-- A passage commuting with `E` commutes with `1 − E`. -/
theorem kronCut_comm_sub {E : Matrix α α ℂ} {a : Matrix (β × α) (α × β) ℂ}
    (ha : a * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * a) :
    a * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ (1 - E)) * a := by
  rw [sub_kron_one, one_kron_sub, Matrix.mul_sub, Matrix.sub_mul, ha, Matrix.mul_one, Matrix.one_mul]

/-- The split matrix agrees with `c` on the range of `E ⊗ 1`. -/
theorem splitM_mul_cut {E : Matrix α α ℂ} (hE : E * E = E) (c s : Matrix (β × α) (α × β) ℂ) :
    splitM E c s * (E ⊗ₖ (1 : Matrix β β ℂ)) = c * (E ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [splitM, Matrix.add_mul, Matrix.mul_assoc, kron_one_idem hE, Matrix.mul_assoc, kron_one_orth hE,
    Matrix.mul_zero, add_zero]

/-- The split matrix agrees with `s` on the range of `(1 - E) ⊗ 1`. -/
theorem splitM_mul_cut' {E : Matrix α α ℂ} (hE : E * E = E) (c s : Matrix (β × α) (α × β) ℂ) :
    splitM E c s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) = s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) := by
  rw [splitM, Matrix.add_mul, Matrix.mul_assoc, kron_one_orth' hE, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
    kron_one_idem' hE]

/-- **The cable of split passages is the split passage of the cables.** -/
theorem cableM_splitM {E : Matrix α α ℂ} (hE : E * E = E) {c s : Matrix (β × α) (α × β) ℂ}
    (hc : c * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * c)
    (hs : s * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * s) (c' s' : Matrix (γ × α) (α × γ) ℂ) :
    cableM (splitM E c s) (splitM E c' s') = splitM E (cableM c c') (cableM s s') := by
  rw [splitM, cableM_add_left, cableM_cut hc (splitM_mul_cut hE c' s'),
    cableM_cut (kronCut_comm_sub hs) (splitM_mul_cut' hE c' s')]
  rfl

/-- **A passage split by a self-adjoint projection commuting with two unitary passages is unitary.** -/
theorem splitM_unitary {E : Matrix α α ℂ} (hE : E * E = E) (hEs : Eᴴ = E) {c s : Matrix (β × α) (α × β) ℂ}
    (hcu : cᴴ * c = 1) (hcu' : c * cᴴ = 1) (hsu : sᴴ * s = 1) (hsu' : s * sᴴ = 1)
    (hc : c * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * c)
    (hs : s * (E ⊗ₖ (1 : Matrix β β ℂ)) = ((1 : Matrix β β ℂ) ⊗ₖ E) * s) :
    (splitM E c s)ᴴ * splitM E c s = 1 ∧ splitM E c s * (splitM E c s)ᴴ = 1 := by
  have hP : (E ⊗ₖ (1 : Matrix β β ℂ))ᴴ = E ⊗ₖ (1 : Matrix β β ℂ) := by
    rw [conjTranspose_kronecker, hEs, conjTranspose_one]
  have hQ : ((1 - E) ⊗ₖ (1 : Matrix β β ℂ))ᴴ = (1 - E) ⊗ₖ (1 : Matrix β β ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, hEs, conjTranspose_one]
  have hP' : ((1 : Matrix β β ℂ) ⊗ₖ E)ᴴ = (1 : Matrix β β ℂ) ⊗ₖ E := by
    rw [conjTranspose_kronecker, hEs, conjTranspose_one]
  have hQ' : ((1 : Matrix β β ℂ) ⊗ₖ (1 - E))ᴴ = (1 : Matrix β β ℂ) ⊗ₖ (1 - E) := by
    rw [conjTranspose_kronecker, conjTranspose_sub, conjTranspose_one, hEs, conjTranspose_one]
  have hc' := kronCut_comm_sub hc
  have hs' := kronCut_comm_sub hs
  -- The adjoints of the commutations.
  have ac : (E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ = cᴴ * ((1 : Matrix β β ℂ) ⊗ₖ E) := by
    have := congrArg conjTranspose hc
    rwa [conjTranspose_mul, conjTranspose_mul, hP, hP'] at this
  have as' : ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ = sᴴ * ((1 : Matrix β β ℂ) ⊗ₖ (1 - E)) := by
    have := congrArg conjTranspose hs'
    rwa [conjTranspose_mul, conjTranspose_mul, hQ, hQ'] at this
  have hadj : (splitM E c s)ᴴ = (E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ + ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ := by
    rw [splitM, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP, hQ]
  have hsum : E ⊗ₖ (1 : Matrix β β ℂ) + (1 - E) ⊗ₖ (1 : Matrix β β ℂ) = 1 := by
    rw [← add_kronecker, add_sub_cancel, one_kronecker_one]
  have hsum' : (1 : Matrix β β ℂ) ⊗ₖ E + (1 : Matrix β β ℂ) ⊗ₖ (1 - E) = 1 := by
    rw [← kronecker_add, add_sub_cancel, one_kronecker_one]
  constructor
  · rw [hadj, splitM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have t1 : (E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ * (c * (E ⊗ₖ (1 : Matrix β β ℂ))) = E ⊗ₖ (1 : Matrix β β ℂ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc cᴴ, hcu, Matrix.one_mul, kron_one_idem hE]
    have t2 : (E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ * (s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ))) = 0 := by
      rw [ac, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ E), ← hs, Matrix.mul_assoc s,
        kron_one_orth' hE, Matrix.mul_zero, Matrix.mul_zero]
    have t3 : ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ * (c * (E ⊗ₖ (1 : Matrix β β ℂ))) = 0 := by
      rw [as', Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix β β ℂ) ⊗ₖ (1 - E)), ← hc', Matrix.mul_assoc c,
        kron_one_orth hE, Matrix.mul_zero, Matrix.mul_zero]
    have t4 : ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ * (s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ))) =
        (1 - E) ⊗ₖ (1 : Matrix β β ℂ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc sᴴ, hsu, Matrix.one_mul, kron_one_idem' hE]
    rw [t1, t2, t3, t4, add_zero, zero_add, hsum]
  · rw [hadj, splitM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have t1 : c * (E ⊗ₖ (1 : Matrix β β ℂ)) * ((E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ) = (1 : Matrix β β ℂ) ⊗ₖ E := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ (1 : Matrix β β ℂ)), kron_one_idem hE, ← Matrix.mul_assoc,
        hc, Matrix.mul_assoc, hcu', Matrix.mul_one]
    have t2 : c * (E ⊗ₖ (1 : Matrix β β ℂ)) * (((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ (1 : Matrix β β ℂ)), kron_one_orth' hE, Matrix.zero_mul,
        Matrix.mul_zero]
    have t3 : s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * ((E ⊗ₖ (1 : Matrix β β ℂ)) * cᴴ) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)), kron_one_orth hE, Matrix.zero_mul,
        Matrix.mul_zero]
    have t4 : s * ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * (((1 - E) ⊗ₖ (1 : Matrix β β ℂ)) * sᴴ) =
        (1 : Matrix β β ℂ) ⊗ₖ (1 - E) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((1 - E) ⊗ₖ (1 : Matrix β β ℂ)), kron_one_idem' hE,
        ← Matrix.mul_assoc, hs', Matrix.mul_assoc, hsu', Matrix.mul_one]
    rw [t1, t2, t3, t4, add_zero, zero_add, hsum']

/-- Every matrix on the passing object commutes with the swap. -/
theorem ofEquiv_prodComm_comm (E : Matrix α α ℂ) :
    ofEquiv (Equiv.prodComm α β) * (E ⊗ₖ (1 : Matrix β β ℂ)) =
      ((1 : Matrix β β ℂ) ⊗ₖ E) * ofEquiv (Equiv.prodComm α β) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨b, a⟩ ⟨a', b'⟩
  simp only [submatrix_apply, kroneckerMap_apply, id, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact mul_comm _ _

/-- The swap past a word is natural. -/
theorem ofEquiv_prodComm_natural (g : Matrix γ β ℂ) :
    ofEquiv (Equiv.prodComm α γ) * ((1 : Matrix α α ℂ) ⊗ₖ g) =
      (g ⊗ₖ (1 : Matrix α α ℂ)) * ofEquiv (Equiv.prodComm α β) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨c, a⟩ ⟨a', b⟩
  simp only [submatrix_apply, kroneckerMap_apply, id, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact mul_comm _ _

end Split

/-! ### The aggregate passage of the pair -/

section Aggregate

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity

variable {n : ℕ} (D : TriangleData n) (PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)


/-- The crossing of the pair past a word, in the coordinates of the matrices on words. -/
def pairCrossW (W : Word Unit) : Matrix (Word.Index (fun _ : Unit => n) W × (Fin n × Fin n))
    ((Fin n × Fin n) × Word.Index (fun _ : Unit => n) W) ℂ :=
  crossing (codeAlphabet D PK) (codeCross D PK) pair W

/-- The swap of the pair past a word. -/
def pairSwapW (W : Word Unit) : Matrix (Word.Index (fun _ : Unit => n) W × (Fin n × Fin n))
    ((Fin n × Fin n) × Word.Index (fun _ : Unit => n) W) ℂ :=
  ofEquiv (Equiv.prodComm (Fin n × Fin n) (Word.Index (fun _ : Unit => n) W))

/-- **The aggregate passage of the pair past a word** (for Theorem 43.9): the code crossing on the range of
`E`, the swap off it. -/
def aggPassM (W : Word Unit) : Matrix (Word.Index (fun _ : Unit => n) W × (Fin n × Fin n))
    ((Fin n × Fin n) × Word.Index (fun _ : Unit => n) W) ℂ :=
  splitM E (pairCrossW D PK W) (pairSwapW W)

/-- The pair crossing on every word is an isometry. -/
theorem pairCrossW_isometry (W : Word Unit) : (pairCrossW D PK W)ᴴ * pairCrossW D PK W = 1 :=
  crossing_isometry (codeAlphabet D PK) (codeCross D PK) (fun _ _ => fourCycle_unitary D) pair W

/-- The pair crossing on every word is a coisometry. -/
theorem pairCrossW_coisometry (W : Word Unit) : pairCrossW D PK W * (pairCrossW D PK W)ᴴ = 1 :=
  crossing_coisometry (codeAlphabet D PK) (codeCross D PK) (fun _ _ => fourCycle_unitary D) pair W

/-- The pair swap on every word is an isometry. -/
theorem pairSwapW_isometry (W : Word Unit) : (pairSwapW (n := n) W)ᴴ * pairSwapW (n := n) W = 1 :=
  ofEquiv_adj_mul _

/-- The pair swap on every word is a coisometry. -/
theorem pairSwapW_coisometry (W : Word Unit) : pairSwapW (n := n) W * (pairSwapW (n := n) W)ᴴ = 1 :=
  mul_ofEquiv_adj _

/-- **`E` commutes with the crossing of the pair** when it is natural for it. -/
theorem pairCrossW_comm {W : Word Unit}
    (hE : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W) :
    pairCrossW D PK W * (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) W) (Word.Index (fun _ : Unit => n) W) ℂ)) =
      ((1 : Matrix (Word.Index (fun _ : Unit => n) W) (Word.Index (fun _ : Unit => n) W) ℂ) ⊗ₖ E) *
        pairCrossW D PK W :=
  (naturalLeft_iff (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W).mp hE

/-- Every matrix on the pair commutes with the swap. -/
theorem pairSwapW_comm (W : Word Unit) :
    pairSwapW W * (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) W) (Word.Index (fun _ : Unit => n) W) ℂ)) =
      ((1 : Matrix (Word.Index (fun _ : Unit => n) W) (Word.Index (fun _ : Unit => n) W) ℂ) ⊗ₖ E) * pairSwapW W :=
  ofEquiv_prodComm_comm E

/-- **The crossing of the pair past a product is the cable of its crossings.** -/
theorem pairCrossW_tensor (U W : Word Unit) :
    pairCrossW D PK (.tensor U W) = cableM (pairCrossW D PK U) (pairCrossW D PK W) :=
  crossing_tensor_right_eq (codeAlphabet D PK) (codeCross D PK) pair U W

/-- **The swap past a product is the cable of the swaps.** -/
theorem pairSwapW_tensor (U W : Word Unit) :
    pairSwapW (n := n) (.tensor U W) = cableM (pairSwapW U) (pairSwapW W) := by
  simp only [pairSwapW, cableM]
  rw [ofEquiv_adj, ofEquiv_adj, ← ofEquiv_refl, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_prod, ofEquiv_trans,
    ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  congr 1

/-- On the empty word the pair crossing is the pair swap. -/
theorem pairCrossW_empty : pairCrossW D PK .empty = pairSwapW (n := n) .empty := by
  ext ⟨u, p⟩ ⟨p', u'⟩
  have h1 : pairCrossW D PK .empty (u, p) (p', u') = if p = p' then 1 else 0 :=
    crossing_right_empty_apply (codeAlphabet D PK) (codeCross D PK) pair u p p' u'
  rw [h1, pairSwapW, ofEquiv_apply]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h : p = p'
  · simp [h]
  · simp [h]

/-- Over the empty word the aggregate passage is the swap. -/
theorem aggPassM_empty : aggPassM D PK E .empty = pairSwapW .empty := by
  rw [aggPassM, splitM, pairCrossW_empty, ← Matrix.mul_add, ← add_kronecker, add_sub_cancel, one_kronecker_one,
    Matrix.mul_one]

variable {D PK E}

/-- **The aggregate passage past a product is the cable of the aggregate passages.** -/
theorem aggPassM_tensor (hE : E * E = E)
    (hnat : ∀ W, NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W) (U W : Word Unit) :
    aggPassM D PK E (.tensor U W) = cableM (aggPassM D PK E U) (aggPassM D PK E W) := by
  rw [aggPassM, aggPassM, aggPassM, cableM_splitM hE (pairCrossW_comm D PK E (hnat U)) (pairSwapW_comm E U),
    pairCrossW_tensor, pairSwapW_tensor]

/-- **The aggregate passage is unitary.** -/
theorem aggPassM_unitary (hE : E * E = E) (hEs : Eᴴ = E)
    (hnat : ∀ W, NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W) (W : Word Unit) :
    (aggPassM D PK E W)ᴴ * aggPassM D PK E W = 1 ∧ aggPassM D PK E W * (aggPassM D PK E W)ᴴ = 1 :=
  splitM_unitary hE hEs (pairCrossW_isometry D PK W) (pairCrossW_coisometry D PK W) (pairSwapW_isometry W)
    (pairSwapW_coisometry W) (pairCrossW_comm D PK E (hnat W)) (pairSwapW_comm E W)

end Aggregate

/-! ### The aggregate detector -/

section Detector

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Odd.Fine

variable {n : ℕ}

/-- The flat reading of the cable of two passages is the cable of their flat readings. -/
theorem sflat_cablePass' {Z U W : BalObj (scalarLetter n)} (a : Z ⊗ U ⟶ U ⊗ Z) (b : Z ⊗ W ⟶ W ⊗ Z) :
    sflat (cablePass' a b) = cableM (sflat a) (sflat b) := by
  simp only [cablePass', sflat_comp, sflat_associator_inv, sflat_whiskerLeft, sflat_whiskerRight, sflat_associator,
    cableM, Matrix.mul_assoc]

variable (D : TriangleData n) (PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The pair as an object of the scalar line. -/
abbrev pairObj : BalObj (scalarLetter n) := ⟨pair⟩

/-- **The letter passage of the aggregate**: the aggregate passage past the letter. -/
def aggLetterPass (l : Unit) :
    pairObj (n := n) ⊗ letterObj (scalarLetter n) l ⟶ letterObj (scalarLetter n) l ⊗ pairObj (n := n) :=
  ofSflat (aggPassM D PK E (.letter l))

variable {D PK E} (hE : E * E = E) (hEs : Eᴴ = E)
  (hnat : ∀ W, NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) E W)

include hE hEs hnat in
/-- The adjoint of the passage of the aggregate through the letter, followed by the passage, is the
    identity. -/
theorem aggLetterPass_unitary (l : Unit) :
    (BalObj.monoidalDagger (scalarLetter n)).adjoint (aggLetterPass D PK E l) ≫ aggLetterPass D PK E l = 𝟙 _ := by
  apply sflat_injective
  rw [sflat_comp, sflat_adjoint, aggLetterPass, sflat_ofSflat, sflat_id]
  exact (aggPassM_unitary hE hEs hnat (.letter l)).2

include hE hEs hnat in
/-- The passage of the aggregate through the letter, followed by its adjoint, is the identity. -/
theorem aggLetterPass_unitary' (l : Unit) :
    aggLetterPass D PK E l ≫ (BalObj.monoidalDagger (scalarLetter n)).adjoint (aggLetterPass D PK E l) = 𝟙 _ := by
  apply sflat_injective
  rw [sflat_comp, sflat_adjoint, aggLetterPass, sflat_ofSflat, sflat_id]
  exact (aggPassM_unitary hE hEs hnat (.letter l)).1

/-- **The aggregate detector of the scalar line** (for Theorem 43.9): the pair `A A` with the passage past every
word cabled from the aggregate passage past the letter (`wordDetector`). -/
def aggDetector : DetectorPassage (BalObj.monoidalDagger (scalarLetter n)) :=
  wordDetector pairObj (aggLetterPass D PK E) (aggLetterPass_unitary hE hEs hnat)
    (aggLetterPass_unitary' hE hEs hnat)

/-- **The passage of the aggregate detector past a word** is the aggregate passage. -/
theorem sflat_aggDetector_pass : ∀ W : Word Unit,
    sflat ((aggDetector hE hEs hnat).pass ⟨W⟩) = aggPassM D PK E W
  | .empty => by
    show sflat ((ρ_ (pairObj (n := n))).hom ≫ (λ_ (pairObj (n := n))).inv) = _
    rw [sflat_comp, sflat_leftUnitor_inv, sflat_rightUnitor, aggPassM_empty, pairSwapW, ofEquiv_adj, ofEquiv_trans]
    congr 1
  | .letter l => sflat_ofSflat _
  | .tensor U W => by
    show sflat (cablePass' ((aggDetector hE hEs hnat).pass ⟨U⟩) ((aggDetector hE hEs hnat).pass ⟨W⟩)) = _
    rw [sflat_cablePass', sflat_aggDetector_pass U, sflat_aggDetector_pass W, aggPassM_tensor hE hnat]
    rfl

/-- **Naturality for the aggregate detector is passing the aggregate probe** (for Theorem 43.9): a map of the
scalar line between words is natural for the aggregate detector exactly when the cut crossing of the pair passes its
flat reading; off the range of `E` the swap is natural for every map. -/
theorem aggDetector_natural_iff {X Y : Word Unit} (f : (⟨X⟩ : BalObj (scalarLetter n)) ⟶ ⟨Y⟩) :
    (aggDetector hE hEs hnat).Natural f ↔ ProjPasses D PK E (sflat f) := by
  have hi : ((1 - E) ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) Y) (Word.Index (fun _ : Unit => n) Y) ℂ)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) *
        ((1 - E) ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) X) (Word.Index (fun _ : Unit => n) X) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have hs : pairSwapW (n := n) Y * ((1 - E) ⊗ₖ
        (1 : Matrix (Word.Index (fun _ : Unit => n) Y) (Word.Index (fun _ : Unit => n) Y) ℂ)) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
      (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * (pairSwapW (n := n) X * ((1 - E) ⊗ₖ
        (1 : Matrix (Word.Index (fun _ : Unit => n) X) (Word.Index (fun _ : Unit => n) X) ℂ))) := by
    rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, pairSwapW, pairSwapW, ofEquiv_prodComm_natural, Matrix.mul_assoc]
  have key : (aggDetector hE hEs hnat).Natural f ↔
      pairCrossW D PK Y *
          (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) Y) (Word.Index (fun _ : Unit => n) Y) ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
        (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * (pairCrossW D PK X *
          (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) X) (Word.Index (fun _ : Unit => n) X) ℂ))) := by
    have e1 : sflat ((aggDetector hE hEs hnat).obj ◁ f ≫ (aggDetector hE hEs hnat).pass ⟨Y⟩) =
        aggPassM D PK E Y * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) := by
      rw [sflat_comp, sflat_aggDetector_pass, sflat_whiskerLeft]
      rfl
    have e2 : sflat ((aggDetector hE hEs hnat).pass ⟨X⟩ ≫ f ▷ (aggDetector hE hEs hnat).obj) =
        (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * aggPassM D PK E X := by
      rw [sflat_comp, sflat_aggDetector_pass, sflat_whiskerRight]
      rfl
    have step1 : (aggDetector hE hEs hnat).Natural f ↔
        sflat ((aggDetector hE hEs hnat).obj ◁ f ≫ (aggDetector hE hEs hnat).pass ⟨Y⟩) =
          sflat ((aggDetector hE hEs hnat).pass ⟨X⟩ ≫ f ▷ (aggDetector hE hEs hnat).obj) :=
      ⟨fun h => congrArg sflat h, fun h => sflat_injective h⟩
    have step2 : (sflat ((aggDetector hE hEs hnat).obj ◁ f ≫ (aggDetector hE hEs hnat).pass ⟨Y⟩) =
          sflat ((aggDetector hE hEs hnat).pass ⟨X⟩ ≫ f ▷ (aggDetector hE hEs hnat).obj)) ↔
        aggPassM D PK E Y * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
          (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * aggPassM D PK E X := by
      rw [e1, e2]
      exact Iff.rfl
    have step3 : aggPassM D PK E Y * ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
          (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * aggPassM D PK E X ↔
        pairCrossW D PK Y *
            (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) Y) (Word.Index (fun _ : Unit => n) Y) ℂ)) *
            ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ sflat f) =
          (sflat f ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * (pairCrossW D PK X *
            (E ⊗ₖ (1 : Matrix (Word.Index (fun _ : Unit => n) X) (Word.Index (fun _ : Unit => n) X) ℂ))) := by
      rw [aggPassM, aggPassM, splitM, splitM, Matrix.add_mul, Matrix.mul_add, hs, add_left_inj]
    exact step1.trans (step2.trans step3)
  exact key.trans (projPasses_iff (D := D) (PK := PK) (E := E) (sflat f)).symm

end Detector

/-! ### At an ordinary lift -/

section Lift

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity SymPlGH.Assembly
  SymPlGH.FiniteType

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)

/-- **The aggregate detector of an ordinary lift** (for Theorem 43.9): the pair `A A` of the scalar
line of the classes, with
the code crossing on the range of the aggregate probe of the code of the lift (`pinch_orth`, `pinch_natE`) and the swap
off it. -/
def liftAggDetector : DetectorPassage (BalObj.monoidalDagger (scalarLetter L.order)) :=
  aggDetector (pinch_orth (liftAtoms L frt)).idempotent (pinch_orth (liftAtoms L frt)).hermitian
    (pinch_natE L hdiag scale frt)

/-- **Naturality for the aggregate detector of an ordinary lift is passing its aggregate probe.** -/
theorem liftAggDetector_natural_iff {X Y : Word Unit} (f : (⟨X⟩ : BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩) :
    (liftAggDetector L hdiag scale frt).Natural f ↔
      ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt)) (sflat f) :=
  aggDetector_natural_iff _ _ _ f

end Lift

end SymPlGH.Decision.Compile.Bal.OrdPal
