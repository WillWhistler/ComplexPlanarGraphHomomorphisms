module

public import SymPlGH.Evaluation.Odd.Chains.BalancedIso
public import SymPlGH.Evaluation.Odd.Chains.BimMonoidal

/-!
# Coherence of isomorphisms out of balanced products

See Section 43.

Isomorphisms out of balanced products given by balanced coisometries (`BimCat.homOfBalanced`) are coherent
with the structure maps of `BimCat` as soon as the coisometries are, on the Kronecker spaces:

* `assoc_homOfBalanced`: if `C T₂ (T₁ ⊗ 1) = T₄ (1 ⊗ T₃) σ` for the reassociation `σ`, then
  `(i₁ ▷ P) ≫ i₂ ≫ c = α ≫ (M ◁ i₃) ≫ i₄`. The balancing projections are absorbed by the balanced
  coisometries, the associator is `Q'^* σ Q` in the flat coordinates of the two bracketings, and
  `Q'^*` meets `(1 ⊗ T₃ E₃) E'` only through the balancing projection of `M` and `N ⊗ P`.
* `leftUnitor_homOfBalanced`, `rightUnitor_homOfBalanced`: if `T (φ ⊗ 1)` (resp. `C T (1 ⊗ φ)`) is the
  action map, the composite is the unitor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- Matrix identity: a balancing projection `Pi` with `T * Pi = T` and `Pi = E * Eᴴ` is absorbed,
    so `C * (T * E) * (Eᴴ * X * E') = C * T * X * E'`. -/
theorem absorb_balancing {a b c d e g : Type} [Fintype b] [Fintype c] [Fintype d] [Fintype e]
    (C : Matrix a b ℂ) (T : Matrix b c ℂ) (E : Matrix c d ℂ) (X : Matrix c e ℂ) (E' : Matrix e g ℂ)
    (Pi : Matrix c c ℂ) (hT : T * Pi = T) (hE : E * Eᴴ = Pi) :
    C * (T * E) * (Eᴴ * X * E') = C * T * X * E' := by
  calc C * (T * E) * (Eᴴ * X * E') = C * (T * (E * Eᴴ)) * X * E' := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hE, hT]

/-- The matrix of a right whiskering `f ▷ P` is the tensor matrix of `mat f` with the identity of
    `P`. -/
theorem mat_whiskerRight' {M N : BimCat F} (f : M ⟶ N) (P : BimCat F) :
    mat (f ▷ P) = tmat (mat f) (1 : Matrix P.bim.ι P.bim.ι ℂ) := rfl

/-- The matrix of a left whiskering `M ◁ g` is the tensor matrix of the identity of `M` with `mat
    g`. -/
theorem mat_whiskerLeft' (M : BimCat F) {N P : BimCat F} (g : N ⟶ P) :
    mat (M ◁ g) = tmat (1 : Matrix M.bim.ι M.bim.ι ℂ) (mat g) := rfl

open BimTree in
/-- **Coherence with the associator**: isomorphisms out of balanced products given by balanced
coisometries are coherent with the associator when the coisometries are, on the Kronecker spaces. -/
theorem assoc_homOfBalanced {M N P A B Z Z' : BimCat F}
    (T₁ : Matrix A.bim.ι (M.bim.ι × N.bim.ι) ℂ) (hb₁ hl₁ hr₁)
    (T₂ : Matrix Z.bim.ι (A.bim.ι × P.bim.ι) ℂ) (hb₂ hl₂ hr₂)
    (T₃ : Matrix B.bim.ι (N.bim.ι × P.bim.ι) ℂ) (hb₃ hl₃ hr₃)
    (T₄ : Matrix Z'.bim.ι (M.bim.ι × B.bim.ι) ℂ) (hb₄ hl₄ hr₄)
    (c : Z ⟶ Z')
    (H : mat c * T₂ * (T₁ ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) =
      T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ T₃) * ofEquiv (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι)) :
    (homOfBalanced M N A T₁ hb₁ hl₁ hr₁ ▷ P) ≫ homOfBalanced A P Z T₂ hb₂ hl₂ hr₂ ≫ c =
      (α_ M N P).hom ≫ (M ◁ homOfBalanced N P B T₃ hb₃ hl₃ hr₃) ≫ homOfBalanced M B Z' T₄ hb₄ hl₄ hr₄ := by
  apply BimHom.ext
  rw [show BimHom.mat ((homOfBalanced M N A T₁ hb₁ hl₁ hr₁ ▷ P) ≫ homOfBalanced A P Z T₂ hb₂ hl₂ hr₂ ≫ c) =
      mat c * mat (homOfBalanced A P Z T₂ hb₂ hl₂ hr₂) * mat (homOfBalanced M N A T₁ hb₁ hl₁ hr₁ ▷ P) from rfl,
    show BimHom.mat ((α_ M N P).hom ≫ (M ◁ homOfBalanced N P B T₃ hb₃ hl₃ hr₃) ≫
      homOfBalanced M B Z' T₄ hb₄ hl₄ hr₄) = mat (homOfBalanced M B Z' T₄ hb₄ hl₄ hr₄) *
        mat (M ◁ homOfBalanced N P B T₃ hb₃ hl₃ hr₃) * mat (associatorIso M N P).hom from rfl,
    mat_whiskerRight', mat_whiskerLeft', mat_associator, mat_homOfBalanced, mat_homOfBalanced,
    mat_homOfBalanced, mat_homOfBalanced]
  unfold tmat Shift.cmp
  have hT₂ : T₂ * A.bim.balancing P.bim F.toSeparability = T₂ := A.bim.mul_balancing_of_balanced P.bim _ T₂ hb₂
  have hT₃ : T₃ * N.bim.balancing P.bim F.toSeparability = T₃ := N.bim.mul_balancing_of_balanced P.bim _ T₃ hb₃
  have hT₄ : T₄ * M.bim.balancing B.bim F.toSeparability = T₄ := M.bim.mul_balancing_of_balanced B.bim _ T₄ hb₄
  have hc := RefBimodule.balancing_tensor_comm F.toSeparability (𝟙 M) (homOfBalanced N P B T₃ hb₃ hl₃ hr₃)
  let Pi₆ : Matrix (M.bim.ι × Fin (bc N P).d) (M.bim.ι × Fin (bc N P).d) ℂ :=
    M.bim.balancing (tensorObj N P).bim F.toSeparability
  have hc' : M.bim.balancing B.bim F.toSeparability * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) =
      ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * Pi₆ := hc
  let E₅ : Matrix (Fin (bc M N).d × P.bim.ι) (Fin (bc (tensorObj M N) P).d) ℂ := (bc (tensorObj M N) P).E
  let E₆ : Matrix (M.bim.ι × Fin (bc N P).d) (Fin (bc M (tensorObj N P)).d) ℂ := (bc M (tensorObj N P)).E
  have hE₆ : E₆ * E₆ᴴ = Pi₆ := (bc M (tensorObj N P)).range
  have key : mat c * (T₂ * (bc A P).E) * ((bc A P).Eᴴ * ((T₁ * (bc M N).E) ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) * E₅) =
      T₄ * (bc M B).E * ((bc M B).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆) *
        ((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) *
          (bc N P).E)) * E₆)ᴴ * ofEquiv (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι) *
          (((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) * (bc M N).E) ⊗ₖ
            (1 : Matrix P.bim.ι P.bim.ι ℂ)) * E₅)) := by
    rw [absorb_balancing (mat c) T₂ (bc A P).E _ _ _ hT₂ (bc A P).range]
    rw [one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.one_mul]
    -- the right side
    have hR : T₄ * (bc M B).E * ((bc M B).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆) *
        (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (bc N P).E) * E₆)ᴴ =
        T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ T₃) := by
      rw [show T₄ * (bc M B).E * ((bc M B).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆) =
          T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆ by
        calc T₄ * (bc M B).E * ((bc M B).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆)
            = T₄ * ((bc M B).E * (bc M B).Eᴴ) * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [(bc M B).range, hT₄]]
      rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      calc T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆ *
            (E₆ᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (bc N P).Eᴴ))
          = T₄ * (((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * (E₆ * E₆ᴴ)) *
            ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (bc N P).Eᴴ) := by simp only [Matrix.mul_assoc]
        _ = T₄ * (M.bim.balancing B.bim F.toSeparability * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E))) *
            ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (bc N P).Eᴴ) := by rw [hE₆, ← hc']
        _ = T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * ((bc N P).E * (bc N P).Eᴴ))) := by
            rw [← Matrix.mul_assoc T₄, hT₄, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
              Matrix.mul_assoc]
        _ = _ := by rw [(bc N P).range, hT₃]
    have hRR : T₄ * (bc M B).E * ((bc M B).Eᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (T₃ * (bc N P).E)) * E₆) *
        ((((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ (bc N P).E) * E₆)ᴴ * ofEquiv (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι) *
          (((bc M N).E ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) * E₅)) =
        T₄ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ T₃) * ofEquiv (Equiv.prodAssoc M.bim.ι N.bim.ι P.bim.ι) *
          ((bc M N).E ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) * E₅ := by
      rw [← hR]; simp only [Matrix.mul_assoc]
    rw [hRR, ← H]
    rw [show (T₁ * (bc M N).E) ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ) =
        (T₁ ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) * ((bc M N).E ⊗ₖ (1 : Matrix P.bim.ι P.bim.ι ℂ)) by
      rw [← mul_kronecker_mul, Matrix.one_mul]]
    simp only [Matrix.mul_assoc]
  exact key

/-- **Coherence with the left unitor**: an isomorphism out of `X ⊗ N` given by a balanced coisometry
`T`, preceded by `φ ▷ N` for `φ : 𝟙 ⟶ X`, is the left unitor when `T (φ ⊗ 1)` is the action map. -/
theorem leftUnitor_homOfBalanced {X N : BimCat F} (φ : unitObj F ⟶ X)
    (T : Matrix N.bim.ι (X.bim.ι × N.bim.ι) ℂ) (hb hl hr)
    (H : T * (mat φ ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = actL N) :
    (φ ▷ N) ≫ homOfBalanced X N N T hb hl hr = (λ_ N).hom := by
  apply BimHom.ext
  rw [show BimHom.mat ((φ ▷ N) ≫ homOfBalanced X N N T hb hl hr) =
      mat (homOfBalanced X N N T hb hl hr) * mat (φ ▷ N) from rfl, mat_whiskerRight', mat_homOfBalanced]
  change _ = actL N * (bc (unitObj F) N).E
  unfold tmat
  have hT : T * X.bim.balancing N.bim F.toSeparability = T := X.bim.mul_balancing_of_balanced N.bim _ T hb
  rw [← H]
  have key := absorb_balancing (1 : Matrix N.bim.ι N.bim.ι ℂ) T (bc X N).E
    (mat φ ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) (bc (unitObj F) N).E _ hT (bc X N).range
  simp only [Matrix.one_mul] at key
  exact key

/-- **Coherence with the right unitor.** -/
theorem rightUnitor_homOfBalanced {X N Z : BimCat F} (φ : unitObj F ⟶ X)
    (T : Matrix Z.bim.ι (N.bim.ι × X.bim.ι) ℂ) (hb hl hr) (c : Z ⟶ N)
    (H : mat c * T * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ mat φ) = actR N) :
    (N ◁ φ) ≫ homOfBalanced N X Z T hb hl hr ≫ c = (ρ_ N).hom := by
  apply BimHom.ext
  rw [show BimHom.mat ((N ◁ φ) ≫ homOfBalanced N X Z T hb hl hr ≫ c) =
      mat c * mat (homOfBalanced N X Z T hb hl hr) * mat (N ◁ φ) from rfl, mat_whiskerLeft', mat_homOfBalanced]
  change _ = actR N * (bc N (unitObj F)).E
  unfold tmat
  have hT : T * N.bim.balancing X.bim F.toSeparability = T := N.bim.mul_balancing_of_balanced X.bim _ T hb
  rw [← H]
  have key := absorb_balancing (mat c) T (bc N X).E
    ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ mat φ) (bc N (unitObj F)).E _ hT (bc N X).range
  exact key

end BimCat

end SymPlGH.Evaluation.Odd.Chains
