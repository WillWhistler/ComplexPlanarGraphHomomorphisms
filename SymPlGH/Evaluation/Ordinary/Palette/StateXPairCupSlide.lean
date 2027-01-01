module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXLeftAct
public import SymPlGH.Evaluation.Ordinary.Palette.StatePairCupNest

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole-pair cup slides the actions of the strand between an odd strand and its dual

Lemma 17.7 (`T` intertwines the passages for the oriented dual of `X`, by the genuine mate) and Theorem 17.23
(the pair of mutually dual fibre bases is identified by the standard pairing; two independently labelled copies
on a wire agree or their product vanishes, with mate labels used at bends; a pure cup has entry `[J(a) = rev
c]`). In the palette with field lines on states an odd letter keeps its whole pair, and the
pure bend of the whole pair is the nested cup `1 ↦ Σ (a, b) ⊗ (b, a)` (`statePairCup`). Its reading `c` (`pairCupR`) is
a duality between the dual odd letter and the odd letter: with the adjoint of the reversed cup (`pairCapR`) it
satisfies the two zigzag laws (`pairCupR_zigL`, `pairCupR_zigR`, `pairCupExact`).

The cup slides the actions of the strand from one leg to the other:
* the right action of a state `a` through the split on the second leg is the left action of `a` on the first
  (`pairCupR_splitActX`), for every state;
* in particular the read projection of the odd letter slides to that of its dual (`pairCupR_proj`);
* the left action of `a` on the second leg is the right action through the split on the first (`pairCupR_leftActX`)
  when the adjoints of the two actions of `a` are the actions of one state `a'`, as for matrix units (`a'` the
  transposed unit) and for states whose two involutions agree (`pairCupR_leftActX_of_star`).

The first slide is the reading of one identity of maps `A → X̄ ⊗ X` of the palette (`slide_route`), proved through the
expansions of the charts. The charts of an odd letter and of its dual are related by the reversal of the pair,
`J_{!o}(p, C) = conj J_o(rev p, C)` (`oddChartOf_mate`), so the cup carries a chart on one leg to the other chart on
the other leg against the class cup (`cupMate_left`, `cupMate_right`), and the snake laws of COPY give
`(J_{!o} ⊗ J_o) COPY` on both sides (`slide_host_left`, `slide_host_right`). In the second slide the state sits between
the two legs of the cup, so no map of the palette from `A` produces it. It follows from the first slide on the reversed
cup by taking adjoints, which gives the identity under the cap, and transposing through the zigzag laws
(`cup_eq_of_cap`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-! ## The cups of the whole pair -/

/-- **The pure bend of the whole pair between two odd letters**: the nested pair of structural cups of the realized
pairs, `1 ↦ Σ (a, b) ⊗ (b, a)`, a generator between the right-nested words. -/
def pairCupGenG (o₁ o₂ : Bool) :
    (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.odd o₁))) (.tensor (.letter (some (CompiledLetter.odd o₂))) .empty)) :=
  ⟨statePairCupMat P words o₂, statePairCupMat_mem P words o₂⟩

/-- The pair cup generator is the pair cup matrix. -/
theorem pairCupGenG_val (o₁ o₂ : Bool) : (pairCupGenG P words o₁ o₂).1 = statePairCupMat P words o₂ :=
  rfl

/-- **The pure bend of the whole pair between two odd letters** as a diagram into their tensor word. -/
def pairCupDiag (o₁ o₂ : Bool) :
    Diagram (statePalette P words).Gen .empty
      (.tensor (.letter (some (CompiledLetter.odd o₁))) (.letter (some (CompiledLetter.odd o₂)))) :=
  .comp (.gen (pairCupGenG P words o₁ o₂)) (.tensor (.id _) (.unitR _))

/-- The nested cup read through the right unitor of its second leg. -/
theorem pairCup_unit_host {n : ℕ} :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
        (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
        (nestedCupDual (n := n)).submatrix (pu (Fin n × Fin n) (Fin n × Fin n)) (Equiv.refl Unit) *
        (1 : Matrix Unit Unit ℂ)) = nestedCupDual (n := n) := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  ext ⟨p, r₁, r₂⟩ u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply, Prod.ext_iff,
    ite_and, Finset.sum_ite_eq]

/-- The state expansion of the pair cup diagram is the nested dual cup. -/
theorem stateExp_pairCupDiag (o₁ o₂ : Bool) :
    stateExp P words ((statePalette P words).read' (pairCupDiag P words o₁ o₂)) = nestedCupDual (n := L.order) := by
  simp only [pairCupDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id, stateExp_read'_unitR,
    stateExp_read'_gen, stateRange_tensor, stateRange_odd, stateRange_empty, pairCupGenG_val]
  have : NeZero L.period := ⟨L.period_pos.ne'⟩
  rw [statePairCupMat_eq P words o₂]
  exact pairCup_unit_host

/-! ## The slides in host coordinates -/

section Host

variable {n : ℕ}

/-- The class COPY followed by the unit vector is the pure class cup, used in the form of a product. -/
theorem cupMate_left (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) (hm : ∀ p C, J₁ p C = star (J₂ (p.2, p.1) C)) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂ᴴ) * nestedCupDual (n := n) =
      (J₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (classCopy (n := n) * unitMatrix (n := n)) := by
  ext ⟨p, C⟩ u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, nestedCupDual, classCopy, unitMatrix,
    Matrix.one_apply, conjTranspose_apply, hm, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The cup through mate embeddings. -/
theorem cupMate_right (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) (hm : ∀ p C, J₁ p C = star (J₂ (p.2, p.1) C)) :
    (J₁ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * nestedCupDual (n := n) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₂) * (classCopy (n := n) * unitMatrix (n := n)) := by
  ext ⟨C, r₁, r₂⟩ u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, nestedCupDual, classCopy, unitMatrix,
    Matrix.one_apply, conjTranspose_apply, hm, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The left zigzag identity in host coordinates. -/
theorem zigL_host :
    ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
            ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (nestedCupDual (n := n))ᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
        (nestedCupDual (n := n) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ =
      1 := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, ofEquiv_adj]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, nestedCupDual, Matrix.one_apply,
    conjTranspose_apply, ofEquiv_apply, Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp [h₁, h₂]

/-- The right zigzag identity in host coordinates. -/
theorem zigR_host :
    ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
            ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          ((nestedCupDual (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit) *
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      1 := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, ofEquiv_adj]
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, nestedCupDual, Matrix.one_apply,
    conjTranspose_apply, ofEquiv_apply, Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> simp [h₁, h₂, eq_comm]

/-- **The cup followed by the right action through the split on its second leg** is the compression of COPY by the
two charts, in host coordinates. -/
theorem slide_host_left (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) (hm : ∀ p C, J₁ p C = star (J₂ (p.2, p.1) C)) :
    ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
            ((J₂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * classCopy (n := n) * J₂ᴴ)ᴴ) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) *
            (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℂ))) *
        (nestedCupDual (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n) Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ =
      (J₁ ⊗ₖ J₂) * classCopy (n := n) := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one]
  rw [splitHost_adj]
  have k1 : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
      (J₂ * (classCopy (n := n))ᴴ * (J₂ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) =
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂) *
        (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (J₂ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  have a1 : ∀ {k : Type} (Y : Matrix (((Fin n × Fin n) × (Fin n × Fin n)) × Fin n) k ℂ),
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (J₂ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
          (ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n × Fin n) (Fin n)) * Y) =
        ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
          ((((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂ᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker]
  have a2 : ∀ {k : Type} (Y : Matrix (Unit × Fin n) k ℂ),
      (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂ᴴ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          ((nestedCupDual (n := n) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        ((J₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, cupMate_left J₁ J₂ hm]
  have a3 : ∀ {k : Type} (Y : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      ofEquiv (Equiv.prodAssoc (Fin n × Fin n) (Fin n) (Fin n)) *
          (((J₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Y) =
        (J₁ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker, Matrix.one_kronecker_one,
      Matrix.mul_assoc]
  have a4 : ∀ {k : Type} (Z : Matrix (Fin n × (Fin n × Fin n)) k ℂ),
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
          ((J₁ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * Z) =
        (J₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) * Z) := by
    intro k Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have a5 : ∀ {k : Type} (Z : Matrix (Fin n × Fin n) k ℂ),
      ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂) * ((J₁ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Z) =
        (J₁ ⊗ₖ J₂) * Z := by
    intro k Z
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hS : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n))ᴴ) *
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *
        (((classCopy (n := n) * unitMatrix (n := n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
          (ofEquiv (Equiv.uniqueProd (Fin n) Unit))ᴴ)) = classCopy (n := n) := by
    have h := classCopy_snakeL (n := n)
    simp only [Matrix.mul_assoc] at h
    exact h
  rw [k1]
  simp only [Matrix.mul_assoc]
  rw [a1, a2, a3, a4, a5, hS]

/-- **The cup followed by the left action on its first leg** is the compression of COPY by the two charts, in host
coordinates. -/
theorem slide_host_right (J₁ J₂ : Matrix (Fin n × Fin n) (Fin n) ℂ) (hm : ∀ p C, J₁ p C = star (J₂ (p.2, p.1) C)) :
    ((J₁ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₁)ᴴ) ⊗ₖ
            (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)) *
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) ⊗ₖ
              (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) *
      (ofEquiv (Equiv.prodUnique (Fin n) Unit) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      (J₁ ⊗ₖ J₂) * classCopy (n := n) := by
  simp only [Matrix.one_kronecker_one, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one]
  have k1 : (J₁ * (classCopy (n := n))ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₁ᴴ)) ⊗ₖ
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) =
      (J₁ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
        (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₁ᴴ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  have b1 : ∀ {k : Type} (Y : Matrix (Fin n × ((Fin n × Fin n) × (Fin n × Fin n))) k ℂ),
      (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₁ᴴ) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n × Fin n) (Fin n × Fin n)))ᴴ * Y) =
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J₁ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) * Y) := by
    intro k Y
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker (1 : Matrix (Fin n) (Fin n) ℂ) J₁
        (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one] at h
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have b2 : ∀ {k : Type} (Y : Matrix (Fin n × Unit) k ℂ),
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (J₁ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ nestedCupDual (n := n)) * Y) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₂)) *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) * Y) := by
    intro k Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, cupMate_right J₁ J₂ hm]
  have b3 : ∀ {k : Type} (Y : Matrix (Fin n × (Fin n × Fin n)) k ℂ),
      (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
          (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₂)) * Y) =
        ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂) *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ * Y) := by
    intro k Y
    have h := congrArg Matrix.conjTranspose
      (SymPlGH.Evaluation.Odd.TypedRealization.ofEquiv_assoc_kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
        (1 : Matrix (Fin n) (Fin n) ℂ) J₂ᴴ)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.one_kronecker_one] at h
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  have b4 : ∀ {k : Type} (Z : Matrix ((Fin n × Fin n) × Fin n) k ℂ),
      ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ J₂) * Z) =
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₂) *
          (((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * Z) := by
    intro k Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have b5 : ∀ {k : Type} (Z : Matrix (Fin n × Fin n) k ℂ),
      (J₁ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) * (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ J₂) * Z) =
        (J₁ ⊗ₖ J₂) * Z := by
    intro k Z
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hS : ((classCopy (n := n))ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (classCopy (n := n) * unitMatrix (n := n))) *
          (ofEquiv (Equiv.prodUnique (Fin n) Unit))ᴴ)) = classCopy (n := n) := by
    have h := classCopy_snake (n := n)
    simp only [Matrix.mul_assoc] at h
    exact h
  rw [k1]
  simp only [Matrix.mul_assoc]
  rw [b1, b2, b3, b4, b5, hS]

end Host

/-- **The charts of an odd letter and of its dual are mates through the reversal of the pair** (Lemma 17.7,
`j e_C = e_C ⊗ (S̄(C, ·) φ)` and its conjugate on the reversed word): `J_{o₁}(p, C) = conj J_{o₂}(rev p, C)`. -/
theorem oddChartOf_mate (o₁ o₂ : Bool) (ho : o₁ = !o₂) (p : Fin L.order × Fin L.order) (C : Fin L.order) :
    oddChartOf P o₁ p C = star (oddChartOf P o₂ (p.2, p.1) C) := by
  subst ho
  cases o₂
  · change oddIso P.tri P.φ₀ p C = star (oddDualIso P.tri P.φ₀ (p.2, p.1) C)
    simp only [oddIso, oddDualIso]
    split_ifs <;> simp [star_mul']
  · change oddDualIso P.tri P.φ₀ p C = star (oddIso P.tri P.φ₀ (p.2, p.1) C)
    simp only [oddIso, oddDualIso]
    split_ifs <;> simp [star_mul']

/-- **The cup followed by the right action of the strand on its second leg through the split**, `A → X₁ X₂`. -/
def slideSplitDiag (o₁ o₂ : Bool) :
    Diagram (statePalette P words).Gen αA
      (.tensor (.letter (some (CompiledLetter.odd o₁))) (.letter (some (CompiledLetter.odd o₂)))) :=
  .comp (.adjoint (.unitL αA)) (.comp (.tensor (pairCupDiag P words o₁ o₂) (.id αA))
    (.comp (.assoc _ _ αA) (.tensor (.id _) (.adjoint (splitDiagS P words o₂)))))

/-- **The cup followed by the left action of the strand on its first leg**, `A → X₁ X₂`. -/
def slideLeftDiag (o₁ o₂ : Bool) :
    Diagram (statePalette P words).Gen αA
      (.tensor (.letter (some (CompiledLetter.odd o₁))) (.letter (some (CompiledLetter.odd o₂)))) :=
  .comp (.adjoint (.unitR αA)) (.comp (.tensor (.id αA) (pairCupDiag P words o₁ o₂))
    (.comp (.adjoint (.assoc αA _ _)) (.tensor (leftActDiag P words o₁) (.id _))))

/-- For dual orientations, the split slide diagram and the left slide diagram have the same
    reading. -/
theorem slide_route (o₁ o₂ : Bool) (ho : o₁ = !o₂) :
    (statePalette P words).read' (slideSplitDiag P words o₁ o₂) =
      (statePalette P words).read' (slideLeftDiag P words o₁ o₂) := by
  apply stateExp_injective
  simp only [slideSplitDiag, slideLeftDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_unitL, stateExp_read'_unitR, stateExp_pairCupDiag,
    stateExp_splitDiagS, stateExp_leftActDiag, stateRange_even, stateRange_odd]
  exact (slide_host_left _ _ (oddChartOf_mate P o₁ o₂ ho)).trans
    (slide_host_right _ _ (oddChartOf_mate P o₁ o₂ ho)).symm

/-- **The zigzag of the cups on the first letter.** -/
def zigLDiag (o₁ o₂ : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o₁)))
      (.letter (some (CompiledLetter.odd o₁))) :=
  .comp (.adjoint (.unitL _)) (.comp (.tensor (pairCupDiag P words o₁ o₂) (.id _))
    (.comp (.assoc _ _ _) (.comp (.tensor (.id _) (.adjoint (pairCupDiag P words o₂ o₁))) (.unitR _))))

/-- **The zigzag of the cups on the second letter.** -/
def zigRDiag (o₁ o₂ : Bool) :
    Diagram (statePalette P words).Gen (.letter (some (CompiledLetter.odd o₂)))
      (.letter (some (CompiledLetter.odd o₂))) :=
  .comp (.adjoint (.unitR _)) (.comp (.tensor (.id _) (pairCupDiag P words o₁ o₂))
    (.comp (.adjoint (.assoc _ _ _)) (.comp (.tensor (.adjoint (pairCupDiag P words o₂ o₁)) (.id _)) (.unitL _))))

/-- The left zigzag diagram reads as the identity. -/
theorem zigL_route (o₁ o₂ : Bool) :
    (statePalette P words).read' (zigLDiag P words o₁ o₂) = (statePalette P words).read' (.id _) := by
  apply stateExp_injective
  simp only [zigLDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_unitL, stateExp_read'_unitR, stateExp_pairCupDiag,
    stateRange_odd]
  exact zigL_host

/-- The right zigzag diagram reads as the identity. -/
theorem zigR_route (o₁ o₂ : Bool) :
    (statePalette P words).read' (zigRDiag P words o₁ o₂) = (statePalette P words).read' (.id _) := by
  apply stateExp_injective
  simp only [zigRDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_id,
    stateExp_read'_adjoint, stateExp_read'_assoc, stateExp_read'_unitL, stateExp_read'_unitR, stateExp_pairCupDiag,
    stateRange_odd]
  exact zigR_host

/-! ## Cups and caps in a monoidal category -/

section Transpose

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **A cap identity of two endomorphisms gives the cup identity** (the transposition through a pair of dual
objects): if `c : 𝟙 ⟶ U ⊗ V` and `e : V ⊗ U ⟶ 𝟙` satisfy the two zigzag laws, and `f` on `V` and `g` on `U` agree
under the cap, `(f ▷ U) ≫ e = (V ◁ g) ≫ e`, then they agree on the cup, `c ≫ (U ◁ f) = c ≫ (g ▷ V)`. -/
theorem cup_eq_of_cap {U V : C} (c : 𝟙_ C ⟶ U ⊗ V) (e : V ⊗ U ⟶ 𝟙_ C)
    (hU : c ▷ U ≫ (α_ U V U).hom ≫ U ◁ e = (λ_ U).hom ≫ (ρ_ U).inv)
    (hV : V ◁ c ≫ (α_ V U V).inv ≫ e ▷ V = (ρ_ V).hom ≫ (λ_ V).inv)
    {f : V ⟶ V} {g : U ⟶ U} (h : f ▷ U ≫ e = V ◁ g ≫ e) : c ≫ U ◁ f = c ≫ g ▷ V := by
  have s1 : f = (ρ_ V).inv ≫ V ◁ (c ≫ g ▷ V) ≫ (α_ V U V).inv ≫ e ▷ V ≫ (λ_ V).hom := by
    calc f = f ⊗≫ (V ◁ c ≫ (α_ V U V).inv ≫ e ▷ V) ⊗≫ 𝟙 _ := by rw [hV]; monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ V ◁ c) ⊗≫ e ▷ V ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (V ◁ c ≫ f ▷ (U ⊗ V)) ⊗≫ e ▷ V ⊗≫ 𝟙 _ := by rw [whisker_exchange f c]
      _ = 𝟙 _ ⊗≫ V ◁ c ⊗≫ (f ▷ U ≫ e) ▷ V ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ V ◁ c ⊗≫ (V ◁ g ≫ e) ▷ V ⊗≫ 𝟙 _ := by rw [h]
      _ = _ := by monoidal
  calc c ≫ U ◁ f = c ≫ U ◁ ((ρ_ V).inv ≫ V ◁ (c ≫ g ▷ V) ≫ (α_ V U V).inv ≫ e ▷ V ≫ (λ_ V).hom) := by
        rw [← s1]
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (U ⊗ V) ◁ c) ⊗≫ U ◁ (V ◁ (g ▷ V)) ⊗≫ U ◁ (e ▷ V) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ c ▷ (U ⊗ V)) ⊗≫ U ◁ (V ◁ (g ▷ V)) ⊗≫ U ◁ (e ▷ V) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange c c]
    _ = 𝟙 _ ⊗≫ c ⊗≫ (c ▷ (U ⊗ V) ≫ (U ⊗ V) ◁ (g ▷ V)) ⊗≫ U ◁ (e ▷ V) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ (𝟙_ C ◁ (g ▷ V) ≫ c ▷ (U ⊗ V)) ⊗≫ U ◁ (e ▷ V) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange c (g ▷ V)]
    _ = 𝟙 _ ⊗≫ (c ≫ g ▷ V) ⊗≫ (c ▷ U ≫ (α_ U V U).hom ≫ U ◁ e) ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = c ≫ g ▷ V := by rw [hU]; monoidal

/-- A state entering the second leg of a cup on the right enters on the left of the cup. -/
theorem cup_whiskerLeft_state {U V A : C} (c : 𝟙_ C ⟶ U ⊗ V) (a : 𝟙_ C ⟶ A) (f : V ⊗ A ⟶ V) :
    c ≫ U ◁ ((ρ_ V).inv ≫ V ◁ a ≫ f) = a ≫ (λ_ A).inv ≫ c ▷ A ≫ (α_ U V A).hom ≫ U ◁ f := by
  calc c ≫ U ◁ ((ρ_ V).inv ≫ V ◁ a ≫ f) = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (U ⊗ V) ◁ a) ⊗≫ U ◁ f := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ a ≫ c ▷ A) ⊗≫ U ◁ f := by rw [whisker_exchange c a]
    _ = _ := by monoidal

/-- A state entering the first leg of a cup on the left enters on the right of the cup. -/
theorem cup_whiskerRight_state {U V A : C} (c : 𝟙_ C ⟶ U ⊗ V) (a : 𝟙_ C ⟶ A) (g : A ⊗ U ⟶ U) :
    c ≫ ((λ_ U).inv ≫ a ▷ U ≫ g) ▷ V = a ≫ (ρ_ A).inv ≫ A ◁ c ≫ (α_ A U V).inv ≫ g ▷ V := by
  calc c ≫ ((λ_ U).inv ≫ a ▷ U ≫ g) ▷ V = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ a ▷ (U ⊗ V)) ⊗≫ g ▷ V := by monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ A ◁ c) ⊗≫ g ▷ V := by rw [whisker_exchange a c]
    _ = _ := by monoidal

end Transpose

/-! ## The slides at a reading -/

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The pure bend of the whole pair between two odd letters at a reading**, `𝟙 → X₁ ⊗ X₂`. -/
def pairCupGenR (o₁ o₂ : Bool) :
    𝟙_ Q ⟶ R.w (.letter (some (CompiledLetter.odd o₁))) ⊗ R.w (.letter (some (CompiledLetter.odd o₂))) :=
  R.e₀.inv ≫ R.diag (fun g => stateGenH P words g) (pairCupDiag P words o₁ o₂) ≫ (R.e _ _).hom

/-- **The whole-pair cup of an odd letter at a reading** (Lemma 17.27, the cup of the reversed wire; Lemma 17.7):
the reading of the pure bend of the whole pair `statePairCup` with its comparisons, `𝟙 → X̄ ⊗ X`. -/
def pairCupR (o : Bool) :
    𝟙_ Q ⟶ R.w (.letter (some (CompiledLetter.odd (!o)))) ⊗ R.w (.letter (some (CompiledLetter.odd o))) :=
  R.e₀.inv ≫ R.G (statePairCup P words o) ≫
    (R.e (.letter (some (CompiledLetter.odd (!o)))) (.tensor (.letter (some (CompiledLetter.odd o))) .empty)).hom ≫
      (R.w _ ◁ ((R.e (.letter (some (CompiledLetter.odd o))) .empty).hom ≫ (R.w _ ◁ R.e₀.hom) ≫ (ρ_ _).hom))

/-- The pair cup of an odd strand is the pair cup generator for the orientations `!o` and `o`. -/
theorem pairCupR_eq (o : Bool) : pairCupR P words R o = pairCupGenR P words R (!o) o := by
  simp only [pairCupR, pairCupGenR, pairCupDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, id_tensorHom]
  rfl

/-- The reading of the split slide diagram is the pair cup whiskered by the strand followed by the
    split reader. -/
theorem diag_slideSplit (o₁ o₂ : Bool) :
    R.diag (fun g => stateGenH P words g) (slideSplitDiag P words o₁ o₂) ≫ (R.e _ _).hom =
      (λ_ _).inv ≫ (pairCupGenR P words R o₁ o₂ ▷ R.w αA) ≫ (α_ _ _ _).hom ≫
        (R.w _ ◁ ((R.e (.letter (some (CompiledLetter.odd o₂))) αA).inv ≫
          d.adjoint (R.diag (fun g => stateGenH P words g) (splitDiagS P words o₂)))) := by
  simp only [slideSplitDiag, pairCupGenR, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, R.e₀_unitary,
    d.adjoint_whiskerRight, d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, id_tensorHom, tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

/-- The reading of the left slide diagram is the strand whiskered by the pair cup followed by the
    left reader. -/
theorem diag_slideLeft (o₁ o₂ : Bool) :
    R.diag (fun g => stateGenH P words g) (slideLeftDiag P words o₁ o₂) ≫ (R.e _ _).hom =
      (ρ_ _).inv ≫ (R.w αA ◁ pairCupGenR P words R o₁ o₂) ≫ (α_ _ _ _).inv ≫
        (((R.e αA (.letter (some (CompiledLetter.odd o₁)))).inv ≫
          R.diag (fun g => stateGenH P words g) (leftActDiag P words o₁)) ▷ R.w _) := by
  simp only [slideLeftDiag, pairCupGenR, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, R.e₀_unitary,
    GeneratedReading.adjoint_e_inv, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, id_tensorHom,
    tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

/-- **The cup slides the right action through the split of its second leg to the left action on its
first** Lemma 17.7 and Theorem 17.23: for every state `a` and two odd letters dual to each other. -/
theorem pairCupGenR_splitActX (o₁ o₂ : Bool) (ho : o₁ = !o₂) (a : 𝟙_ Q ⟶ R.w αA) :
    pairCupGenR P words R o₁ o₂ ≫ (R.w _ ◁ splitActX P words R o₂ a) =
      pairCupGenR P words R o₁ o₂ ≫ (leftActX P words R o₁ a ▷ R.w _) := by
  have hd := diag_eq_of_read' P words R (slide_route P words o₁ o₂ ho)
  unfold splitActX leftActX
  rw [cup_whiskerLeft_state, cup_whiskerRight_state, ← diag_slideSplit, ← diag_slideLeft, hd]

/-- The reading of the left zigzag diagram. -/
theorem diag_zigL (o₁ o₂ : Bool) :
    R.diag (fun g => stateGenH P words g) (zigLDiag P words o₁ o₂) =
      (λ_ _).inv ≫ (pairCupGenR P words R o₁ o₂ ▷ R.w _) ≫ (α_ _ _ _).hom ≫
        (R.w _ ◁ d.adjoint (pairCupGenR P words R o₂ o₁)) ≫ (ρ_ _).hom := by
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  simp only [zigLDiag, pairCupGenR, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, R.e₀_unitary, h0,
    d.adjoint_whiskerRight, d.adjoint_leftUnitor, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom,
    tensorHom_id, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]

/-- The reading of the right zigzag diagram. -/
theorem diag_zigR (o₁ o₂ : Bool) :
    R.diag (fun g => stateGenH P words g) (zigRDiag P words o₁ o₂) =
      (ρ_ _).inv ≫ (R.w _ ◁ pairCupGenR P words R o₁ o₂) ≫ (α_ _ _ _).inv ≫
        (d.adjoint (pairCupGenR P words R o₂ o₁) ▷ R.w _) ≫ (λ_ _).hom := by
  have h0 : d.adjoint R.e₀.inv = R.e₀.hom := by rw [← R.e₀_unitary, d.adjoint_adjoint]
  simp only [zigRDiag, pairCupGenR, GeneratedReading.diag, d.adjoint_comp, R.e_unitary, R.e₀_unitary, h0,
    GeneratedReading.adjoint_e_inv, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, tensorHom_id, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]

/-- **The zigzag law of the whole-pair cups on the first letter**: the cup between `X₁` and `X₂` and the adjoint of
the cup between `X₂` and `X₁` are the coevaluation and the evaluation of a duality. -/
theorem pairCupGenR_zigL (o₁ o₂ : Bool) :
    (pairCupGenR P words R o₁ o₂ ▷ R.w _) ≫ (α_ _ _ _).hom ≫ (R.w _ ◁ d.adjoint (pairCupGenR P words R o₂ o₁)) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have h := (diag_zigL P words R o₁ o₂).symm.trans (diag_eq_of_read' P words R (zigL_route P words o₁ o₂))
  simp only [GeneratedReading.diag] at h
  rw [← cancel_epi (λ_ _).inv, ← cancel_mono (ρ_ _).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact h

/-- **The zigzag law of the whole-pair cups on the second letter.** -/
theorem pairCupGenR_zigR (o₁ o₂ : Bool) :
    (R.w _ ◁ pairCupGenR P words R o₁ o₂) ≫ (α_ _ _ _).inv ≫ (d.adjoint (pairCupGenR P words R o₂ o₁) ▷ R.w _) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have h := (diag_zigR P words R o₁ o₂).symm.trans (diag_eq_of_read' P words R (zigR_route P words o₁ o₂))
  simp only [GeneratedReading.diag] at h
  rw [← cancel_epi (ρ_ _).inv, ← cancel_mono (λ_ _).hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  exact h

/-- **The whole-pair cup slides the right action of a state on its second leg to the left action on its first**
(Lemma 17.27, the cup carries the units of one leg to the transposed units of the other; Lemma 17.7, the genuine
mate for the oriented dual): `c ≫ (X̄ ◁ R_a) = c ≫ (L_a ▷ X)`, with `R_a` the right action of `a` through the split
and `L_a` the left action of `a`, for every state `a`. -/
theorem pairCupR_splitActX (o : Bool) (a : 𝟙_ Q ⟶ R.w αA) :
    pairCupR P words R o ≫ (R.w _ ◁ splitActX P words R o a) =
      pairCupR P words R o ≫ (leftActX P words R (!o) a ▷ R.w _) := by
  rw [pairCupR_eq]
  exact pairCupGenR_splitActX P words R (!o) o rfl a

/-- **The whole-pair cup slides the left action of a state on its second leg to the right action through the
split on its first**, when the adjoints of the two actions of the state are the actions of one state `a'` (as for
matrix units, `a'` the transposed unit, and for self-adjoint block states): the adjoint of the slide of the right
action at `a'` on the reversed cup is the identity under the cap, and the zigzag laws of the two cups carry it to the
cup. -/
theorem pairCupR_leftActX (o : Bool) (a a' : 𝟙_ Q ⟶ R.w αA)
    (hL : d.adjoint (leftActX P words R o a) = leftActX P words R o a')
    (hS : d.adjoint (splitActX P words R (!o) a) = splitActX P words R (!o) a') :
    pairCupR P words R o ≫ (R.w _ ◁ leftActX P words R o a) =
      pairCupR P words R o ≫ (splitActX P words R (!o) a ▷ R.w _) := by
  rw [pairCupR_eq]
  have hL' : d.adjoint (leftActX P words R o a') = leftActX P words R o a := by
    rw [← hL, d.adjoint_adjoint]
  have hS' : d.adjoint (splitActX P words R (!o) a') = splitActX P words R (!o) a := by
    rw [← hS, d.adjoint_adjoint]
  have h1 := congrArg d.adjoint
    (pairCupGenR_splitActX P words R o (!o) (Bool.not_not o).symm a')
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, hL', hS'] at h1
  exact cup_eq_of_cap _ _ (pairCupGenR_zigL P words R (!o) o) (pairCupGenR_zigR P words R (!o) o) h1.symm

/-- **The adjoint of the reversed whole-pair cup**, `X ⊗ X̄ → 𝟙`, the cap paired with `pairCupR`. -/
def pairCapR (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⊗ R.w (.letter (some (CompiledLetter.odd (!o)))) ⟶ 𝟙_ Q :=
  d.adjoint (pairCupGenR P words R o (!o))

/-- **The zigzag law of the whole-pair cup on the dual letter.** -/
theorem pairCupR_zigL (o : Bool) :
    (pairCupR P words R o ▷ R.w _) ≫ (α_ _ _ _).hom ≫ (R.w _ ◁ pairCapR P words R o) = (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [pairCupR_eq]
  exact pairCupGenR_zigL P words R (!o) o

/-- **The zigzag law of the whole-pair cup on the odd letter.** -/
theorem pairCupR_zigR (o : Bool) :
    (R.w _ ◁ pairCupR P words R o) ≫ (α_ _ _ _).inv ≫ (pairCapR P words R o ▷ R.w _) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [pairCupR_eq]
  exact pairCupGenR_zigR P words R (!o) o

/-- **The whole-pair cup and its cap as an exact pairing** of the dual odd letter with the odd letter. -/
@[instance_reducible]
def pairCupExact (o : Bool) :
    ExactPairing (R.w (.letter (some (CompiledLetter.odd (!o))))) (R.w (.letter (some (CompiledLetter.odd o)))) where
  coevaluation' := pairCupR P words R o
  evaluation' := pairCapR P words R o
  coevaluation_evaluation' := pairCupR_zigR P words R o
  evaluation_coevaluation' := pairCupR_zigL P words R o

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
