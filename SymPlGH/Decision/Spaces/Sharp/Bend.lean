module

public import SymPlGH.Decision.Spaces.Sharp.Ideal
public import SymPlGH.Decision.Spaces.Words.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The spaces `H` are all maps for finitely many `b`

Lemma 43.6: for `i, j` one decomposes `R_i^∨ R_j`; by the two bends any `R_i U → R_j V` corresponds to
`U V^∨ → R_i^∨ R_j`, every nonzero simple component factors through the chosen `B` by a symmetric map, by
fullness on the symmetric words, and undoing the bends gives exactly the required factorization.

The symmetric maps are all maps between the readings of symmetric words
(`fullSpaces`). Given duals of the remainders (`R_i^∨` with an exact pairing,
including `R₀ = 1`) and of the symmetric words (`dw V`, a symmetric word with an
exact pairing with `V`), a map `f : R_i U → R_j V` bends to
`f₃ : U (dw V) → R_i^∨ R_j` (`tensorRightHomEquiv`, `tensorLeftHomEquiv`). For each
`i, j` finitely many factorizations `g_l : B_l → R_i^∨ R_j` through symmetric words
reproduce every such `f₃` (`exists_factorization`), and unbending gives
`f = ∑ (b_l 1_V)(1_i s_l)` with `b_l` the unbent `g_l` (`unbend_term`). Hence the
spaces of Lemma 43.2 are all maps (`exists_remainderMaps`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Unbending a bent term gives the term. -/
theorem unbend_term {Ri Rj U V V' B : C} [ExactPairing V' V] (y : U ⊗ V' ⟶ B) (b : Ri ⊗ B ⟶ Rj) :
    tensorRightHomEquiv (Ri ⊗ U) V' V Rj ((α_ Ri U V').hom ≫ Ri ◁ y ≫ b) =
      Ri ◁ ((ρ_ U).inv ≫ U ◁ η_ V' V ≫ (α_ U V' V).inv ≫ y ▷ V) ≫ (α_ Ri B V).inv ≫ b ▷ V := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
  monoidal

end Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C}

variable (D d) in
/-- **All maps between symmetric words** (Lemma 43.6). -/
def fullSpaces : SymmetricSpaces D d where
  S _ _ := ⊤
  id_mem _ := Submodule.mem_top
  comp_mem _ _ := Submodule.mem_top
  tensor_mem _ _ := Submodule.mem_top
  adjoint_mem _ := Submodule.mem_top
  assoc_mem _ _ _ := Submodule.mem_top
  leftUnitor_mem _ := Submodule.mem_top
  rightUnitor_mem _ := Submodule.mem_top

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- The right bending equivalence commutes with finite sums. -/
theorem tensorRightHomEquiv_sum {X Y Y' Z : C} [ExactPairing Y Y'] {ι : Type*} (s : Finset ι)
    (x : ι → (X ⊗ Y ⟶ Z)) :
    tensorRightHomEquiv X Y Y' Z (∑ l ∈ s, x l) = ∑ l ∈ s, tensorRightHomEquiv X Y Y' Z (x l) := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, sum_whiskerRight, Preadditive.comp_sum]

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- The inverse left bending equivalence commutes with finite sums. -/
theorem tensorLeftHomEquiv_symm_sum {X Y Y' Z : C} [ExactPairing Y Y'] {ι : Type*} (s : Finset ι)
    (x : ι → (X ⟶ Y ⊗ Z)) :
    (tensorLeftHomEquiv X Y Y' Z).symm (∑ l ∈ s, x l) =
      ∑ l ∈ s, (tensorLeftHomEquiv X Y Y' Z).symm (x l) := by
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, whiskerLeft_sum, Preadditive.sum_comp]

/-- **Finitely many `b` make the spaces all maps** (Lemma 43.6). -/
theorem exists_remainderMaps (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (dR : Option κ → C)
    (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Λ → Word Λ)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) :
    ∃ bs : RemainderMaps κ Λ R D, (∀ i j, Finite (bs.idx i j)) ∧
      ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤ := by
  have fac := fun (i j : Option κ) =>
    haveI := fin (dR i ⊗ rem R j) (dR i ⊗ rem R j)
    exists_factorization rows (dR i ⊗ rem R j) (real D)
  choose N k h g hfac using fac
  let bs : RemainderMaps κ Λ R D :=
    { idx := fun i j => Fin (N i j)
      word := fun {i j} l => k i j l
      map := fun {i j} l =>
        letI := pairR i
        (tensorLeftHomEquiv (real D (k i j l)) (dR i) (rem R i) (rem R j)).symm (g i j l) }
  refine ⟨bs, fun i j => inferInstanceAs (Finite (Fin (N i j))), fun i U j V => ?_⟩
  refine eq_top_iff.mpr fun f _ => ?_
  let _ := pairR i
  let _ := pairW V
  set f₁ := (tensorRightHomEquiv (rem R i ⊗ real D U) (real D (dw V)) (real D V) (rem R j)).symm f
  set f₂ : rem R i ⊗ real D (.tensor U (dw V)) ⟶ rem R j := (α_ _ _ _).inv ≫ f₁
  set f₃ := tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i) (rem R j) f₂
  have e1 : f = tensorRightHomEquiv _ _ _ _ f₁ := (Equiv.apply_symm_apply _ f).symm
  have e2 : f₁ = (α_ _ _ _).hom ≫ f₂ := by simp [f₂]
  have e3 : f₂ = ∑ l, rem R i ◁ (f₃ ≫ h i j l) ≫ bs.map l := by
    have e3a : f₂ = (tensorLeftHomEquiv (real D (.tensor U (dw V))) (dR i) (rem R i)
        (rem R j)).symm (∑ l, (f₃ ≫ h i j l) ≫ g i j l) := by
      rw [← hfac i j _ f₃]; exact (Equiv.symm_apply_apply _ _).symm
    rw [e3a, tensorLeftHomEquiv_symm_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [tensorLeftHomEquiv_symm_naturality]
  rw [e1, e2, e3, Preadditive.comp_sum, tensorRightHomEquiv_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [unbend_term]
  exact term_mem (𝒮 := fullSpaces D d) (bs := bs) l Submodule.mem_top

end SymPlGH.Decision.Spaces.Sharp
