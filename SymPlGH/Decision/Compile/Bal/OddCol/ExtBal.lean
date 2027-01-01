module

public import SymPlGH.Decision.Compile.Bal.SkelExt
public import SymPlGH.Decision.Compile.Bal.BalModel
public import SymPlGH.Decision.Compile.Bal.Graded.ColShape

/-!
# The letters of the shape and the outer letters in one balanced word category

Section 43 (a bimodule is taken; the opened letters, the maps `B` and the
opened coordinate cups and caps are sent to the word test), Section 44 and Theorem 44.2. At a
realization of the letters of a shape (the
letters and the remainders of the pair setup of a corner), further bimodules over the same reference (the outer
letters of a grading part: the carriers `W`, `Wᵛ` of the column form, the grading letters and the objects of the
rules, of the input letters and of the bridges) are read in one balanced word category with the letters of the
shape (`extBal`): the letters of the shape at their codes, the outer letters at the codes after them.

* `extA`, `extDims`, `extBal`: the letters, their sizes and the balanced data;
* `extBal_dimU`, `extBal_fL`, `extBal_fR`: at a code of the shape the size and the flat actions of the reference
  are those of the realization of the shape (`bimBal`); `extBal_dimU_outer`: at an outer code the size is that of
  the outer letter.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open SymPlGH.Decision.Compile.Bal

universe u v

/-! ### Single letters of balanced data -/

section Letter

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The flat matrix of a matrix of a bimodule in a numbering of its coordinates. -/
def flatOn (M : BimCat F) {n : ℕ} (h : Fintype.card M.bim.ι = n) (X : Matrix M.bim.ι M.bim.ι ℂ) : FM :=
  matE (Fintype.equivFinOfCardEq h) (Fintype.equivFinOfCardEq h) X

/-- The flat reading of a matrix is congruent along equalities of bimodules and sizes. -/
theorem flatOn_congr {M₁ M₂ : BimCat F} (e : M₂ = M₁) {n₁ n₂ : ℕ} (hn : n₂ = n₁)
    (h₁ : Fintype.card M₁.bim.ι = n₁) (h₂ : Fintype.card M₂.bim.ι = n₂)
    (X₁ : Matrix M₁.bim.ι M₁.bim.ι ℂ) (X₂ : Matrix M₂.bim.ι M₂.bim.ι ℂ) (hX : HEq X₂ X₁) :
    flatOn M₂ h₂ X₂ = flatOn M₁ h₁ X₁ := by
  subst e hn
  cases hX
  rfl

/-- The numbering of a letter of balanced data, with the size of the letter. -/
theorem matE_bnum_letter {A : ℕ → BimCat F} {dims : List ℕ} (hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0)
    (g : ℕ) (X : Matrix (A g).bim.ι (A g).bim.ι ℂ) :
    matE ((balData A dims hc).bnum (.letter g)) ((balData A dims hc).bnum (.letter g)) X = flatOn (A g) (hc g) X :=
  (matE_congr_left ((balData A dims hc).bnum (.letter g)) (Fintype.equivFinOfCardEq (hc g)) _ X
    (fun _ => rfl)).trans (matE_congr_right _ _ (Fintype.equivFinOfCardEq (hc g)) X (fun _ => rfl))

/-- The left actions of equal bimodules agree. -/
theorem heq_bim_left {M₁ M₂ : BimCat F} (e : M₂ = M₁) (b : K) : HEq (M₂.bim.left b) (M₁.bim.left b) := by
  subst e
  rfl

/-- The right actions of equal bimodules agree. -/
theorem heq_bim_right {M₁ M₂ : BimCat F} (e : M₂ = M₁) (b : Kᵐᵒᵖ) : HEq (M₂.bim.right b) (M₁.bim.right b) := by
  subst e
  rfl

/-- The flat left action on a single letter of balanced data. -/
theorem flatL_letter {A : ℕ → BimCat F} {dims : List ℕ} (hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0)
    (g i : ℕ) : (balData A dims hc).flatL (.letter g) i =
      if h : i < F.k then flatOn (A g) (hc g) ((A g).bim.left (F.b ⟨i, h⟩)) else 0 := by
  by_cases h : i < F.k
  · simp only [BalData.flatL, balData, h, ↓reduceDIte]
    exact matE_bnum_letter hc g _
  · simp only [BalData.flatL, balData, h, ↓reduceDIte]

/-- The flat right action on a single letter of balanced data. -/
theorem flatR_letter {A : ℕ → BimCat F} {dims : List ℕ} (hc : ∀ g, Fintype.card (A g).bim.ι = dims.getD g 0)
    (g i : ℕ) : (balData A dims hc).flatR (.letter g) i =
      if h : i < F.k then flatOn (A g) (hc g) ((A g).bim.right (MulOpposite.op (F.b ⟨i, h⟩))) else 0 := by
  by_cases h : i < F.k
  · simp only [BalData.flatR, balData, h, ↓reduceDIte]
    exact matE_bnum_letter hc g _
  · simp only [BalData.flatR, balData, h, ↓reduceDIte]

/-- **The flat action on a single letter depends only on the letter**: two families of letters that agree at a
letter give the same flat left action on it. -/
theorem flatL_letter_congr {A₁ A₂ : ℕ → BimCat F} {dims₁ dims₂ : List ℕ}
    (hc₁ : ∀ g, Fintype.card (A₁ g).bim.ι = dims₁.getD g 0) (hc₂ : ∀ g, Fintype.card (A₂ g).bim.ι = dims₂.getD g 0)
    {g : ℕ} (hA : A₂ g = A₁ g) (i : ℕ) :
    (balData A₂ dims₂ hc₂).flatL (.letter g) i = (balData A₁ dims₁ hc₁).flatL (.letter g) i := by
  have hd : dims₂.getD g 0 = dims₁.getD g 0 := by rw [← hc₁ g, ← hc₂ g, hA]
  rw [flatL_letter, flatL_letter]
  by_cases h : i < F.k
  · simp only [h, ↓reduceDIte]
    exact flatOn_congr hA hd (hc₁ g) (hc₂ g) _ _ (heq_bim_left hA (F.b ⟨i, h⟩))
  · simp only [h, ↓reduceDIte]

/-- The flat right action on a single letter depends only on the letter. -/
theorem flatR_letter_congr {A₁ A₂ : ℕ → BimCat F} {dims₁ dims₂ : List ℕ}
    (hc₁ : ∀ g, Fintype.card (A₁ g).bim.ι = dims₁.getD g 0) (hc₂ : ∀ g, Fintype.card (A₂ g).bim.ι = dims₂.getD g 0)
    {g : ℕ} (hA : A₂ g = A₁ g) (i : ℕ) :
    (balData A₂ dims₂ hc₂).flatR (.letter g) i = (balData A₁ dims₁ hc₁).flatR (.letter g) i := by
  have hd : dims₂.getD g 0 = dims₁.getD g 0 := by rw [← hc₁ g, ← hc₂ g, hA]
  rw [flatR_letter, flatR_letter]
  by_cases h : i < F.k
  · simp only [h, ↓reduceDIte]
    exact flatOn_congr hA hd (hc₁ g) (hc₂ g) _ _ (heq_bim_right hA (MulOpposite.op (F.b ⟨i, h⟩)))
  · simp only [h, ↓reduceDIte]

end Letter

/-! ### The letters of a realized shape with outer letters -/

section Ext

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) (hz : 𝟙 z = 0) (O : List (BimCat F))

/-- **The letters with outer letters**: the realized letters of the shape at their codes, then the outer letters. -/
def extA (g : ℕ) : BimCat F :=
  if g < (bimDims G R D z).length then bimA G R D z g
  else O.getD (g - (bimDims G R D z).length) (bimA G R D z g)

/-- The sizes of the letters with outer letters. -/
def extDims : List ℕ := bimDims G R D z ++ O.map fun M => Fintype.card M.bim.ι

variable {G R D z} in
include hz in
/-- The `g`-th bimodule of the extended data has the `g`-th listed dimension. -/
theorem ext_hcard (g : ℕ) : Fintype.card (extA G R D z O g).bim.ι = (extDims G R D z O).getD g 0 := by
  unfold extA extDims
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
    exact bim_hcard G hz g
  · rw [List.getD_append_right _ _ _ _ (not_lt.1 h)]
    by_cases h' : g - (bimDims G R D z).length < O.length
    · rw [List.getD_eq_getElem _ _ h', List.getD_eq_getElem _ _ (by simpa using h'), List.getElem_map]
    · rw [List.getD_eq_default _ _ (not_lt.1 h'), List.getD_eq_default _ _ (by simpa using h'),
        bim_hcard G hz g, List.getD_eq_default _ _ (not_lt.1 h)]

/-- **The balanced data of the letters of the shape and the outer letters.** -/
abbrev extBal : BalData := balData (extA G R D z O) (extDims G R D z O) (ext_hcard hz O)

variable {G R D z}

/-- Below the corner letters, the extended data has the bimodules of the corner. -/
theorem extA_lt {g : ℕ} (hg : g < (bimDims G R D z).length) : extA G R D z O g = bimA G R D z g := by
  simp only [extA, hg, ↓reduceIte]

/-- The extended data at position `|bimDims| + m` is the `m`-th outer bimodule. -/
theorem extA_outer {m : ℕ} (hm : m < O.length) : extA G R D z O ((bimDims G R D z).length + m) = O[m] := by
  simp only [extA, show ¬ (bimDims G R D z).length + m < (bimDims G R D z).length by omega, ↓reduceIte,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hm]

/-- At a code of the shape the size is that of the realization of the shape. -/
theorem extBal_dimU {c : ℕ} (hc : c ≤ (bimDims G R D z).length) :
    (extBal G R D z hz O).dimU c = (bimBal G R D hz).dimU c := by
  rcases c with _ | g
  · rfl
  · show (extDims G R D z O).getD g 0 = (bimDims G R D z).getD g 0
    rw [extDims, List.getD_append _ _ _ _ (by omega)]

/-- At a code of the shape the flat left actions are those of the realization of the shape. -/
theorem extBal_fL {c : ℕ} (hc : c ≤ (bimDims G R D z).length) (i : ℕ) :
    (extBal G R D z hz O).fL [c] i = (bimBal G R D hz).fL [c] i := by
  rcases c with _ | g
  · rfl
  · exact flatL_letter_congr (bim_hcard G hz) (ext_hcard hz O) (extA_lt O (by omega)) i

/-- At a code of the shape the flat right actions are those of the realization of the shape. -/
theorem extBal_fR {c : ℕ} (hc : c ≤ (bimDims G R D z).length) (i : ℕ) :
    (extBal G R D z hz O).fR [c] i = (bimBal G R D hz).fR [c] i := by
  rcases c with _ | g
  · rfl
  · exact flatR_letter_congr (bim_hcard G hz) (ext_hcard hz O) (extA_lt O (by omega)) i

end Ext

end SymPlGH.Decision.Compile.Bal.OddCol
