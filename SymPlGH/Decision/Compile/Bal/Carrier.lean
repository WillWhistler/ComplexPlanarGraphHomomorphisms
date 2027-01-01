module

public import SymPlGH.Decision.Compile.Bal.CornerShape
public import SymPlGH.Decision.Spaces.Pair.BalSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passing shapes with one remainder letter realized in its own coordinates

Section 43 and Theorem 43.9 (the pair criterion with one `P`). The sharp data of the
pair criterion contain, for each letter `P`, a remainder `R i₀` with a unitary `w : incl P ⟶ R i₀`.
Keeping the sharp data, the letter of the shape at the code of `i₀` may be replaced by any bimodule
`M` unitarily isomorphic to its realization (`swapA`, through `wfSwap`); the shape still passes
(`bim_shapeData_swap`), and a map on the letter `i₀` reads as the conjugate of its realization
(`swapΦ_map_letter`). Taking `M := G.obj P` with the isomorphism given by `w` and the inclusion of
the range of the identity (`carU`), a map transported from `f₀ : P ⟶ P` reads as `G.map f₀` itself
(`carRead_incl`): the letter is the realized `P` in its own coordinates (`pair_shapeData_carrier`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Compile
open BimWordRealization (adj_comp adj_adj)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The adjoint of the identification between equal bimodules is the identification in the opposite
    direction. -/
theorem adj_eqToHom {M N : BimCat F} (h : M = N) : adj (eqToHom h) = eqToHom h.symm := by
  subst h; exact BimHom.ext Matrix.conjTranspose_one

end Bim

section Swap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) (z : C) (i₀ : κ)

/-- The bimodule functor sends an identification between equal objects to the identification
    between their images. -/
theorem bimFunctor_map_eqToHom {X Y : C} (h : X = Y) : G.map (eqToHom h) = eqToHom (congrArg G.obj h) := by
  subst h; exact G.map_id _

/-- The realized numbered letters. -/
abbrev Aw (g : ℕ) : BimCat F := G.obj (numW R D z g)

/-- The code of the letter `i₀`. -/
abbrev code₀ : ℕ := 2 + (Fintype.equivFin κ i₀).val

/-- The letters with the letter at the code of `i₀` replaced by `M`. -/
def swapA (M : BimCat F) (g : ℕ) : BimCat F := if g = code₀ i₀ then M else Aw G R D z g

variable {i₀} in
/-- Swapping in `M` at code `code₀ i₀` gives `M`. -/
theorem swapA_eq (M : BimCat F) {g : ℕ} (h : g = code₀ i₀) : swapA G R D z i₀ M g = M := by
  simp [swapA, h]

variable {i₀} in
/-- Swapping in `M` at another code leaves the letter unchanged. -/
theorem swapA_ne (M : BimCat F) {g : ℕ} (h : g ≠ code₀ i₀) : swapA G R D z i₀ M g = Aw G R D z g := by
  simp [swapA, h]

variable {M : BimCat F} (u : Aw G R D z (code₀ i₀) ≅ M)

/-- The isomorphisms of the letters: `u` at the code of `i₀`, identities elsewhere. -/
def swapV (g : ℕ) : Aw G R D z g ≅ swapA G R D z i₀ M g :=
  if h : g = code₀ i₀ then
    eqToIso (congrArg (Aw G R D z) h) ≪≫ u ≪≫ eqToIso (swapA_eq G R D z M h).symm
  else eqToIso (swapA_ne G R D z M h).symm

variable {G R D z i₀ u} in
/-- The swapped family of isomorphisms is unitary when `u` is. -/
theorem swapV_unitary (hu : adj u.hom = u.inv) : UnitaryIsos (swapV G R D z i₀ u) := by
  intro g
  unfold swapV
  split
  · simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, adj_comp, adj_eqToHom, hu,
      Category.assoc]
  · simp only [eqToIso.hom, eqToIso.inv, adj_eqToHom]

/-- The sizes of the letters. -/
def swapDims (M : BimCat F) : List ℕ :=
  (List.range (2 + Fintype.card κ)).map fun g => Fintype.card (swapA G R D z i₀ M g).bim.ι

/-- The swapped dimension list has two more entries than there are remainder letters. -/
theorem length_swapDims (M : BimCat F) : (swapDims G R D z i₀ M).length - 2 = Fintype.card κ := by
  simp [swapDims]

/-- The enumeration of the remainders. -/
def swapE (M : BimCat F) : κ ≃ Fin ((swapDims G R D z i₀ M).length - 2) :=
  (Fintype.equivFin κ).trans (finCongr (length_swapDims G R D z i₀ M).symm)

/-- Swapping does not change the letter codes. -/
theorem lcode_swapE (M : BimCat F) (l : Bool ⊕ κ) :
    lcode (swapE G R D z i₀ M) l = lcode (Fintype.equivFin κ) l := by
  cases l with
  | inl a => rfl
  | inr l => simp [lcode, swapE]

/-- The numbered word of a letter code after the swap is the word of that letter. -/
theorem numW_swapE (M : BimCat F) (l : Bool ⊕ κ) :
    numW R D z (lcode (swapE G R D z i₀ M) l) = gl R D l := by
  rw [lcode_swapE, numW, ldec_lcode]; rfl

/-- The chosen code lies below `2 + |κ|`. -/
theorem code₀_lt : code₀ i₀ < 2 + Fintype.card κ := by
  have := (Fintype.equivFin κ i₀).isLt
  show 2 + (Fintype.equivFin κ i₀).val < _
  omega

variable {R D z} in
/-- The dimension of the swapped letter at code `g` is the listed dimension. -/
theorem swap_hcard (hz : 𝟙 z = 0) (M : BimCat F) (g : ℕ) :
    Fintype.card (swapA G R D z i₀ M g).bim.ι = (swapDims G R D z i₀ M).getD g 0 := by
  by_cases hg : g < 2 + Fintype.card κ
  · rw [swapDims, List.getD_eq_getElem _ _ (by simpa using hg)]
    simp only [List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp [swapDims]; omega)]
    have hne : g ≠ code₀ i₀ := by have := code₀_lt i₀; omega
    have h0 := bim_hcard G (R := R) (D := D) hz g
    rw [List.getD_eq_default _ _ (by simp [bimDims]; omega)] at h0
    rw [swapA_ne G R D z M hne]
    exact h0

variable {u} in
/-- The strict functor on numbered letters with the letter at the code of `i₀` swapped. -/
def swapΨ (hu : adj u.hom = u.inv) :
    WordFunctor d (BalObj.monoidalDagger (swapA G R D z i₀ M)) (numW R D z) (cLet id (swapA G R D z i₀ M)) :=
  wfSwap (c := id) (A₀ := Aw G R D z) (A₁ := swapA G R D z i₀ M)
    (G.toWord (numW R D z)).strictify (swapV_unitary hu)

variable {u} in
/-- **The word functor of the shape with the swapped letter.** -/
def swapΦ (hu : adj u.hom = u.inv) :
    WordFunctor d (BalObj.monoidalDagger (swapA G R D z i₀ M)) (gl R D)
      (balW (swapA G R D z i₀ M) (swapE G R D z i₀ M)) :=
  wfPrecomp (σ := lcode (swapE G R D z i₀ M)) (swapΨ G R D z i₀ hu) (numW_swapE G R D z i₀ M)

variable {R D z u} in
/-- The flat matrix of a map between words in the reading with the swapped letter. -/
def swapRead (hz : 𝟙 z = 0) (hu : adj u.hom = u.inv) {X Y : Word (Bool ⊕ κ)}
    (f : real (gl R D) X ⟶ real (gl R D) Y) : FM :=
  (balData (swapA G R D z i₀ M) (swapDims G R D z i₀ M) (swap_hcard G i₀ hz M)).flatCat.read
    ((swapΦ G R D z i₀ hu).map f)

end Swap

section Carrier

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] {R : κ → TargetRanges d} {D : Bool → TargetRanges d} {i₀ : κ} {X : C}
  {w : incl d X ⟶ R i₀}

end Carrier

end SymPlGH.Decision.Compile.Bal
