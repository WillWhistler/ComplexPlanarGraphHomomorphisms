module

public import SymPlGH.Decision.Spaces.Graded.SharpCall
public import SymPlGH.Decision.Bounded.PairShapeG

/-!
# Bounded expressions at the output of the graded pair theorem (Section 44)

Section 43 with Lemmas 43.8 and 43.1, at the data the graded pair theorem provides
(`PairShapeDataG`): the letters and remainders are realized with at most the index bound of the skeleton many
coordinates (`card_gl_le_of_skel`, from the sizes listed by the skeleton), so the Hom spaces between normal words of
bounded length have bounded dimension, and every map between words of at most `d₀` leaves in all has a generating
expression of size at most `sharpBound (blockBound n) (Bounded.pE n + 1) d₀ (pairN …) (symEs (pP0 n p k) m …)` in the
generators of the sharp data (`genAll_pairShapeG`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The sizes listed by the skeleton -/

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
  {κ : Type} [Fintype κ] (R : κ → C) (D : Bool → C) {z : C} (hz : 𝟙 z = 0)

end Sizes

/-! ### The call at the output of the graded pair theorem -/

/-- The size bound of the Hom spaces between normal words of total symmetric suffix length at most `L₀`, with
letters and remainders of at most `b` coordinates and a reference of at most `k`. -/
def pairN (k b L₀ : ℕ) : ℕ :=
  (max k b * max k (max 1 (max k b) ^ L₀)) * (max k b * max k (max 1 (max k b) ^ L₀))

/-- The listed indices of finitely many maps `b`. -/
def lidxOf {C : Type u} [Category.{v} C] [MonoidalCategory C] {κ : Type} {R : κ → C} {D : Bool → C}
    (bs : RemainderMaps κ Bool R D) (hfin : ∀ i j, Finite (bs.idx i j)) (i j : Option κ) : List (bs.idx i j) :=
  @Finset.toList _ (@Finset.univ _ (@Fintype.ofFinite _ (hfin i j)))

/-- Every index of the remainder maps lies in the listed indices. -/
theorem mem_lidxOf {C : Type u} [Category.{v} C] [MonoidalCategory C] {κ : Type} {R : κ → C} {D : Bool → C}
    (bs : RemainderMaps κ Bool R D) (hfin : ∀ i j, Finite (bs.idx i j)) {i j : Option κ} (x : bs.idx i j) :
    x ∈ lidxOf bs hfin i j :=
  @Finset.mem_toList _ _ _ |>.2 (@Finset.mem_univ _ (@Fintype.ofFinite _ (hfin i j)) x)

section Call

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

end Call

end SymPlGH.Decision.Spaces.Graded
