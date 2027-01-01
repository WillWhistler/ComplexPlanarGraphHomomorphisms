module

public import SymPlGH.Evaluation.Odd.Codes.CableBlockCommute
public import SymPlGH.Evaluation.Odd.Fine.WordCodeCarrier

@[expose] public section

attribute [local simp] Function.swap

/-!
# Passages graded by translations: commuting blocks and the trivial parity

A passage `ρ : Y ⊗ U → U ⊗ Y` of a cable `U` through a carrier `Y` whose points are labelled by an abelian group `G`
is *graded by translations* when its entry from `(x, a)` to `(b, y)` depends on the points only through the
difference `e y - e x`: `ρ_(x a),(b y) = (Π_(e y - e x))_(a b)` for a family `Π` of matrices on `U`. This is the form
of the passage of a code through an object graded by its positions, `Π_g` being the projection onto the part of
grade `g`.

* `passBlocksCommute_of_translation`: the blocks of a passage graded by translations commute. Each block is a
  combination of the translation matrices `T_g` of the carrier (`T_g T_h = T_(g+h)`), which commute.
* `flipC_natural_of_translation`: at the trivial parity the super flip of `C` is natural for the cable of such a
  passage of `C`.
* `FineCableWord.codePass_blocksCommute_of_translation`, `FineCableWord.codePass_flipC_natural_of_translation`: for
  a word passed by both fine strands, if the blocks of the passage of the code of a strand through `C` are
  self-adjoint and depend only on the difference of the two points, then the passage of `C` through the line of the
  code (the inverse of the code passage) has commuting blocks, and the super flip of `C` at the trivial parity is
  natural for it.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Selection
  SymPlGH.Evaluation.Odd.Fine

section Translation

variable {Y U G : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [AddCommGroup G]

/-- The reflection `y ↦ x + z - y` of the points through the midpoint of `x` and `z`. -/
def pointReflection (e : Y ≃ G) (x z : Y) : Y ≃ Y where
  toFun y := e.symm (e x + e z - e y)
  invFun y := e.symm (e x + e z - e y)
  left_inv y := by simp
  right_inv y := by simp

/-- **The blocks of a passage graded by translations commute.** -/
theorem passBlocksCommute_of_translation (ρ : Matrix (Y × U) (U × Y) ℂ) (e : Y ≃ G) (Pi : G → Matrix U U ℂ)
    (h : ∀ x a b y, ρ (x, a) (b, y) = Pi (e y - e x) a b) : PassBlocksCommute ρ := by
  intro a b c d
  ext x z
  simp only [Matrix.mul_apply, passageBlock, h]
  refine Fintype.sum_equiv (pointReflection e x z) _ _ fun y => ?_
  simp only [pointReflection, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  have e1 : e x + e z - e y - e x = e z - e y := by abel
  have e2 : e z - (e x + e z - e y) = e y - e x := by abel
  rw [e1, e2, mul_comm]

/-- **At the trivial parity the super flip of `C` is natural for the cable of a passage graded by translations.** -/
theorem flipC_natural_of_translation (A : SuperCutAlgebra) (hpar : ∀ i, A.par i = 0)
    (ρ : Matrix (Y × (A.ι × A.ι)) ((A.ι × A.ι) × Y) ℂ) (e : Y ≃ G) (Pi : G → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)
    (h : ∀ x a b y, ρ (x, a) (b, y) = Pi (e y - e x) a b) :
    MatrixPassNatural (successiveCablePassage ρ ρ) (successiveCablePassage ρ ρ) (flipC A) :=
  flipC_natural_of_blocksCommute A hpar (passBlocksCommute_of_translation ρ e Pi h)

/-- The entries of the inverse of a passage whose blocks are self-adjoint and graded by translations. -/
theorem conjTranspose_apply_of_translation (σ : Matrix (U × Y) (Y × U) ℂ) (e : Y ≃ G) (Pi : G → Matrix U U ℂ)
    (hPi : ∀ g, (Pi g)ᴴ = Pi g) (h : ∀ y x, passageBlock σ y x = Pi (e y - e x)) (x : Y) (a b : U) (y : Y) :
    σᴴ (x, a) (b, y) = Pi (e y - e x) a b := by
  have hb := congrFun (congrFun (h y x) b) a
  have hs := congrFun (congrFun (hPi (e y - e x)) a) b
  simp only [passageBlock] at hb
  simp only [conjTranspose_apply] at hs ⊢
  rw [hb, hs]

end Translation

section FineWord

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SymPlGH.TwoSorted.SupportFinePalette H S T}
  {CR : SymPlGH.TwoSorted.MaskedHadamardClassNumbering H S}
  {CL : SymPlGH.TwoSorted.MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {G : Type} [AddCommGroup G]

/-- **The passage of `C` through the line of a fine code has commuting blocks** when the blocks of the code passage
through `C` are self-adjoint and depend only on the difference of the two points of the code. -/
theorem FineCableWord.codePass_blocksCommute_of_translation {υ : Type} [Fintype υ] [DecidableEq υ]
    (W : FineCodeData.FineCableWord d υ) (s : Bool) (e : Fin (d.s s) ≃ G)
    (Pi : G → Matrix (υ × υ) (υ × υ) ℂ) (hPi : ∀ g, (Pi g)ᴴ = Pi g)
    (h : ∀ y x, passageBlock (W.codePass s) y x = Pi (e y - e x)) :
    PassBlocksCommute (W.codePass s)ᴴ :=
  passBlocksCommute_of_translation _ e Pi (conjTranspose_apply_of_translation _ e Pi hPi h)

/-- **At the trivial parity the super flip of `C` is natural for the passage of `C` through the line of a fine code**
when the blocks of the code passage through `C` are self-adjoint and depend only on the difference of the two
points of the code. -/
theorem FineCableWord.codePass_flipC_natural_of_translation (A : SuperCutAlgebra) (hpar : ∀ i, A.par i = 0)
    (W : FineCodeData.FineCableWord d A.ι) (s : Bool) (e : Fin (d.s s) ≃ G)
    (Pi : G → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) (hPi : ∀ g, (Pi g)ᴴ = Pi g)
    (h : ∀ y x, passageBlock (W.codePass s) y x = Pi (e y - e x)) :
    MatrixPassNatural (successiveCablePassage (W.codePass s)ᴴ (W.codePass s)ᴴ)
      (successiveCablePassage (W.codePass s)ᴴ (W.codePass s)ᴴ) (flipC A) :=
  flipC_natural_of_blocksCommute A hpar (FineCableWord.codePass_blocksCommute_of_translation W s e Pi hPi h)

end FineWord

end SymPlGH.Paper.Section15
