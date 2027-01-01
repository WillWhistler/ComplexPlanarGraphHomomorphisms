module

public import SymPlGH.Evaluation.Odd.Structure.OpenedOneLeg
public import SymPlGH.Evaluation.Odd.Structure.OpenedFrobenius
public import SymPlGH.Evaluation.Odd.Structure.OpenedCorners

/-!
# The point projections have rank `n / h` in every simple block of the opened algebra (Lemma 15.16)

See Lemma 15.16.

Assembled from the standard form of the opened algebra (`opened_unitValue_eq_leftTrace`), its
one-leg identity (`opened_oneLeg`) and the block-free rank fraction (`trace_leftAction_central_mul`):
for every central element `f` of `N`, `h · Tr(L_f L_{z ⊗ ε}) = Tr(L_f)` (`opened_rankFraction`). At
the unit `f_α` of a simple block `M_n` this reads `h · n · rank_α(z) = n²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]

/-- The element `z ⊗ ε` of the opened algebra, as a column. -/
def openedPoint (z : G → ℂ) (ε : Y → ℂ) : Matrix (G × Y) Unit ℂ :=
  Matrix.of fun p _ => openedUnit z ε p

/-- **Right multiplication by `z ⊗ ε` in the opened algebra is the right action of `z`.** -/
theorem frobeniusRightAction_openedPoint (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (ε : Y → ℂ) (z : G → ℂ)
    (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * ε y₁ = if y'' = y then 1 else 0) :
    frobeniusRightAction (openedMul m c' μ) (openedPoint z ε) = rightActM m c' z := by
  ext p q
  have h := congrFun (openedProd_unitElem_right m c' μ ε z hμε (Pi.single q 1)) p
  simp only [openedProd, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  rw [frobeniusRightAction_apply, ← h]
  rfl

/-- **Rank fractions of the point projections in the opened algebra** (Lemma 15.16). -/
theorem opened_rankFraction (m : Matrix G (G × G) ℂ) (e : Matrix G Unit ℂ) (c : Matrix (Y × G) (G × Y) ℂ)
    (μ : Matrix Y (Y × Y) ℂ) (v : Matrix Y Unit ℂ)
    (lK : SpecialDaggerFrobeniusMatrix m e 1) (lA : SpecialDaggerFrobeniusMatrix μ v 1)
    (iso : cᴴ * c = 1) (coiso : c * cᴴ = 1)
    (natK : MatrixPassNatural c (successiveCablePassage c c) mᴴ)
    (natA : MatrixPassNatural cᴴ (successiveCablePassage cᴴ cᴴ) μᴴ)
    (unitK : MatrixPassNatural unitCarrierPassage c e)
    (unitA : MatrixPassNatural unitCarrierPassage cᴴ v)
    (normK : (eᴴ * e) () () = Fintype.card G) (normA : (vᴴ * v) () () = Fintype.card Y)
    (hm : ∀ i a b d, ∑ t, m i (t, d) * m t (a, b) = ∑ t, m i (a, t) * m t (b, d))
    (mulUnit : ∀ i a, ∑ s, m i (a, s) * e s () = if i = a then 1 else 0)
    (hcm : ∀ t y₅ y b s₄, ∑ u, cᴴ (t, y₅) (y, u) * m u (b, s₄) =
      ∑ s, ∑ s₂, ∑ y', m t (s, s₂) * cᴴ (s, y') (y, b) * cᴴ (s₂, y₅) (y', s₄))
    (hμε : ∀ y'' y, ∑ y₁, μ y'' (y, y₁) * v y₁ () = if y'' = y then 1 else 0)
    (z : G → ℂ) (central : ∀ i b, ∑ a, m i (a, b) * z a = ∑ a, m i (b, a) * z a)
    {ι : Type} [Fintype ι] (w : ι → G → ℂ) (ρ : ι → Matrix Y Y ℂ)
    (decomp : rightActM m cᴴ z = ∑ x, rightMulM m (w x) ⊗ₖ ρ x)
    (sumW : ∑ x, w x = fun k => e k ())
    (h : ℂ) (hh : h ≠ 0) (oneLegA : ∀ x, μ * (ρ x ⊗ₖ (1 : Matrix Y Y ℂ)) * μᴴ = h⁻¹ • 1)
    (f : Matrix (G × Y) Unit ℂ)
    (fCentral : frobeniusLeftAction (openedMul m cᴴ μ) f = frobeniusRightAction (openedMul m cᴴ μ) f) :
    h * (frobeniusLeftAction (openedMul m cᴴ μ) f *
        frobeniusLeftAction (openedMul m cᴴ μ) (openedPoint z (fun y => v y ()))).trace =
      (frobeniusLeftAction (openedMul m cᴴ μ) f).trace := by
  have laws := opened_specialDaggerFrobenius m c μ e v lK lA iso coiso natK natA unitK unitA
  have standard := opened_unitValue_eq_leftTrace m c μ e v lK lA iso coiso natK natA unitK unitA
    normK normA
  have special : m * mᴴ = 1 := lK.special
  have oneLeg := opened_oneLeg m (fun k => e k ()) cᴴ μ hm mulUnit hcm special
    (by rw [Matrix.conjTranspose_conjTranspose]; exact iso) z central w ρ decomp sumW h oneLegA
  rw [← frobeniusRightAction_openedPoint m cᴴ μ (fun y => v y ()) z hμε] at oneLeg
  exact trace_leftAction_central_mul laws standard _ f h hh fCentral oneLeg

end SymPlGH.Evaluation.Odd.Structure
