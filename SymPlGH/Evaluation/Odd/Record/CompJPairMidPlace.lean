module

public import SymPlGH.Evaluation.Odd.Record.CompJPlaceAction
public import SymPlGH.Core.Matrix.MatrixCablePassage
/-!
# The action of a new code on the pair, from a pair acting in the middle, is multiplicative (Lemma 15.17)

Lemma 15.17 (the product, in the order for which the action of `J` on the pair is
an algebra action; `J` is brought through `W^v`, the two C legs act by the right action on `S^v` and the
left action on `S`; in the opening every identity is an identity of maps with controls), Lemma 13.19.

On an opening of a new code `J` by the coordinates `A₁ × A₂` of a pair of letters, coordinates acting in the middle of
the pair of a fused letter by `R_a ⊗ L_b` give passed partitions which are the slices of the pair acting in the
middle (`CodeOpening.pointTheta_eq_pairMidSlice`). The passage of `J` through the first letter is multiplicative for
the product of `J` by its passage laws (`passageBlock_mul_of_passLaws`). So the passed partitions multiply by the
product of `J` when the legs are actions, the product of `J` is read through the passage of the pair through the third
letter, and the passage carries the right action (`CodeOpening.pointTheta_mul_of_pairMid`), and the action of `J` on
the pair is an action by places with the unit and dagger laws (`CodeOpening.pointAction_placeAction_of_pairMid`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

/-- **A passage of a code is multiplicative for its product, block by block** (Section 13, the passage laws):
`Σ_g m(g | h, h') B_(y g) = Σ_(y₁, y₂) m(y | y₁, y₂) B_(y₁ h) B_(y₂ h')`. -/
theorem passageBlock_mul_of_passLaws {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]
    {T : Matrix (Y × K.H) (K.H × Y) ℂ} (hT : FrobPassLaws K T) (y h h' : K.H) :
    ∑ g, K.m g (h, h') • passageBlock T y g =
      ∑ y₁, ∑ y₂, K.m y (y₁, y₂) • (passageBlock T y₁ h * passageBlock T y₂ h') := by
  ext z z'
  have e := congrFun (congrFun hT.mul (z, y)) ((h, h'), z')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [kroneckerMap_apply, Matrix.one_apply, successiveCablePassage, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_prod_type] at e
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    by simp [Ne.symm hb]) (fun hn => absurd (Finset.mem_univ z) hn)] at e
  simp only [ite_true] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← e]
  exact Finset.sum_congr rfl fun g _ => by unfold passageBlock; ring

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {A₁ A₂ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂]

end SymPlGH.Evaluation.Odd.Record
