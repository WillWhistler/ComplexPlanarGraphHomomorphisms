module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# CellPairReadUnitFirst

The tensor with a unit on the first leg read at the copied point (Lemma 15.17): the left unitor on a
projected input reads as the identity (`pairReadAll_leftUnit_pre`), and at a pin whose unit column is fixed by the
pin passage the reading is the product of the two readings (`unitFirst_atPin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY

set_option maxHeartbeats 1100000 in
/-- The pair reading of `g` after the inverse left unitor is the pair reading of `g`. -/
theorem pairReadAll_leftUnit_pre {U V : Detectors.Alpha.AWords (LObjY)}
    {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ U ⟶ V} (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y ((λ_ U).inv ≫ g) = pairReadAll Y g := by
  have hl := pairReadAll_comp_leftUnitor_inv Y (𝟙 U)
  rw [Category.id_comp] at hl
  have hi := pairReadAll_adjoint Y (g := (λ_ U).inv) (ActualClass.leftUnitor_inv_mem _)
  have hh := pairReadAll_adjoint Y (g := 𝟙 U) ((EActY).id_mem _)
  have ha : (AWY).adjoint (λ_ U).inv = (λ_ U).hom := Fine.adjoint_leftUnitor_inv' U
  have h0 : pairReadAll Y (λ_ U).hom = pairReadAll Y (𝟙 U) :=
    (congrArg (pairReadAll Y) ha).symm.trans (hi.trans ((congrArg Matrix.conjTranspose hl).trans
      (hh.symm.trans (congrArg (pairReadAll Y) ((AWY).adjoint_id U)))))
  have h := pairReadAll_comp Y (f := (λ_ U).hom) (g := (λ_ U).inv ≫ g)
    ((EActY).leftUnitor_mem _) ((EActY).comp_mem (ActualClass.leftUnitor_inv_mem _) hg)
  rw [Iso.hom_inv_id_assoc] at h
  have e := pairReadAll_comp Y (f := 𝟙 U) (g := (λ_ U).inv ≫ g)
    ((EActY).id_mem _) ((EActY).comp_mem (ActualClass.leftUnitor_inv_mem _) hg)
  rw [Category.id_comp] at e
  exact e.trans ((congrArg (pairReadAll Y ((λ_ U).inv ≫ g) * ·) h0.symm).trans h.symm)

set_option maxHeartbeats 1100000 in
/-- The pair reading with the unit in the first factor, at a pin. -/
theorem unitFirst_atPin {U X V : Detectors.Alpha.AWords (LObjY)}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X} {g : U ⟶ V}
    (hu : u.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual)
    (o : oneSlotPt S)
    (hfix : ∀ a, ∑ c, passageBlock (cellPairPassMat Y X) o o a c *
          pairReadAll Y u (o, c) (o, ()) = pairReadAll Y u (o, a) (o, ()))
    (a : Fine.wordTy (YB) ((CBaseY) X)) (b : Fine.wordTy (YB) ((CBaseY) V))
    (w : Fine.wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y ((λ_ U).inv ≫ (u ⊗ₘ g)) (o, (cellAppendEquiv Y X V).symm (a, b)) (o, w) =
      pairReadAll Y u (o, a) (o, ()) * pairReadAll Y g (o, b) (o, w) := by
  rw [pairReadAll_leftUnit_pre Y (actual_tensorHom_cell Y hu hg)]
  have ht := congrFun (congrFun (pairReadAll_tensorHom Y hu hg) (o, (a, b))) (o, ((), w))
  have hb := congrFun (congrFun (pointBlock_tensorRule (cellPairPassMat_checkerboard Y X)
    (h := pairReadAll Y g) (fun x x' v y h => pairReadAll_pinDiag Y hg h v y) (pairReadAll Y u) o) (a,b)) ((),w)
  refine ht.trans (hb.trans ((tensorRule_block_apply _ _ _ o a b () w).trans ?_))
  let G := Matrix.of fun c (_ : Unit) => pairReadAll Y u (o, c) (o, ())
  have hG : passageBlock (cellPairPassMat Y X) o o * G = G := by
    ext c y
    exact hfix c
  rw [Fintype.sum_eq_single o]
  · exact congrArg (· * pairReadAll Y g (o, b) (o, w)) (hfix a)
  · intro x hx
    have e := (cellPairPassMat_checkerboard Y X).columnProduct o x o
    have z : passageBlock (cellPairPassMat Y X) x o * G = 0 := by
      conv_lhs => rhs; rw [← hG]
      rw [← Matrix.mul_assoc, e, ite_eq_right hx, Matrix.zero_mul]
    have zz := congrFun (congrFun z a) ()
    simp only [Matrix.mul_apply, G, Matrix.of_apply, Matrix.zero_apply] at zz
    exact (congrArg (· * pairReadAll Y g (x, b) (x, w)) zz).trans (zero_mul _)
end RNatCell
end SymPlGH.Evaluation.Odd.Record
