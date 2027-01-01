module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardMarkedSiteTemplate

/-!
# Fine-colour table of the printed marked site circuit

The signed arm carries its full physical vector at each
negative edge. A root prepares the fine colour, the successive
splits copy its work state, and the head reads one arm and both
matrix ports at each occurrence. The marked closure contributes the
original mark word once.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

local notation "Pin" => Fin l ⊕ Fin r
local notation "one[" x "]" => (fun _ : Fin 1 => x)

/-- The local laws are read on the actual menu used by the numbered
writer. The one-arm table is a physical vector, with no support
restriction beyond that required by its particular application. -/
structure FineSiteRead where
  phase : Colour l r side → P.field.K
  work : Colour l r side → ℕ → PortState P 1
  arm : Colour l r side → Pin → P.field.K
  primal : Colour l r side → Pin → P.field.K
  dual : Colour l r side → Pin → P.field.K
  rootScale : ℕ → P.field.K
  splitScale : ℕ → P.field.K
  headScale : P.field.K
  rootRead : ∀ n x pins, (D.rootAt n).table pins one[x.val] =
    (rootScale n * phase x^(n+1)) * checkerboardWorkState (work x n) x.val pins
  stepRead : ∀ k x, (D.splitAt k).act (checkerboardWorkState (work x (k+1)) x.val) =
    splitScale k • appendState (checkerboardWorkState (work x 0) x.val)
      (checkerboardWorkState (work x k) x.val)
  headRead : ∀ x signed row col,
    D.head.act (checkerboardWorkState (work x 0) x.val) (checkerboardAtomPins signed row col) =
      headScale * (arm x signed * (primal x row * dual x col))

variable (T : FineSiteRead D)

/-- The constant scalar at one positive-degree site involves one
root, one split per return, and one head per original occurrence. -/
def FineSiteRead.scale {D : CheckerboardSiteCouponMenu R side false grade leaf}
    (T : FineSiteRead D) (n : ℕ) : P.field.K :=
  T.rootScale n * checkerboardSiteSplitScale T.splitScale n * T.headScale^(n+1)

/-- The fine table of the rooted site is the scale times a phase power times the product of the arm
    factors. -/
theorem actualRootedSite_fineTable (n : ℕ) (x : Colour l r side)
    (signed row col : Fin (n+1) → Pin) :
    (actualRootedSite D n).table
      (checkerboardSitePins n (fun i => checkerboardAtomPins (signed i) (row i) (col i))) one[x.val] =
    T.scale n * T.phase x^(n+1) *
      ((∏ i, T.arm x (signed i)) * ∏ i, T.primal x (row i) * T.dual x (col i)) := by
  let body := actualBody D n
  let pins := checkerboardSitePins n (fun i => checkerboardAtomPins (signed i) (row i) (col i))
  let state k := checkerboardWorkState (T.work x k) x.val
  change ((D.rootAt n).series body).table pins one[x.val] = _
  have rootAction : (D.rootAt n).act (portDelta one[x.val]) =
      (T.rootScale n * T.phase x^(n+1)) • state n := by
    rw [act_portDelta]
    exact funext (T.rootRead n x)
  have action := congrFun (act_portDelta ((D.rootAt n).series body) one[x.val]) pins
  rw [← action,act_series,rootAction,act_smul]
  change _ * (nativeCheckerboardSiteBody D.splitAt D.head n).act (state n) pins = _
  rw [act_nativeCheckerboardSiteBody D.splitAt D.head state T.splitScale (fun k => T.stepRead k x) n]
  simp only [state,T.headRead]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_mul_distrib]
  unfold FineSiteRead.scale
  ring

/-- The literal numbered marked site pays the mark word once,
even when the physical class vector occupies multiple coordinates. -/
theorem numberedSiteClosed_fineTable (n : ℕ) (marks : NumberedShoreWord P side)
    (balanced : shoreComponent R side (checkerboardWorkCurrent grade n) =
      -(EffectiveProduct.markGrade R side (marks.labels side) : ZMod (R.shoreOrder side)))
    (signed row col : Fin (n+1) → Pin) :
    (closeNumberedMarkedRoot (numberedSite D n) (marks.labels side) balanced).table
      (checkerboardSitePins n (fun i => checkerboardAtomPins (signed i) (row i) (col i))) Fin.elim0 =
    T.scale n * ∑ x : Colour l r side,
      (T.phase x^(n+1) * shoreWordValue P side (marks.labels side) x) *
        ((∏ i, T.arm x (signed i)) * ∏ i, T.primal x (row i) * T.dual x (col i)) := by
  rw [numberedSiteClosed_table,closeMarkedPoint_table,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [actualRootedSite_fineTable D T n x]
  ring

end SymPlGH.Record.CheckerboardSiteCoupon
