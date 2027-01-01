module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteAdvance

/-!
# Original edge occurrences of a checkerboard site body

One step adds a split and a head. The old tail retains each
edge at its original local number, even when several edges
share their endpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

/-- The two new coupons followed by the unchanged coupons of the tail. -/
def stepCoupons (n : ℕ) : Bool ⊕ BodyCoupon n ≃ BodyCoupon (n+1) where
  toFun := Sum.elim (fun tag => .inl (0,tag)) advanceCoupon
  invFun
    | .inl (i,tag) => Fin.cases (.inl tag) (fun j => .inr (.inl (j,tag))) i
    | .inr i => .inr (.inr i)
  left_inv := by
    rintro (tag | (⟨i,tag⟩ | i)) <;> rfl
  right_inv := by
    rintro (⟨i,tag⟩ | i)
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The local edges of a coupon. -/
abbrev BodyLocalEdge (n : ℕ) (c : BodyCoupon n) :=
  Fin ((names D n).literalTemplate (.inr c)).1.graph.val.edges.length

/-- The edges of the body. -/
abbrev BodyEdges (n : ℕ) := (c : BodyCoupon n) × BodyLocalEdge D n c

/-- The edges of the first coupons of the next body. -/
abbrev FirstEdges (n : ℕ) := (b : Bool) × BodyLocalEdge D (n+1) (.inl (0,b))

def advanceEdge (n : ℕ) (c : BodyCoupon n) :
    BodyLocalEdge D n c ≃ BodyLocalEdge D (n+1) (advanceCoupon c) :=
  finCongr (congrArg (fun p => p.1.graph.val.edges.length) (advance_local_read D c)).symm

/-- Edge numbering for the new split and head and the original
tail, used when comparing the recursively sewn graph with the roster. -/
def stepEdges (n : ℕ) : FirstEdges D n ⊕ BodyEdges D n ≃ BodyEdges D (n+1) :=
  ((Equiv.refl (FirstEdges D n)).sumCongr (Equiv.sigmaCongrRight (advanceEdge D n))).trans
    ((Equiv.sumSigmaDistrib (BodyLocalEdge D (n+1) ∘ stepCoupons n)).symm.trans
      (Equiv.sigmaCongrLeft (stepCoupons n)))

/-- New step edges are edges of the new split. -/
@[simp] theorem stepEdges_new (n : ℕ) (b : Bool) (e : BodyLocalEdge D (n+1) (.inl (0,b))) :
    stepEdges D n (.inl ⟨b,e⟩) = ⟨.inl (0,b),e⟩ := rfl

/-- The step edge map sends an old local edge of a coupon to the advanced edge of the advanced
    coupon. -/
@[simp] theorem stepEdges_old (n : ℕ) (c : BodyCoupon n) (e : BodyLocalEdge D n c) :
    stepEdges D n (.inr ⟨c,e⟩) = ⟨advanceCoupon c,advanceEdge D n c e⟩ := rfl

/-- The step edge map keeps the number of an old local edge. -/
theorem stepEdges_old_number (n : ℕ) (c : BodyCoupon n) (e : BodyLocalEdge D n c) :
    (stepEdges D n (.inr ⟨c,e⟩)).2.val = e.val := rfl

end SymPlGH.Record.CheckerboardSiteCoupon
