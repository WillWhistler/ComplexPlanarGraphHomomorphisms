module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyOrigins
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterSelectedMarks

/-!
# Read the original mark word of a selected body vertex

A coupon contributes its word at the unique original vertex
with the given address. An absent coupon contributes no marks.
This description is stable under exact local incidence transports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.NativeSeamRosterNames SymPlGH.Record.CheckerboardBodyWire
open scoped Classical

section Origins

variable {V W X : Type} (address : V → X)

/-- The original vertex with a given address, if any. -/
def findOrigin (x : X) : Option V :=
  if h : ∃ v, address v = x then some (Classical.choose h) else none

/-- For an injective address map, `findOrigin` returns `v` exactly when `v` has address `x`. -/
theorem findOrigin_some (injective : Function.Injective address) (x : X) (v : V) :
    findOrigin address x = some v ↔ address v = x := by
  by_cases h : ∃ w, address w = x
  · rw [findOrigin,dite_eq_left h,Option.some.injEq]
    exact ⟨fun equal => equal ▸ Classical.choose_spec h,
      fun same => injective ((Classical.choose_spec h).trans same.symm)⟩
  · rw [findOrigin,dite_eq_right h]
    constructor
    · intro impossible
      cases impossible
    · exact fun same => (h ⟨v,same⟩).elim

/-- `findOrigin` returns nothing exactly when no vertex has address `x`. -/
theorem findOrigin_none (x : X) :
    findOrigin address x = none ↔ ∀ v, address v ≠ x := by
  by_cases h : ∃ w, address w = x
  · rw [findOrigin,dite_eq_left h]
    constructor
    · intro impossible
      cases impossible
    · intro absent
      exact (absent (Classical.choose h) (Classical.choose_spec h)).elim
  · rw [findOrigin,dite_eq_right h]
    exact ⟨fun _ w same => h ⟨w,same⟩,fun _ => rfl⟩

/-- Transporting an injective address map along an equivalence that preserves addresses transports
    the result of `findOrigin`. -/
theorem findOrigin_transport (injective : Function.Injective address) (address' : W → X)
    (move : V ≃ W) (read : ∀ v, address' (move v) = address v) (x : X) :
    findOrigin address' x = (findOrigin address x).map move := by
  rcases old : findOrigin address x with _ | v
  · apply (findOrigin_none address' x).mpr
    intro w
    obtain ⟨u,rfl⟩ := move.surjective w
    rw [read]
    exact (findOrigin_none address x).mp old u
  · have unique : Function.Injective address' := by
      intro w₁ w₂ same
      obtain ⟨u₁,rfl⟩ := move.surjective w₁
      obtain ⟨u₂,rfl⟩ := move.surjective w₂
      exact congrArg move (injective ((read u₁).symm.trans (same.trans (read u₂))))
    exact (findOrigin_some address' unique x (move v)).mpr
      ((read v).trans ((findOrigin_some address injective x v).mp old))

end Origins

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- Field words of a shore. -/
abbrev FieldWord (P : Presentation l r) (right : Bool) :=
  List (Fin (if right then P.rightFields.length else P.leftFields.length))

/-- The field word of a vertex. -/
def fieldWord (I : FieldedInput P) : (right : Bool) → ShoreVertices I.graph.val → FieldWord P right
  | false => leftFieldWord I
  | true => rightFieldWord I

/-- The field word of a body vertex. -/
def bodyFieldWord (n : ℕ) : (right : Bool) → BodyVertex D n → FieldWord P right
  | false => bodyLeftWord D n
  | true => bodyRightWord D n

/-- The contribution of a coupon to the field word of a vertex. -/
def contribution (n : ℕ) (c : BodyCoupon n) (right : Bool) (v : BodyVertex D n) : FieldWord P right :=
  (findOrigin (localAddress D n c) v).elim [] (fieldWord ((bodyNative D n).input c) right)

private theorem piece_origin (n : ℕ) (c : BodyCoupon n) (v : BodyVertex D n) (z : (bodyNative D n).Local c) :
    (bodyNative D n).vertex c z = (bodyVertices D n).symm v ↔ some z = findOrigin (localAddress D n c) v := by
  exact ((bodyVertices D n).eq_symm_apply).trans
    (((findOrigin_some (localAddress D n c) (localAddress_injective D n c) v z).symm).trans eq_comm)

/-- The body field word at a vertex is the body word of the contributions of all coupons at that
    vertex. -/
theorem bodyFieldWord_contributions (n : ℕ) (right : Bool) (v : BodyVertex D n) :
    bodyFieldWord D n right v = bodyWord n (fun c => contribution D n c right v) := by
  cases right
  · unfold bodyFieldWord bodyLeftWord
    apply congrArg (bodyWord n)
    funext c
    exact leftPieceWord_selected (seam := bodyRole (n := n))
      (side := fun w => shoreSide (rootedNumber side n w.val)) _
      c (findOrigin (localAddress D n c) v) (piece_origin D n c v)
  · unfold bodyFieldWord bodyRightWord
    apply congrArg (bodyWord n)
    funext c
    exact rightPieceWord_selected (seam := bodyRole (n := n))
      (side := fun w => shoreSide (rootedNumber side n w.val)) _
      c (findOrigin (localAddress D n c) v) (piece_origin D n c v)

/-- A coupon's contribution at a body vertex is the field word of its original vertex when that
    vertex exists, and empty otherwise. -/
theorem contribution_transport (n : ℕ) (c : BodyCoupon n) (right : Bool) (x : BodyVertex D n)
    (I : FieldedInput P) (copy : FieldedIncidenceEquiv I ((bodyNative D n).input c))
    (address : ShoreVertices I.graph.val → BodyVertex D n) (unique : Function.Injective address)
    (read : ∀ v, localAddress D n c (copy.incidence.vertex v) = address v) :
    contribution D n c right x = (findOrigin address x).elim [] (fieldWord I right) := by
  unfold contribution
  rw [findOrigin_transport address unique (localAddress D n c) copy.incidence.vertex read]
  rcases findOrigin address x with _ | v
  · rfl
  · cases right
    · exact (copy.leftWord v).symm
    · exact (copy.rightWord v).symm

/-- The body word of empty contributions is empty. -/
theorem bodyWord_empty {M : Type} (n : ℕ) : bodyWord (M := M) n (fun _ => []) = [] := by
  induction n with
  | zero => exact bodyWord_zero _
  | succ n ih =>
    rw [bodyWord_succ]
    exact ih

end SymPlGH.Record.CheckerboardSiteCoupon
