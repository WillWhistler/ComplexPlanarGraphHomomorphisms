module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteRosterExact
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterMarkWords

/-!
# The named checkerboard body before the root is added

The body reads the same original pieces as the site. Its shared
vertices are the named work, feed, and output wires. The two
field words collect the original contributions in coupon order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.TwoSorted.NativeSeamRosterNames SymPlGH.Record.CheckerboardBodyWire PlanarHom.MultiGraph

/-- The root name is absent from all body sockets. -/
theorem bodyRole_present {n : ℕ} (c : BodyCoupon n) (p : Port (.inr c)) :
    (role (.inr c) p).isSome := by
  rcases c with ⟨i,_|_⟩ | i <;> fin_cases p <;> rfl

/-- The named wires of the body. -/
abbrev BodyNamedWire (n : ℕ) := {x : Option (CheckerboardBodyWire n) // x.isSome}

/-- The named wire at a port of a coupon. -/
def bodyRole {n : ℕ} (c : BodyCoupon n) (p : Port (.inr c)) : BodyNamedWire n :=
  ⟨role (.inr c) p,bodyRole_present c p⟩

/-- Expose the underlying unrooted work, feed or output name. -/
def bodyWireEquiv (n : ℕ) : BodyNamedWire n ≃ CheckerboardBodyWire n where
  toFun x := x.val.get x.property
  invFun x := ⟨some x,rfl⟩
  left_inv := by
    rintro ⟨(_|x),h⟩
    · cases h
    · rfl
  right_inv _ := rfl

/-- The body wire equivalence sends a named wire to its underlying wire. -/
theorem bodyWireEquiv_some (n : ℕ) (w : BodyNamedWire n) :
    some (bodyWireEquiv n w) = w.val := congrArg Subtype.val ((bodyWireEquiv n).symm_apply_apply w)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- Drop the root from the original-palette roster without changing
any other local table, port word, or mark row. -/
def bodyNative (n : ℕ) :=
  NativeSeamGraph.ofOrderedPieces (bodyRole (n := n))
    (fun x => shoreSide (rootedNumber side n x.val)) (fun c : BodyCoupon n => pieces D (.inr c))

/-- The private vertices of the body. -/
abbrev BodyPrivate (n : ℕ) := (c : BodyCoupon n) × (bodyNative D n).Private c

/-- The vertices of the body: wires and private vertices. -/
abbrev BodyVertex (n : ℕ) := CheckerboardBodyWire n ⊕ BodyPrivate D n

/-- The vertices of the native body are the body vertices. -/
def bodyVertices (n : ℕ) : (bodyNative D n).Vertex ≃ BodyVertex D n :=
  (bodyWireEquiv n).sumCongr (Equiv.refl _)

/-- The graph of the body. -/
def bodyGraph (n : ℕ) : PlanarHom.MultiGraph (BodyVertex D n) (bodyNative D n).Edge :=
  (bodyNative D n).graph.reindex (bodyVertices D n) (Equiv.refl _)

/-- The shore of a body vertex. -/
def bodyTag (n : ℕ) (v : BodyVertex D n) : Bool :=
  (bodyNative D n).vertexSide ((bodyVertices D n).symm v)

/-- Group the marked contributions in the exact written body order. -/
def bodyWord {M : Type} (n : ℕ) (read : BodyCoupon n → List M) : List M :=
  (List.ofFn (Sum.elim (fun _ => []) read ∘ order n)).tail.flatten

/-- The body word at size `n+1` is the two new coupon words followed by the body word at size `n`
    of the advanced coupons. -/
theorem bodyWord_succ {M : Type} (n : ℕ) (read : BodyCoupon (n+1) → List M) :
    bodyWord (n+1) read =
      read (.inl (0,false)) ++ read (.inl (0,true)) ++ bodyWord n (read ∘ advanceCoupon) := by
  unfold bodyWord
  rw [orderedSuffix_succ]
  simp only [Sum.elim_inl,Sum.elim_inr,List.cons_append,List.nil_append,List.flatten_cons]
  rw [List.append_assoc]
  rfl

/-- The body word at size 0 is the word of the single closing coupon. -/
theorem bodyWord_zero {M : Type} (read : BodyCoupon 0 → List M) :
    bodyWord 0 read = read (.inr 0) := by
  change (read (.inr 0)) ++ [] = _
  rw [List.append_nil]

/-- The left word of a body vertex. -/
def bodyLeftWord (n : ℕ) (v : BodyVertex D n) : List (Fin P.leftFields.length) :=
  bodyWord n (leftPieceWord (seam := bodyRole (n := n))
    (side := fun w => shoreSide (rootedNumber side n w.val))
    (pieces := fun c : BodyCoupon n => pieces D (.inr c)) ((bodyVertices D n).symm v))

/-- The right word of a body vertex. -/
def bodyRightWord (n : ℕ) (v : BodyVertex D n) : List (Fin P.rightFields.length) :=
  bodyWord n (rightPieceWord (seam := bodyRole (n := n))
    (side := fun w => shoreSide (rootedNumber side n w.val))
    (pieces := fun c : BodyCoupon n => pieces D (.inr c)) ((bodyVertices D n).symm v))

/-- The body tag of a local vertex of a coupon is its shore side. -/
theorem bodyTag_local (n : ℕ) (c : BodyCoupon n) (v : (bodyNative D n).Local c) :
    bodyTag D n (bodyVertices D n ((bodyNative D n).vertex c v)) = shoreSide v := by
  unfold bodyTag
  rw [Equiv.symm_apply_apply]
  exact (bodyNative D n).vertex_side c v

end SymPlGH.Record.CheckerboardSiteCoupon
