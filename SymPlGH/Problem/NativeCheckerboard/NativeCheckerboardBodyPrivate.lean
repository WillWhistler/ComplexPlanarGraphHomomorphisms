module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteBodyEdges

/-!
# Group the private vertices of a checkerboard step

Each of the new split, new head, and relocated tail retains its
own private vertices. Equality of the original physical contours
provides the same partition into ports and private vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {m n : ℕ} {V W : Type}

/-- An exact transport of all ports restricts to the complement. -/
def privatePortEquiv (ports : Fin m ↪ V) (other : Fin n ↪ W) (move : V ≃ W)
    (order : Fin m ≃ Fin n) (read : ∀ i, move (ports i) = other (order i)) :
    {v : V // v ∉ Set.range ports} ≃ {w : W // w ∉ Set.range other} :=
  move.subtypeEquiv (fun v => not_congr (by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨order i,(read i).symm⟩
    · rintro ⟨j,port⟩
      obtain ⟨i,rfl⟩ := order.surjective j
      exact ⟨i,move.injective ((read i).trans port)⟩))

end SymPlGH.TwoSorted

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The split coupon of the next body. -/
abbrev splitCoupon (n : ℕ) : BodyCoupon (n+1) := .inl (0,false)
/-- The first head coupon of the next body. -/
abbrev firstHeadCoupon (n : ℕ) : BodyCoupon (n+1) := .inl (0,true)

/-- The split gadget. -/
abbrev splitAtom (n : ℕ) := (D.splitAt n).gadget
/-- The head gadget. -/
abbrev headAtom := D.head.gadget

/-- The split gadget inside the next body. -/
def splitCopy (n : ℕ) :
    FieldedIncidenceEquiv (splitAtom D n).input ((bodyNative D (n+1)).input (splitCoupon n)) :=
  sameLocalInput (congrArg Prod.fst (physicalRead_split D n).symm)

/-- The head gadget inside the next body. -/
def firstHeadCopy (n : ℕ) :
    FieldedIncidenceEquiv (headAtom D).input ((bodyNative D (n+1)).input (firstHeadCoupon n)) :=
  sameLocalInput (congrArg Prod.fst (physicalRead_firstHead D n).symm)

/-- The split copy sends the `p`-th port of the split atom to the `p`-th port of the split coupon
    in the next body. -/
theorem splitCopy_port (n : ℕ) (p : Fin 6) :
    (splitCopy D n).incidence.vertex ((splitAtom D n).ports p) =
      (bodyNative D (n+1)).ports (splitCoupon n) p :=
  sameRead_port D (splitAtom D n) _ (physicalRead_split D n) (Equiv.refl (Fin 6)) (fun _ => rfl) p

/-- The first head copy sends the `p`-th port of the head atom to the `p`-th port of the first head
    coupon in the next body. -/
theorem firstHeadCopy_port (n : ℕ) (p : Fin 5) :
    (firstHeadCopy D n).incidence.vertex ((headAtom D).ports p) =
      (bodyNative D (n+1)).ports (firstHeadCoupon n) p :=
  sameRead_port D (headAtom D) _ (physicalRead_firstHead D n) (Equiv.refl (Fin 5)) (fun _ => rfl) p

/-- The private vertices of the split gadget in the next body. -/
def splitPrivate (n : ℕ) : (splitAtom D n).PrivateVertex ≃ (bodyNative D (n+1)).Private (splitCoupon n) :=
  privatePortEquiv (splitAtom D n).ports ((bodyNative D (n+1)).ports (splitCoupon n))
    (splitCopy D n).incidence.vertex (Equiv.refl (Fin 6)) (splitCopy_port D n)

/-- The private vertices of the head gadget in the next body. -/
def firstHeadPrivate (n : ℕ) : (headAtom D).PrivateVertex ≃ (bodyNative D (n+1)).Private (firstHeadCoupon n) :=
  privatePortEquiv (headAtom D).ports ((bodyNative D (n+1)).ports (firstHeadCoupon n))
    (firstHeadCopy D n).incidence.vertex (Equiv.refl (Fin 5)) (firstHeadCopy_port D n)

/-- The private vertices of a coupon in the next body. -/
def advancePrivate (n : ℕ) (c : BodyCoupon n) :
    (bodyNative D n).Private c ≃ (bodyNative D (n+1)).Private (advanceCoupon c) :=
  privatePortEquiv ((bodyNative D n).ports c) ((bodyNative D (n+1)).ports (advanceCoupon c))
    (advanceLocalIncidence D c).incidence.vertex (advancePort c) (advanceLocalIncidence_port D c)

/-- A sum of two types as a sigma type over `Bool`. -/
def fromBoolSummands (T : Bool → Type) : T false ⊕ T true ≃ (b : Bool) × T b :=
  (Equiv.sumEquivSigmaBool (T false) (T true)).trans
    (Equiv.sigmaCongrRight (fun b => by cases b <;> exact Equiv.refl _))

def firstPrivate (n : ℕ) :
    (splitAtom D n).PrivateVertex ⊕ (headAtom D).PrivateVertex ≃
      (b : Bool) × (bodyNative D (n+1)).Private (.inl (0,b)) :=
  ((splitPrivate D n).sumCongr (firstHeadPrivate D n)).trans
    (fromBoolSummands (fun b => (bodyNative D (n+1)).Private (.inl (0,b))))

/-- The three disjoint private groups fill the complete new body. -/
def stepPrivate (n : ℕ) :
    (splitAtom D n).PrivateVertex ⊕ ((headAtom D).PrivateVertex ⊕ BodyPrivate D n) ≃ BodyPrivate D (n+1) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((firstPrivate D n).sumCongr (Equiv.sigmaCongrRight (advancePrivate D n))).trans
      ((Equiv.sumSigmaDistrib ((bodyNative D (n+1)).Private ∘ stepCoupons n)).symm.trans
         (Equiv.sigmaCongrLeft (stepCoupons n))))

/-- Private split vertices belong to the split coupon. -/
@[simp] theorem stepPrivate_split (n : ℕ) (v : (splitAtom D n).PrivateVertex) :
    stepPrivate D n (.inl v) = ⟨splitCoupon n,splitPrivate D n v⟩ := rfl

/-- Private head vertices belong to the first head coupon. -/
@[simp] theorem stepPrivate_head (n : ℕ) (v : (headAtom D).PrivateVertex) :
    stepPrivate D n (.inr (.inl v)) = ⟨firstHeadCoupon n,firstHeadPrivate D n v⟩ := rfl

/-- Private tail vertices belong to their advanced coupon. -/
@[simp] theorem stepPrivate_tail (n : ℕ) (c : BodyCoupon n) (v : (bodyNative D n).Private c) :
    stepPrivate D n (.inr (.inr ⟨c,v⟩)) = ⟨advanceCoupon c,advancePrivate D n c v⟩ := rfl

/-- The two newly inserted blocks name exactly the first two groups
of edge occurrences, followed by all old tail occurrences. -/
def stepOccurrenceEdges (n : ℕ) :
    (splitAtom D n).OldEdge ⊕ ((headAtom D).OldEdge ⊕ (bodyNative D n).Edge) ≃ (bodyNative D (n+1)).Edge :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((((splitCopy D n).incidence.edge.sumCongr (firstHeadCopy D n).incidence.edge).trans
      (fromBoolSummands (BodyLocalEdge D (n+1) ∘ fun b => .inl (0,b)))).sumCongr (Equiv.refl _)).trans
        (stepEdges D n))

end SymPlGH.Record.CheckerboardSiteCoupon
