module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyStepMaps

/-!
# Original vertices of each coupon in a checkerboard body

Within one coupon, distinct local vertices keep distinct
addresses. The head and tail also have disjoint image inside the
right product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The split address map is injective. -/
theorem splitAddress_injective (n : ℕ) : Function.Injective (splitAddress D n) :=
  (stepVertexNames D n).injective.comp
    (stepPlacement n (splitAtom D n).PrivateVertex (RightPrivate D n)).left.injective

/-- The right address map is injective. -/
theorem rightAddress_injective (n : ℕ) : Function.Injective (rightAddress D n) :=
  (stepVertexNames D n).injective.comp
    (((successor n).injective.comp Sum.inr_injective).sumMap Sum.inr_injective)

/-- The head address map is injective. -/
theorem headAddress_injective (n : ℕ) : Function.Injective (headAddress D n) :=
  (rightAddress_injective D n).comp (Sum.inl_injective.sumMap Sum.inl_injective)

/-- The tail address map is injective. -/
theorem tailAddress_injective (n : ℕ) : Function.Injective (tailAddress D n) :=
  (rightAddress_injective D n).comp (Sum.inr_injective.sumMap Sum.inr_injective)

/-- Head addresses and tail addresses are disjoint. -/
theorem headAddress_ne_tail (n : ℕ) (v : HeadWire ⊕ HeadPrivate D) (w : BodyVertex D n) :
    headAddress D n v ≠ tailAddress D n w := by
  intro equal
  have hit := rightAddress_injective D n equal
  rcases v with _ | _ <;> rcases w with _ | _ <;> cases hit

private theorem initial_role : Function.Injective (bodyRole (.inr (0 : Fin 1) : BodyCoupon 0)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem injective_of_read {V W X : Type} {f : W → X} {read : V → X}
    (copy : V ≃ W) (unique : Function.Injective read) (same : ∀ v, f (copy v) = read v) :
    Function.Injective f := by
  intro x y equal
  obtain ⟨p,rfl⟩ := copy.surjective x
  obtain ⟨q,rfl⟩ := copy.surjective y
  exact congrArg copy (unique ((same p).symm.trans (equal.trans (same q))))

/-- Local addresses are injective. -/
theorem localAddress_injective : ∀ n c, Function.Injective (localAddress D n c)
  | 0, .inl (i,_) => i.elim0
  | 0, .inr i => by
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    exact (bodyVertices D 0).injective.comp
      ((bodyNative D 0).vertex_injective_of_seams (.inr 0) initial_role)
  | n+1, c => by
    obtain ⟨i,rfl⟩ := (stepCoupons n).surjective c
    rcases i with (_|_) | c
    · let copy := ((splitAtom D n).seamPieceNumber (a := 2) (b := 4)).trans (splitCopy D n).incidence.vertex
      exact injective_of_read copy (splitAddress_injective D n) (fun p => (splitAddress_local D n p).symm)
    · exact injective_of_read (firstHeadCopy D n).incidence.vertex
        ((headAddress_injective D n).comp (headAddresses D).injective) (fun p => (headAddress_local D n p).symm)
    · exact injective_of_read (advanceLocalIncidence D c).incidence.vertex
        ((tailAddress_injective D n).comp (localAddress_injective n c)) (fun p => (tailAddress_local D n c p).symm)

end SymPlGH.Record.CheckerboardSiteCoupon
