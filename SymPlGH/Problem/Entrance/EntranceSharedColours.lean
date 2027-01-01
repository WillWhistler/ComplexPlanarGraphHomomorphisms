module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import SymPlGH.Problem.NativeSeam.NativeSeamCouponTensor

/-!
# Separate old colours and the four bank colours at each midpoint

The one native shared assignment names every original fine lane and
both bank inputs at each original midpoint. These finite coordinates
retain the original shore and keep the different occurrences distinct.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {l r : ℕ} {P : Presentation l r} {C E : Type} {Port : C → Type} {width : E × Bool → ℕ}
  (N : NativeSeamGraph P Port (EntranceSharedRail width))
  (bankSide : ∀ e b i, N.side (.inr (e,b,i)) = b)

abbrev EntranceSharedColours.Old (b : Bool) := {w : EntranceFineLane width // N.side (.inl w) = b}
open EntranceSharedColours

/-- A colouring of the old rails. -/
abbrev EntranceOldAssignment := (Old N false → Fin l) × (Old N true → Fin r)

/-- A colouring of the four bank rails of each edge. -/
abbrev EntranceBankAssignment := E → (Fin 2 → Fin r) × (Fin 2 → Fin l)

def typedWire (b : Bool) : Old N b ⊕ (E × Fin 2) → N.TypedWire b
  | .inl w => ⟨.inl w.val,w.property⟩
  | .inr (e,i) => ⟨.inr (e,b,i),bankSide e b i⟩

def splitTypedWire (b : Bool) : Old N b ⊕ (E × Fin 2) ≃ N.TypedWire b :=
  Equiv.ofBijective (typedWire N bankSide b) ⟨by
    rintro (a | ⟨e,i⟩) (a' | ⟨e',i'⟩) eq
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq)))
    · exact (Sum.inl_ne_inr (congrArg Subtype.val eq)).elim
    · exact (Sum.inr_ne_inl (congrArg Subtype.val eq)).elim
    · exact congrArg Sum.inr (congrArg (fun p : E × Bool × Fin 2 => (p.1,p.2.2))
        (Sum.inr.inj (congrArg Subtype.val eq))),by
    rintro ⟨(w | ⟨e,s,i⟩),side⟩
    · exact ⟨.inl ⟨w,side⟩,rfl⟩
    · have same : s = b := (bankSide e s i).symm.trans side
      subst s
      exact ⟨.inr (e,i),rfl⟩⟩

def splitFunctions (b : Bool) (X : Type) :
    (N.TypedWire b → X) ≃ ((Old N b → X) × (E × Fin 2 → X)) :=
  (((splitTypedWire N bankSide b).symm).arrowCongr (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

def collectBanks :
    (((Old N false → Fin l) × (E × Fin 2 → Fin l)) × ((Old N true → Fin r) × (E × Fin 2 → Fin r))) ≃
      EntranceOldAssignment N × EntranceBankAssignment (l := l) (r := r) (E := E) where
  toFun a := ((a.1.1,a.2.1),fun e => (fun i => a.2.2 (e,i),fun i => a.1.2 (e,i)))
  invFun a := ((a.1.1,fun (e,i) => (a.2 e).2 i),(a.1.2,fun (e,i) => (a.2 e).1 i))
  left_inv a := by rcases a with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv a := by
    refine Prod.ext rfl ?_
    funext e
    exact Prod.ext rfl rfl

/-- Split the assignment over all shared vertices into the old
half-lane colours and two actual bank pairs at each original midpoint. -/
def entranceSharedColourChart :
    N.SharedAssignment ≃ EntranceOldAssignment N × EntranceBankAssignment (l := l) (r := r) (E := E) :=
  ((splitFunctions N bankSide false (Fin l)).prodCongr (splitFunctions N bankSide true (Fin r))).trans (collectBanks N)

variable (a : EntranceOldAssignment N) (b : EntranceBankAssignment (l := l) (r := r) (E := E))

private abbrev state := (entranceSharedColourChart N bankSide).symm (a,b)

end SymPlGH.TwoSorted.NativeSourceOneRoster
