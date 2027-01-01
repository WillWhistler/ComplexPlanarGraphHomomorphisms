module

public import SymPlGH.Problem.Projected.ProjectedHostProductCut
public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement

/-!
# The named seams between consecutive placed host factors
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- Consecutive factors meet two actual sockets of a local tile,
or are joined by a named connector in either direction. -/
inductive HostSocketLink : (Wire × Bool) → (Wire × Bool) → Type
  | tile (site : C) (first last : Port site) :
      HostSocketLink (A.ends ⟨site,first⟩) (A.ends ⟨site,last⟩)
  | connector (wire : Wire) (forward : Bool) :
      HostSocketLink (wire,forward) (wire,!forward)
  | join {first middle last : Wire × Bool} :
      HostSocketLink first middle → HostSocketLink middle last → HostSocketLink first last

namespace HostSocketLink

variable {A} {p q : Wire × Bool}

/-- Every intermediate site of the directed host path lies outside
this cut. In particular, a connector retains both of its ends. -/
def Avoids (selected : Set C) : {p q : Wire × Bool} → A.HostSocketLink p q → Prop
  | _, _, .tile site _ _ => site ∉ selected
  | _, _, .connector wire _ => ∀ b, (A.ends.symm (wire,b)).1 ∉ selected
  | _, _, .join first last => first.Avoids selected ∧ last.Avoids selected

end HostSocketLink

end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.Record

open SymPlGH.TwoSorted

/-- The vacant identity has no placed ports. Every other factor,
including a whole unary strip, keeps its position and its operand. -/
def occupiedProjectedHostFactors (factors : List ProjectedHostTree) : List ProjectedHostTree :=
  factors.filter fun
    | .leaf none _ => false
    | _ => true

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- The two exposed sockets of each occurrence in the literal
product order. A neighboring pair retains its actual joining
tile or connector on the same placement. -/
structure PlacedHostFactorRow (factors : List ProjectedHostTree) where
  sockets : Fin factors.length → (Wire × Bool) × (Wire × Bool)
  link : ∀ (i : Fin factors.length) (next : i.val+1 < factors.length),
    A.HostSocketLink (sockets i).2 (sockets ⟨i.val+1,next⟩).1

namespace PlacedHostFactorRow

variable {A} {before middle after : List ProjectedHostTree}

end PlacedHostFactorRow

namespace ProjectedHostDegreeTwoCut

variable {A} {tree : ProjectedHostTree} {leading centre following : LiveHostProjectorMark}

end ProjectedHostDegreeTwoCut
end SymPlGH.Record
