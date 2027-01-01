module

public import SymPlGH.Problem.Native.NativeCopyCutCensus

/-!
# The measured boundary of a paid COPY region
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire : Type} {Port : Site → Type} {A : NativeSeamPlacement R Port Wire}

/-- Name the full boundary of the connected paid COPY footprint by its
incoming root socket and its ordered outward arm occurrences. -/
structure MeasuredCopyBoundary (A : NativeSeamPlacement R Port Wire) (side : Bool) (arms : ℕ) where
  inventory : A.MeasuredCopyInventory side
  name : Option (Fin arms) → Wire × Bool
  order : Option (Fin arms) ≃ A.CutSocket (inventory.region : Set Site)
  at_name : ∀ i, ((order i).val.1.val,(order i).val.2) = name i
  rootAt : (A.ends.symm (name none)).1 = inventory.root

namespace MeasuredCopyBoundary

variable {side : Bool} {arms : ℕ} (old : A.MeasuredCopyBoundary side arms)

def socketName {chosen : Set Site} (p : A.CutSocket chosen) : Wire × Bool := (p.val.1.val,p.val.2)

theorem socketName_injective {chosen : Set Site} :
    Function.Injective (socketName (A := A) (chosen := chosen)) := by
  intro a b same
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun p : Wire × Bool => p.2) same)

/-- A complete directed cut census on the same original sockets constructs
the boundary equivalence, keeping the given arm ranks. -/
def ofCensus (inventory : A.MeasuredCopyInventory side) (name : Option (Fin arms) → Wire × Bool)
    (distinct : Function.Injective name)
    (complete : ∀ p, A.IsCutEnd inventory.region p ↔ ∃ i, name i = p)
    (rootAt : (A.ends.symm (name none)).1 = inventory.root) : A.MeasuredCopyBoundary side arms := by
  let marks (i : Option (Fin arms)) : A.CutSocket (inventory.region : Set Site) :=
    ((complete (name i)).mpr ⟨i,rfl⟩).socket
  refine ⟨inventory,name,Equiv.ofBijective marks ⟨?_,?_⟩,fun _ => rfl,rootAt⟩
  · intro i j same
    exact distinct (congrArg socketName same)
  · intro p
    obtain ⟨i,here⟩ := (complete (socketName p)).mp (cutSocket_isCutEnd p)
    exact ⟨i,socketName_injective here⟩

/-- Every named boundary port of the measured COPY is on its side. -/
theorem shore (i : Option (Fin arms)) : A.shore (old.name i).1 = side := by
  let port := A.ends.symm (old.name i)
  have cut : A.IsCutEnd old.inventory.region (old.name i) := old.at_name i ▸ cutSocket_isCutEnd (old.order i)
  have inside : port.1 ∈ old.inventory.region := cut.1
  have grade := (old.inventory.tile ⟨port.1,inside⟩).grade port.2
  change A.shore (A.ends ⟨port.1,port.2⟩).1 = side at grade
  have same : (⟨port.1,port.2⟩ : Sigma Port) = port := by cases port; rfl
  rw [same,A.ends.apply_symm_apply] at grade
  exact grade

/-- This boundary uses the actual paid tile units and exact root socket. -/
theorem paid [Fintype Site] [Fintype Wire] :
    PaidCopyRegion (old.order none) side old.inventory.scale :=
  old.inventory.paid _ ((congrArg (fun p => (A.ends.symm p).1) (old.at_name none)).trans old.rootAt)

variable {T Z : Type} {Other : T → Type} {B : NativeSeamPlacement R Other Z} {edited : Set Site}
  (keep : RetainedFactors A B edited) (live : ∀ s ∈ old.inventory.region, s ∉ edited)
  (ports : keep.ReadsPorts) (ends : keep.ReadsEnds)

/-- Unrelated replacements keep the full paid footprint and every named
boundary occurrence on the original retained connectors. -/
def retain : B.MeasuredCopyBoundary side arms where
  inventory := old.inventory.retain keep live ports
  name := keep.endName ∘ old.name
  order := old.order.trans (old.inventory.retainCutSockets keep live ports ends)
  at_name i := (old.inventory.retainCutSockets_name keep live ports ends (old.order i)).trans
    (congrArg keep.endName (old.at_name i))
  rootAt := by
    change (B.ends.symm (keep.endName (old.name none))).1 = (old.inventory.retain keep live ports).root
    rw [keep.owner_atEndName ports _ (live _ (old.rootAt.symm ▸ old.inventory.rootIn))]
    exact congrArg keep.site (Subtype.ext old.rootAt)

end MeasuredCopyBoundary
end SymPlGH.TwoSorted.NativeSeamPlacement
