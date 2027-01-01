module

public import SymPlGH.Problem.Native.NativeCopyInventoryRetention
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFork
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds

/-!
# The named boundary of a retained COPY region
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open Set
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {Site Wire S W : Type} {Port : Site → Type} {Other : S → Type}
  {A : NativeSeamPlacement R Port Wire} {B : NativeSeamPlacement R Other W}

def NativeCopyCutCensus.mate {Z : Type} (endName : Z × Bool) : Z × Bool :=
  (endName.1,!endName.2)
open NativeCopyCutCensus

private theorem mate_involutive {Z : Type} : Function.Involutive (mate (Z := Z)) := by
  rintro ⟨w,b⟩
  exact Prod.ext rfl (Bool.not_not b)

/-- A named end is on the cut exactly when its own tile is
selected and the mate's tile is retained outside. -/
def IsCutEnd (A : NativeSeamPlacement R Port Wire) (region : Finset Site) (e : Wire × Bool) : Prop :=
  (A.ends.symm e).1 ∈ region ∧ (A.ends.symm (mate e)).1 ∉ region

/-- A cut socket uses the same directed name and original wire. -/
def IsCutEnd.socket {region : Finset Site} {e : Wire × Bool} (h : A.IsCutEnd region e) :
    A.CutSocket (region : Set Site) :=
  ⟨(⟨e.1,fun internal => h.2 (internal (!e.2))⟩,e.2),h.1⟩

/-- Every cut socket of a region is a cut end. -/
theorem cutSocket_isCutEnd {region : Finset Site} (b : A.CutSocket (region : Set Site)) :
    A.IsCutEnd region (b.val.1.val,b.val.2) := by
  refine ⟨b.property,?_⟩
  intro far
  apply b.val.1.property
  intro d
  cases h : b.val.2 <;> cases d
  · simpa only [h] using b.property
  · simpa only [mate,h,Bool.not_false,Finset.mem_coe] using far
  · simpa only [mate,h,Bool.not_true,Finset.mem_coe] using far
  · simpa only [h] using b.property

namespace LocatedFactor

private theorem socket_atOwner (d : Σ c, Port c) {c : Site} (same : d.1 = c) :
    (⟨c,same ▸ d.2⟩ : Σ n, Port n) = d := by
  cases d
  cases same
  rfl

/-- A measured factor orders every original socket of its tile. -/
theorem exists_pin_of_owner {n : ℕ} {word : Fin n → Bool} {gadget : ResidueBoundaryGadget R word}
    (F : A.LocatedFactor gadget) {e : Wire × Bool} (atSite : (A.ends.symm e).1 = F.site) :
    ∃ j, F.atPin j = e := by
  let d := A.ends.symm e
  have same : d.1 = F.site := atSite
  obtain ⟨j,rank⟩ := F.measured.order.surjective (same ▸ d.2)
  refine ⟨j,?_⟩
  change A.ends ⟨F.site,F.measured.order j⟩ = e
  rw [rank,← A.ends.apply_symm_apply e]
  apply congrArg A.ends
  exact socket_atOwner d same

end LocatedFactor

namespace MeasuredCopyInventory

variable {side : Bool} {edited : Set Site}
  (old : A.MeasuredCopyInventory side) (keep : RetainedFactors A B edited)
  (live : ∀ s ∈ old.region, s ∉ edited) (ports : keep.ReadsPorts) (ends : keep.ReadsEnds)

include ends in
private theorem exists_oldEnd_of_retain {e : W × Bool}
    (h : (B.ends.symm e).1 ∈ (old.retain keep live ports).region) :
    ∃ p, (A.ends.symm p).1 ∈ old.region ∧ e = keep.endName p := by
  obtain ⟨u,site⟩ := (old.mem_retain_iff keep live ports _).mp h
  let leaf := old.tile u
  let F : A.LocatedFactor leaf.gadget := ⟨u.val,leaf.measured⟩
  let h := live u.val u.property
  let retained := F.retain keep h
  obtain ⟨j,read⟩ := retained.exists_pin_of_owner site.symm
  refine ⟨F.atPin j,?_,read.symm.trans (F.retain_atPin keep ends h j)⟩
  rw [F.owner_atPin]
  exact u.property

private theorem retainedOwner_iff (ends : keep.ReadsEnds) (e : Wire × Bool) :
    (B.ends.symm (keep.endName e)).1 ∈ (old.retain keep live ports).region ↔
      (A.ends.symm e).1 ∈ old.region := by
  constructor
  · intro found
    obtain ⟨p,inside,same⟩ := old.exists_oldEnd_of_retain keep live ports ends found
    have name : e = p := Prod.ext (keep.wire.injective (congrArg (fun d : W × Bool => d.1) same)) (congrArg (fun d : W × Bool => d.2) same)
    exact name.symm ▸ inside
  · intro inside
    rw [keep.owner_atEndName ports e (live _ inside)]
    exact old.retain_mem keep live ports _ inside

/-- Every surviving COPY tile keeps its whole ordered port row.
Its cut ends therefore keep their names even when an outside
tile at the other end of a connector is refined. -/
theorem cutEnds_afterRetain (ends : keep.ReadsEnds) (e : W × Bool) :
    B.IsCutEnd (old.retain keep live ports).region e ↔ ∃ p, A.IsCutEnd old.region p ∧ e = keep.endName p := by
  have at_name (p : Wire × Bool) :
      B.IsCutEnd (old.retain keep live ports).region (keep.endName p) ↔ A.IsCutEnd old.region p :=
    and_congr (old.retainedOwner_iff keep live ports ends p)
      (not_congr (old.retainedOwner_iff keep live ports ends (mate p)))
  constructor
  · intro boundary
    obtain ⟨p,_,rfl⟩ := old.exists_oldEnd_of_retain keep live ports ends boundary.1
    exact ⟨p,(at_name p).mp boundary,rfl⟩
  · rintro ⟨p,boundary,rfl⟩
    exact (at_name p).mpr boundary

/-- An unrelated measured refinement keeps the complete selected
boundary with the original directions and the retained wire names. -/
def retainCutSockets (ends : keep.ReadsEnds) :
    A.CutSocket (old.region : Set Site) ≃ B.CutSocket ((old.retain keep live ports).region : Set S) := by
  let name (p : A.CutSocket (old.region : Set Site)) := (p.val.1.val,p.val.2)
  let output (b : B.CutSocket ((old.retain keep live ports).region : Set S)) := (b.val.1.val,b.val.2)
  have unchanged (p : A.CutSocket (old.region : Set Site)) :
      B.IsCutEnd (old.retain keep live ports).region (keep.endName (name p)) :=
    (old.cutEnds_afterRetain keep live ports ends _).mpr ⟨name p,cutSocket_isCutEnd p,rfl⟩
  let map (p : A.CutSocket (old.region : Set Site)) := (unchanged p).socket
  refine Equiv.ofBijective map ⟨?_,?_⟩
  · intro p r same
    have exactName := congrArg output same
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (keep.wire.injective (congrArg (fun d : W × Bool => d.1) exactName)))
      (congrArg (fun d : W × Bool => d.2) exactName)
  · intro b
    obtain ⟨p,inside,nameEq⟩ := (old.cutEnds_afterRetain keep live ports ends (output b)).mp
      (cutSocket_isCutEnd b)
    refine ⟨inside.socket,?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun d : W × Bool => d.1) nameEq.symm)) (congrArg (fun d : W × Bool => d.2) nameEq.symm)

/-- A retained cut socket carries the end name of the original socket. -/
theorem retainCutSockets_name (ends : keep.ReadsEnds) (b : A.CutSocket (old.region : Set Site)) :
    let moved := old.retainCutSockets keep live ports ends b
    (moved.val.1.val,moved.val.2) = keep.endName (b.val.1.val,b.val.2) := rfl

section MeasuredFork

variable {leadingWord trailingWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {leadingGadget : ResidueBoundaryGadget R leadingWord} {trailingGadget : ResidueBoundaryGadget R trailingWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor leadingGadget) (trail : A.LocatedFactor trailingGadget)
  (copy : A.LocatedFactor copyGadget)
  (first : copy.atPin (0 : Fin 3) = mate (lead.atPin (1 : Fin 2)))
  (second : trail.atPin (0 : Fin 2) = mate (copy.atPin (2 : Fin 3)))

end MeasuredFork

section Fork

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {colour : Fin q ↪ Fin q ⊕ Fin q} {embed : P.field.K →+* ℂ}
  {control : CheckerboardEncoderControl R side colour embed}
  (lead trail : A.LocatedFactor control.wire.gadget)
  (copy : A.LocatedFactor control.paidHostCopy.placed.gadget)
  (first : copy.atPin (0 : Fin 3) = mate (lead.atPin (1 : Fin 2)))
  (second : trail.atPin (0 : Fin 2) = mate (copy.atPin (2 : Fin 3)))

end Fork

end MeasuredCopyInventory

end SymPlGH.TwoSorted.NativeSeamPlacement
