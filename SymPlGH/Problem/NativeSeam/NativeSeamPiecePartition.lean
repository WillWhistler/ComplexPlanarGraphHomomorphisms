module

public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement

/-!
# Split a placed site into its disjoint drawn pieces
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open PlanarCounting.Statement (toPlanarHomGraph)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y : Type} {Port : C → Type} {NewPort : Y → Type}
  (A : NativeSeamPlacement R Port Wire) (site : C)

abbrev selectedSet (site : C) : Set C := (({site} : Finset C) : Set C)

/-- At a site without a closed seam, every local socket is exactly
one old directed exterior end. -/
def portsOfSingletonCut (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selectedSet site)) :
    Port site ≃ A.CutSocket (selectedSet site) := by
  let name (p : Port site) : A.CutSocket (selectedSet site) :=
    ⟨(⟨A.seam site p,out p⟩,(A.ends ⟨site,p⟩).2),by
      change (A.ends.symm ((A.ends ⟨site,p⟩).1,(A.ends ⟨site,p⟩).2)).1 ∈ (selectedSet site)
      rw [Prod.mk.eta,A.ends.symm_apply_apply]
      exact Finset.mem_singleton_self _⟩
  refine Equiv.ofBijective name ⟨?_,?_⟩
  · intro p q equal
    have same := A.ends.injective (congrArg (fun x : A.CutSocket (selectedSet site) => (x.val.1.val,x.val.2)) equal)
    exact eq_of_heq ((Sigma.mk.inj_iff.mp same).2)
  · intro b
    rcases reads : A.ends.symm (b.val.1.val,b.val.2) with ⟨c,p⟩
    have inside : c ∈ (selectedSet site) := by
      have atSite := b.property
      rw [reads] at atSite
      exact atSite
    have atSite : c = site := Finset.mem_singleton.mp inside
    subst c
    refine ⟨p,?_⟩
    have endRead : A.ends ⟨site,p⟩ = (b.val.1.val,b.val.2) := reads ▸ A.ends.apply_symm_apply _
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun e : Wire × Bool => e.1) endRead)
    · exact congrArg (fun e : Wire × Bool => e.2) endRead

/-- When no port of a site is internal to the singleton cut, the cut socket of each port has the
    end of that port. -/
@[simp] theorem portsOfSingletonCut_read
    (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selectedSet site)) (p : Port site) :
    let b := A.portsOfSingletonCut site out p
    (b.val.1.val,b.val.2) = A.ends ⟨site,p⟩ := rfl

variable (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (selectedSet site))
  (names : (Σ c, NewPort c) ≃ Port site)

variable (tiles : ∀ c : Y, NativeOrderedRailPiece R (NewPort c) (A.shore ∘ A.seam site ∘ fun p => names ⟨c,p⟩))
  (draws : ∀ c, PlaneDrawing (toPlanarHomGraph ((tiles c).gadget.input.graph.val.toGraph
    (Classical.choose (tiles c).gadget.input.graph.property))))
  (fits : ∀ c, (draws c).support ⊆ A.placement.region site)
  (separate : Pairwise fun c d => Disjoint (draws c).support (draws d).support)
  (sockets : ∀ c p, (draws c).point ((tiles c).ports p) =
    (A.placement.piece site).point (A.graph.ports site (names ⟨c,p⟩)))

end SymPlGH.TwoSorted.NativeSeamPlacement
