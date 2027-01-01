module

public import SymPlGH.Problem.Marked.MarkedProbeAttachment
public import SymPlGH.Problem.Marked.MarkedTemplateTyping
public import PlanarHom.PlaneDrawingEdgeless

/-!
# Component values through an actual bipartite bridge

The bridge only needs a constant nonzero entry within a component across
opposite shores. The reserved root domain of each joined piece removes
all unused same-shore entries before the component sum is factored.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedRootedClass

open SymPlGH.IsingAmbient SymPlGH.TwoSorted
open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PrescribedDomains TypedGadgetAppend
open scoped Classical BigOperators

variable {C I K : Type} [Fintype C] [CommSemiring K] {b u : ℕ}

/-- The weighted component contribution is selected at the literal root,+with every ordinary and reserved unary row retained. -/
def markedAtRoot (M : Fin b → Matrix C C K) (U : Fin u → C → K) (classOf : C → I)
    (sector : I) (g : MixedCode) (root : Fin g.vertices) : K :=
  ∑ colour : Fin g.vertices → C, if classOf (colour root) = sector then factor g M U colour else 0

/-- Nonzero assignment weight requires the prescribed colour set at the root. -/
def RootSupported (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (g : MixedCode) (root : Fin g.vertices) (S : Set C) : Prop :=
  ∀ a : Fin g.vertices → C, a root ∉ S → factor g M U a = 0

/-- The joined graph still reads the original host domain at its original
root. This needs no condition on the bridge entries. -/
theorem RootSupported.attachMarkedProbe (M : Fin b → Matrix C C K) (U : Fin u → C → K)
    (host : MixedCode) (hostPlanar : host.PlanarValid b u) (root : Fin host.vertices) (S : Set C)
    (probe : MarkedProbe b u) (bridge : Fin b)
    (hostSupport : RootSupported M U host root S) :
    RootSupported M U (attachMarkedProbe probe bridge (root.val, host)) (Fin.castAdd probe.code.vertices root) S := by
  intro a outside
  let hostColour := fun v : Fin host.vertices => a (Fin.castAdd probe.code.vertices v)
  let probeColour := fun v : Fin probe.code.vertices => a (Fin.natAdd host.vertices v)
  have split : a = mergeColor hostColour probeColour := by
    funext v
    induction v using Fin.addCases with
    | left v => exact (mergeColor_left hostColour probeColour v).symm
    | right v => exact (mergeColor_right hostColour probeColour v).symm
  rw [split]
  refine (factor_attachMarkedProbe_mergeColor probe bridge host hostPlanar root M U hostColour probeColour).trans ?_
  rw [hostSupport hostColour outside, zero_mul]

end SymPlGH.MixedRootedClass
