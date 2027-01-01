module

public import SymPlGH.Problem.CableRooted

/-!
# The rooted compilation of a palette of drawn signatures of width `w`

`RootedCableCompile` is the rooted compilation for signatures whose
arguments are `w`-tuples of colours: a polynomial-time writer of connected
plane rooted graphs whose rooted value at `c₀` is the Holant value of the
palette restricted to the arguments all of whose strands lie in the block of
`c₀`. The drawn palette has it (`rootedCableCompileOn`); at `w = 1` it is the
rooted compilation `RootedHolantCompile` (`rootedHolantCompileOn_of_cable_one`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Cable

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact SymPlGH.Bridge PlanarCounting.Statement SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Ordinary
open scoped Classical

/-- **The rooted compilation of width `w`.** -/
structure RootedCableCompile {d w : ℕ} {C B : Type} (good : MixedCode → Prop) (pal : Presentation d)
    (F : ExactFieldPresentation) [Fintype C] {b : ℕ}
    (M : Fin b → Matrix C C F.K) (ι : pal.K →+* F.K) (colour : Fin d ≃ (Fin w → C)) (blockOf : C → B) where
  writer : SymPlGH.Complexity.Structured.Program (PlaneInput pal) (ℕ × MixedCode)
    (planeInputBitEncoding pal) (BitEncoding.nat.prod MixedCode.encoding).toFinEncoding
  valid : ∀ input, RootedValid b (writer.run input) ∧ good (writer.run input).2
  value : ∀ (input : PlaneInput pal) (c₀ : C),
    rootedClassValue M id c₀ (writer.run input) =
      ι (holant (restrictBlockBy pal.palette (fun x => ∀ s, blockOf (colour x s) = blockOf c₀)) input.val)

variable {d b w : ℕ} (pal : Presentation d) {F : ExactFieldPresentation}
variable {C Bk : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt : Fin b)

/-- The rooted compiled graph of a code: the network with the free root of its cable. -/
abbrev rootedCableGraph (code : RawCode) : MixedCode :=
  rootedGraph (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) (cableRight pal drawRight) tie bt
    (cableCode w code)

variable (good : MixedCode → Prop)
variable (hgood : ∀ code : RawCode, code.WellFormed pal.palette → code.IsPlane →
  good (rootedCableGraph pal drawLeft drawRight tie bt code))
variable (blockOf : C → Bk) (hbt : ∀ x y, M bt x y = if blockOf x = blockOf y then 1 else 0)
variable (blockLocal : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
  (∃ p s p' s', blockOf (colour (x p) s) ≠ blockOf (colour (x p') s')) → σ.table x = 0)
variable (hconnL : ∀ i, PortConnected (drawLeft i).graph) (hconnR : ∀ i, PortConnected (drawRight i).graph)

end SymPlGH.Cable
