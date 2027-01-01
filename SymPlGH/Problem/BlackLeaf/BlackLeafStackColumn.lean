module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripFanValue
public import SymPlGH.Problem.Native.NativeBlackLeafTipTrace
public import SymPlGH.Problem.Native.NativeHostFringeStripWords
/-!
# Sum the intermediate tip colours on the actual strip stack

The seam indices of the two aliases stay fixed at each frame.
Summing the intermediate retiring colour gives successive paid
bends of one old decoder, in the original inner-to-outer order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.ProjectedHostCornerContext

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)

/-- The two occupied seam coordinates at every original unary frame. -/
abbrev CornerStackSeams : ProjectedHostCornerContext → Type
  | .hole _ => Unit
  | .strip address _ child => CornerStackSeams child × (directory address).Carrier × (directory address).Carrier
  | .leftFactor _ child _ | .rightFactor _ _ child => CornerStackSeams child

/-- `CornerStackSeams directory context` is finite. -/
instance cornerStackSeamsFintype (context : ProjectedHostCornerContext) :
    Fintype (CornerStackSeams directory context) := by
  induction context with
  | hole => exact inferInstanceAs (Fintype Unit)
  | strip address hints child ih =>
    letI := ih
    exact inferInstanceAs (Fintype (CornerStackSeams directory child × (directory address).Carrier ×
      (directory address).Carrier))
  | leftFactor hints child right ih | rightFactor hints left child ih => exact ih

variable [Nonempty I]
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  {side : Bool} {H : CheckerboardEncoderControl R side (if side then rc else lc) embed}

local notation "Fringe" => NativeHostFringeAt (sources := sources) (one := one) H

end SymPlGH.Record.ProjectedHostCornerContext
