module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipArcWord

/-!
# The counted group at a swept right tip

The host group stays at its original address. Only the transported
tip word is appended before using the uniform counit on both.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner Matrix
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Entry" => NativeFringeEntry sources one V
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
