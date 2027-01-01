module

public import SymPlGH.Problem.NativeField.NativeFieldEnvelopeOnAtoms
public import SymPlGH.Problem.Native.NativeSaturatedKrausRange

/-!
# Field occupancy in the selected reader chart

The calibrated projection of the original field channel keeps
its class range. The selected carried atoms then give the
coordinates of every occupied column in that same range.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I A : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.NativeUniformCodeModel

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH SymPlGH.Envelope
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (C : NativeUniformCodeModel R false (leftFieldHostColours q) embed)
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "V" => fieldCurrentHost conj A B f
local notation "Atom" => Fin C.split.blockCount

end SymPlGH.TwoSorted.FieldReaderCycle
