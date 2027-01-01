module

public import SymPlGH.Problem.Native.NativeSaturatedReader
public import SymPlGH.Core.MixedProbeAtomCarry

/-!
# The left read carried by the native right reader

The literal reader is calibrated on the atom lines. Linearity
extends that read to every matrix in the saturated current.
The own probe passage then gives the corresponding left read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "P₀" => C.split.codeAtom

omit [Fintype I] [DecidableEq I] in
private theorem entries_sum {J : Type} [Fintype J] (X : J → Matrix I I ℂ) :
    entries (∑ j, X j) = ∑ j, entries (X j) := by
  funext p
  simp only [entries,Matrix.sum_apply,Finset.sum_apply]

end SymPlGH.TwoSorted.NativeUniformCodeModel
