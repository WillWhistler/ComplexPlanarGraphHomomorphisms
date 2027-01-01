module

public import SymPlGH.Problem.Marked.MarkedCableRoute
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapPermutationRoute
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord
public import SymPlGH.Core.Finite.FiniteCopyCablePermutation

/-!
# Native cable permutations and one COPY per strand

A supplied neutral two-wire crossing implements each adjacent
transposition. The route word uses fixed straight strands to retain
the unaffected positions. Parallel copies initially interleave
their paired outputs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedCableRoute

open SymPlGH.Bridge SymPlGH.Core
open scoped Classical BigOperators

variable {l r d : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {F : Type} [Field F] {embed : P.field.K →+* F}
  {read write : Fin d → (Fin l ⊕ Fin r) → F}
local notation "Logical(" n ")" => (Fin n → Fin d)

/-- Parallel placement of the same actual straight strand. -/
def identities
    (straight : MarkedCableRoute R side embed read write (id : Logical(1) → Logical(1))) :
    (n : ℕ) → MarkedCableRoute R side embed read write (id : Logical(n) → Logical(n))
  | 0 => MarkedCableRoute.empty R side embed read write
  | n+1 => by
      have same : cableParallelRoute (id : Logical(n) → Logical(n)) (id : Logical(1) → Logical(1)) = id := by
        funext x
        exact Fin.append_castAdd_natAdd
      exact same ▸ (identities straight n).parallel straight

/-- Pad the actual crossing at the selected position of the cable. -/
def adjacent
    (straight : MarkedCableRoute R side embed read write (id : Logical(1) → Logical(1)))
    (crossing : MarkedCableRoute R side embed read write (fun x : Logical(2) => x ∘ Fin.rev))
    {n : ℕ} (slot : AdjacentCableSlot n) :
    MarkedCableRoute R side embed read write (slot.assignment (d := d)) := by
  cases slot with
  | mk left right width =>
      cases width
      exact ((identities straight left).parallel crossing).parallel (identities straight right)

end SymPlGH.TwoSorted.MarkedCableRoute
