module

public import SymPlGH.Problem.BlackFace.BlackFaceSiteRailSlots
public import SymPlGH.Problem.Native.NativeRailPieceAddress

/-!
# The actual charged site at its numbered rail ports

The closed source word leaves one signed rail and two matrix
rails at each pair of original occurrences. The physical port
and its current come from the ordered site gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
variable (G : MarkedRectangularOperator R Fin.elim0 word Fin.elim0 current)

/-- The physical output vertices of a marked state with no exposed input. -/
def statePort : Fin n ↪ ShoreVertices G.gadget.input.graph.val :=
  ⟨fun i => G.gadget.ports (Fin.natAdd 0 i),fun i j read =>
    Fin.ext (by
      simpa only [Fin.val_natAdd,Nat.zero_add] using congrArg Fin.val (G.gadget.ports.injective read))⟩

/-- The `i`-th state port is the `i`-th port of the gadget. -/
@[simp] theorem statePort_apply (i : Fin n) :
    G.statePort i = G.gadget.ports (Fin.natAdd 0 i) := rfl

private theorem siteShore_eq_triples (site target : Bool) (n : ℕ) :
    checkerboardSiteShore site target n = checkerboardSitePins n (fun _ => checkerboardAtomShore site target) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fin.append (checkerboardAtomShore site target) (checkerboardSiteShore site target n) =
      Fin.append (checkerboardAtomShore site target) (checkerboardSitePins n (fun _ => checkerboardAtomShore site target))
    rw [ih]

/-- The rail port `rail` of arm `arm` of a placed site lies on the atom shore of that rail. -/
theorem checkerboardSiteShore_at_triple (site target : Bool) (n : ℕ) (arm : Fin (n+1)) (rail : Fin 3) :
    checkerboardSiteShore site target n (checkerboardSiteTripleIndex n (arm,rail)) =
      checkerboardAtomShore site target rail := by
  rw [siteShore_eq_triples,checkerboardSitePins_at_triple]

private theorem siteCurrent_eq_triples (grade leaf : R.PortCurrent) (n : ℕ) :
    checkerboardSiteCurrent grade leaf n = checkerboardSitePins n (fun _ => checkerboardAtomCurrent grade leaf) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fin.append (checkerboardAtomCurrent grade leaf) (checkerboardSiteCurrent grade leaf n) =
      Fin.append (checkerboardAtomCurrent grade leaf) (checkerboardSitePins n (fun _ => checkerboardAtomCurrent grade leaf))
    rw [ih]

/-- The site current at the triple index of `(arm, rail)` is the atom current of `rail`. -/
theorem checkerboardSiteCurrent_at_triple (grade leaf : R.PortCurrent) (n : ℕ) (arm : Fin (n+1)) (rail : Fin 3) :
    checkerboardSiteCurrent grade leaf n (checkerboardSiteTripleIndex n (arm,rail)) =
      checkerboardAtomCurrent grade leaf rail := by
  rw [siteCurrent_eq_triples,checkerboardSitePins_at_triple]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable (input : PlaneInput)
abbrev BlackFacePlacedSitePorts.map := publicBlockFaceMap input
open BlackFacePlacedSitePorts
variable (well : (map input).WellFormed)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (v : PublicExteriorSite input) (n : ℕ)
variable (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)
variable {target : Bool} {grade leaf : R.PortCurrent}
variable (site : MarkedRectangularOperator R Fin.elim0 (checkerboardSiteShore (shoreSide v) target n)
  Fin.elim0 (checkerboardSiteCurrent grade leaf n))

/-- Keep the actual contour of the completed original marked site
and name its output vertices by their public occurrence slots. -/
def checkerboardPlacedSitePort : CheckerboardSiteRailSlot input v ↪ ShoreVertices site.gadget.input.graph.val :=
  (checkerboardSiteRailSlot input well success v n count).symm.toEmbedding.trans site.statePort

abbrev BlackFacePlacedSitePorts.ports := checkerboardPlacedSitePort input well success v n count site

variable (rail : CheckerboardSiteRailSlot input v → ℕ)
variable (privateVertex : {p : ShoreVertices site.gadget.input.graph.val //
  p ∉ Set.range (ports input well success v n count site)} → ℕ)

end SymPlGH.Record
