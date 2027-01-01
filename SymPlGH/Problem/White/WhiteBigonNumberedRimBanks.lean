module

public import SymPlGH.Problem.Swept.SweptSharedRimBankProgram
public import SymPlGH.Problem.Swept.SweptSharedRimBanks

/-!
# Split the measured original rim into its two numbered banks

Both lists inherit their ports from the same original site row.
Splitting happens on that row before empty sites are discarded.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim

open SymPlGH SymPlGH Set unitInterval Kasteleyn PlaneOrientation
open SymPlGH.Complexity.Structured

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {row : D.SweptWindowRimRow W} (rim : D.SweptSharedComponentRim W clear row)

local notation "Port" => PlaneDrawing.SweptCutPort D W
local notation "N" => Nat.card (D.SweptWindowRimSite W)
local notation "slot" => originalRimPortAt (clear := clear) (row := row)

/-- The two original gaps on the positively traversed rim.
The span counts original sites after the first gap. -/
structure NumberedBanks where
  gap : Fin (N+1)
  span : ℕ
  printed : numberedRimPortRoster ((gap.val,false),List.ofFn (fun i => (slot i).toList)) = rim.word

/-- The base graph's directed half-edge at the original rim
contact, before subdividing that piece for the cap scanner. -/
def contactDart (p : Port) : Dart E := (p.val.1.1,!p.val.1.2)

variable {rim} (banks : NumberedBanks rim)

/-- The original site rows retain each port at its measured address. -/
def NumberedBanks.originalRows {A : Type} (payload : Port → A) : List (List A) :=
  List.ofFn (fun i => ((slot i).map payload).toList)

local notation "Rows" => NumberedBanks.originalRows (clear := clear) (row := row)

/-- Open the cyclic site row immediately after the first gap. -/
def NumberedBanks.recut : List (List Port) :=
  (Rows id).drop banks.gap.val ++ (Rows id).take banks.gap.val

/-- The ports of the outgoing bank: the first `span` pieces of the recut rim word. -/
def NumberedBanks.outgoing : List Port := (banks.recut.take banks.span).flatten
/-- The ports of the incoming bank: the remaining pieces of the recut rim word. -/
def NumberedBanks.incomingDual : List Port := (banks.recut.drop banks.span).flatten

/-- The rim word is the outgoing bank followed by the dual of the incoming bank. -/
theorem NumberedBanks.sides : rim.word = banks.outgoing ++ banks.incomingDual := by
  have rows : Rows id = List.ofFn (fun i => (slot i).toList) := by simp [NumberedBanks.originalRows]
  have printed : banks.recut.flatten = rim.word := by
    simpa only [NumberedBanks.recut,rows,numberedRimPortRoster,Bool.false_eq_true,ite_false] using banks.printed
  rw [← printed,NumberedBanks.outgoing,NumberedBanks.incomingDual,← List.flatten_append,List.take_append_drop]

variable [Finite E]

end PlanarHom.MultiGraph.PlaneDrawing.SweptSharedComponentRim
