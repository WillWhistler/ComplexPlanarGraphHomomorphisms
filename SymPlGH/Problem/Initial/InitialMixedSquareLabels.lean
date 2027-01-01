module

public import SymPlGH.Problem.Initial.InitialMixedSignedLabels

/-!
# The two fundamental paid arms of the actual original square

Both directed occurrences come from the same original negative
edge. Their source units can vary with the surrounding degree;
the original carried power and physical shore stay fixed.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel FramedProductData.RightEntranceCarriers
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R) (x : FieldedNonzeroConnectedInput D.residuePalette)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (leftBase rightBase : NativeSourceUnit period phasePeriod)
  (widePeriod : 1 < period)

local notation "graph" => x.val.val.val.val.graph
local notation "run" => ((fieldedNonzeroConnectedSeedProgram D.residuePalette).run x).val
local notation "Label" => RightCarryLabel period phasePeriod
local notation "kind" => initialMixedSignedKind D x divides twoPower leftBase rightBase

end SymPlGH.Record
