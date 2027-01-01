module

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Wire`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Wire` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.WFP

set_option hygiene false in
/-- `WFP` abbreviates `Cr.adjoinWireFramePlacement full ew Cd R X E s Cp positive`. -/
scoped notation "WFP" => Cr.adjoinWireFramePlacement full ew Cd R X E s Cp positive

end SymPlGH.Evaluation.Odd.Record.Notation.WFP

namespace SymPlGH.Evaluation.Odd.Record.Notation.slotW

set_option hygiene false in
/-- `slotW` abbreviates `mergedSlotPlace (X.adjoinWireDatum E s) R.toMergedFrameFull`. -/
scoped notation "slotW" => mergedSlotPlace (X.adjoinWireDatum E s) R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.slotW

namespace SymPlGH.Evaluation.Odd.Record.Notation.typedW

set_option hygiene false in
/-- `typedW` abbreviates a term built from `mergedSlotPlace_typed`. -/
scoped notation "typedW" => mergedSlotPlace_typed (X.adjoinWireDatum E s) R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.typedW

namespace SymPlGH.Evaluation.Odd.Record.Notation.injW

set_option hygiene false in
/-- `injW` abbreviates a term built from `mergedSlotPlace_injective`. -/
scoped notation "injW" => mergedSlotPlace_injective (X.adjoinWireDatum E s) R.toMergedFrameFull

end SymPlGH.Evaluation.Odd.Record.Notation.injW

namespace SymPlGH.Evaluation.Odd.Record.Notation.WMMz

set_option hygiene false in
open scoped «WFP» «injW» «slotW» «typedW» in
/-- `WMMz` abbreviates a term built from `mergedMemberFrame`. -/
scoped notation "WMMz" => mergedMemberFrame (X.adjoinWireDatum E s) R.toMergedFrameFull slotW typedW injW (WFP).ZeroMem

end SymPlGH.Evaluation.Odd.Record.Notation.WMMz

namespace SymPlGH.Evaluation.Odd.Record.Notation.Cw_X₀

set_option hygiene false in
/-- `Cw` abbreviates a term built from `WireCell.ofOrbit`. -/
scoped notation "Cw" => WireCell.ofOrbit laws O A e₀ mul₀ unit₀ pass₀ (vcrossOf laws e₀ e₀ pass₀) c₀ s₀ Inc z dB root
  slotInc slotGroup he hm hu hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z
  inc_surj

set_option hygiene false in
/-- `X₀` abbreviates `vcrossOf laws e₀ e₀ pass₀`. -/
scoped notation "X₀" => vcrossOf laws e₀ e₀ pass₀

end SymPlGH.Evaluation.Odd.Record.Notation.Cw_X₀

namespace SymPlGH.Evaluation.Odd.Record.Notation.Cw

set_option hygiene false in
/-- `Cw` abbreviates a term built from `WireCell.ofOrbit`. -/
scoped notation "Cw" => WireCell.ofOrbit laws O A e₀ mul₀ unit₀ pass₀ X₀ c₀ s₀ Inc z dB root slotInc slotGroup he hm hu
  hp hX hcd hQs z_central z_star z_idem z_letter root_spec hstabm hstabc hstabs slot_z inc_surj

end SymPlGH.Evaluation.Odd.Record.Notation.Cw
