module

public import SymPlGH.Paper.Section14RecordScaleEveryField
public import SymPlGH.Paper.Section14RecordAssemblyPartsLedgerEvery

/-!
# Lemma 14.38 (Scale) at the table of the data of an expansion

The clauses of Section 14 and the entry ledger through the private expression hold at every datum
(`partsLedgerEvery`), so Lemma 14.38 holds, at the table of the data of an expansion (`PlusData.F`), at every
even datum of finite raw type (`lemma14_24_everyField_core`),
 with the kit of the wire system of Lemma 14.13; and at every such datum
with the conjugation and the roots (`lemma14_24`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **Lemma 14.38 (Scale) at the table of the data of an expansion** (`Lemma14_24EveryField`) at every even datum
of finite raw type. The lemma at the table `F` of `D⁺` is `lemma_14_38_plus_full`. -/
theorem lemma14_24_everyField_core : Lemma14_24EveryField :=
  lemma14_24EveryField_of_partsLedger partsLedgerEvery

/-- **Lemma 14.38 (Scale) at the table of the data of an expansion** (`Lemma14_24`) at every even datum of finite
raw type with the conjugation and the roots. -/
theorem lemma14_24 : Lemma14_24 := lemma14_24_of_partsLedger partsLedgerEvery

end SymPlGH.Paper.Section14Record
