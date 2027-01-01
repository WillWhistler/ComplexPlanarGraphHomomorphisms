module

public import SymPlGH.Paper.Section14RecordAssemblyPartsEvery
public import SymPlGH.Paper.Section14RecordAssemblyPrivateLedgerConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivOffZConcrete
public import SymPlGH.Paper.Section14RecordPlusEntryPrivConcreteEntry
public import SymPlGH.Even.Direct.CyclicAtTagPeriod
public import SymPlGH.Paper.Section14RecordKitRoute

/-!
# Lemmas 14.34 and 14.37 at every datum

At every even datum and every entrance of the route with a wire system, the clauses of the construction hold
(`section14ConcreteParts_of`) and so does the entry ledger through the private expression at their pieces
(`privateTableLedger_concrete_of`): the gate of the carried positions of the private expression is `privZstarI`,
with the vanishing off it (`privOffZ_run`) and the root data inside it (`privRoot_run`), at the cyclic presentation at
its tag period, of finite raw type (`FramedCyclicPresentation.hasFiniteRawType_atTagPeriod`). So Lemmas 14.34 and 14.37
hold at every datum (`lemma14_20And23`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.TwoSorted
open SymPlGH.Paper.Section14RecordKit (routeBlocks routeBanks)

set_option maxHeartbeats 4000000 in
/-- **The clauses of Section 14 and the entry ledger through the private expression hold at every datum.** -/
theorem partsLedgerEvery : PartsLedgerEvery := by
  intro q P₀ R₀ D period Cy _hev hraw _hroots E W
  let _ := E.nonempty
  let NT : NodeTables (plusRD E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X))).signature :=
    { listOne := fun _ => false, occOf := fun _ _ _ => none, occNode := fun _ _ => none
      listOneNode := fun _ _ _ _ => .identity (0, false)
      readLetter := plusLo E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X))
      freshFlags := fun _ _ _ => [] }
  let H := section14ConcreteParts_of E.X Cy W
  let a₀ := plusLo E.X (routeTyping E.X) (kitExtra E.X (routeBlocks E.X) (routeBanks E.X)) (0, false)
  let dflt : Fin (plusDataKit E.X (routeBlocks E.X) (routeBanks E.X)).labels := ⟨0, textLabelCount_pos _⟩
  exact ⟨H, privateTableLedger_concrete_of E.X NT H Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod hraw) a₀ dflt
    (privZstarI E.X H a₀ dflt) (privOffZ_run E.X (datumLetterOfP E.X) (datumLetterOfP_run E.X) NT H a₀ dflt)
    (fun Γ _ _ k val hval => privRoot_run E.X Γ k val hval (datumLetterOfP E.X) (datumLetterOfP_run E.X) NT H
      Cy.atTagPeriod (Cy.hasFiniteRawType_atTagPeriod hraw) a₀ dflt)⟩

/-- **Lemmas 14.34 (Table) and 14.37 (Entries) at the table of the data of an expansion** (`Lemma14_20And23`,
`PlusData.F`) at every datum. -/
theorem lemma14_20And23 : Lemma14_20And23 := lemma14_20And23_of_partsLedger partsLedgerEvery

end SymPlGH.Paper.Section14Record
