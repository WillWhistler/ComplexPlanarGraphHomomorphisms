module

public import SymPlGH.Paper.Section14RecordPlusRuns
public import SymPlGH.Paper.Section14RecordPlusEntryProgramLedger

/-!
# Lemmas 14.34 (Table) and 14.37 (Entries) at the table of the data of the expansion `D⁺`

`Record.plus Cat K r` is the expansion `D⁺` of a closed record, with a reader at the start of every run
(`Record.runStarts`). `Lemma14_20` is Lemma 14.34 for it, and `Lemma14_20And23` adds Lemma 14.37 for the same table.
`lemma14_20And23_of_ledger` gives both from the entry ledger of the table, and `lemma14_20_of_lemma14_20And23` the
first from the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-- **The expansion `D⁺` of a record**, with a reader at the start of every run. -/
def Record.plus (P : PlusData) (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) :
    SymPlGH.Record.Direct.WordProgram × SymPlGH.Record.Direct.CExpr P.R.signature :=
  Record.plusWith Cat (Record.runStarts Cat K r) K r

/-- **Lemma 14.34 (Table) at the table of the data of the expansion `D⁺`** (`PlusData.F`). -/
def Lemma14_20 : Prop := Lemma14_20With Record.plus

/-- **Lemmas 14.34 (Table) and 14.37 (Entries) at the table of the data of the expansion `D⁺`** (`PlusData.F`),
for one table. -/
def Lemma14_20And23 : Prop := Lemma14_20And23With Record.plus

/-- **Lemmas 14.34 and 14.37 from the entry ledger of the table.** -/
theorem lemma14_20And23_of_ledger (h : Lemma14_23LedgerWith Record.plus) : Lemma14_20And23 :=
  lemma14_20And23With_of_ledger Record.plus h

/-- **Lemma 14.34 from Lemmas 14.34 and 14.37.** -/
theorem lemma14_20_of_lemma14_20And23 (h : Lemma14_20And23) : Lemma14_20 := by
  intro n P R D period C even raw roots
  obtain ⟨K, m, run, Q, Cat, a, b, hzero, hval, _, _, _, _, _, _, _, _, _, hall⟩ := h C even raw roots
  refine ⟨K, m, run, Q, Cat, a, b, hzero, hval, fun x r root hout => ?_⟩
  obtain ⟨E, ps, hE, hw, hb, hc, hsum, _⟩ := hall x r root hout
  exact ⟨E, ps, hE, hw, hb, hc, hsum⟩

end SymPlGH.Paper.Section14Record
