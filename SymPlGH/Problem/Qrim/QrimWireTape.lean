module

public import SymPlGH.Problem.Qrim.QrimNumberedGaps
public import SymPlGH.Complexity.Structured.SumInject
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Print the exact Q wire sites on the numbered contour

Each original contact contributes the two actual cap tips.
A spoke uses its original column between the tips; a return
uses the two column pins of its own paid crossing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

/-- The Boolean selects a cap tip or crossing pin. Its two
remaining fields are the unchanged dart number and transverse side. -/
abbrev QrimPrivateWireSite := Bool × QrimTip

/-- A wire site: a numbered column vertex or a private wire site. -/
abbrev QrimWireSite := ℕ ⊕ QrimPrivateWireSite

abbrev N_qrimWireTape := natBitEncoding
abbrev B_qrimWireTape := boolBitEncoding
abbrev QrimWireTape.Tip := prodBitEncoding N_qrimWireTape B_qrimWireTape
open QrimWireTape
abbrev QrimWireTape.Private := prodBitEncoding B_qrimWireTape Tip
/-- The bit encoding of `QrimWireSite`, as the sum of `N` and `Private`. -/
abbrev qrimWireSiteBits : BitEncoding QrimWireSite := sumBitEncoding N_qrimWireTape Private
abbrev QrimWireTape.Sites := listBitEncoding qrimWireSiteBits

def contactSites (p : QrimContact) : List QrimWireSite :=
  let b : Bool := decide (p.1%2 = 1)
  let incoming : QrimTip := (p.1,!b)
  let outgoing : QrimTip := (p.1,b)
  .inr (false,incoming) ::
    (if p.2.1 then [.inl p.2.2] else [.inr (true,incoming),.inr (true,outgoing)]) ++
      [.inr (false,outgoing)]

def contactSitesProgram : Program QrimContact (List QrimWireSite) qrimContactBits Sites := by
  let dart := projectFirst N_qrimWireTape (prodBitEncoding B_qrimWireTape N_qrimWireTape)
  let data := projectSecond N_qrimWireTape (prodBitEncoding B_qrimWireTape N_qrimWireTape)
  let column := (projectFirst B_qrimWireTape N_qrimWireTape).comp data
  let target := (projectSecond B_qrimWireTape N_qrimWireTape).comp data
  let direction := parity.comp dart
  let start := dart.fanout ((ofFiniteDomain B_qrimWireTape B_qrimWireTape Bool.not).comp direction)
  let finish := dart.fanout direction
  let cap := constant qrimContactBits B_qrimWireTape false
  let cross := constant qrimContactBits B_qrimWireTape true
  let privateSite := sumInr N_qrimWireTape Private
  let tipIn := privateSite.comp (cap.fanout start)
  let tipOut := privateSite.comp (cap.fanout finish)
  let pinIn := privateSite.comp (cross.fanout start)
  let pinOut := privateSite.comp (cross.fanout finish)
  let singleton := singletonFramedList qrimWireSiteBits
  let prepend := consFramedList qrimWireSiteBits
  let oldSite := singleton.comp ((sumInl N_qrimWireTape Private).comp target)
  let crossed := prepend.comp (pinIn.fanout (singleton.comp pinOut))
  let middle := (selectByBool Sites).comp (column.fanout (oldSite.fanout crossed))
  let followed := (appendFramedList qrimWireSiteBits).comp (middle.fanout (singleton.comp tipOut))
  exact prepend.comp (tipIn.fanout followed)

private theorem contactSitesProgram_run (p : QrimContact) :
    contactSitesProgram.run p = contactSites p := by
  simp [contactSitesProgram,contactSites,ofFiniteDomain_run,sumInr,sumInl]

/-- The exact wire vertices in the original cyclic visit order,
before consecutive occurrences are joined by the paid Q entries. -/
def numberedQrimWireSitesProgram :
    Program (List QrimContact) (List QrimWireSite) (listBitEncoding qrimContactBits) Sites :=
  (flattenFramedList qrimWireSiteBits).comp (mapFramedList contactSitesProgram)

/-- Running `numberedQrimWireSitesProgram` on `row` returns `row.flatMap contactSites`. -/
theorem numberedQrimWireSitesProgram_run (row : List QrimContact) :
    numberedQrimWireSitesProgram.run row = row.flatMap contactSites := by
  simp only [numberedQrimWireSitesProgram,Program.comp_run,flattenFramedList_run,mapFramedList_run,
    List.flatMap_def]
  rw [List.map_congr_left (fun p _ => contactSitesProgram_run p)]

/-- These are exactly the additional column colours in a row.
Each exposed cap contributes two tips, and only a return
contributes the two extra paid Q ports. -/
theorem numberedQrimWireSitesProgram_private_count (row : List QrimContact) :
    ((numberedQrimWireSitesProgram.run row).filterMap (Sum.elim (fun _ => none) some)).length =
      2 * row.length + 2 * (row.filter fun p => !p.2.1).length := by
  rw [numberedQrimWireSitesProgram_run]
  induction row with
  | nil => rfl
  | cons p tail ih =>
    rw [List.flatMap_cons,List.filterMap_append,List.length_append,ih]
    cases side : p.2.1 <;> simp [contactSites,side,List.filterMap_cons] <;> omega

/-- The wire tape has three sites per contact plus one per unflagged contact. -/
theorem numberedQrimWireSitesProgram_length (row : List QrimContact) :
    (numberedQrimWireSitesProgram.run row).length =
      3 * row.length + (row.filter fun p => !p.2.1).length := by
  rw [numberedQrimWireSitesProgram_run]
  induction row with
  | nil => rfl
  | cons p tail ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    cases side : p.2.1 <;> simp [contactSites,side] <;> omega

/-- The interval between two old column visits starts after the first
incoming cap tip and ends before the last outgoing cap tip. -/
def numberedQrimColumnIntervalSites (start finish : QrimContact) (between : List QrimContact) :
    List QrimWireSite :=
  ((numberedQrimWireSitesProgram.run (start :: between ++ [finish])).drop 1).dropLast

/-- The extracted interval includes the original column vertices at both
ends, even when they name the same old column. Every return in between
has two retained cap tips and its own two paid Q pins. -/
theorem numberedQrimColumnIntervalSites_reads (start finish : QrimContact) (between : List QrimContact)
    (left : start.2.1 = true) (right : finish.2.1 = true) :
    numberedQrimColumnIntervalSites start finish between =
      [.inl start.2.2,.inr (false,start.1,decide (start.1 % 2 = 1))] ++
        numberedQrimWireSitesProgram.run between ++
      [.inr (false,finish.1,!decide (finish.1 % 2 = 1)),.inl finish.2.2] := by
  simp only [numberedQrimColumnIntervalSites,numberedQrimWireSitesProgram_run,
    List.flatMap_cons,List.flatMap_append]
  rw [show contactSites start = [.inr (false,start.1,!decide (start.1 % 2 = 1)),
    .inl start.2.2,.inr (false,start.1,decide (start.1 % 2 = 1))] by simp [contactSites,left]]
  rw [show contactSites finish = [.inr (false,finish.1,!decide (finish.1 % 2 = 1)),
    .inl finish.2.2,.inr (false,finish.1,decide (finish.1 % 2 = 1))] by simp [contactSites,right]]
  exact List.dropLast_append_cons (l₁ :=
    [.inl start.2.2,.inr (false,start.1,decide (start.1 % 2 = 1))] ++ between.flatMap contactSites)
    (b := .inr (false,finish.1,!decide (finish.1 % 2 = 1)))
    (l₂ := [.inl finish.2.2,.inr (false,finish.1,decide (finish.1 % 2 = 1))])

/-- Count the newly summed colours on the actual interval, with the old
column vertices excluded from that count. -/
theorem numberedQrimColumnIntervalSites_counts (start finish : QrimContact) (between : List QrimContact)
    (left : start.2.1 = true) (right : finish.2.1 = true)
    (returns : ∀ p ∈ between, p.2.1 = false) :
    ((numberedQrimColumnIntervalSites start finish between).filterMap
      (Sum.elim (fun _ => none) some)).length = 2 + 4 * between.length ∧
    (numberedQrimColumnIntervalSites start finish between).length = 4 + 4 * between.length := by
  have allReturns : (between.filter fun p => !p.2.1) = between :=
    List.filter_eq_self.mpr (fun p hp => by simp [returns p hp])
  have privateCount := numberedQrimWireSitesProgram_private_count between
  have allCount := numberedQrimWireSitesProgram_length between
  rw [allReturns] at privateCount allCount
  rw [numberedQrimColumnIntervalSites_reads start finish between left right]
  constructor
  · simp only [List.filterMap_append,List.length_append,privateCount]
    change 1 + (2 * between.length + 2 * between.length) + 1 = _
    omega
  · simp only [List.length_append,allCount]
    change 2 + (3 * between.length + between.length) + 2 = _
    omega

end SymPlGH.TwoSorted
