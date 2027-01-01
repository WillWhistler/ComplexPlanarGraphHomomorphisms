module

public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowTurns
public import SymPlGH.Paper.Section14RecordPlusRunsChainSearch
public import SymPlGH.Paper.Section14RecordPlusEntryPropagationTransfer

/-!
# The names at the legs read backwards of `D⁺` (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

A target leg read backwards of a fixed tensor or of a listed readout (`Record.bwdOut`) carries the identity in `D⁺`:
its run starts elsewhere. Its name is printed like a turn slot. Every such leg gets a leaf of its own, appended to the
decorated program after the leaves of the word nodes (`Record.bwdLegExtras`), with the letter of the leg and the
label of the start of its run, found by the search of the starts (`Record.letterWalk`, `Record.normStart`); and the
oracle table gets one member per such leg after the word nodes, a reference to that leaf (`Record.bwdLegTurns`). The
legs are those of the markers of `Record.plusTagged`: a marker and the leg of `D⁺` at its place are one leaf, so the
letter of the leg is the letter `0` of that leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

/-- **The legs read backwards of `D⁺`**: the markers of `Record.plusTagged` whose legs are target legs read backwards
of local tensors that carry no wire across, in the order of the leaves. -/
def Record.bwdLegs : List (ℕ × ℕ × (ℕ × Bool)) :=
  (markers (Record.plusTagged Cat K r).2).filter fun e =>
    Record.bwdOut Cat K r (legOfCode e.2.1).1 (legOfCode e.2.1).2.1 (legOfCode e.2.1).2.2

/-- **The letter of the leg `k` read backwards**: the letter `0` of its leaf. -/
def Record.bwdLegLetter (k : ℕ) : ℕ × ℕ := (((Record.bwdLegs Cat K r)[k]?).map fun e => (e.1, 0)).getD (0, 0)

/-- **The letter of the datum at the leg `k` read backwards**: the letter of the leaf node of its marker. -/
def Record.bwdLegWire (k : ℕ) : Letter :=
  (((Record.bwdLegs Cat K r)[k]?).map fun e => (portWordAt (Record.tws Cat K r) (e.2.2.1, false)).headD (0, false)).getD
    (0, false)

/-- **The start of the run of the leg `k` read backwards**, with the chain from it: the normalised search. -/
def Record.bwdLegWalk (k : ℕ) : Option ((ℕ × ℕ) × List StartStep) :=
  (Record.letterWalk Cat K r (Record.bwdLegLetter Cat K r k)).bind (Record.normStart Cat K r)

/-- **The start of the run of the leg `k` read backwards.** -/
def Record.bwdLegSeed (k : ℕ) : Option (ℕ × ℕ) := (Record.bwdLegWalk Cat K r k).map Prod.fst

/-- **The chain from the start of the run to the leg `k` read backwards.** -/
def Record.bwdLegSteps (k : ℕ) : List StartStep := ((Record.bwdLegWalk Cat K r k).map Prod.snd).getD []

/-- **The label of the leaf of the leg `k` read backwards**: the variable of the start of its run. -/
def Record.bwdLegLab (k : ℕ) : ℕ × ℕ := (Record.startLabel Cat K r ((Record.bwdLegSeed Cat K r k).getD (0, 0)), 0)

/-- **The leaves of the legs read backwards**, one per leg, with the letter of the leg and the label of the start of
its run. -/
def Record.bwdLegExtras : DecoProgram :=
  (List.range (Record.bwdLegs Cat K r).length).map fun k =>
    .letter (Record.bwdLegWire Cat K r k, Record.bwdLegLab Cat K r k)

/-- **The decorated program with the leaves of the legs read backwards**, after those of the word nodes. -/
def Record.plusP0L : DecoProgram := Record.plusP0R Cat wl K r ++ Record.bwdLegExtras Cat K r

/-- **The member of the leg `k` read backwards**: at the offset `nWord D⁺ + k`, a reference to its leaf, under the
member of its offset. -/
def Record.bwdLegTurns : List (ℕ × DecoSel P.R ℕ) :=
  (List.range (Record.bwdLegs Cat K r).length).map fun k =>
    (nWord (Record.plusD Cat K r) + k, .ref ((Record.plusP0R Cat wl K r).length + k) (nWord (Record.plusD Cat K r) + k)
      true)

/-- **The oracle table with the members of the legs read backwards**, after those of the word nodes. -/
def Record.plusTurnsL : List (ℕ × DecoSel P.R ℕ) := Record.plusTurnsR Cat wl K r ++ Record.bwdLegTurns Cat wl K r

theorem length_bwdLegExtras : (Record.bwdLegExtras Cat K r).length = (Record.bwdLegs Cat K r).length := by
  simp [Record.bwdLegExtras]

/-- The leaf of the leg `k` read backwards. -/
theorem plusP0L_getElem_bwdLeg {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.plusP0L Cat wl K r)[(Record.plusP0R Cat wl K r).length + k]? =
      some (.letter (Record.bwdLegWire Cat K r k, Record.bwdLegLab Cat K r k)) := by
  unfold Record.plusP0L
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp [Record.bwdLegExtras, hk]

theorem lookup_map_add {β : Type} (b : ℕ) (F : ℕ → β) :
    ∀ (l : List ℕ) {k : ℕ}, k ∈ l → (l.map fun k => (b + k, F k)).lookup (b + k) = some (F k)
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, k, h => by
      simp only [List.map_cons, List.lookup_cons]
      by_cases hka : k = a
      · subst hka; simp
      · have hne : (b + k == b + a) = false := by simp [hka]
        rw [hne]
        exact lookup_map_add b F l ((List.mem_cons.mp h).resolve_left hka)

/-- The member of the leg `k` read backwards. -/
theorem lookup_bwdLegTurns {k : ℕ} (hk : k < (Record.bwdLegs Cat K r).length) :
    (Record.bwdLegTurns Cat wl K r).lookup (nWord (Record.plusD Cat K r) + k) =
      some (.ref ((Record.plusP0R Cat wl K r).length + k) (nWord (Record.plusD Cat K r) + k) true) :=
  lookup_map_add (nWord (Record.plusD Cat K r))
    (fun k => DecoSel.ref (R := P.R) ((Record.plusP0R Cat wl K r).length + k) (nWord (Record.plusD Cat K r) + k) true)
    _ (List.mem_range.mpr hk)

end SymPlGH.Paper.Section14Record
