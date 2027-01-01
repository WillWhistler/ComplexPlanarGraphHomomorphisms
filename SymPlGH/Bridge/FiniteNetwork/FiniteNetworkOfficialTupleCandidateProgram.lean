module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPinnedDomains
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkOfficialPinnedDomainsProgram
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed full-tuple candidate restriction

The candidate word contains a physical occurrence index and its complete
tuple. The machine enumerates the tuple ports, appends their pin triples to
the earlier pin list, and calls the official pinned-domain writer. The
full-arity condition belongs to the semantic singleton theorem, not to the
machine's total input type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkOfficialTupleCandidateProgram := natBitEncoding
abbrev Row_finiteNetworkOfficialTupleCandidateProgram := listBitEncoding N_finiteNetworkOfficialTupleCandidateProgram
abbrev FiniteNetworkOfficialTupleCandidateProgram.RawPin := ℕ × (ℕ × ℕ)
open FiniteNetworkOfficialTupleCandidateProgram
abbrev FiniteNetworkOfficialTupleCandidateProgram.Pin := prodBitEncoding N_finiteNetworkOfficialTupleCandidateProgram (prodBitEncoding N_finiteNetworkOfficialTupleCandidateProgram N_finiteNetworkOfficialTupleCandidateProgram)
abbrev FiniteNetworkOfficialTupleCandidateProgram.Pins := listBitEncoding Pin
abbrev FiniteNetworkOfficialTupleCandidateProgram.Candidate := prodBitEncoding N_finiteNetworkOfficialTupleCandidateProgram Row_finiteNetworkOfficialTupleCandidateProgram

/-- Standard-TM2 enumeration of the candidate's numbered port pins. -/
noncomputable def rawTupleCandidatePinsProgram :
    Program (ℕ × List ℕ) (List RawPin)
      Candidate Pins := by
  let N_finiteNetworkOfficialTupleCandidateProgram := N_finiteNetworkOfficialTupleCandidateProgram
  let R := Row_finiteNetworkOfficialTupleCandidateProgram
  let C := Candidate
  let vertex : Program _ ℕ C N_finiteNetworkOfficialTupleCandidateProgram :=
    projectFirst N_finiteNetworkOfficialTupleCandidateProgram R
  let tuple : Program _ (List ℕ) C R :=
    projectSecond N_finiteNetworkOfficialTupleCandidateProgram R
  let indexed : Program _ (List (ℕ × ℕ)) C
      (listBitEncoding (prodBitEncoding N_finiteNetworkOfficialTupleCandidateProgram N_finiteNetworkOfficialTupleCandidateProgram)) :=
    (enumerateFramedList N_finiteNetworkOfficialTupleCandidateProgram).comp tuple
  exact (retainedWordRow (Program.identity Pin)).comp
    (vertex.fanout indexed)

/-- The candidate pins program lists the vertex with each port index and label of the candidate. -/
@[simp] theorem rawTupleCandidatePinsProgram_run
    (vertex : ℕ) (candidate : List ℕ) :
    rawTupleCandidatePinsProgram.run (vertex, candidate) =
      candidate.mapIdx fun port label =>
        (vertex, (port, label)) := by
  simp [rawTupleCandidatePinsProgram,
    enumerateFramedList_run, retainedWordRow_run,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  funext i
  rfl

private noncomputable abbrev PlanePins {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (planeInputBitEncoding P) Pins
private noncomputable abbrev Input {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (PlanePins P) Candidate

end SymPlGH.Bridge
