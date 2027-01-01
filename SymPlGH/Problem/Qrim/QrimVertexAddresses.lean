module

public import SymPlGH.Problem.Qrim.QrimNumberedVertices
public import SymPlGH.Problem.Qrim.QrimNumberedLaneEdges
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Dense original, column and row-cut addresses for the Q-rim

Old sites keep their original numbers. The printed private column
sites follow them; the four cuts on each active original return
come next in their measured edge order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_qrimVertexAddresses := natBitEncoding
abbrev B_qrimVertexAddresses := boolBitEncoding
abbrev QrimVertexAddresses.Private := listBitEncoding qrimPrivateSiteBits
open QrimVertexAddresses
abbrev QrimVertexAddresses.Edges := listBitEncoding N_qrimVertexAddresses
abbrev qrimColumnAddressesBits := prodBitEncoding N_qrimVertexAddresses Private
abbrev qrimRowCutAddressesBits := prodBitEncoding N_qrimVertexAddresses Edges

/-- A column port is either its original site or an actual printed
private name. The index uses the shared private vertex list. -/
def qrimColumnAddress (layout : ℕ × List QrimPrivateWireSite) : QrimWireSite → ℕ :=
  Sum.elim id (fun key => layout.1 + layout.2.idxOf key)

def qrimColumnAddressProgram :
    Program ((ℕ × List QrimPrivateWireSite) × QrimWireSite) ℕ
      (prodBitEncoding qrimColumnAddressesBits qrimWireSiteBits) N_qrimVertexAddresses := by
  let layout := projectFirst qrimColumnAddressesBits qrimWireSiteBits
  let key := projectSecond qrimColumnAddressesBits qrimWireSiteBits
  let first := (projectFirst N_qrimVertexAddresses Private).comp layout
  let roster := (projectSecond N_qrimVertexAddresses Private).comp layout
  let actual := (twoWaySumProgram (Program.identity N_qrimVertexAddresses) (constant qrimPrivateSiteBits N_qrimVertexAddresses 0)).comp key
  let privateKey := (twoWaySumProgram (constant N_qrimVertexAddresses qrimPrivateSiteBits (false,0,false))
    (Program.identity qrimPrivateSiteBits)).comp key
  let privateBranch := (twoWaySumProgram (constant N_qrimVertexAddresses B_qrimVertexAddresses false) (constant qrimPrivateSiteBits B_qrimVertexAddresses true)).comp key
  let rank := (firstIndexFramedList qrimPrivateSiteBits).comp (privateKey.fanout roster)
  let fresh := add.comp (first.fanout rank)
  exact (selectByBool N_qrimVertexAddresses).comp (privateBranch.fanout (fresh.fanout actual))

theorem qrimColumnAddressProgram_run (layout : ℕ × List QrimPrivateWireSite) (key : QrimWireSite) :
    qrimColumnAddressProgram.run (layout,key) = qrimColumnAddress layout key := by
  cases key <;> rfl

theorem qrimColumnAddress_old (layout : ℕ × List QrimPrivateWireSite) (v : ℕ) :
    qrimColumnAddressProgram.run (layout,.inl v) = v := rfl

theorem qrimColumnAddress_private_range (layout : ℕ × List QrimPrivateWireSite)
    (key : QrimPrivateWireSite) (actual : key ∈ layout.2) :
    layout.1 ≤ qrimColumnAddressProgram.run (layout,.inr key) ∧
      qrimColumnAddressProgram.run (layout,.inr key) < layout.1 + layout.2.length := by
  rw [qrimColumnAddressProgram_run]
  change layout.1 ≤ layout.1 + layout.2.idxOf key ∧
    layout.1 + layout.2.idxOf key < layout.1 + layout.2.length
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr actual) _⟩

/-- The four row cut names share one occurrence rank, even when
their source and target are the same old site. -/
def qrimNumberedRowCut (layout : ℕ × List ℕ) (edge slot : ℕ) : ℕ :=
  layout.1 + 4 * layout.2.idxOf edge + slot

abbrev qrimRowCutInputBits := prodBitEncoding qrimRowCutAddressesBits (prodBitEncoding N_qrimVertexAddresses N_qrimVertexAddresses)

def qrimNumberedRowCutProgram :
    Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ qrimRowCutInputBits N_qrimVertexAddresses := by
  let layout := projectFirst qrimRowCutAddressesBits (prodBitEncoding N_qrimVertexAddresses N_qrimVertexAddresses)
  let address := projectSecond qrimRowCutAddressesBits (prodBitEncoding N_qrimVertexAddresses N_qrimVertexAddresses)
  let first := (projectFirst N_qrimVertexAddresses Edges).comp layout
  let roster := (projectSecond N_qrimVertexAddresses Edges).comp layout
  let edge := (projectFirst N_qrimVertexAddresses N_qrimVertexAddresses).comp address
  let slot := (projectSecond N_qrimVertexAddresses N_qrimVertexAddresses).comp address
  let rank := (firstIndexFramedList N_qrimVertexAddresses).comp (edge.fanout roster)
  let twice := add.comp (rank.fanout rank)
  let four := add.comp (twice.fanout twice)
  let block := add.comp (first.fanout four)
  exact add.comp (block.fanout slot)

theorem qrimNumberedRowCutProgram_run (layout : ℕ × List ℕ) (edge slot : ℕ) :
    qrimNumberedRowCutProgram.run (layout,edge,slot) = qrimNumberedRowCut layout edge slot := by
  change layout.1 + (layout.2.idxOf edge + layout.2.idxOf edge +
    (layout.2.idxOf edge + layout.2.idxOf edge)) + slot = _
  unfold qrimNumberedRowCut
  omega

theorem qrimNumberedRowCut_range (layout : ℕ × List ℕ) (edge slot : ℕ)
    (active : edge ∈ layout.2) (atSlot : slot < 4) :
    layout.1 ≤ qrimNumberedRowCutProgram.run (layout,edge,slot) ∧
      qrimNumberedRowCutProgram.run (layout,edge,slot) < layout.1 + 4 * layout.2.length := by
  rw [qrimNumberedRowCutProgram_run,qrimNumberedRowCut]
  have edgeRank := List.idxOf_lt_length_iff.mpr active
  omega

/-- Connect the actual two signed names of a lane to their
new numeric sites, keeping its fixed paid Q label. -/
def numberedQrimLaneEdgeProgram (paidQ : ℕ) :
    Program ((ℕ × List QrimPrivateWireSite) × QrimLaneEdge) (ℕ × ℕ × ℕ)
      (prodBitEncoding qrimColumnAddressesBits qrimLaneEdgeBits)
      (prodBitEncoding N_qrimVertexAddresses (prodBitEncoding N_qrimVertexAddresses N_qrimVertexAddresses)) := by
  let layout := projectFirst qrimColumnAddressesBits qrimLaneEdgeBits
  let edge := projectSecond qrimColumnAddressesBits qrimLaneEdgeBits
  let start := (projectFirst qrimWireSiteBits qrimWireSiteBits).comp edge
  let finish := (projectSecond qrimWireSiteBits qrimWireSiteBits).comp edge
  let u := qrimColumnAddressProgram.comp (layout.fanout start)
  let v := qrimColumnAddressProgram.comp (layout.fanout finish)
  exact u.fanout (v.fanout (constant (prodBitEncoding qrimColumnAddressesBits qrimLaneEdgeBits) N_qrimVertexAddresses paidQ))

theorem numberedQrimLaneEdgeProgram_run (paidQ : ℕ) (layout : ℕ × List QrimPrivateWireSite)
    (edge : QrimLaneEdge) :
    (numberedQrimLaneEdgeProgram paidQ).run (layout,edge) =
      (qrimColumnAddress layout edge.1,qrimColumnAddress layout edge.2,paidQ) := by
  simp [numberedQrimLaneEdgeProgram,qrimColumnAddressProgram_run]

end SymPlGH.TwoSorted
