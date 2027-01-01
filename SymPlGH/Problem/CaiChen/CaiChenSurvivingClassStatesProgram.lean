module

public import SymPlGH.Problem.CaiChen.CaiChenSupportFromHigherPacket
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Cancellation-aware selection of higher row classes

Each physical packet carries a representative vector and one class-frame
state. The exact field sum selects precisely the classes that survive
one suffix-variable summation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev CaiChenSurvivingClassStatesProgram.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenSurvivingClassStatesProgram
abbrev CaiChenSurvivingClassStatesProgram.ClassPacket {d : ℕ} (P : Presentation d) :=
  List P.K × ClassState d
abbrev CaiChenSurvivingClassStatesProgram.StateEncoding (d : ℕ) :=
  prodBitEncoding
    (listBitEncoding unitBitEncoding)
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))
noncomputable abbrev CaiChenSurvivingClassStatesProgram.PacketEncoding {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (listBitEncoding P.bitEncoding)
    (StateEncoding d)

/-- Filter complete physical class packets by exact representative
coordinate sum and retain their frame states. -/
noncomputable def survivingClassStatesProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (ClassPacket P))
      (List (ClassState d))
      (listBitEncoding (PacketEncoding P))
      (listBitEncoding (StateEncoding d)) := by
  let V := listBitEncoding P.bitEncoding
  let S := StateEncoding d
  let E := PacketEncoding P
  let vector : Program (ClassPacket P) (List P.K)
      E V := projectFirst V S
  let survives : Program (ClassPacket P) Bool
      E boolBitEncoding :=
    (fieldValueNonzeroProgram P).comp
      (P.fieldListSum.comp vector)
  exact (mapFramedList (projectSecond V S)).comp
    (filterFramedList survives)

/-- The surviving class states program keeps the states of the packets whose vector sum is nonzero. -/
@[simp] theorem survivingClassStatesProgram_run
    {d : ℕ} (P : Presentation d)
    (packets : List (ClassPacket P)) :
    (survivingClassStatesProgram P).run packets =
      (packets.filter fun packet =>
        (fieldValueNonzeroProgram P).run
          packet.1.sum).map Prod.snd := by
  simp only [survivingClassStatesProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run]
  have htest (packet : ClassPacket P) :
      ((fieldValueNonzeroProgram P).comp
        (P.fieldListSum.comp
          (projectFirst (listBitEncoding P.bitEncoding)
            (StateEncoding d)))).run packet =
      (fieldValueNonzeroProgram P).run packet.1.sum := by
    simp [Program.comp_run]
  have hfilter := List.filter_congr
    (l := packets) (fun packet _ => htest packet)
  rw [hfilter]
  apply List.map_congr_left
  intro packet _
  rfl

/-- A class state is selected exactly when one of its physical
packets has a nonzero vector sum in the fixed exact presentation. -/
theorem mem_survivingClassStatesProgram_iff
    {d : ℕ} (P : Presentation d)
    (packets : List (ClassPacket P))
    (state : ClassState d) :
    state ∈ (survivingClassStatesProgram P).run packets ↔
      ∃ packet ∈ packets,
        packet.2 = state ∧ packet.1.sum ≠ 0 := by
  rw [survivingClassStatesProgram_run]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨packet, ⟨hpacket, hkeep⟩, rfl⟩
    exact ⟨packet, hpacket, rfl,
      (fieldValueNonzeroProgram_eq_true_iff P _).mp hkeep⟩
  · rintro ⟨packet, hpacket, rfl, hsum⟩
    exact ⟨packet,
      ⟨hpacket,
        (fieldValueNonzeroProgram_eq_true_iff P _).mpr hsum⟩,
      rfl⟩

end SymPlGH.Problem.CaiChen
