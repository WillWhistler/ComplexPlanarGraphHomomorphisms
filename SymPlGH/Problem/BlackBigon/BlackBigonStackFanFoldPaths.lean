module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFold

/-!
# Preserve old decoder bindings across the numbered fan fold

Each selected decoder appends one measured register. All other
readers keep their complete old binding, including missing readers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

/-- Exact decoder paths from one selected COPY fan. The new
entries use the registry present at the start of this visit. -/
theorem physicalCopyFanReplayProgram_decoderPaths
    (physical : List DecoratedRootSlot) (receipt : BlackBigonStripReceipt)
    (words : AddressedWord × List ℕ) (paths : DecoderStripPaths) (order : List Bool)
    (out : BlackBigonSeamFanReplayOutput)
    (written : physicalCopyFanReplayProgram.run ((physical,receipt),words,paths,order) = some out)
    (aligned : paths.1.length = paths.2.length)
    (distinct : ((physical.filter Prod.fst).map Prod.snd).Nodup) :
    let fan := (physical.filter Prod.fst).map Prod.snd
    out.2.1.1.1.length = out.2.1.1.2.length ∧
      (∀ id ∉ fan, out.2.1.1.read id = paths.read id) ∧
      (∀ j : Fin fan.length, out.2.1.1.read (fan.get j) = paths.read (fan.get j) ++ [receipt.2.1.length+j.val]) ∧
      ∀ id, paths.read id <+: out.2.1.1.read id := by
  intro fan
  rw [physicalCopyFanReplayProgram_run] at written
  change (receipt.2.1[receipt.2.2.1]?).map _ = some out at written
  cases received : receipt.2.1[receipt.2.2.1]? with
  | none =>
    rw [received,Option.map_none] at written
    cases written
  | some source =>
    rw [received,Option.map_some,Option.some.injEq] at written
    let bends := decoderFanStripReplayProgram.run (fan,paths,receipt.2.1,source)
    have route : out.2.1.1 = bends.1 :=
      (congrArg (fun row : BlackBigonSeamFanReplayOutput => row.2.1.1) written).symm
    obtain ⟨_,length,_,_,same,added⟩ :=
      decoderFanStripReplayProgram_addresses fan paths receipt.2.1 source aligned distinct
    have outside : ∀ id ∉ fan, out.2.1.1.read id = paths.read id := by rw [route]; exact same
    have inside (j : Fin fan.length) : out.2.1.1.read (fan.get j) =
        paths.read (fan.get j) ++ [receipt.2.1.length+j.val] := by
      rw [route]
      exact (added j).1
    refine ⟨by rw [route]; exact length,outside,inside,?_⟩
    intro id
    by_cases member : id ∈ fan
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
      rw [inside]
      exact List.prefix_append _ _
    · rw [outside id member]

end SymPlGH.Record
