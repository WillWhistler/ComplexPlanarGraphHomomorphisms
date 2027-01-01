module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamFanReplay
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripCornerWords
public import SymPlGH.Problem.BlackBigon.BlackBigonMateStrip
public import SymPlGH.Problem.Degree.DegreeTwoDecoderStripPackets

/-!
# Apply a paid fan to an already placed pair of aliases

All previous strip positions retain their packets. Appending the
reverse decoder legs and the live mates reads one source word,
with consecutive coordinates from the same physical strand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

abbrev keepBeforeDual {source : Fin n} (ext : WordDag.Extension (words.push (.dual source))) :
    WordDag.Extension words :=
  ⟨ext.size,ext.dag,(Nat.le_succ n).trans ext.grows,fun i => by
    have address : i.castLE ((Nat.le_succ n).trans ext.grows) = i.castSucc.castLE ext.grows := Fin.ext rfl
    rw [address,ext.keeps,WordDag.read_push_castSucc]⟩

attribute [local irreducible] blackBigonSeamFanReplayProgram blackBigonOneStripFanProgram
  blackBigonOneStripDecoderFanProgram blackBigonOneStripCornerFanProgram
  decoderFanStripReplayProgram blackBigonOneStripCornerReplayProgram

omit [Nonempty I] in
set_option maxRecDepth 2700 in
/-- Read the mixed arms of one paid visit in an already placed fan.
The two alias coordinates, all new path addresses, and the shared
dual word come from a single replay receipt. -/
theorem physicalCopyFanReplayProgram_reads {births cuts : ℕ} (prior : WordDag.EditTrace ℕ words births cuts)
    (directory : ℕ → NativeArchivedHostStrip words ports sources one)
    (physical : List DecoratedRootSlot) (mark : LiveHostProjectorMark)
    (visit : ℕ × ℕ) (old registry : List ℕ) (paths : DecoderStripPaths) (oldFirst : List Bool)
    (registered : ∀ i < registry.length, registry[i]? = some (directory i).wordAddress.val)
    (sourceFits : visit.1 < registry.length) (lastFits : visit.2+1 < registry.length)
    (fit : ∀ a ∈ old, a < n) (cover : ∀ flag ∈ (physical.filter (fun p => !p.1)).map Prod.snd, flag < old.length)
    (aligned : paths.1.length = paths.2.length) (u v : (directory visit.1).Carrier)
    (left : directory visit.2 = (directory visit.1).withEnds (directory visit.1).target u)
    (right : directory (visit.2+1) = (directory visit.1).withEnds v (directory visit.1).source) :
    let decoders := (physical.filter Prod.fst).map Prod.snd
    let corners := (physical.filter (fun p => !p.1)).map Prod.snd
    let strip := directory visit.1
    let receipt : BlackBigonStripReceipt := (mark,registry,visit.1,visit.2,visit.2+1)
    let bendEnd := registry.length+decoders.length
    ∀ flow : Fin (physical.length+1) → strip.Carrier,
      flow 0 = v → flow (Fin.last physical.length) = u → physical.Nodup →
      ∃ (output : BlackBigonSeamFanReplayOutput) (ext : WordDag.Extension (words.push (.dual strip.wordAddress)))
        (read : ℕ → NativeArchivedHostStrip ext.dag ports sources one),
        physicalCopyFanReplayProgram.run ((physical,receipt),(words.addressedWord,old),paths,oldFirst) = some output ∧
        output.1.1 = ext.dag.addressedWord ∧ ext.size = n+1+corners.length ∧
        (words.push (.dual strip.wordAddress)).addressedWord <+: output.1.1 ∧
        output.1.2.length = old.length ∧ (∀ flag, flag ∉ corners → output.1.2[flag]? = old[flag]?) ∧
        Nonempty (WordDag.EditTrace ℕ ext.dag (births+1+corners.length) cuts) ∧
        registry <+: output.2.1.2 ∧ output.2.1.2.length = registry.length+physical.length ∧
        output.2.1.1.1.length = output.2.1.1.2.length ∧
        (∀ i < output.2.1.2.length, output.2.1.2[i]? = some (read i).wordAddress.val) ∧
        (∀ i < registry.length, read i = (directory i).extendWordTable (keepBeforeDual ext)) ∧
        read visit.2 = (strip.withEnds strip.target (flow (Fin.last physical.length))).extendWordTable
            (keepBeforeDual ext) ∧
        read (visit.2+1) = (strip.withEnds (flow 0) strip.source).extendWordTable (keepBeforeDual ext) ∧
        (∀ id, id ∉ decoders → output.2.1.1.read id = paths.read id) ∧
        (∀ j : Fin decoders.length, let name := decoders.get j
          ∃ position : Fin physical.length,
            physical.get position = (true,name) ∧ position.val = physical.idxOf (true,name) ∧
            output.2.1.1.read name = paths.read name ++ [registry.length+j.val] ∧
            read (registry.length+j.val) = (strip.withEnds (flow position.succ)
                (flow position.castSucc)).extendWordTable
              (keepBeforeDual ext)) ∧
        ∀ j : Fin corners.length, let flag := corners.get j
          ∃ (position : Fin physical.length) (handle : Fin ext.size) (previous : Fin n),
            physical.get position = (false,flag) ∧ position.val = physical.idxOf (false,flag) ∧
            output.2.2[j.val]? = some (flag,bendEnd+j.val) ∧ handle.val = n+1+j.val ∧
            old[flag]? = some previous.val ∧ output.1.2[flag]? = some handle.val ∧
            read (bendEnd+j.val) = (strip.mateVisit (flow position.succ) (flow position.castSucc)).extendWordTable ext ∧
            ext.dag.node handle = if oldFirst[flag]?.getD false then
              .cat (previous.castLE (keepBeforeDual ext).grows) ((Fin.last n).castLE ext.grows)
            else .cat ((Fin.last n).castLE ext.grows) (previous.castLE (keepBeforeDual ext).grows) := by
  intro decoders corners strip receipt bendEnd flow starts ends distinct
  have selected : registry[visit.1]? = some strip.wordAddress.val := registered _ sourceFits
  let names (tag : Bool) := (physical.filter (fun p => p.1 == tag)).map Prod.snd
  have namesAt (tag : Bool) : ∀ id ∈ names tag, (tag,id) ∈ physical := by
    intro id shown
    obtain ⟨⟨side,name⟩,inName,rfl⟩ := List.mem_map.mp shown
    obtain ⟨used,valid⟩ := List.mem_filter.mp inName
    have same : side = tag := beq_iff_eq.mp valid
    exact same ▸ used
  have unique (tag : Bool) : (names tag).Nodup := by
    apply List.Nodup.map_on _ (distinct.filter (fun p => p.1 == tag))
    intro a seenA b seenB same
    exact Prod.ext ((beq_iff_eq.mp (List.mem_filter.mp seenA).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp seenB).2).symm) same
  have decoderPort {id : ℕ} (shown : id ∈ decoders) : (true,id) ∈ physical :=
    namesAt true id (by simpa only [names,beq_true] using shown)
  have cornerPort {id : ℕ} (shown : id ∈ corners) : (false,id) ∈ physical :=
    namesAt false id (by simpa only [names,beq_false] using shown)
  have linearCorners : corners.Nodup := by simpa only [names,beq_false] using unique false
  have linearDecoders : decoders.Nodup := by simpa only [names,beq_true] using unique true
  let signed := words.push (.dual strip.wordAddress)
  let wordOutput := cornerFanStripReplayProgram.run ((signed.addressedWord,old),corners,n,oldFirst)
  obtain ⟨ext,table,width,kept,oldSize,untouched,trace,liveRows⟩ :=
    cornerFanStripReplayProgram_dualTyped words prior old corners strip.wordAddress oldFirst fit cover linearCorners
  let bent := decoderFanStripReplayProgram.run (decoders,paths,registry,strip.wordAddress.val)
  obtain ⟨_,pathAlignment,bendWidth,bendOld,bendOther,bendRows⟩ := decoderFanStripReplayProgram_addresses
    decoders paths registry strip.wordAddress.val aligned linearDecoders
  have bendSize : bent.2.length = bendEnd := bendWidth
  let output : BlackBigonSeamFanReplayOutput :=
    (wordOutput,(bent.1,bent.2 ++ corners.map (fun _ => n)),corners.mapIdx (fun j flag => (flag,bendEnd+j)))
  have wrote : physicalCopyFanReplayProgram.run ((physical, receipt), (words.addressedWord, old), paths,
      oldFirst) = some output := by
    rw [physicalCopyFanReplayProgram_run,selected,Option.map_some]
    simp only [output,wordOutput,signed,WordDag.addressedWord_push,WordDag.addressedWord_length,WordNode.map]
    change some (_, (bent.1,bent.2 ++ _),corners.mapIdx (fun j flag => (flag,bent.2.length+j))) = _
    rw [bendSize]
  let bendPosition (j : Fin decoders.length) : Fin physical.length :=
    ⟨physical.idxOf (true,decoders.get j),List.idxOf_lt_length_iff.mpr
      (decoderPort (List.get_mem decoders j))⟩
  let matePosition (j : Fin corners.length) : Fin physical.length :=
    ⟨physical.idxOf (false,corners.get j),List.idxOf_lt_length_iff.mpr
      (cornerPort (List.get_mem corners j))⟩
  let previous := keepBeforeDual ext
  let bend (j : Fin decoders.length) :=
    (strip.withEnds (flow (bendPosition j).succ) (flow (bendPosition j).castSucc)).extendWordTable previous
  let mate (j : Fin corners.length) :=
    (strip.mateVisit (flow (matePosition j).succ) (flow (matePosition j).castSucc)).extendWordTable ext
  let read (i : ℕ) := if i < registry.length then (directory i).extendWordTable previous
    else if onBend : i-registry.length < decoders.length then bend ⟨i-registry.length,onBend⟩
    else if onMate : i-bendEnd < corners.length then mate ⟨i-bendEnd,onMate⟩
    else (directory i).extendWordTable previous
  have old_read (i) (earlier : i < registry.length) : read i = (directory i).extendWordTable previous :=
    ite_eq_left earlier
  have bendRead (j : Fin decoders.length) : read (registry.length+j.val) = bend j := by
    dsimp only [read]
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,dite_eq_left j.isLt]
  have mateRead (j : Fin corners.length) : read (bendEnd+j.val) = mate j := by
    have outside : ¬ bendEnd+j.val < registry.length := by dsimp only [bendEnd]; omega
    have afterBend : ¬ bendEnd+j.val-registry.length < decoders.length := by dsimp only [bendEnd]; omega
    dsimp only [read]
    rw [ite_eq_right outside,dite_eq_right afterBend,Nat.add_sub_cancel_left,dite_eq_left j.isLt]
  have finalSize : output.2.1.2.length = bendEnd+corners.length := by
    change (bent.2 ++ corners.map (fun _ => n)).length = _
    rw [List.length_append,bendSize,List.length_map]
  have retainedRegistry : registry <+: output.2.1.2 := by
    have retained : registry <+: bent.2 := by
      change registry <+: (decoderFanStripReplayProgram.run (decoders,paths,registry,strip.wordAddress.val)).2
      rw [decoderFanStripReplayProgram_run]
      exact List.prefix_append _ _
    exact retained.trans (List.prefix_append _ _)
  have armCount : decoders.length+corners.length = physical.length := by
    simp only [decoders,corners,List.length_map,← List.countP_eq_length_filter]
    exact (physical.length_eq_countP_add_countP Prod.fst).symm
  have allArms : output.2.1.2.length = registry.length+physical.length := by
    rw [finalSize,show bendEnd = registry.length+decoders.length from rfl,Nat.add_assoc,armCount]
  refine ⟨output,ext,read,wrote,table,width,kept,oldSize,untouched,trace,retainedRegistry,allArms,pathAlignment,
    ?_,old_read,?_,?_,bendOther,?_,?_⟩
  · intro i seen
    rw [finalSize] at seen
    by_cases oldAddress : i < registry.length
    · rw [old_read _ oldAddress,NativeArchivedHostStrip.extendWordTable_address]
      change (bent.2 ++ corners.map (fun _ => n))[i]? = _
      rw [List.getElem?_append_left (bendSize.symm ▸ Nat.lt_of_lt_of_le oldAddress (Nat.le_add_right _ _)),
          bendOld i oldAddress]
      exact registered i oldAddress
    by_cases atBend : i < bendEnd
    · let j : Fin decoders.length := ⟨i-registry.length,by dsimp only [bendEnd] at atBend; omega⟩
      have atRow : i = registry.length+j.val := by dsimp only [j]; omega
      rw [atRow,bendRead,NativeArchivedHostStrip.extendWordTable_address]
      change (bent.2 ++ corners.map (fun _ => n))[registry.length+j.val]? = _
      rw [List.getElem?_append_left (bendSize.symm ▸ Nat.add_lt_add_left j.isLt _)]
      exact (bendRows j).2
    · let j : Fin corners.length := ⟨i-bendEnd,by omega⟩
      have atRow : i = bendEnd+j.val := by dsimp only [j]; omega
      rw [atRow,mateRead]
      change (bent.2 ++ corners.map (fun _ => n))[bendEnd+j.val]? = some n
      rw [← bendSize,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map,
        List.getElem?_eq_getElem j.isLt,Option.map_some]
  · rw [old_read _ (by omega),left,ends]
  · rw [old_read _ lastFits,right,starts]
  · intro j name
    have actual := List.getElem?_idxOf (decoderPort (List.get_mem decoders j))
    change physical[(bendPosition j).val]? = some (true,name) at actual
    rw [List.getElem?_eq_getElem (bendPosition j).isLt,Option.some.injEq] at actual
    exact ⟨bendPosition j,actual,rfl,(bendRows j).1,bendRead j⟩
  · intro j flag
    obtain ⟨handle,earlier,numbered,oldAt,newAt,readNode⟩ := liveRows j
    have actual := List.getElem?_idxOf (cornerPort (List.get_mem corners j))
    change physical[(matePosition j).val]? = some (false,flag) at actual
    rw [List.getElem?_eq_getElem (matePosition j).isLt,Option.some.injEq] at actual
    have written : output.2.2[j.val]? = some (flag,bendEnd+j.val) := by
      change (corners.mapIdx (fun j flag => (flag,bendEnd+j)))[j.val]? = _
      rw [List.getElem?_mapIdx,List.getElem?_eq_getElem j.isLt,Option.map_some]
      rfl
    exact ⟨matePosition j,handle,earlier,actual,rfl,written,numbered,oldAt,newAt,mateRead j,readNode⟩

end SymPlGH.Record
