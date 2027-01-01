module

public import SymPlGH.Even.Direct.Core.CoreGatherBundle
public import SymPlGH.Even.Direct.GatherBigonNext

/-!
# The fusions of the gather of a white bigon take their disks

Theorem 14.10 and Lemma 14.23: the program of the gather
computes the gather when its fusions take their disks (`ReplayTable.FoldedExtraction.GatherFuses`). A disk the gather
fuses on written data (`ReplayTable.FoldedExtraction.DiskFuse`) is one the fusion takes
(`ReplayTable.FoldedExtraction.DiskFuse.fuse_takes`). On two disks, the disk on `u` is fused on the data after the
gather of the disk on `w`: after its fusion alone when the owner on `w` keeps its factors, after the ungluing and the
exit of its vacuum otherwise; in both cases the disk on `u` stays a disk the gather fuses
(`ReplayTable.FoldedExtraction.chordGather_two_secondDisk`, by `ReplayTable.FoldedExtraction.chordGather_two_exitDisk`
of the gather on two disks). So at a white bigon of a route-typed shape, with the clearing read for the gather
(`ReplayTable.Shape.tag3Clear_gather`), the fusions of the gather take their disks
(`ReplayTable.Shape.tag3Gather_fuses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

variable {X} in
/-- **A disk the gather fuses on written data is a disk the fusion takes.** -/
theorem DiskFuse.fuse_takes {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O rest : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) : X.FuseTakes D.m O IO Bd := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  refine ⟨W.wf, ⟨_, fuseD_nodes M D hW H.hold⟩, H.kinds, fun v hv p hp => ?_, fuseD_inNames M D hW H.hold H.ports,
    H.oldBased⟩
  rcases List.mem_append.mp (H.ports.subset (List.mem_flatMap.mpr ⟨v, hv, hp⟩)) with h | h
  · exact List.mem_append_left _ (mem_bothEnds.mp h)
  · exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- **The fusions of the gather take their disks whatever the other old nodes.** -/
theorem GatherFuses.rest (M : LiveMap) (D : ClearData) (d b u w : ℕ) (O rest rest' : List MacroVertex)
    (IO : List ℕ) : X.GatherFuses M D d b u w O rest IO → X.GatherFuses M D d b u w O rest' IO := by
  unfold GatherFuses
  rw [(X.ownerGatherD_sameCore M (ClearData.SameCore.refl D) d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
    (linkedPart O u ++ rest') (unlinkedNames IO O u) [(w, true)]).1.m]
  exact id

/-- **The disk on `u` of a gather on two disks is a disk the fusion takes on the data after the gather of the disk on
`w`** (Section 14): after the fusion of the disk on `w` alone, or after the ungluing and the exit
of the vacuum of its owner. -/
theorem chordGather_two_secondDisk {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    {Ou Ow rest : List MacroVertex} {IOu IOw : List ℕ} (Hw : X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)])
    (Hu₁ : X.DiskFuse M (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]) Ou
      (rest ++ [X.fusedOwner D.m Ow IOw [(w,true)]]) IOu [(u,false)]) :
    X.FuseTakes (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1.m Ou IOu [(u, false)] := by
  have W₁ : (X.fuseD D Ow (Ou ++ rest) IOw [(w,true)]).Written T M :=
    ((GatherFacts.of_step_facts (X := X) S wf₀ slots₀ (entranceLabel fun _ => ([] : Word))
      fun _ _ _ => entranceLabel_of_nil rfl).fuseDisk Hw).written
  cases hfw : (X.fusedNode D.m Ow IOw [(w,true)]).2.fa with
  | none =>
    have e : (X.ownerGatherD M D d b 8 Ow (Ou ++ rest) IOw [(w, true)]).1 = X.fuseD D Ow (Ou ++ rest) IOw [(w,true)] :=
      by simp only [ownerGatherD, hfw]
    rw [e]
    exact Hu₁.fuse_takes W₁
  | some ωw =>
    obtain ⟨W₃, Hu₃, -⟩ := chordGather_two_exitDisk S wf₀ slots₀ bg C Hw Hu₁ hfw
    exact Hu₃.fuse_takes W₃

/-- **The fusion of the interior of a chord on one disk takes it** (Section 14). -/
theorem chordGather_fuses_one {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) : X.GatherFuses M D d b u w Oold rest IO := by
  unfold GatherFuses
  simp only [link, ↓reduceIte]
  exact (X.chordFuse_one S.written S.faces bg C kinds recNodes opp based oldP link disk hold).fuse_takes S.written

/-- **The fusions of the interior of a chord on two disks take them** (Section 14). -/
theorem chordGather_fuses_two {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (hl : ¬ NamesLinked Oold u w) (split : Oold.Perm (linkedPart Oold u ++ unlinkedPart Oold u))
    (ioSplit : IO.Perm (linkedNames IO Oold u ++ unlinkedNames IO Oold u))
    (portsU : (portList (linkedPart Oold u)).Perm (linkedNames IO Oold u ++ (linkedNames IO Oold u ++ [u])))
    (portsW : (portList (unlinkedPart Oold u)).Perm
      (unlinkedNames IO Oold u ++ (unlinkedNames IO Oold u ++ [w])))
    (du : DiskOn (linkedPart Oold u) [u]) (dw : DiskOn (unlinkedPart Oold u) [w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) : X.GatherFuses M D d b u w Oold rest IO := by
  unfold GatherFuses
  simp only [hl, ↓reduceIte]
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  have nd := chordAt_names_nodup T W bg C
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have ndUW : (linkedNames IO Oold u ++ unlinkedNames IO Oold u).Nodup := ioSplit.nodup_iff.mp ndIO
  have apart : ∀ e ∈ linkedNames IO Oold u ++ [(u,false)].map Prod.fst, e ∉ unlinkedNames IO Oold u := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact fun h' => (List.nodup_append.mp ndUW).2.2 e h e h' rfl
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      exact fun h' => uIO (ioSplit.symm.subset (List.mem_append_right _ h'))
  obtain ⟨Hw, Hu⟩ :=
    X.chordFuse_two S.written bg C kinds recNodes opp based oldP split ioSplit portsU portsW du dw hold
  have Hu₁ := DiskFuse.afterFuse S.written Hw Hu apart
  exact ⟨Hw.fuse_takes S.written, X.chordGather_two_secondDisk S wf₀ slots₀ bg C Hw Hu₁⟩

/-- **The fusions of the gather of the interior of a chord take their disks** (Section 14): on
written data after the clearing whose interior is attached to the inner sides of the chord, in a plane drawing, by the
two cases of `chordAt_disks_ports`. -/
theorem gatherFuses_of_written {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b e₀ : ℕ}
    {Ec : List WiringEvent} (S : T.StepFacts ws M D₀ D b 8 e₀ Ec) (wf₀ : D₀.m.WellFormed)
    (slots₀ : SlotsBelow b 0 D₀.m) {d : ℕ} (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (attached : ∀ v ∈ Oold, ∃ q ∈ v.2, NamesLinked Oold u q.1 ∨ NamesLinked Oold w q.1)
    (planar : D.m.toMap.IsPlanar) {rest : List MacroVertex} (hold : D.old.Perm (Oold ++ rest)) :
    X.GatherFuses M D d b u w Oold rest IO := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := S.written
  rcases chordAt_disks_ports T W bg C attached planar with ⟨link, disk⟩ |
    ⟨hl, split, ioSplit, portsU, portsW, du, dw⟩
  · exact X.chordGather_fuses_one S bg C kinds recNodes opp based oldP link disk hold
  · exact X.chordGather_fuses_two S wf₀ slots₀ bg C kinds recNodes opp based oldP hl split ioSplit portsU portsW du dw
      hold

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **At a white bigon of a route-typed shape the fusions of the gather take their disks** (for
Lemma 14.13): for the data of the shape and some list `rest` of the other old nodes, the fusions of the gather of the
interior read off the cleared drawing take their disks. The typing data take the physical coupons and the fusion, the
vacua are not of list `1` and are typed at their current only, and the node clauses hold at the old nodes of the
shape. -/
theorem Shape.tag3Gather_fuses (X : T.FoldedExtraction) (entrance : MacroState) (M : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (bg : M.WhiteBigonAt d) {R : RouteTyping}
    (P : T.PhysicalOne R) (typed : s.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf) :
    ∃ rest : List MacroVertex,
      X.GatherFuses M (T.tag3ClearedD M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)
        d s.freshBase (sweepName s.freshBase 5 4)
        (T.tag3ClearedW M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)
        (T.tag3Interior M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length) rest
        (bigonIO (T.tag3Interior M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)
          (sweepName s.freshBase 5 4)
          (T.tag3ClearedW M (clearData₀ s hostIn legs old root stem fringe rf) d s.freshBase s.1.1.length)) := by
  obtain ⟨rest, facts, wf₀, slots₀, C', kinds, recNodes, opp, based, oldP, attached, planar, hold⟩ :=
    Shape.tag3Clear_gather T X entrance M s hostIn legs physical old shape col sh bg P typed vacOne vacTypes
      vacPorts cupsOld W F
  exact ⟨rest, X.gatherFuses_of_written facts wf₀ slots₀ bg C' kinds recNodes opp based oldP attached planar hold⟩

end ReplayTable

end SymPlGH.Record.Direct
