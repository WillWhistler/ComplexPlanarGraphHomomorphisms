module

public import SymPlGH.Even.Direct.GatherFacts
public import SymPlGH.Even.Direct.GatherJoined
public import SymPlGH.Even.Direct.ShapeFuseNode
public import SymPlGH.Even.Direct.Seed.SeedShape
public import SymPlGH.Even.Direct.ChordAtDisks
public import SymPlGH.Even.Direct.White.WhiteBigonChordFlags

/-!
# The disks of the interior of a chord are disks the fusion takes

Theorem 14.10 and Lemma 14.23. A node the fusion takes stays one
when the program is extended and its ports keep their words (`ReplayTable.FoldedExtraction.FuseNode.keep`). The inputs
of the fusion of a disk on the data (`ReplayTable.FoldedExtraction.DiskFuse`) carry the facts of the gather
(`GatherFacts.fuseDisk`). Names linked through old nodes lie on one face (`sameFace_of_namesLinked`). The interior of a
chord whose inner sides are linked through it is a disk the fusion takes on `u, w` (`chordFuse_one`); otherwise it is
two disks the fusion takes, one on `w` and one on `u` (`chordFuse_two`). A disk stays one after a step that keeps its
ribbons (`DiskFuse.keep`), in particular beside a fused disk (`DiskFuse.afterFuse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **Names linked through old nodes lie on one face** (Section 14): the ports of an old node lie on one face. -/
theorem sameFace_of_namesLinked {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro}
    {old : List MacroVertex} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (F : StemFaces T M m old stem fringe rf) {O : List MacroVertex} (sub : ∀ v ∈ O, v ∈ old) {a c : ℕ}
    (h : NamesLinked O a c) : M.SameFace (rf a) (rf c) := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ step ih =>
    obtain ⟨v, hv, h₁, h₂⟩ := step
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h₂
    exact ih.trans (F.olds v (sub v hv) p hp p' hp')

/-- The two ends of the internal ribbons, the unflagged ends first, are their ends ribbon by ribbon. -/
theorem ribbonEnds_perm_bothEnds : ∀ IO : List ℕ, (ribbonEnds IO).Perm (bothEnds IO)
  | [] => List.Perm.refl _
  | e :: IO => by
    have ih := ribbonEnds_perm_bothEnds IO
    simp only [ribbonEnds, bothEnds, List.map_cons, List.flatMap_cons, List.cons_append, List.singleton_append,
      List.nil_append] at ih ⊢
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ ih))

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}

/-- **A node the fusion takes stays one** when the program is extended and its ports keep their words. -/
theorem FuseNode.keep {m m' : Macro} {v : MacroVertex} (h : X.FuseNode m.1 (macroWord m) v)
    (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (pw : ∀ p ∈ v.2, macroWord m' p.1 = macroWord m p.1) : X.FuseNode m'.1 (macroWord m') v := by
  obtain ⟨more, hm⟩ := ext
  have pwf : v.2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m)) :=
    List.flatMap_congr fun p hp => by simp only [portWord, pw p hp]
  rcases h with ⟨l, hl, n₁, n₂, nat⟩ | ⟨s, ω, r, rfl, hω, hr⟩ |
    ⟨vb, va, J₀, hv, ob, oa, cb, ca, ub, ua, src, tgt, typ, nat⟩
  · exact Or.inl ⟨l, hl, n₁, n₂, by rw [pwf]; exact nat⟩
  · refine Or.inr (Or.inl ⟨s, ω, r, rfl, hω, ?_⟩)
    rw [pw (r,false) (List.mem_singleton_self _)]
    exact hr
  · have w := within _ hv
    obtain ⟨⟨wb, wa⟩, wJ⟩ := w
    have form := ownerForm_append T m.1 more _ (within _ hv) ⟨vb, va, J₀, rfl, ob, oa, nat⟩
    obtain ⟨vb', va', J', eR, ob', oa', nat'⟩ := form
    simp only [Expr.comp.injEq, Expr.tensor.injEq] at eR
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eR
    have wordAt : ∀ x < m.1.length, m'.1.word x = m.1.word x := fun x hx => by
      rw [hm]; exact WordProgram.word_append _ _ hx
    have wb' := Expr.words_append m.1 more vb wb
    have wJ' := Expr.words_append m.1 more J₀ wJ
    refine Or.inr (Or.inr ⟨vb, va, J₀, hv, by rw [hm]; exact ob', by rw [hm]; exact oa', fun l x y e => ?_,
      fun l x y e => ?_, fun w' e => ?_, fun w' e => ?_, ?_, ?_, ?_, by rw [hm]; exact nat'⟩)
    · subst e
      obtain ⟨ix, iy⟩ := wb
      rw [wordAt x ix, wordAt y iy]
      exact cb l x y rfl
    · subst e
      obtain ⟨ix, iy⟩ := wa
      rw [wordAt x ix, wordAt y iy]
      exact ca l x y rfl
    · subst e
      rw [wordAt w' wb]
      exact ub w' rfl
    · subst e
      rw [wordAt w' wa]
      exact ua w' rfl
    · rw [hm, wJ'.1, wb'.2, (Expr.words_append m.1 more va wa).2]
      exact src
    · rw [hm, wJ'.2, pwf]
      exact tgt
    · rw [hm]
      exact typed_append m.1 more J₀ wJ typ

/-- **The ribbons of the interior of a chord carry old words based at the source one** (Section 14). -/
theorem chordRibbons_based {M : LiveMap} {D : ClearData} (hW : D.Written T M) {d e₁ u w e₃ : ℕ} {IO : List ℕ}
    {Oold : List MacroVertex} (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters) :
    ∀ e ∈ IO ++ [u, w], (∀ a ∈ macroWord D.m e, a.1 ∈ T.oldLetters) ∧ PathChain T.letterPath 1 (macroWord D.m e) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  intro e he
  have he' : e ∈ IO ++ (IO ++ [u, w]) := by
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  obtain ⟨v, hv, hp⟩ := List.mem_flatMap.mp (C.ports.symm.subset he')
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
  have vOld : v ∈ D.old := C.interior.subset hv
  have vD : v ∈ D.m.2.2 := W.nodes.symm.subset (List.mem_append_right _ vOld)
  have old := oldP v vOld p hp'
  exact ⟨old, based p.1 (W.wf.ports v vD p hp') old⟩

/-- **A port of a part of a disk lies in the part** when the rest of the disk reads no port of its ribbon. -/
theorem mem_part_of_count {O Op Or : List MacroVertex} (split : O.Perm (Op ++ Or)) {q : ℕ × Bool}
    (hq : q ∈ O.flatMap Prod.snd) (none : (portList Or).count q.1 = 0) : q ∈ Op.flatMap Prod.snd := by
  have h := (split.flatMap_right Prod.snd).subset hq
  rw [List.flatMap_append] at h
  rcases List.mem_append.mp h with h | h
  · exact h
  · exfalso
    obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp h
    have hm : q.1 ∈ portList Or := List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hqv⟩
    have := List.count_pos_iff.mpr hm
    omega

variable (X) in
/-- **The inputs of the fusion of a disk of old nodes on the data** (Section 14): the disk `O` beside the other
old nodes `rest`, of nodes the fusion takes and nodes of the record, reading its internal ribbons `IO` at both ends and
its boundary ports `Bd` in one piece on one face, plane, its ribbons carrying old words based at the source one. -/
structure DiskFuse (M : LiveMap) (D : ClearData) (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
    Prop where
  hold : D.old.Perm (O ++ rest)
  kinds : ∀ v ∈ O, X.FuseNode D.m.1 (macroWord D.m) v
  ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)
  nd : IO.Nodup
  bd_out : ∀ q ∈ Bd, q.1 ∉ IO
  bdNd : (Bd.map Prod.fst).Nodup
  oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord D.m e, a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord D.m e)
  plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])
  joined : RowsJoined (O.map Prod.snd) Bd
  disk : DiskOn O (Bd.map Prod.fst)
  recNodes : ∀ v ∈ O, T.RecordNode D.m v
  bdFace : ∀ q ∈ Bd, ∀ q' ∈ Bd, M.SameFace (D.rf q.1) (D.rf q'.1)

/-- **A fusion of a disk carries the facts of the gather** (Section 14). -/
theorem GatherFacts.fuseDisk {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    {O rest : List MacroVertex} {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) :
    X.GatherFacts ws M D₀ (X.fuseD D O rest IO Bd) b k₀ kk e₀ B E (sc * (X.fusedNode D.m O IO Bd).2.scale) :=
  G.fuse O rest H.hold IO Bd H.kinds H.ports H.nd H.bd_out H.bdNd H.oldBased H.plane H.joined H.disk H.recNodes
    H.bdFace

/-- **The interior of a chord whose inner sides are linked through it is a disk the fusion takes**
(Section 14): its boundary ports are `u` unflagged and `w` flagged. -/
theorem chordFuse_one {M : LiveMap} {D : ClearData} (hW : D.Written T M) (hF : D.Faces T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    (link : NamesLinked Oold u w) (disk : DiskOn Oold [u, w]) {rest : List MacroVertex}
    (hold : D.old.Perm (Oold ++ rest)) :
    X.DiskFuse M D Oold rest IO [(u,false),(w,true)] := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have F : StemFaces T M D.m D.old D.stem D.fringe D.rf := hF
  have inOld : ∀ v ∈ Oold, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_left _ hv)
  have nd := chordAt_names_nodup T W bg C
  obtain ⟨fu, fw, fIO⟩ := chordOold_flags T W bg C opp oldP
  have ndBd : ([(u,false),(w,true)].map Prod.fst ++ IO).Nodup := nd
  have ports₀ := regionPorts_of_names (Bd := [(u,false),(w,true)]) C.ports fIO (fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fu
    · exact fw) ndBd
  have ports : (Oold.flatMap Prod.snd).Perm (bothEnds IO ++ [(u,false),(w,true)]) :=
    ports₀.trans ((ribbonEnds_perm_bothEnds IO).append_right _)
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have wIO : w ∉ IO := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have uw : u ≠ w := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
  have bd_out : ∀ q ∈ [(u,false),(w,true)], q.1 ∉ IO := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact uIO
    · exact wIO
  have bdNd : ([(u,false),(w,true)].map Prod.fst).Nodup := by
    simp only [List.map_cons, List.map_nil]
    exact List.nodup_cons.mpr ⟨by simpa using uw, List.nodup_singleton _⟩
  have bdLinked : ∀ q ∈ [(u,false),(w,true)], ∀ q' ∈ [(u,false),(w,true)], NamesLinked Oold q.1 q'.1 := by
    intro q hq q' hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact .refl
    · exact link
    · exact link.symm
    · exact .refl
  exact ⟨hold, fun v hv => kinds v (inOld v hv), ports, ndIO, bd_out, bdNd,
    fun e he => chordRibbons_based hW C based oldP e (by simpa using he),
    planarRows_of_diskOn ports ndIO bd_out bdNd disk, rowsJoined_of_namesLinked (diskPorts_nodup ports ndIO bd_out bdNd)
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact fu
        · exact fw) bdLinked, disk, fun v hv => recNodes v (inOld v hv),
    fun q hq q' hq' => sameFace_of_namesLinked F inOld (bdLinked q hq q' hq')⟩

/-- **The interior of a chord whose inner sides are not linked through it is two disks the fusion
takes** (Section 14): the part on `w`, its boundary port `w` flagged, beside the part on `u`, and
the part on `u`, its boundary
port `u` unflagged, beside the part on `w`. -/
theorem chordFuse_two {M : LiveMap} {D : ClearData} (hW : D.Written T M) {d : ℕ}
    (bg : M.WhiteBigonAt d) {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex}
    (C : ChordAt M D.old D.stem D.fringe d e₁ u w e₃ IO Oold)
    (kinds : ∀ v ∈ D.old, X.FuseNode D.m.1 (macroWord D.m) v) (recNodes : ∀ v ∈ D.old, T.RecordNode D.m v)
    (opp : OldOpposite T.oldLetters D.m) (based : T.OldBased D.m)
    (oldP : ∀ v ∈ D.old, ∀ p ∈ v.2, ∀ a ∈ macroWord D.m p.1, a.1 ∈ T.oldLetters)
    {Ou Ow : List MacroVertex} {IOu IOw : List ℕ} (split : Oold.Perm (Ou ++ Ow)) (ioSplit : IO.Perm (IOu ++ IOw))
    (portsU : (portList Ou).Perm (IOu ++ (IOu ++ [u]))) (portsW : (portList Ow).Perm (IOw ++ (IOw ++ [w])))
    (du : DiskOn Ou [u]) (dw : DiskOn Ow [w]) {rest : List MacroVertex} (hold : D.old.Perm (Oold ++ rest)) :
    X.DiskFuse M D Ow (Ou ++ rest) IOw [(w,true)] ∧ X.DiskFuse M D Ou (Ow ++ rest) IOu [(u,false)] := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have inOld : ∀ v ∈ Oold, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_left _ hv)
  have inU : ∀ v ∈ Ou, v ∈ Oold := fun v hv => split.symm.subset (List.mem_append_left _ hv)
  have inW : ∀ v ∈ Ow, v ∈ Oold := fun v hv => split.symm.subset (List.mem_append_right _ hv)
  have nd := chordAt_names_nodup T W bg C
  obtain ⟨fu, fw, fIO⟩ := chordOold_flags T W bg C opp oldP
  have ndIO : IO.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  have uIO : u ∉ IO := fun h => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ h)
  have wIO : w ∉ IO := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have uw : u ≠ w := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
  have ndUW : (IOu ++ IOw).Nodup := ioSplit.nodup_iff.mp ndIO
  have ndU : IOu.Nodup := (List.nodup_append.mp ndUW).1
  have ndW : IOw.Nodup := (List.nodup_append.mp ndUW).2.1
  have disj : ∀ e ∈ IOu, e ∉ IOw := fun e h₁ h₂ => (List.nodup_append.mp ndUW).2.2 e h₁ e h₂ rfl
  have ioU : ∀ e ∈ IOu, e ∈ IO := fun e h => ioSplit.symm.subset (List.mem_append_left _ h)
  have ioW : ∀ e ∈ IOw, e ∈ IO := fun e h => ioSplit.symm.subset (List.mem_append_right _ h)
  have cU : ∀ e, e ∉ IOu → e ≠ u → (portList Ou).count e = 0 := fun e h₁ h₂ => by
    rw [portsU.count_eq, List.count_append, List.count_append, List.count_eq_zero_of_not_mem h₁,
      List.count_eq_zero_of_not_mem (by simpa using h₂)]
  have cW : ∀ e, e ∉ IOw → e ≠ w → (portList Ow).count e = 0 := fun e h₁ h₂ => by
    rw [portsW.count_eq, List.count_append, List.count_append, List.count_eq_zero_of_not_mem h₁,
      List.count_eq_zero_of_not_mem (by simpa using h₂)]
  have splitW : Oold.Perm (Ow ++ Ou) := split.trans List.perm_append_comm
  -- the part on `w`
  have endsW : ∀ e ∈ IOw, (e,false) ∈ Ow.flatMap Prod.snd ∧ (e,true) ∈ Ow.flatMap Prod.snd := fun e he =>
    ⟨mem_part_of_count splitW (fIO e (ioW e he)).1 (cU e (fun h => disj e h he) fun h => uIO (h ▸ ioW e he)),
      mem_part_of_count splitW (fIO e (ioW e he)).2 (cU e (fun h => disj e h he) fun h => uIO (h ▸ ioW e he))⟩
  have bdW : (w,true) ∈ Ow.flatMap Prod.snd := mem_part_of_count splitW fw (cU w (fun h => wIO (ioU w h)) uw.symm)
  have portsW' : (Ow.flatMap Prod.snd).Perm (bothEnds IOw ++ [(w,true)]) :=
    (regionPorts_of_names (Bd := [(w,true)]) portsW endsW (fun p hp => by rw [List.mem_singleton.mp hp]; exact bdW)
      (List.nodup_cons.mpr ⟨fun h => wIO (ioW w h), ndW⟩)).trans ((ribbonEnds_perm_bothEnds IOw).append_right _)
  -- the part on `u`
  have endsU : ∀ e ∈ IOu, (e,false) ∈ Ou.flatMap Prod.snd ∧ (e,true) ∈ Ou.flatMap Prod.snd := fun e he =>
    ⟨mem_part_of_count split (fIO e (ioU e he)).1 (cW e (disj e he) fun h => wIO (h ▸ ioU e he)),
      mem_part_of_count split (fIO e (ioU e he)).2 (cW e (disj e he) fun h => wIO (h ▸ ioU e he))⟩
  have bdU : (u,false) ∈ Ou.flatMap Prod.snd := mem_part_of_count split fu (cW u (fun h => uIO (ioW u h)) uw)
  have portsU' : (Ou.flatMap Prod.snd).Perm (bothEnds IOu ++ [(u,false)]) :=
    (regionPorts_of_names (Bd := [(u,false)]) portsU endsU (fun p hp => by rw [List.mem_singleton.mp hp]; exact bdU)
      (List.nodup_cons.mpr ⟨fun h => uIO (ioU u h), ndU⟩)).trans ((ribbonEnds_perm_bothEnds IOu).append_right _)
  have ribs := chordRibbons_based hW C based oldP
  have rowOf : ∀ {Op : List MacroVertex} {q : ℕ × Bool}, q ∈ Op.flatMap Prod.snd → ∃ x ∈ Op.map Prod.snd, q ∈ x :=
    fun hq => by
      obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
      exact ⟨v.2, List.mem_map_of_mem hv, hqv⟩
  have single : ∀ (q : ℕ × Bool) (f : ℕ → ℕ), ∀ p ∈ [q], ∀ p' ∈ [q], M.SameFace (f p.1) (f p'.1) := by
    intro q f p hp p' hp'
    rw [List.mem_singleton.mp hp, List.mem_singleton.mp hp']
    exact ⟨0, rfl⟩
  refine ⟨⟨?_, fun v hv => kinds v (inOld v (inW v hv)), portsW', ndW, ?_, by simp, fun e he => ribs e ?_,
    planarRows_of_diskOn portsW' ndW ?_ (by simp) dw, FoldedExtraction.rowsJoined_single (rowOf bdW), dw,
    fun v hv => recNodes v (inOld v (inW v hv)), single _ _⟩,
    ⟨?_, fun v hv => kinds v (inOld v (inU v hv)), portsU', ndU, ?_, by simp, fun e he => ribs e ?_,
    planarRows_of_diskOn portsU' ndU ?_ (by simp) du, FoldedExtraction.rowsJoined_single (rowOf bdU), du,
    fun v hv => recNodes v (inOld v (inU v hv)), single _ _⟩⟩
  · refine hold.trans ((splitW.append_right rest).trans ?_)
    rw [List.append_assoc]
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact fun h => wIO (ioW w h)
  · rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (ioW e h)
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      simp
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact fun h => wIO (ioW w h)
  · refine hold.trans ((split.append_right rest).trans ?_)
    rw [List.append_assoc]
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact fun h => uIO (ioU u h)
  · rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ (ioU e h)
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
      subst h
      simp
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact fun h => uIO (ioU u h)

/-- **A disk stays a disk the fusion takes** after a step that keeps it among the old nodes, extends the program and
keeps the words of its ribbons and the faces of its boundary ports. -/
theorem DiskFuse.keep {M : LiveMap} {D D' : ClearData} (hW : D.Written T M) {O rest rest' : List MacroVertex}
    {IO : List ℕ} {Bd : List (ℕ × Bool)} (H : X.DiskFuse M D O rest IO Bd) (hold' : D'.old.Perm (O ++ rest'))
    (ext : ∃ more : WordProgram, D'.m.1 = D.m.1 ++ more)
    (pw : ∀ e ∈ IO ++ Bd.map Prod.fst, macroWord D'.m e = macroWord D.m e)
    (rf' : ∀ q ∈ Bd, D'.rf q.1 = D.rf q.1) : X.DiskFuse M D' O rest' IO Bd := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have inD : ∀ v ∈ O, v ∈ D.m.2.2 := fun v hv =>
    W.nodes.symm.subset (List.mem_append_right _ (H.hold.symm.subset (List.mem_append_left _ hv)))
  have within : ∀ v ∈ O, ∀ recipe, v.1 = .inr recipe → recipe.Within D.m.1.length := fun v hv recipe hr =>
    W.wf.recipes v (inD v hv) recipe hr
  have port_in : ∀ v ∈ O, ∀ p ∈ v.2, p.1 ∈ IO ++ Bd.map Prod.fst := by
    intro v hv p hp
    rcases List.mem_append.mp (H.ports.subset (List.mem_flatMap.mpr ⟨v, hv, hp⟩)) with h | h
    · exact List.mem_append_left _ (mem_bothEnds.mp h)
    · exact List.mem_append_right _ (List.mem_map_of_mem h)
  refine ⟨hold', fun v hv => (H.kinds v hv).keep ext (within v hv) fun p hp => pw p.1 (port_in v hv p hp), H.ports,
    H.nd, H.bd_out, H.bdNd, fun e he => by rw [pw e he]; exact H.oldBased e he, H.plane, H.joined, H.disk,
    fun v hv => T.recordNode_of_extends ext (within v hv) (H.recNodes v hv), fun q hq q' hq' => ?_⟩
  rw [rf' q hq, rf' q' hq']
  exact H.bdFace q hq q' hq'

/-- **A disk beside a fused disk stays a disk the fusion takes** (Section 14): its ribbons are none of the internal
ribbons of the fused disk. -/
theorem DiskFuse.afterFuse {M : LiveMap} {D : ClearData} (hW : D.Written T M) {O₁ O₂ rest : List MacroVertex}
    {IO₁ IO₂ : List ℕ} {Bd₁ Bd₂ : List (ℕ × Bool)} (H₁ : X.DiskFuse M D O₁ (O₂ ++ rest) IO₁ Bd₁)
    (H₂ : X.DiskFuse M D O₂ (O₁ ++ rest) IO₂ Bd₂) (apart : ∀ e ∈ IO₂ ++ Bd₂.map Prod.fst, e ∉ IO₁) :
    X.DiskFuse M (X.fuseD D O₁ (O₂ ++ rest) IO₁ Bd₁) O₂ (rest ++ [X.fusedOwner D.m O₁ IO₁ Bd₁]) IO₂ Bd₂ := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨-, -, -, -, -, -, -, -, prog, -, words', -⟩ := X.fuseWrite_spec D.m O₁ IO₁ Bd₁ W.wf
    (fuseD_nodes M D hW H₁.hold) H₁.kinds H₁.ports H₁.nd H₁.bd_out H₁.bdNd (fuseD_inNames M D hW H₁.hold H₁.ports)
    H₁.oldBased H₁.plane H₁.joined
  refine H₂.keep hW ?_ ⟨_, prog⟩ (fun e he => words' e (fuseD_inNames M D hW H₂.hold H₂.ports e he) (apart e he))
    fun _ _ => rfl
  show ((O₂ ++ rest) ++ [X.fusedOwner D.m O₁ IO₁ Bd₁]).Perm (O₂ ++ (rest ++ [X.fusedOwner D.m O₁ IO₁ Bd₁]))
  rw [List.append_assoc]

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
