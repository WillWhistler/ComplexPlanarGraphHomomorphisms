module

public import SymPlGH.Even.Direct.GatherRuns
public import SymPlGH.Even.Direct.GatherFuseRecord
public import SymPlGH.Even.Direct.White.WhitePetalFuseTyped
public import SymPlGH.Even.Direct.White.WhitePetalFuseDisk
public import SymPlGH.Even.Direct.OppositeSteps

/-!
# The fusion of a disk of old nodes on the data of a written drawing

Theorem 14.10 and Lemma 14.23. On the data of a written drawing during the
gather of a white bigon, the fusion writer replaces a plane disk `O` of old nodes by the owner of the fused node on its
boundary ports (`ReplayTable.FoldedExtraction.fuseD`). The internal ribbons of the disk are ribbons of no physical node
(`WrittenData.internal_apart`), so the step keeps the written drawing and the face assignment; the value is the scale
of the fusion, a unit, times the value after the step; the fused owner is a node the gather writes (a node of the
record in the owner form, `fusedOwner_recordNode`), the words written read old letters, every old ribbon keeps both
ends, and the step is typed when the nodes of the disk are (`ReplayTable.FoldedExtraction.fuseD_spec`). The nodes of
the drawing are the disk, the physical material and the other old nodes (`fuseD_nodes`), and the ribbons of the disk
are ribbons of the drawing (`fuseD_inNames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The nodes of a written drawing with a disk of old nodes first** (Section 14): the disk `O`, then the physical
material and the other old nodes `rest`. -/
theorem fuseD_nodes (M : LiveMap) (D : ClearData) (hW : D.Written T M) {O rest : List MacroVertex}
    (hold : D.old.Perm (O ++ rest)) :
    D.m.2.2.Perm (O ++ (M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      T.stemPhysical M D.root D.stem D.fringe ++ rest)) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  refine W.nodes.trans ?_
  have := (List.Perm.refl (M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
    T.stemPhysical M D.root D.stem D.fringe)).append hold
  refine this.trans ?_
  rw [List.perm_iff_count]; intro z
  simp only [List.count_append]
  omega

/-- **The ribbons of a disk of old nodes are ribbons of the drawing**: its internal ribbons and its boundary ports. -/
theorem fuseD_inNames (M : LiveMap) (D : ClearData) (hW : D.Written T M) {O rest : List MacroVertex}
    (hold : D.old.Perm (O ++ rest)) {IO : List ℕ} {Bd : List (ℕ × Bool)}
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) :
    ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ D.m.2.1.map Prod.fst := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  intro e he
  have hq : ∃ q ∈ O.flatMap Prod.snd, q.1 = e := by
    rcases List.mem_append.mp he with h | h
    · exact ⟨(e,false), ports.symm.subset (List.mem_append_left _ (mem_bothEnds.mpr h)), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      exact ⟨q, ports.symm.subset (List.mem_append_right _ hq), rfl⟩
  obtain ⟨q, hq, rfl⟩ := hq
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp hq
  exact W.wf.ports v ((fuseD_nodes M D hW hold).symm.subset (List.mem_append_left _ hv)) q hqv

/-- **The fusion of a disk of old nodes on the data** (Section 14): the drawing is the fusion writer
on the disk `O`, the
old nodes are the others `rest` and the fused owner. -/
def fuseD (D : ClearData) (O rest : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) : ClearData :=
  { D with m := X.fuseWrite D.m O IO Bd, old := rest ++ [X.fusedOwner D.m O IO Bd] }

/-- **The fusion of a disk on the data keeps the written drawing** (Section 14): the value is the
scale of the fusion, a unit, times the value after the step; the face assignment, the plane drawing, the slots and the
empty word are kept; the record clauses of a step of the gather hold; and the step is typed when the nodes of the disk
are. -/
theorem fuseD_spec (M : LiveMap) (D : ClearData) (hW : D.Written T M) (hF : D.Faces T M)
    (O rest : List MacroVertex) (hold : D.old.Perm (O ++ rest)) (IO : List ℕ) (Bd : List (ℕ × Bool))
    (kinds : ∀ v ∈ O, X.FuseNode D.m.1 (macroWord D.m) v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord D.m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord D.m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse]))
    (joined : RowsJoined (O.map Prod.snd) Bd) (disk : DiskOn O (Bd.map Prod.fst))
    (recNodes : ∀ v ∈ O, T.RecordNode D.m v) (bdFace : ∀ q ∈ Bd, ∀ q' ∈ Bd, M.SameFace (D.rf q.1) (D.rf q'.1))
    (ws : WordProgram) (pre : ∃ more, D.m.1 = ws ++ more) (e₀ b kk : ℕ) (B : ℕ → LabelledWord)
    (slots : SlotsBelow b kk D.m) (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) :
    let D' := X.fuseD D O rest IO Bd
    macroDenote T.alphabet D.m = (X.fusedNode D.m O IO Bd).2.scale * macroDenote T.alphabet D'.m ∧
      (X.fusedNode D.m O IO Bd).2.scale ≠ 0 ∧
      D'.Written T M ∧ D'.Faces T M ∧ (D.m.toMap.IsPlanar → D'.m.toMap.IsPlanar) ∧ SlotsBelow b kk D'.m ∧
      D'.m.1.word e₀ = [] ∧ e₀ < D'.m.1.length ∧ (∃ more, D'.m.1 = ws ++ more) ∧
      T.GatherRecord ws e₀ b kk kk B D D' [] ∧
      (∀ R : RouteTyping, X.FuseRouteTyped R → (∀ v ∈ O, NodeTypedAt T R D.m v) → TypedStep T R D.m D'.m) := by
  intro D'
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have F : StemFaces T M D.m D.old D.stem D.fringe D.rf := hF
  set Z := M.corners T.L D.hostIn ++ M.copies T.L D.legs ++ ([] : List (List ℕ)).map (copyNode T.L) ++
    T.stemPhysical M D.root D.stem D.fringe ++ rest with hZ
  have hn : D.m.2.2.Perm (O ++ Z) := fuseD_nodes M D hW hold
  have port_in : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ++ Bd.map Prod.fst := by
    intro v hv q hq
    have h1 := ports.subset (List.mem_flatMap.mpr ⟨v,hv,hq⟩)
    rcases List.mem_append.mp h1 with h2 | h2
    · exact List.mem_append_left _ (mem_bothEnds.mp h2)
    · exact List.mem_append_right _ (List.mem_map_of_mem h2)
  have in_names := fuseD_inNames M D hW hold ports
  obtain ⟨val, scale, wf', nodes', rowEq, nf, rt, tr, prog, names', words', -⟩ :=
    X.fuseWrite_spec D.m O IO Bd W.wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  have oldSub : O.Subperm D.old := (List.sublist_append_left O rest).subperm.trans hold.symm.subperm
  have twoIO : ∀ e ∈ IO, (portList O).count e = 2 := by
    intro e he
    have hb : e ∉ Bd.map Prod.fst := by
      intro h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact bd_out q hq he
    rw [(portList_of_ports ports).count_eq]
    simp [List.count_append,List.count_eq_one_of_mem nd he,List.count_eq_zero_of_not_mem hb]
  have keep : ∀ e ∈ D.m.2.1.map Prod.fst, e ∉ IO → macroWord D'.m e = macroWord D.m e := fun e he hI =>
    words' e he hI
  have W' : D'.Written T M := by
    refine W.oldStep T wf' (nodes'.trans ?_) fun e he hp => keep e he fun hI =>
      W.internal_apart T oldSub (twoIO e hI) hp
    show (Z ++ [X.fusedOwner D.m O IO Bd]).Perm _
    simp only [hZ, List.append_assoc]
    exact List.Perm.refl _
  have namesSub : ∀ e ∈ D'.m.2.1.map Prod.fst, e ∈ D.m.2.1.map Prod.fst ∧ e ∉ IO := fun e he => (names' e).mp he
  have oldIn : ∀ v ∈ rest, v ∈ D.old := fun v hv => hold.symm.subset (List.mem_append_right _ hv)
  have restPorts : ∀ v ∈ rest, ∀ p ∈ v.2, p.1 ∈ D.m.2.1.map Prod.fst := fun v hv p hp =>
    W.wf.ports v (W.nodes.symm.subset (List.mem_append_right _ (oldIn v hv))) p hp
  have bdWords : ∀ q ∈ Bd, macroWord D'.m q.1 = macroWord D.m q.1 := fun q hq =>
    keep q.1 (in_names q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))) (bd_out q hq)
  -- the faces
  have F' : D'.Faces T M := by
    refine ⟨fun hc e he hold' => ?_, fun v hv p hp p' hp' => ?_, F.leaves, F.stems⟩
    · obtain ⟨heD, hI⟩ := namesSub e he
      rw [keep e heD hI] at hold'
      exact F.darts hc e heD hold'
    · rcases List.mem_append.mp hv with hv | hv
      · exact F.olds v (oldIn v hv) p hp p' hp'
      · rw [List.mem_singleton] at hv
        subst hv
        have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
        rw [e₁] at hp hp'
        exact bdFace p hp p' hp'
  -- the record
  have prog' : (X.fuseWrite D.m O IO Bd).1 = D.m.1 ++ X.fuseMoreOf D.m O IO Bd := prog
  have record : T.GatherRecord ws e₀ b kk kk B D D' [] := by
    refine ⟨fun e he => Or.inl ⟨(namesSub e he).1, keep e (namesSub e he).1 (namesSub e he).2⟩, fun v hv => ?_,
      ⟨X.fuseMoreOf D.m O IO Bd, prog', X.fuseMoreOf_letters ws D.m O IO Bd pre
        (fun e he => (oldBased e he).1) port_in⟩, fun opp => ?_, fun based e he hold' => ?_, wiringWellFormed_nil,
      fun _ hev => absurd hev List.not_mem_nil, fun _ hev => absurd hev List.not_mem_nil, fun L rep fresh => ?_⟩
    · rcases List.mem_append.mp hv with hv | hv
      · exact Or.inl (oldIn v hv)
      · rw [List.mem_singleton] at hv
        subst hv
        right
        refine ⟨X.fusedOwner_recordNode D.m O IO Bd W.wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
          recNodes, fun ⟨l, el⟩ => (by cases el), fun recipe hr => ?_, fun p hp a ha => ?_⟩
        · simp only [fusedOwner, Sum.inr.injEq] at hr
          subst hr
          exact nf.ownerForm
        · have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
          rw [e₁] at hp
          rw [bdWords p hp] at ha
          exact (oldBased p.1 (List.mem_append_right _ (List.mem_map_of_mem hp))).1 a ha
    · have opp₁ : OldOpposite T.oldLetters (D.m.extendWords (X.fuseMoreOf D.m O IO Bd)) :=
        opp.extendWords (NamesOK.of_wellFormed W.wf) _
      refine opp₁.replaceRegion O [X.fusedOwner D.m O IO Bd] IO []
        (show O.Subperm (D.m.extendWords (X.fuseMoreOf D.m O IO Bd)).2.2 from
          (List.sublist_append_left O Z).subperm.trans hn.symm.subperm) (fun q hq hI _ => ?_)
        (fun e he => absurd he List.not_mem_nil)
      have e₁ : (X.fusedOwner D.m O IO Bd).2 = Bd := rowEq
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e₁]
      rcases List.mem_append.mp (ports.subset hq) with h | h
      · exact absurd (mem_bothEnds.mp h) hI
      · exact h
    · obtain ⟨heD, hI⟩ := namesSub e he
      rw [keep e heD hI] at hold' ⊢
      exact based e heD hold'
    · refine ⟨fun e he hold' => ?_, fresh⟩
      obtain ⟨heD, hI⟩ := namesSub e he
      rw [keep e heD hI] at hold' ⊢
      exact rep e heD hold'
  refine ⟨val, scale, W', F', fun pl => X.fuseWrite_isPlanar D.m O IO Bd W.wf hn ports nd bd_out bdNd rowEq disk pl,
    fun e he => slots e (namesSub e he).1, ?_, ?_, ?_, record, fun R FR typedO => ?_⟩
  · show (X.fuseWrite D.m O IO Bd).1.word e₀ = []
    rw [prog']; rw [WordProgram.word_append _ _ helen]; exact empty
  · show e₀ < (X.fuseWrite D.m O IO Bd).1.length
    rw [prog']; simp; omega
  · obtain ⟨more, hm⟩ := pre
    exact ⟨more ++ X.fuseMoreOf D.m O IO Bd, by
      show (X.fuseWrite D.m O IO Bd).1 = _
      rw [prog', hm, List.append_assoc]⟩
  · have oldNodes : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels := by
      intro v hv l hl
      rcases recNodes v hv with ⟨l', hl', el⟩ | ⟨recipe, hr, -, -⟩
      · rw [hl] at el; cases el; exact hl'
      · rw [hl] at hr; cases hr
    exact X.fuseWrite_typed R FR D.m O IO Bd W.wf hn ports nd bd_out typedO oldNodes wf' rowEq rt tr

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
