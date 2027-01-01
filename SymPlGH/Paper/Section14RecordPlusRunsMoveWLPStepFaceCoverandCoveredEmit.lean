module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredEmitBigon
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredNodes

/-!
# The emission keeps the cover of the faces (proof of Lemma 14.23, the cover of the faces)

At the emission of the unshaded doubled leaf (`Record.wlpTrackEmit`) the readout leaf of (B2) is attached to the tree
of the hub (`hubAddReadout`), which keeps its crossings and passages (`hubAddReadout_crossings`), and the bigon holds
the emitted vector before its last rotation. The faces away from the bigon keep their cover
(`Record.wlpTrackEmit_faceCoverAt_other`); so does the bigon without an exposed wire, its content and reading staying
(`Record.wlpTrackEmit_faceCoverAt_none`), and with one by the runs of the aligned form
(`Record.wlpTrackEmit_faceCoverAt_some`, from `faceCoverAt_emitted`): `Record.wlpTrackEmit_faceCover`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The tree of the hub with the readout leaf -/

theorem hubSplit_cases {T : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit T = some (U, cz, th)) :
    (∃ k p inv, U = some (k, p, inv) ∧ (T = .equality (.cons (.crossing k p inv (.corner cz)) th) ∨
      (th = .nil ∧ T = .crossing k p inv (.corner cz)))) ∨
    (U = none ∧ (T = .equality (.cons (.corner cz) th) ∨ (th = .nil ∧ T = .corner cz))) := by
  unfold hubSplit at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact .inl ⟨_, _, _, rfl, .inl rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact .inr ⟨rfl, .inl rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact .inl ⟨_, _, _, rfl, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact .inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem hubAddReadout_eq (key k p : ℕ) (T : RTree) :
    (hubSplit T = none ∧ hubAddReadout (some (key, k, p)) T = T) ∨
    ∃ U cz th, hubSplit T = some (U, cz, th) ∧
      ((∃ κ pU inv, U = some (κ, pU, inv) ∧ hubAddReadout (some (key, k, p)) T =
        .equality (.cons (.crossing κ pU inv (.corner cz)) (.cons (.readout key k p 0) th))) ∨
       (U = none ∧ hubAddReadout (some (key, k, p)) T = .equality (.cons (.corner cz) (.cons (.readout key k p 0) th)))) := by
  rcases h : hubSplit T with _ | ⟨_ | ⟨κ, pU, inv⟩, cz, th⟩
  · exact .inl ⟨rfl, by simp [hubAddReadout, h]⟩
  · exact .inr ⟨_, _, _, rfl, .inr ⟨rfl, by simp [hubAddReadout, h]⟩⟩
  · exact .inr ⟨_, _, _, rfl, .inl ⟨_, _, _, rfl, by simp [hubAddReadout, h]⟩⟩

/-- **The readout leaf added to the tree of the hub keeps its crossings and passages, and adds a readout leaf.** -/
theorem hubAddReadout_crossings (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) :
    (hubAddReadout ro T).crossingsKN = T.crossingsKN ∧ (hubAddReadout ro T).crossingsKI = T.crossingsKI ∧
      ∀ x ∈ T.readoutsKND, x ∈ (hubAddReadout ro T).readoutsKND := by
  rcases ro with _ | ⟨key, k, p⟩
  · exact ⟨rfl, rfl, fun x hx => hx⟩
  rcases hubAddReadout_eq key k p T with ⟨-, e⟩ | ⟨U, cz, th, hs, ⟨κ, pU, inv, rfl, e⟩ | ⟨rfl, e⟩⟩
  · rw [e]; exact ⟨rfl, rfl, fun x hx => hx⟩
  · rw [e]
    rcases hubSplit_cases hs with ⟨κ', pU', inv', h', hT⟩ | ⟨h', -⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rcases hT with rfl | ⟨rfl, rfl⟩ <;>
        simp [RTree.crossingsKN, RForest.crossingsKN, RTree.crossingsKI, RForest.crossingsKI,
          RTree.readoutsKND, RForest.readoutsKND] <;> exact fun _ _ _ h => .inr h
    · cases h'
  · rw [e]
    rcases hubSplit_cases hs with ⟨κ', pU', inv', h', -⟩ | ⟨-, hT⟩
    · cases h'
    · rcases hT with rfl | ⟨rfl, rfl⟩ <;>
        simp [RTree.crossingsKN, RForest.crossingsKN, RTree.crossingsKI, RForest.crossingsKI,
          RTree.readoutsKND, RForest.readoutsKND] <;> exact fun _ _ _ h => .inr h

/-- The readout leaf added to a cleared tree of the hub is one of its readout leaves. -/
theorem hubAddReadout_readout {key k p : ℕ} {T : RTree} (hT : hubSplit T ≠ none) :
    (key, p, 0) ∈ (hubAddReadout (some (key, k, p)) T).readoutsKND := by
  rcases hubAddReadout_eq key k p T with ⟨h, -⟩ | ⟨U, cz, th, -, ⟨κ, pU, inv, -, e⟩ | ⟨-, e⟩⟩
  · exact absurd h hT
  · rw [e]; simp [RTree.readoutsKND, RForest.readoutsKND]
  · rw [e]; simp [RTree.readoutsKND, RForest.readoutsKND]

theorem lookup_mem_key {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: l, k, v, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      have : k = k' := by simpa using hk
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_key h)

/-! ## The records of the emission -/

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (F : Record)

/-- The change of the trees of the vertices at the emission. -/
def wlpEmitTrees : ℕ × RTree → ℕ × RTree := fun v =>
  if v.1 = r.graph.leafR₂ d then (v.1, hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) v.2) else v

theorem wlpTrackEmit_vertexTrees :
    (r.wlpTrackEmit ops cT dT d F).vertexTrees = (r.wlpTrackPre ops cT dT d F).vertexTrees.map
      (r.wlpEmitTrees ops cT dT d) := rfl

theorem wlpEmitTrees_crossingsKN (v : ℕ × RTree) :
    (r.wlpEmitTrees ops cT dT d v).2.crossingsKN = v.2.crossingsKN := by
  unfold wlpEmitTrees; split
  · exact (hubAddReadout_crossings _ _).1
  · rfl

theorem wlpEmitTrees_crossingsKI (v : ℕ × RTree) :
    (r.wlpEmitTrees ops cT dT d v).2.crossingsKI = v.2.crossingsKI := by
  unfold wlpEmitTrees; split
  · exact (hubAddReadout_crossings _ _).2.1
  · rfl

theorem wlpEmitTrees_readouts (v : ℕ × RTree) :
    ∀ x ∈ v.2.readoutsKND, x ∈ (r.wlpEmitTrees ops cT dT d v).2.readoutsKND := by
  unfold wlpEmitTrees; split
  · exact (hubAddReadout_crossings _ _).2.2
  · exact fun x hx => hx

theorem wlpTrackEmit_faces_length :
    (r.wlpTrackEmit ops cT dT d F).faces.length = (r.wlpTrackPre ops cT dT d F).faces.length := by
  show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).length = _
  rw [List.length_set]

theorem wlpTrackEmit_face_ne {f : ℕ} (hne : f ≠ r.wlpBigonIdx d) :
    (r.wlpTrackEmit ops cT dT d F).faces.getD f ([], [], 0) = (r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0) := by
  show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD f ([], [], 0) = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm hne)]

theorem wlpTrackEmit_face_bigon (hb : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length) :
    (r.wlpTrackEmit ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0) =
      (((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).1, [r.wlpEmitReading ops cT dT d],
        r.wlpEmitNode ops cT d) := by
  show ((r.wlpTrackPre ops cT dT d F).faces.set _ _).getD _ ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hb]; rfl

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The faces away from the bigon keep their cover at the emission.** -/
theorem wlpTrackEmit_faceCoverAt_other (hP : FaceCover Cat K (r.wlpTrackPre ops cT dT d F)) {f : ℕ}
    (hf : f < (r.wlpTrackEmit ops cT dT d F).faces.length) (hne : f ≠ r.wlpBigonIdx d) :
    FaceCoverAt (Cat := Cat) (K := K) (r.wlpTrackEmit ops cT dT d F) f :=
  faceCoverAt_of_treesMap (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
    (r.wlpEmitTrees ops cT dT d) rfl rfl rfl rfl
    (r.wlpEmitTrees_crossingsKN ops cT dT d) (r.wlpEmitTrees_crossingsKI ops cT dT d)
    (r.wlpEmitTrees_readouts ops cT dT d) hf (by rw [← r.wlpTrackEmit_faces_length ops cT dT d F]; exact hf)
    (r.wlpTrackEmit_face_ne ops cT dT d F hne) hP

/-- **Without an exposed wire the bigon keeps its cover at the emission**: its content and its reading stay. -/
theorem wlpTrackEmit_faceCoverAt_none (hP : FaceCover Cat K (r.wlpTrackPre ops cT dT d F))
    (hb : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length)
    (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = none)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node) :
    FaceCoverAt (Cat := Cat) (K := K) (r.wlpTrackEmit ops cT dT d F) (r.wlpBigonIdx d) := by
  have hro : r.leafReadout (leafEmission ops cT dT) d = none := by
    simp [Record.leafReadout, leafEmission, hm]
  refine faceCoverAt_of_treesMap_reading (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
    (r.wlpEmitTrees ops cT dT d) rfl rfl rfl rfl
    (r.wlpEmitTrees_crossingsKN ops cT dT d) (r.wlpEmitTrees_crossingsKI ops cT dT d)
    (r.wlpEmitTrees_readouts ops cT dT d) (by rw [r.wlpTrackEmit_faces_length ops cT dT d F]; exact hb) hb ?_ ?_ hP
  · rw [r.wlpTrackEmit_face_bigon ops cT dT d F hb, hPread]
    simp [Record.faceReading, wlpEmitReading, hro, _root_.SymPlGH.Paper.Section14Record.readoutItems]
  · unfold Record.faceContent
    rw [r.wlpTrackEmit_face_bigon ops cT dT d F hb]
    rw [Record.faceContent] at hPc
    rw [hPc]
    simp only [wlpEmitNode, emitStep, hm]

end Record

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) (r : Record) (d : ℕ) (F : Record)
  {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- With an exposed wire, the emission writes the dual of its letter before the end of the program. -/
theorem wlpEmit_dual_lt {m : ℕ} (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) :
    (r.leafAligned ops d).1.program.length + 1 <
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program.length := by
  have e : (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1.program =
      (r.leafAligned ops d).1.program ++ emitWords K (r.leafAligned ops d).1.program.length m
        ((r.leafAligned ops d).2.sideWire (!(r.hubSide d))) := by
    simp only [emitStep, hm]; exact Record.pushExprs_program' _ _
  rw [e]; simp [emitWords]

/-- **The nodes of the emitted vector** in a record that extends the emission. -/
theorem wlpEmit_shape {m : ℕ} (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) {s : Record}
    (hEF : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 s)
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length) :
    WEmitShape s (r.wlpEmitNode ops cT d) (r.leafAligned ops d).2.map
      ((r.leafAligned ops d).1.program.length + 1) (r.hubSide d) := by
  set A := r.leafAligned ops d with hA
  set side := r.hubSide d with hside
  set n := A.1.exprs.length with hn
  set o := A.2.sideWire (!side) with ho
  have hstep : emitStep ops cT side A.1 A.2 =
      ((({ A.1 with program := A.1.program ++ emitWords K A.1.program.length m o } : Record)).pushExprs
        (emitNodes ops side (cT m) n A.2.map A.1.program.length (A.1.program.length + 1)
          (A.1.program.length + 2) o), emitForm side n o) := by
    simp only [emitStep, hm]; rfl
  have hget : ∀ (i : ℕ) (e : ENode), (emitNodes ops side (cT m) n A.2.map A.1.program.length
      (A.1.program.length + 1) (A.1.program.length + 2) o)[i]? = some e → s.exprs[n + i]? = some e := by
    intro i e h
    obtain ⟨-, ⟨me, hme⟩⟩ := hEF
    rw [hme, hstep, Record.pushExprs_exprs, List.append_assoc,
      List.getElem?_append_right (by show A.1.exprs.length ≤ n + i; omega)]
    have hl : n + i - A.1.exprs.length = i := by rw [hn]; omega
    rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  have hnode : r.wlpEmitNode ops cT d = (emitForm side n o).node := by
    show (emitStep ops cT side A.1 A.2).2.node = _
    rw [hstep]
  rw [hnode]
  rcases hoa : o with _ | a
  · have e : (emitForm side n none).node = n + 6 := by cases side <;> rfl
    rw [e]
    refine ⟨n + 4, n + 5, cT m, n + 3, n, n + 2, n + 1, hget 6 _ (by rw [hoa]; rfl), by omega, by omega,
      hget 4 _ (by rw [hoa]; rfl), by omega, hget 3 _ (by rw [hoa]; rfl), by omega, by omega,
      hget 2 _ (by rw [hoa]; cases side <;> rfl), by omega, by omega, hget 1 _ (by rw [hoa]; rfl)⟩
  · have e : (emitForm side n (some a)).node = n + 8 := by cases side <;> rfl
    rw [e]
    refine ⟨n + 6, n + 7, cT m, n + 5, n + 2, n + 4, n + 3, hget 8 _ (by rw [hoa]; rfl), by omega, by omega,
      hget 6 _ (by rw [hoa]; rfl), by omega, hget 5 _ (by rw [hoa]; rfl), by omega, by omega,
      hget 4 _ (by rw [hoa]; cases side <;> rfl), by omega, by omega, hget 3 _ (by rw [hoa]; rfl)⟩

/-- **With an exposed wire the bigon keeps its cover at the emission**, from the runs of the aligned form at a record
with the program and the expressions of the emission and no shared leaf. -/
theorem wlpTrackEmit_faceCoverAt_some (hP : FaceCover Cat K (r.wlpTrackPre ops cT dT d F))
    (hb : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length) {m : ℕ}
    (hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hEF : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
      (r.wlpTrackEmit ops cT dT d F))
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hE : Record.ExpOK Cat K (r.wlpTrackEmit ops cT dT d F))
    (hFA : ∃ R : Record, R.program = (r.wlpTrackEmit ops cT dT d F).program ∧
      R.exprs = (r.wlpTrackEmit ops cT dT d F).exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node) :
    FaceCoverAt (Cat := Cat) (K := K) (r.wlpTrackEmit ops cT dT d F) (r.wlpBigonIdx d) := by
  obtain ⟨R, hRp, hRe, hRsh, ⟨sa, ta, hlm, hlc⟩, back, fwd, bB, bF, NM, NC, hX⟩ := hFA
  obtain ⟨-, -, hvF, -, -⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  have eL := exprLegs_congr_fc (K := K) hRp hRe
  have eT : ∀ i, Record.nodeTagged Cat K R i = Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F) i :=
    nodeTagged_congr_fc hRp hRe
  have htgt : (tgtL (Cat.plusProgram (r.wlpTrackEmit ops cT dT d F).program)
      (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F) (r.leafAligned ops d).2.map) 0).length =
      (tgtL (Cat.plusProgram (r.wlpTrackEmit ops cT dT d F).program)
        (Record.nodeTagged Cat K (r.wlpTrackEmit ops cT dT d F) (r.leafAligned ops d).2.node) 0).length := by
    have h := congrArg List.length hX.tgt
    simp only [List.length_map] at h
    rw [← eT, ← eT, ← hRp, length_tgtL, length_tgtL]
    exact h
  have hD : Record.sideDual (r.wlpTrackEmit ops cT dT d F) = Record.sideDual (r.wlpTrackPre ops cT dT d F) := by
    funext κ c; unfold Record.sideDual
    rw [crossingInvs_treesMap (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
      (r.wlpEmitTrees ops cT dT d) rfl rfl (r.wlpEmitTrees_crossingsKI ops cT dT d)]
  have hro : r.leafReadout (leafEmission ops cT dT) d =
      some (r.freshKey, dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1) := by
    simp [Record.leafReadout, leafEmission, hm]
  refine faceCoverAt_emitted (s₀ := r.wlpTrackPre ops cT dT d F) (key := r.freshKey) rfl rfl
    (fun q κ c sd hs => sideOcc_mono (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F) rfl
      (crossingItems_treesMap (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
        (r.wlpEmitTrees ops cT dT d) rfl rfl (r.wlpEmitTrees_crossingsKN ops cT dT d)) hD
      (readoutItems_treesMap (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
        (r.wlpEmitTrees ops cT dT d) rfl rfl (r.wlpEmitTrees_readouts ops cT dT d)) hs)
    (by rw [r.wlpTrackEmit_faces_length ops cT dT d F]; exact hb) (hP _ hb) hPc ?_ ?_ ?_ ?_ hE
    (by rw [← eL]; exact hlm) (by rw [← eL]; exact hlc) htgt (tgtBlocksTo_of_formRunsX hRp hRe hRsh hX)
    (r.wlpEmit_shape ops cT d hm hEF hmA)
  · unfold Record.faceContent
    rw [r.wlpTrackEmit_face_bigon ops cT dT d F hb]
  · rw [r.wlpTrackEmit_face_bigon ops cT dT d F hb, hPread]
    cases hs : r.hubSide d <;>
      simp [Record.faceReading, wlpEmitReading, hro, _root_.SymPlGH.Paper.Section14Record.readoutItems, hs]
  · exact lt_of_lt_of_le (r.wlpEmit_dual_lt ops cT d hm) hEF.length_le
  · obtain ⟨T, hT, hTs⟩ := hhub
    have hmem : (r.graph.leafR₂ d, hubAddReadout (r.leafReadout (leafEmission ops cT dT) d) T) ∈
        (r.wlpTrackEmit ops cT dT d F).vertexTrees := by
      rw [r.wlpTrackEmit_vertexTrees ops cT dT d F, hvF]
      exact List.mem_map.mpr ⟨(r.graph.leafR₂ d, T), hT, by simp [wlpEmitTrees]⟩
    rw [hro] at hmem
    simp only [Record.readoutItems, Record.trees_eq, List.mem_flatMap, List.mem_append, List.mem_map]
    exact ⟨_, .inl ⟨_, hmem, rfl⟩, hubAddReadout_readout hTs⟩

/-- **The emission keeps the cover of the faces** (proof of Lemma 14.23): the faces away from the bigon keep it, and
the bigon keeps it without an exposed wire, and with one by the runs of the aligned form. -/
theorem wlpTrackEmit_faceCover (hP : FaceCover Cat K (r.wlpTrackPre ops cT dT d F))
    (hb : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length)
    (hPread : Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)) =
      r.wlpAlignedReading d)
    (hPc : Record.faceContent (r.wlpTrackPre ops cT dT d F) (r.wlpBigonIdx d) = (r.leafAligned ops d).2.node)
    (hEF : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
      (r.wlpTrackEmit ops cT dT d F))
    (hmA : (r.leafAligned ops d).2.map < (r.leafAligned ops d).1.exprs.length)
    (hhub : ∃ T, (r.graph.leafR₂ d, T) ∈ r.vertexTrees ∧ hubSplit T ≠ none)
    (hE : Record.ExpOK Cat K (r.wlpTrackEmit ops cT dT d F))
    (hFA : ∃ R : Record, R.program = (r.wlpTrackEmit ops cT dT d F).program ∧
      R.exprs = (r.wlpTrackEmit ops cT dT d F).exprs ∧ (∀ q, ¬ Record.SharedLeaf K R q) ∧
      Record.FormAtX Cat K R (r.leafAligned ops d).2.map (r.leafAligned ops d).2.node) :
    FaceCover Cat K (r.wlpTrackEmit ops cT dT d F) := by
  intro f hf
  by_cases hfb : f = r.wlpBigonIdx d
  · subst hfb
    rcases hm : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
    · exact r.wlpTrackEmit_faceCoverAt_none ops cT dT d F hP hb hm hPread hPc
    · exact r.wlpTrackEmit_faceCoverAt_some ops cT dT d F hP hb hm hPread hPc hEF hmA hhub hE hFA
  · exact r.wlpTrackEmit_faceCoverAt_other ops cT dT d F hP hf hfb

end Record

end SymPlGH.Paper.Section14Record
