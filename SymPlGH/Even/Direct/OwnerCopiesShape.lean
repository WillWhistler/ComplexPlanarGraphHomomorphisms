module

public import SymPlGH.Even.Direct.OwnerCopies
public import SymPlGH.Even.Direct.LiveMap

/-!
# A state that writes the live map writes it with its owners on their own blocks

Lemma 14.23: moving every owner of a state onto
its own block of copies (`ownerize`) keeps the ports of the nodes, the words of the ribbons, the wiring record and the
words the recipes read. So the combinatorial map of the drawing is unchanged (`Macro.toMap_eq_of_snd`), and a state
that writes the live map writes it after the move, with the moved owners as its old nodes, when the old nodes are the
owners and the other listed nodes coupons (`Shape.ownerize`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The map of a drawing reads its ports only -/

/-- The rotation table depends only on the ports of the nodes. -/
theorem rotationTable_eq_of_snd : ∀ (o : ℕ) (vs vs' : List MacroVertex), vs.map Prod.snd = vs'.map Prod.snd →
    rotationTable o vs = rotationTable o vs'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | o, v :: vs, v' :: vs', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [rotationTable, h.1, rotationTable_eq_of_snd _ vs vs' h.2]

/-- The port names depend only on the ports of the nodes. -/
theorem Macro.portNames_eq_of_snd {d d' : Macro} (h : d.2.2.map Prod.snd = d'.2.2.map Prod.snd) :
    d.portNames = d'.portNames := by
  have := congrArg (List.flatMap fun ps : List (ℕ × Bool) => ps.map Prod.fst) h
  simpa [Macro.portNames, List.flatMap_map] using this

/-- **The map of a drawing reads only the ports of its nodes.** -/
theorem Macro.toMap_eq_of_snd {d d' : Macro} (h : d.2.2.map Prod.snd = d'.2.2.map Prod.snd) :
    d.toMap = d'.toMap := by
  have hn := Macro.portNames_eq_of_snd h
  have hr := rotationTable_eq_of_snd 0 _ _ h
  unfold Macro.toMap
  rw [hr, hn]

/-- A plane drawing with its nesting record is read off its map. -/
theorem Macro.isPlaneDrawing_of_toMap {d d' : Macro} {n : List NestingEntry} (h : d.toMap = d'.toMap)
    (hp : d.IsPlaneDrawing n) : d'.IsPlaneDrawing n := by
  obtain ⟨planar, ⟨listed, enclosing, depth⟩⟩ := hp
  refine ⟨h ▸ planar, ⟨?_, ?_, depth⟩⟩
  · rw [← h]; exact listed
  · rw [← h]; exact enclosing

/-! ## The nodes on their blocks -/

private theorem filter_mapIdx_fix (p : MacroVertex → Bool) :
    ∀ (l : List MacroVertex) (f : ℕ → MacroVertex → MacroVertex), (∀ k v, p v = true → f k v = v) →
      (∀ k v, p (f k v) = p v) → (l.mapIdx f).filter p = l.filter p
  | [], _, _, _ => rfl
  | v :: l, f, hf, hp => by
      rw [List.mapIdx_cons, List.filter_cons, List.filter_cons, hp 0 v]
      have ih := filter_mapIdx_fix p l (fun i => f (i + 1)) (fun k w hw => hf (k + 1) w hw) (fun k w => hp (k + 1) w)
      by_cases hv : p v = true
      · simp only [hv, ↓reduceIte, hf 0 v hv, ih]
      · simp only [hv, ih]
        simp

/-- The coupon nodes stay where they are. -/
theorem filter_isLeft_mapIdx_ownerAt {Z F : ℕ} (l : List MacroVertex) :
    (l.mapIdx (ownerAt Z F)).filter (fun v => v.1.isLeft) = l.filter fun v => v.1.isLeft := by
  refine filter_mapIdx_fix _ l _ (fun k v hv => ?_) (fun k v => ?_)
  · rcases v with ⟨l | r, ps⟩
    · rfl
    · simp at hv
  · rcases v with ⟨l | r, ps⟩ <;> rfl

/-- A list is a permutation of its coupon nodes followed by its owners. -/
theorem perm_filter_isLeft_isRight (l : List MacroVertex) :
    l.Perm (l.filter (fun v => v.1.isLeft) ++ l.filter fun v => v.1.isRight) := by
  have h := List.filter_append_perm (fun v : MacroVertex => v.1.isLeft) l
  have e : (l.filter fun v : MacroVertex => !v.1.isLeft) = l.filter fun v => v.1.isRight := by
    congr 1
    funext v
    rcases v with ⟨_ | _, _⟩ <;> rfl
  rw [e] at h
  exact h.symm

/-! ## Old nodes of the blocks -/

/-- **A moved owner is a node of the record** when the owner is: the same labels, and the moved addresses read the
words of the original ones. -/
theorem ReplayTable.recordNode_shift {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {d : Macro}
    {ws' : WordProgram} {o : ℕ} {v : MacroVertex}
    (h : ∀ r, v.1 = .inr r → ∀ a ∈ r.addresses, ws'.word (a + o) = d.1.word a) (hv : T.RecordNode d v) :
    T.RecordNode (ws', d.2) (Sum.map id (Expr.shiftWords o) v.1, v.2) := by
  rcases hv with ⟨l, hl, e⟩ | ⟨r, e, labels, words⟩
  · left
    exact ⟨l, hl, by rw [e]; rfl⟩
  · right
    refine ⟨r.shiftWords o, by rw [e]; rfl, fun l hl => labels l (by simpa using hl), fun w hw a ha => ?_⟩
    simp only [Expr.addresses_shiftWords, List.mem_map] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    have := h r e b hb
    simp only at ha
    rw [this] at ha
    exact words b hb a ha

variable {K : Type} [Field K] [StarRing K]

/-- **A state writes the live map with its owners on their own blocks** (for Lemma 14.13): the old nodes of
the moved state are its owners, when the old nodes of the state are owners reading words below `F` and the other
listed nodes coupons, the program has length `Z ≥ F`, and the entrance reads its words as before. -/
theorem Shape.ownerize_state {T : ReplayTable K} {entrance : MacroState} {M : LiveMap} {m : MacroState}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M m hostIn legs detached physical old) {Z F : ℕ}
    (hZ : m.1.1.length = Z) (hF : F ≤ Z)
    (hEntrance : macroWord (ownerize Z F entrance).1 = macroWord entrance.1)
    (coupons : ∀ v ∈ M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical,
      v.1.isLeft = true)
    (owners : ∀ v ∈ old, v.1.isRight = true)
    (within : ∀ v ∈ old, ∀ r, v.1 = .inr r → r.Within F) :
    Shape T (ownerize Z F entrance) M (ownerize Z F m) hostIn legs detached physical
      ((ownerize Z F m).1.2.2.filter fun v => v.1.isRight) := by
  have probes : ∀ p ∈ m.probes, p.Within Z := fun p hp => hZ ▸ shape.probesWithin p hp
  set N := m.1.2.2 with hN
  set P := M.corners T.L hostIn ++ M.copies T.L legs ++ detached.map (copyNode T.L) ++ physical with hP
  have hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z := fun r hr => (hZ ▸ shape.wellFormed.addresses r hr).le
  have hW : macroWord (ownerize Z F m).1 = macroWord m.1 := macroWord_ownerize hZ hr
  -- the nodes of the state: the listed coupons and the old owners
  have inN : ∀ v ∈ N, v ∈ P ∨ v ∈ old := fun v hv => List.mem_append.mp (shape.nodes.subset hv)
  have nodeOld : ∀ v ∈ N, v.1.isRight = true → v ∈ old := by
    intro v hv hright
    rcases inN v hv with hp | ho
    · have := coupons v hp
      rcases v with ⟨_ | _, _⟩ <;> simp_all
    · exact ho
  have withinN : ∀ v ∈ N, ∀ r, v.1 = .inr r → r.Within F := by
    intro v hv r hr
    exact within v (nodeOld v hv (by rw [hr]; rfl)) r hr
  -- the moved old nodes
  have memOld : ∀ v ∈ (ownerize Z F m).1.2.2.filter (fun v => v.1.isRight),
      ∃ (k : ℕ) (hk : k < N.length), v = ownerAt Z F k N[k] ∧ N[k] ∈ old := by
    intro v hv
    obtain ⟨hv, hright⟩ := List.mem_filter.mp hv
    obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
    rw [ownerAt_isRight] at hright
    exact ⟨k, hk, rfl, nodeOld _ (List.getElem_mem hk) hright⟩
  have shiftWords : ∀ k (hk : k < N.length), ∀ r, N[k].1 = .inr r →
      ∀ a ∈ r.addresses, (ownerProgram Z F m).word (a + copyBase Z F k) = m.1.1.word a :=
    fun k hk r hrk => word_shift_copyBase hZ hF hk (withinN _ (List.getElem_mem hk) r hrk)
  -- the perm of the nodes
  have nodesPerm : ((ownerize Z F m).1.2.2).Perm (P ++ (ownerize Z F m).1.2.2.filter fun v => v.1.isRight) := by
    have split := perm_filter_isLeft_isRight ((ownerize Z F m).1.2.2)
    have left : ((ownerize Z F m).1.2.2.filter fun v => v.1.isLeft).Perm P := by
      rw [ownerize_nodes, filter_isLeft_mapIdx_ownerAt]
      have hfilter := (shape.nodes.filter fun v => v.1.isLeft)
      rw [List.filter_append] at hfilter
      have hPl : P.filter (fun v => v.1.isLeft) = P := List.filter_eq_self.mpr coupons
      have hOl : old.filter (fun v => v.1.isLeft) = [] := by
        refine List.filter_eq_nil_iff.mpr fun v hv => ?_
        have := owners v hv
        rcases v with ⟨_ | _, _⟩ <;> simp_all
      rw [hPl, hOl, List.append_nil] at hfilter
      exact hfilter
    exact split.trans (left.append_right _)
  refine
    { wellFormed := wellFormed_ownerize hZ shape.wellFormed withinN
      plane := Macro.isPlaneDrawing_of_toMap (Macro.toMap_eq_of_snd (map_snd_mapIdx_ownerAt N).symm) shape.plane
      nodes := nodesPerm
      legWord := fun i hi => by rw [hW]; exact shape.legWord i hi
      hostWord := fun i hi => by rw [hW]; exact shape.hostWord i hi
      oldNodes := fun v hv => by
        obtain ⟨k, hk, rfl, hold⟩ := memOld v hv
        exact T.recordNode_shift (shiftWords k hk) (shape.oldNodes _ hold)
      oldNatural := fun v hv hl => by
        obtain ⟨-, hright⟩ := List.mem_filter.mp hv
        obtain ⟨l, hl⟩ := hl
        rw [hl] at hright
        cases hright
      normalForm := fun v hv recipe hrec => by
        obtain ⟨k, hk, rfl, hold⟩ := memOld v hv
        rcases hu : N[k] with ⟨l | r, ps⟩
        · rw [hu] at hrec; cases hrec
        · rw [hu] at hrec
          simp only [ownerAt_inr, Sum.inr.injEq] at hrec
          subst hrec
          exact T.ownerForm_shiftWords (shiftWords k hk r (by rw [hu]))
            (shape.normalForm _ hold r (by rw [hu]))
      letters := fun e he a ha => by
        rw [hW] at ha
        exact shape.letters e he a ha
      oldPorts := fun v hv p hp a ha => by
        obtain ⟨k, hk, rfl, hold⟩ := memOld v hv
        rw [hW] at ha
        exact shape.oldPorts _ hold p hp a ha
      oldBased := fun e he hold => by
        rw [hW] at hold ⊢
        exact shape.oldBased e he hold
      entranceNames := shape.entranceNames
      probes := fun p hp => by
        have hm := shape.probes p hp
        refine ⟨hm.1, fun w hw a ha => hm.2 w hw a ?_⟩
        have hwZ := addresses_lt Z p (probes p hp) w hw
        rw [show (ownerize Z F m).1.1.word w = m.1.1.word w from ownerProgram_word hZ hwZ] at ha
        exact ha
      probesWithin := fun p hp => by
        have hle : Z ≤ (ownerize Z F m).1.1.length := by
          rw [show (ownerize Z F m).1.1 = ownerProgram Z F m from rfl, length_ownerProgram hZ]
          omega
        have mono : ∀ e : SymPlGH.Record.Direct.Expr, e.Within Z → e.Within (ownerize Z F m).1.1.length := by
          intro e
          induction e with
          | coupon _ _ _ => exact fun h => ⟨lt_of_lt_of_le h.1 hle, lt_of_lt_of_le h.2 hle⟩
          | identity _ => exact fun h => lt_of_lt_of_le h hle
          | cup _ => exact fun h => lt_of_lt_of_le h hle
          | cap _ => exact fun h => lt_of_lt_of_le h hle
          | comp _ _ ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
          | tensor _ _ ihf ihg => exact fun h => ⟨ihf h.1, ihg h.2⟩
        exact mono p (probes p hp)
      wiring := shape.wiring
      strands := shape.strands
      opposite := fun e he hold => by
        rw [hW] at hold
        have h := shape.opposite e he hold
        have hports := flatMap_mapIdx_ownerAt (Z := Z) (F := F) id N
        simp only [id] at hports
        show (e, false) ∈ (N.mapIdx (ownerAt Z F)).flatMap Prod.snd ∧
          (e, true) ∈ (N.mapIdx (ownerAt Z F)).flatMap Prod.snd
        have e' : (N.mapIdx (ownerAt Z F)).flatMap Prod.snd = N.flatMap Prod.snd := hports
        rw [e']
        exact h
      history := by
        obtain ⟨W, hWe, hstarts, hrep⟩ := shape.history
        refine ⟨W, fun e he => ?_, hstarts, fun e he hold => ?_⟩
        · rw [hWe e he]
          unfold entranceWords
          simp only [ownerize_ribbons, hEntrance]
        · rw [hW] at hold ⊢
          exact hrep e he hold
      physicalClause := by
        obtain ⟨root, stem, fringe, items, grafts, ribbonFace, D⟩ := shape.physicalClause
        refine ⟨root, stem, fringe, items, grafts, ribbonFace, ?_⟩
        exact
          { ends := D.ends
            copyLegs := D.copyLegs
            copy_rot := D.copy_rot
            leafItems := D.leafItems
            paths := D.paths
            passClosed := D.passClosed
            passFaces := D.passFaces
            passWords := fun i hi g hg => by rw [hW]; exact D.passWords i hi g hg
            roots := D.roots
            phys := D.phys
            graftWords := fun g hg => by rw [hW]; exact D.graftWords g hg
            graftShores := D.graftShores
            graftLegs := D.graftLegs
            chains := fun i hi => by rw [hW]; exact D.chains i hi
            leaves := fun i hi f hf => by rw [hW]; exact D.leaves i hi f hf
            stemOld := D.stemOld
            stemYs := D.stemYs
            stemsApart := D.stemsApart
            leafOlds := D.leafOlds
            hostOutWord := fun i hi f hf => by rw [hW]; exact D.hostOutWord i hi f hf
            faceDarts := fun hc e he hold => by
              rw [hW] at hold
              exact D.faceDarts hc e he hold
            faceOld := fun v hv p hp p' hp' => by
              obtain ⟨k, hk, rfl, hold⟩ := memOld v hv
              exact D.faceOld _ hold p hp p' hp'
            faceLeaves := D.faceLeaves
            faceStems := D.faceStems
            faceGrafts := D.faceGrafts } }

end SymPlGH.Record.Direct
