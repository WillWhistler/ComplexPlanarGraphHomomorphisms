module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesDeadCore

/-!
# The face of `ra` after the contraction at a leg that ends nowhere (Lemma 14.8, proof of Lemma 14.23)

When the tree of `x` is a leg that ends nowhere and the moved interval has a piece, the white corner at `b = R z` holds
nothing (`M2Run.dead_seg_b`), and the face of `ra` of the state after the contraction reads the legs of the reading of
the record after the core of the contraction with the strip legs reversed and the old legs of the interval inserted
after the moved legs, in one block; the cleaned state reads it without that block (`M2Run.dead_ra_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **At a leg that ends nowhere the white corner at `b` holds nothing.** -/
theorem M2Run.dead_seg_b (hu : UInv Kt letters decs PM st) (hc : st.Clean) (R : M2Run Kt K letters decs PM r nm d st)
    (htx : r.m2Tx d = .equality .nil) : st.seg (st.S.right R.x₀) = [] := by
  have hbx := R.black
  unfold OState.black at hbx
  have h₀ : st.C.faceColour R.x₀ = false := by
    have := st.C.colour_at_next_vertex R.x₀; rw [hbx] at this
    revert this; cases st.C.faceColour R.x₀ <;> decide
  have hb₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
  have hya : st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
    unfold OState.black
    have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [hli]; exact hb₁
  have hcolra : st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) = false := by
    have hv₀ := st.C.colour_at_next_vertex (st.S.left⁻¹ (st.S.right R.x₀))
    have e : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [e, hb₁] at hv₀
    revert hv₀; cases st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) <;> decide
  obtain ⟨hdx, -⟩ := R.x_deg2 hu (by rw [htx]; rfl)
  have hdeg2 : st.S.left (st.S.right R.x₀) = st.S.left⁻¹ (st.S.right R.x₀) := by
    have := congrArg st.S.left hdx
    simp at this
    exact this.symm
  have hbw : st.black (st.S.right R.x₀) = false := by
    unfold OState.black; rw [hdeg2]; exact hcolra
  obtain ⟨ub, hub, hyub, hMb⟩ := R.rerootAt_merged hu hya
  have hea : r.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
    unfold Record.m2Ra
    rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
  have htx' : r.rerootAt r.keyBound (R.e (st.S.left⁻¹ (st.S.right R.x₀))) = .equality .nil := by
    rw [← hea]; exact htx
  rw [htx'] at hMb
  have hRHS := merged_nil_copy hMb
  have he : ub.root = st.S.left⁻¹ (st.S.right R.x₀) := by
    by_contra he
    rw [if_neg he] at hRHS
    have hnf : ¬ (CTree.leaf (st.cname ub.root)).Fades := fun h => by simp [CTree.Fades] at h
    exact CTree.not_fades_rerootIn _ _ _ hnf (by rw [hRHS]; trivial)
  rw [if_pos he] at hRHS
  have hnil : ub.tree = .copy .nil :=
    CTree.eq_nil_of_fades (hc.2 ub hub) (hc.1.1 ub hub) (CTree.fades_of_fades_clean (by rw [hRHS]; trivial))
  have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
  have hbu := uinv_mem_of_mem_sameCycle hu hub hyub hraL
  have hbne : st.S.right R.x₀ ≠ ub.root := by
    rw [he]; intro e
    have : st.C.faceColour (st.S.right R.x₀) = st.C.faceColour (st.S.left⁻¹ (st.S.right R.x₀)) := by rw [← e]
    rw [hb₁, hcolra] at this; exact absurd this (by decide)
  have hbd : st.S.right R.x₀ ∈ ub.ds := by
    rcases List.mem_cons.mp hbu with h | h
    · exact absurd h hbne
    · exact h
  have hit := hu.items ub hub
  rw [hnil] at hit
  have hflat : (ub.ds.map st.cornerItems).flatten = [] := hit.symm
  have hci : st.cornerItems (st.S.right R.x₀) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have : x ∈ (ub.ds.map st.cornerItems).flatten := List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hbd, hx⟩
      rw [hflat] at this; exact absurd this List.not_mem_nil
  unfold OState.cornerItems at hci
  rw [if_neg (by rw [hbw]; decide)] at hci
  exact hci

/-- Mapping a list without repetition by two functions that agree but at one member. -/
theorem map_reverse_flatten_split {α : Type} {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) (g g' : ℕ → List α)
    (hgg : ∀ i ∈ l, i ≠ a → g i = g' i) :
    ∃ P Q : List α, (l.map g).reverse.flatten = P ++ g a ++ Q ∧ (l.map g').reverse.flatten = P ++ g' a ++ Q ∧
      (∀ x ∈ P ++ Q, ∃ i ∈ l, i ≠ a ∧ x ∈ g i) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  have hnd' := List.nodup_append.mp hnd
  have ha₁ : a ∉ l₁ := fun h => hnd'.2.2 a h a List.mem_cons_self rfl
  have ha₂ : a ∉ l₂ := (List.nodup_cons.mp hnd'.2.1).1
  have e₁ : l₁.map g = l₁.map g' := List.map_congr_left fun i hi => hgg i (List.mem_append_left _ hi)
    (fun e => ha₁ (e ▸ hi))
  have e₂ : l₂.map g = l₂.map g' := List.map_congr_left fun i hi => hgg i (by simp [hi])
    (fun e => ha₂ (e ▸ hi))
  refine ⟨(l₂.map g).reverse.flatten, (l₁.map g).reverse.flatten, ?_, ?_, ?_⟩
  · simp [List.map_append, List.reverse_append, List.flatten_append, List.append_assoc]
  · simp [List.map_append, List.reverse_append, List.flatten_append, List.append_assoc, e₁, e₂]
  · intro x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨_, ⟨i, hi, rfl⟩, hxi⟩ | ⟨_, ⟨i, hi, rfl⟩, hxi⟩
    · exact ⟨i, by simp [hi], fun e => ha₂ (e ▸ hi), hxi⟩
    · exact ⟨i, by simp [hi], fun e => ha₁ (e ▸ hi), hxi⟩

/-- **The face of `ra` with a closing, after the core of the contraction at the agreeing record**, with the legs of
the old interval: its view is cut at the letter position of the cups before the old interval, whose legs are the old
legs, which spells the string of the pieces, and the reading after
the move reads blocks of the legs of the view with the moved interval in place of the old interval. -/
theorem M2Run.m2DeadItems_old (hu : UInv Kt letters decs PM st) (hD : Denotes Kt K r nm st) (hI : RunInv K r)
    (hK : K.DetachedLocal) (R : M2Run Kt K letters decs PM r nm d st) {r₁ r' : Record} (hA : M2RotAgree r r₁)
    (hI₁ : RunInvCore K r₁) (h₂ : m2Core r₁ d = some r') {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (hdd : r₁.m2Dead d = true) (hra : r₁.m2Ra d ∈ f₁.1) :
    ∃ A M B₁, r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters r₁.program A = r₁.m2Pos d ∧
      readingLegs r₁.program nm M = r.m2OldLegs nm d ∧
      M.flatMap r₁.itemWord = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) ∧
      ∃ Ls : List (List (List ℕ)),
        Ls.flatten = A.map (RItem.legs r₁.program nm) ++
          (intervalItems (r₁.m2Fz d)).map (RItem.legs r'.program (r₁.m2Naming nm d R.yf R.ys)) ++
          B₁.map (RItem.legs r₁.program nm) ∧
        List.Forall₂ (fun it L => it.legs r'.program (r₁.m2Naming nm d R.yf R.ys) = L.flatten)
          (Record.faceReading (r₁.m2Face d f₁)) Ls := by
  obtain ⟨more, hm⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hm] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hm]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hm
  obtain ⟨f, hf, h₁, h₂'⟩ := hA.face_mem hf₁
  have hYo := fun hps => (M2Run.Y_length hArr hD hu hI hIrr R hps).1
  have hps0 := fun hps => (M2Run.no_pieces hArr hu hI.toCore R hps).2
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  have hraf : r.m2Ra d ∈ f.1 := by rw [← h₁, hA.m2Ra] at hra; exact hra
  obtain ⟨A, B₁, hv, hl, hb⟩ := (M2Run.withProgram hI.toCore more hK R).faceItems_dead hu hIrr hDrr R.yf R.ys
    htx hYo hps0 hf hraf
  set M := faceItems f (r.m2z d) ++ (faceItems f (r.graph.R (r.graph.L (r.m2z d)))).take
    (r.stretchItems (r.graph.L (r.m2z d))).length with hM
  refine ⟨A, M, B₁, ?_, ?_, ?_, ?_, hb.to_exists ?_ ?_ ?_ ?_⟩
  · rw [m2View_congr r d h₁.symm h₂'.symm]; exact hv
  · rw [← length_readingLegs r₁.program nm, hm, hB.m2Pos_of_program hp]; exact hl
  · have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
    have hzf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).1
    have hrcf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).2
    have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
    have hlen := hI.facesNodup.2.2 f hf
    have hMall : ∀ it ∈ M, it ∈ r.allItems := by
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact mem_allItems hf hzf hnd hlen h
      · exact mem_allItems hf hrcf hnd hlen (List.mem_of_mem_take h)
    rw [hm, readingLegs_withProgram hI.toCore more nm hMall]
    exact R.zrc_legs hu hI.toCore hf hzf
  · -- the old interval spells the string of the pieces
    have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
    have hzf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).1
    have hrcf := (R.zFace_Lb hu hI.toCore hf (heq ▸ hraf)).2
    have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
    have hlen := hI.facesNodup.2.2 f hf
    have hMall : ∀ it ∈ M, it ∈ r.allItems := by
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact mem_allItems hf hzf hnd hlen h
      · exact mem_allItems hf hrcf hnd hlen (List.mem_of_mem_take h)
    have hword : M.flatMap r₁.itemWord = M.flatMap fun it => (it.legs r.program nm).map st.ltr := by
      refine List.flatMap_congr fun it hit => ?_
      obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it (hMall it hit))
      have hb' := (RTree.mem_ritems t (hI.treesBelow t ht) it hat).2
      rw [itemWord_of_extends hA.rtrees hm hb', Denotes.allItems_letters hD hu hI it (hMall it hit)]
    have hO := R.zrc_legs hu hI.toCore hf hzf
    have hW := R.intervalWord_eq hD hu hI hps
    have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
      unfold Record.m2Wy m2Write; rw [if_neg hps]
    obtain ⟨-, -, -, hw, -⟩ := writePieces_spec hI.backward _ hps (m2Pieces_below hI.toCore)
    rw [hword, ← List.map_flatMap, ← readingLegs, hO, (R.oldLegs_letters hD hu hI).1, hW,
      show m2Write r.program (intervalPieces (r.m2Interval (r.m2z d))) = r.m2Wy d from rfl, hwy, hw, hA.m2Fz, hm,
      piecesWord_append_Y _ _ _ (m2Pieces_below hI.toCore)]
  · rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  · exact hB.m2Naming_of_program hp d nm R.yf R.ys
  · exact hB.faceReading_m2Face_of_program hp d h₁.symm h₂'.symm
  · rw [hm, ← hB.m2Fz, m2Core_program_eq h₂, hB.m2Nf_of_program hp, hB.m2Naming_of_program hp d nm R.yf R.ys]
    rfl


/-- **When the moved interval has a piece the strip legs are not empty.** -/
theorem M2Run.ys_ne_nil (hu : UInv Kt letters decs PM st) (hI : RunInv K r) (R : M2Run Kt K letters decs PM r nm d st)
    (hps : intervalPieces (r.m2Fz d) ≠ []) : R.ys ≠ [] := by
    intro h0
    have hlen := (R.next_lens hu hI.toCore).2.2.1
    rw [h0] at hlen
    have hO : r.m2OldLegs nm d = [] := List.eq_nil_of_length_eq_zero hlen.symm
    have hit : intervalItems (r.m2Fz d) ≠ [] := by
      intro h
      apply hps
      apply List.eq_nil_of_length_eq_zero
      have : (intervalPieces (r.m2Fz d)).length = (intervalItems (r.m2Fz d)).length := by
        simp only [intervalPieces, intervalItems, List.length_flatMap, RTree.length_pieces]
      rw [this, h]; rfl
    obtain ⟨it, hit'⟩ := List.exists_mem_of_ne_nil _ hit
    obtain ⟨g, hg', hitg⟩ := List.mem_flatMap.mp hit'
    have hgt : g.2 ∈ r.rtrees := m2Fz_mem_rtrees hg'
    have hb := (RTree.mem_ritems g.2 (hI.treesBelow g.2 hgt) it hitg).2
    have hne := hI.wordsNonempty it.node hb
    have hl0 : readingLegs r.program nm (intervalItems (r.m2Fz d)) = [] := hO
    unfold readingLegs at hl0
    have := List.flatMap_eq_nil_iff.mp hl0 it hit'
    simp [RItem.legs, names, hne] at this

theorem free_of_nodup_block {U G V : List ℕ} (hnd : (U ++ G ++ V).Nodup) :
    (∀ n ∈ U, n ∉ G) ∧ (∀ n ∈ V, n ∉ G) := by
  have hc := List.nodup_iff_count_le_one.mp hnd
  refine ⟨fun n hn hg => ?_, fun n hn hg => ?_⟩
  all_goals
    have h1 := hc n
    simp only [List.count_append] at h1
    have := List.count_pos_iff.mpr hn
    have := List.count_pos_iff.mpr hg
    omega

/-- **The face of `ra` after the contraction at a leg that ends nowhere**: its view is cut at the cups before the
old interval; the record after the core reads it with the moved legs in place of the old ones; the state after the
contraction reads, listed from any dart, the legs of the view with the moved legs and the strip legs reversed inserted
at the cut, the strip legs reversed and the old legs in one block; the cleaned state reads it without that block. -/
theorem M2Run.dead_ra_reading (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (laws : KitLaws Kt letters decs) (hI : RunInv K r) (hK : K.DetachedLocal)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hdd : r₁.m2Dead d = true)
    {ds' : List (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart} (hpc : R.next.pieces = [.face ds'])
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y)))
    {f₀ : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) (h₁ : f₁.1 = f₀.1) (h₁' : f₁.2.1 = f₀.2.1) (hraf : r₁.m2Ra d ∈ f₁.1)
    (hwhite : ∀ x : Dt, (R.e x).val ∈ f₀.1 → st.C.faceColour x = false)
    (hL : IsCycleList (SymPlGH.Decision.Even.Open.facePerm R.next.S)
      (dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))))))
    (j' : ℕ) (hndds : (itemLegs (R.next.frame.dc.reading ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
      (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j'))).Nodup) :
    ∃ A M B₁ : List RItem, r.m2View d f₁ = A ++ M ++ B₁ ∧ itemLetters r₁.program A = r₁.m2Pos d ∧
      readingLegs r₁.program nm M = r.m2OldLegs nm d ∧
      M.flatMap r₁.itemWord = piecesWord r₁.program (intervalPieces (r₁.m2Fz d)) ∧
      readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
        readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁ ∧
      (∃ t'', R.next.frame.dc.reading ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
          (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j') =
        ((readingLegs r₁.program nm A ++ (R.yf ++ R.ys.reverse) ++
          (r.m2OldLegs nm d ++ readingLegs r₁.program nm B₁)).map Sum.inl).rotate t'') ∧
      ∃ U V : List ℕ, itemLegs (R.next.frame.dc.reading ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
          (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j')) = U ++ R.ys.reverse ++ r.m2OldLegs nm d ++ V ∧
        itemLegs ((R.next.clean₃ Kt).frame.dc.reading ((dartsOf e₃ ((f₀.1.filter (r.graph.m2Keep (r.m2z d))).map
          (rankBelow (r.graph.m2Keep (r.m2z d))))).rotate j')) = U ++ V ∧
        (∀ n ∈ U, n ∉ R.ys.reverse ++ r.m2OldLegs nm d) ∧ (∀ n ∈ V, n ∉ R.ys.reverse ++ r.m2OldLegs nm d) := by
  obtain ⟨htx, hps⟩ := m2Dead_true hA hdd
  obtain ⟨Y, hE1, hread', -, -, -, hfree, hglnd, -⟩ := R.dead_state hD hu hc laws hI htx hps hpc
  obtain ⟨A, M, B₁, hv, hlA, hMl, hMw, Ls, hLs, hF⟩ := R.m2DeadItems_old hu hD hI hK hA hI₁ h₂ hf₁ hdd hraf
  have hN3 : readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      readingLegs r₁.program nm A ++ R.yf ++ readingLegs r₁.program nm B₁ := by
    rw [readingLegs_of_blocks _ _ hF, hLs]
    simp only [List.flatten_append]
    rw [readingLegs_eq_blocks, readingLegs_eq_blocks, readingLegs_eq_blocks, R.moved_legs hu hI hA hI₁ h₂]
  refine ⟨A, M, B₁, hv, hlA, hMl, hMw, hN3, ?_⟩
  -- the record on the program of `r₁`
  obtain ⟨more, hmore⟩ := hA.program
  have hIrr : RunInvCore K (r.withProgram (r.program ++ more)) := by
    have := RunInvCore.withProgram hK hI.toCore hI₁ hA; rwa [hmore] at this
  have hDrr := Denotes.withProgram hI.toCore more hK hD
  have hArr : M2RotAgree r (r.withProgram (r.program ++ more)) := ⟨rfl, rfl, rfl, rfl, ⟨more, rfl⟩, rfl⟩
  have hB : M2RotAgree (r.withProgram (r.program ++ more)) r₁ :=
    ⟨hA.graph, hA.vertexTrees, hA.stretches, hA.faces, ⟨[], by simp [Record.withProgram, hmore]⟩, hA.q⟩
  have hp : r₁.program = (r.withProgram (r.program ++ more)).program := hmore
  have hmov := R.moved_renamed hArr hu hI.toCore hIrr
  have hnf : ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1 = r₂.program := by
    rw [m2Core_program_eq h₂, hB.m2Nf_of_program hp]
  have hnm : (r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys = r₁.m2Naming nm d R.yf R.ys :=
    (hB.m2Naming_of_program hp d nm R.yf R.ys).symm
  have hFE : (r.withProgram (r.program ++ more)).m2FaceE d f₀ = r₁.m2FaceE d f₁ :=
    (hB.m2FaceE_of_program hp d h₁ h₁').symm
  have hOL : (r.withProgram (r.program ++ more)).m2OldLegs nm d = r.m2OldLegs nm d := hArr.m2OldLegs_eq d hI.toCore nm
  have hraf₀ : r.m2Ra d ∈ f₀.1 := by rw [← h₁, ← hA.m2Ra]; exact hraf
  set keep := r.graph.m2Keep (r.m2z d) with hkeep
  set F := (f₀.1.filter keep).map (rankBelow keep) with hF'
  set flag := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag with hflag
  set ws := (r.withProgram (r.program ++ more)).program with hws
  set tk := readingLegs ws nm ((faceItems f₀ (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length)
  set dr := readingLegs ws nm ((faceItems f₀ (r.m2Ra d)).drop (r.stretchItems (r.graph.R (r.m2Ra d))).length)
  set drc := readingLegs ws nm ((faceItems f₀ (r.graph.R (r.graph.L (r.m2z d)))).drop
    (r.stretchItems (r.graph.L (r.m2z d))).length)
  set RA := tk ++ R.yf ++ R.ys.reverse ++ (dr ++ r.m2OldLegs nm d ++ drc) with hRA
  -- the corner at `b` holds nothing
  have hdr0 : dr = [] := by
    have hraw : (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val ∈ f₀.1 := by rw [R.ra_enum]; exact hraf₀
    have h : readingLegs ws nm ((faceItems f₀ (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val).drop
        (r.stretchItems (r.graph.R (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val)).length) =
        itemLegs (st.seg (st.S.left⁻¹ (st.S.left⁻¹ (st.S.right R.x₀)))) :=
      (M2Run.withProgram hI.toCore more hK R).drop_legs hu hIrr hf₀ (w := st.S.left⁻¹ (st.S.right R.x₀)) hraw
    have hdx := (R.x_deg2 hu (by rw [htx]; rfl)).1
    rw [hdx, R.dead_seg_b hu hc htx, R.ra_enum] at h
    exact h
  -- the legs of the entries of the state after the move
  set sL : ℕ → List ℕ := fun i => if i = r.m2Ra d then RA else
    readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (r₁.m2FaceE d f₁ i) with hsL
  have hlt : ∀ i ∈ f₀.1, i < r.graph.count := hI.toCore.facesNodup.2.1 f₀ hf₀
  have hu' := (R.next_spec hu laws).1
  have hFm : ∀ i ∈ F, i < m := by
    intro i hi
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
    obtain ⟨hi₀f, hk⟩ := List.mem_filter.mp hi₀
    have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
    obtain ⟨y, hy⟩ := (hm2 (R.e.symm ⟨i₀, hlt i₀ hi₀f⟩)).2 (by simp only [Equiv.apply_symm_apply]; rw [R.hx]; exact hk)
    have := he₃ y
    rw [hy, Equiv.apply_symm_apply] at this
    rw [← this]; exact (e₃ y).isLt
  have hent : List.Forall₂ (fun (ww : _ × _) (l : List ℕ) => R.next.frame.dc.entry ww.1 ww.2 = l.map Sum.inl)
      ((dartsOf e₃ F).zip ((dartsOf e₃ F).rotate ((dartsOf e₃ F).length - 1))) ((f₀.1.filter keep).map sL) := by
    rw [forall₂_entries_iff hL]
    refine ⟨by rw [List.length_map, dartsOf_length e₃ F hFm, hF', List.length_map], fun k hk hk' => ?_⟩
    set y := (dartsOf e₃ F)[k] with hy
    have hyv : (e₃ y).val = F[k]'(by rw [← dartsOf_length e₃ F hFm]; exact hk) := dartsOf_getElem e₃ F hFm k hk
    have hkf : k < (f₀.1.filter keep).length := by
      have := dartsOf_length e₃ F hFm
      rw [hF', List.length_map] at this
      rw [← this]; exact hk
    set i := (f₀.1.filter keep)[k] with hi
    have hiF : F[k]'(by rw [← dartsOf_length e₃ F hFm]; exact hk) = rankBelow keep i := by simp [hF', hi]
    have hifk := List.getElem_mem (l := f₀.1.filter keep) hkf
    rw [← hi] at hifk
    obtain ⟨hif, hik⟩ := List.mem_filter.mp hifk
    have hyi : (R.e (flag y)).val = i := by
      have h1 := he₃ y
      rw [hyv, hiF] at h1
      have hky : keep (R.e (flag y)).val = true := by
        have hm2 := m2Keep_flag ((st.liftAt R.c).m2Norm R.x₀).C R.move₁ r.graph R.e R.hL R.hR
        have := (hm2 (flag y)).1 ⟨y, rfl⟩
        rw [hkeep, ← R.hx]; exact this
      exact rankBelow_injective keep hky hik h1.symm
    have hits : ((f₀.1.filter keep).map sL)[k]'hk' = sL i := by simp [hi]
    rw [hits]
    have hw' : st.C.faceColour (flag y) = false := hwhite _ (by rw [hyi]; exact hif)
    have hlegs : itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) = sL i := by
      by_cases hira : i = r.m2Ra d
      · have hy' : (R.e (flag y)).val = r.m2Ra d := hyi.trans hira
        obtain ⟨hS, -⟩ := (M2Run.withProgram hI.toCore more hK R).dead_ra_legs hu hIrr hDrr hps htx hmov hf₀
          (hira ▸ hif) y hw' hy'
        have hS' : itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) =
            tk ++ R.yf ++ R.ys.reverse ++ (dr ++ (r.withProgram (r.program ++ more)).m2OldLegs nm d ++ drc) := hS
        rw [hS', hOL]
        simp only [hsL, if_pos hira, hRA]
      · have hnra : (R.e (flag y)).val ≠ r.m2Ra d := fun e => hira (hyi.symm.trans e)
        have heq := (R.x_deg2 hu (by rw [htx]; rfl)).2
        have h := (M2Run.withProgram hI.toCore more hK R).next_dart_legs_other hu hIrr hDrr hf₀ y hw'
          (show (R.e (flag y)).val ∈ f₀.1 by rw [hyi]; exact hif) hnra (by show _ ≠ r.graph.L (r.graph.R (r.m2z d)); rw [← heq]; exact hnra)
        have h' : itemLegs (R.next.frame.dc.entry y ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) =
            readingLegs ((r.withProgram (r.program ++ more)).m2Nf d).2.1.1
              ((r.withProgram (r.program ++ more)).m2Naming nm d R.yf R.ys)
              ((r.withProgram (r.program ++ more)).m2FaceE d f₀ (R.e (flag y)).val) := h
        rw [h', hnf, hnm, hFE, hyi]
        simp only [hsL, if_neg hira]
    rw [← hlegs]
    apply eq_map_inl_itemLegs
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; exact ⟨n, rfl⟩
    · refine hu'.seg_legs _ ?_ x hx
      show R.next.C.faceColour (R.next.S.left (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y))) =
        false
      have : R.next.S.left (R.next.S.right ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y)) = y := by
        show SymPlGH.Decision.Even.Open.facePerm R.next.S ((SymPlGH.Decision.Even.Open.facePerm R.next.S)⁻¹ y) = y
        simp
      rw [this]
      exact ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).faceColour y).trans hw'
  have hrak : r.m2Ra d ∈ f₀.1.filter keep := List.mem_filter.mpr ⟨hraf₀, R.ra_keep hu⟩
  have hndf : (f₀.1.filter keep).Nodup :=
    ((List.nodup_flatMap.mp hI.toCore.facesNodup.1).1 f₀ hf₀).filter _
  -- the record's legs and the state's legs, read in the order of the record
  have hsplit := map_reverse_flatten_split hndf hrak sL
    (fun i => readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (r₁.m2FaceE d f₁ i))
    (fun i _ hne => by simp only [hsL, if_neg hne])
  obtain ⟨P, Q, e1, e2, -⟩ := hsplit
  have hsLra : sL (r.m2Ra d) = RA := by simp only [hsL, if_pos rfl]
  rw [hsLra] at e1
  have hrecRA : readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (r₁.m2FaceE d f₁ (r.m2Ra d)) =
      tk ++ R.yf ++ (dr ++ drc) := by
    have hy' : (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val = r.m2Ra d := R.ra_enum
    obtain ⟨y₀, hy₀⟩ := m2ra_survives ((st.liftAt R.c).m2Norm R.x₀).C R.move₁
    have hw₀ : st.C.faceColour ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y₀) = false :=
      hwhite _ (by rw [hy₀]; exact (show (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val ∈ f₀.1 by rw [hy']; exact hraf₀))
    have hy₀' : (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y₀)).val = r.m2Ra d := by
      rw [hy₀]; exact hy'
    obtain ⟨-, hRec⟩ := (M2Run.withProgram hI.toCore more hK R).dead_ra_legs hu hIrr hDrr hps htx hmov hf₀ hraf₀
      y₀ hw₀ hy₀'
    rw [← hnf, ← hnm, ← hFE]
    exact hRec
  have hN3' : readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys) (Record.faceReading (r₁.m2Face d f₁)) =
      P ++ (tk ++ R.yf ++ (dr ++ drc)) ++ Q := by
    rw [← hrecRA, ← e2]
    have hF2 : (r₁.m2Face d f₁).2.1 = (f₀.1.filter keep).map (r₁.m2FaceE d f₁) := by
      show (f₁.1.filter (r₁.graph.m2Keep (r₁.m2z d))).map (r₁.m2FaceE d f₁) = _
      rw [hA.m2z, hA.graph, h₁]
    unfold Record.faceReading
    rw [hF2, readingLegs_flatten, List.map_reverse, List.map_map]
    rfl
  -- the reading of the state after the move, from the dart of the record's list
  have hRe := Deco.reading_of_legs R.next.frame.dc hent
  rw [e1] at hRe
  obtain ⟨t'', ht''⟩ := reading_rotate R.next.frame.dc (dartsOf e₃ F) j'
  rw [hRe] at ht''
  have hndN3 : (readingLegs r₂.program (r₁.m2Naming nm d R.yf R.ys)
      (Record.faceReading (r₁.m2Face d f₁))).Nodup := by
    have hnd'' : (P ++ RA ++ Q).Nodup := by
      rw [ht'', itemLegs_map_inl_rotate] at hndds
      exact List.nodup_rotate.mp hndds
    rw [hN3']
    refine hnd''.sublist ?_
    have key : List.Sublist (tk ++ R.yf ++ (dr ++ drc)) RA := by
      rw [hRA, hdr0]
      simp only [List.nil_append, List.append_assoc]
      exact List.Sublist.append_left (List.Sublist.append_left
        ((List.sublist_append_right _ drc).trans (List.sublist_append_right _ _)) _) _
    exact (key.append_left P).append_right Q
  have hys : R.ys ≠ [] := R.ys_ne_nil hu hI hps
  have hyf : R.yf ≠ [] := fun h => hys (List.eq_nil_of_length_eq_zero (by rw [R.yf_length, h]; rfl))
  have hcut : P ++ tk = readingLegs r₁.program nm A ∧ drc ++ Q = readingLegs r₁.program nm B₁ := by
    have h := hN3'.symm.trans hN3
    rw [hdr0] at h
    have hnd3 := hndN3
    rw [hN3', hdr0] at hnd3
    refine append_block_unique (Y := R.yf) ?_ hyf ?_
    · simpa only [List.nil_append, List.append_assoc] using hnd3
    · simpa only [List.nil_append, List.append_assoc] using h
  obtain ⟨hcA, hcB⟩ := hcut
  refine ⟨⟨t'', ?_⟩, ?_⟩
  · rw [ht'']
    congr 2
    rw [← hcA, ← hcB, hRA, hdr0]
    simp only [List.nil_append, List.append_assoc]
  · have hent' := forall₂_entries_rotate hL hent j'
    have hRe' := Deco.reading_of_legs R.next.frame.dc hent'
    have hmemRA : RA ∈ ((f₀.1.filter keep).map sL).rotate j' := by
      rw [List.mem_rotate]
      exact List.mem_map.mpr ⟨_, hrak, by simp only [hsL, if_pos rfl]⟩
    obtain ⟨X, Z, hXZ⟩ := List.append_of_mem (List.mem_reverse.mpr hmemRA)
    rw [hXZ] at hRe'
    have hlegsR : itemLegs (R.next.frame.dc.reading ((dartsOf e₃ F).rotate j')) =
        (X.flatten ++ tk ++ R.yf) ++ R.ys.reverse ++ r.m2OldLegs nm d ++ (drc ++ Z.flatten) := by
      rw [hRe', itemLegs_map_inl, hRA, hdr0]
      simp [List.flatten_append, List.append_assoc]
    refine ⟨X.flatten ++ tk ++ R.yf, drc ++ Z.flatten, hlegsR, ?_, ?_⟩
    · rw [hread', itemLegs_filter_ghostKeep, hlegsR]
      have hnd := hndds
      rw [hlegsR] at hnd
      have := filter_out_two (A := X.flatten ++ tk) (B := R.yf) (G₁ := R.ys.reverse) (C := [])
        (G₂ := r.m2OldLegs nm d) (E := drc ++ Z.flatten) (by simpa only [List.nil_append, List.append_assoc] using hnd)
      simpa only [List.nil_append, List.append_assoc] using this
    · have hnd := hndds
      rw [hlegsR] at hnd
      exact free_of_nodup_block (G := R.ys.reverse ++ r.m2OldLegs nm d)
        (by simpa only [List.append_assoc] using hnd)

end SymPlGH.Paper.Section14Record
