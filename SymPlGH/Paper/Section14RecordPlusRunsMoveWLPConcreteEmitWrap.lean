module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitWrapLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteTrackFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPStepFaceCoverandCoveredEmit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts

/-!
# The facts of the row at the emitted vector before its last rotation (Lemma 14.11, proof of Lemma 14.23)

The record with the emitted vector before its last rotation (`Record.wlpTrackEmit`) has the program, the expressions
and the stretches of the record with the rotated face beyond (`Record.wlpTrackPre`); its bigon holds the emitted
vector and reads the readout of (B2) beside the aligned reading, and the readout leaf is attached to the tree of the
hub. So it has the facts of the row (`Record.wlpTrackEmit_wrapFacts`), given those of the record with the rotated face
beyond, the facts of the aligned form used by the emission and the cover of its faces:

* the program, the expressions, their types and their cover stay;
* the faces away from the bigon keep their contents and readings, and the items read the same strings
  (`Record.wlpTrackEmit_itemWord`, the readout leaf keeping the orientations of the crossings); the bigon reads the
  target items of the emitted vector, the target items of the aligned node beside the dual of the exposed wire
  (`Record.wlpEmit_legs`), which is the string of the readout leaf;
* the items are those of the record before the move (`Record.wlpTrackPre_allItems_perm`) and the readout leaf, whose
  key is fresh;
* the crossings stay, and the only new readout leaf lies on the dual of the exposed wire, a node of the program
  (`readoutItems_wlpTrackEmit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists -/

theorem le_foldr_max_of_mem_wlp : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | y :: l, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max_of_mem_wlp h) (le_max_right _ _)

/-- **An item of a record has a key below the fresh key.** -/
theorem Record.item_key_lt_freshKey {r : Record} {it : RItem} (h : it ∈ r.allItems) : it.key < r.freshKey := by
  unfold Record.freshKey
  have := le_foldr_max_of_mem_wlp (l := r.trees.flatMap RTree.keys ++ r.allItems.map RItem.key)
    (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨it, h, rfl⟩)))
  omega

/-- The blocks of a list with one entry replaced, together with the old block, are the new block and the old
blocks. -/
theorem flatMap_set_perm_wlp {α β : Type} (g : α → List β) (L : List α) (i : ℕ) (a : α) (h : i < L.length) :
    ((L.set i a).flatMap g ++ g L[i]).Perm (g a ++ L.flatMap g) := by
  classical
  have hS : L.set i a = L.take i ++ a :: L.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos h]
  have e : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have hL : L.flatMap g = (L.take i).flatMap g ++ g L[i] ++ (L.drop (i + 1)).flatMap g := by
    rw [show L.flatMap g = (L.take i ++ L[i] :: L.drop (i + 1)).flatMap g from congrArg (List.flatMap g) e]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [hS, hL]
  rw [List.perm_iff_count]
  intro x
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
  omega

/-! ## The tree of the hub with the readout leaf -/

/-- **The readout leaves of the tree of the hub with the readout leaf** are its old readout leaves and the new one. -/
theorem hubAddReadout_readouts_mem (ro : Option (ℕ × ℕ × ℕ)) (T : RTree) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ (hubAddReadout ro T).readoutsKND) :
    x ∈ T.readoutsKND ∨ ∃ key k p, ro = some (key, k, p) ∧ x = (key, p, 0) := by
  rcases ro with _ | ⟨key, k, p⟩
  · exact .inl hx
  rcases hubAddReadout_eq key k p T with ⟨-, e⟩ | ⟨U, cz, th, hs, ⟨κ, pU, inv, rfl, e⟩ | ⟨rfl, e⟩⟩
  · rw [e] at hx; exact .inl hx
  · rw [e] at hx
    simp only [RTree.readoutsKND, RForest.readoutsKND, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · left
      rcases hubSplit_cases hs with ⟨κ', pU', inv', h', hT⟩ | ⟨h', -⟩
      · rcases hT with rfl | ⟨rfl, rfl⟩
        · simp only [RTree.readoutsKND, RForest.readoutsKND, List.nil_append, List.mem_append]
          exact hx
        · simp [RForest.readoutsKND] at hx
      · cases h'
  · rw [e] at hx
    simp only [RTree.readoutsKND, RForest.readoutsKND, List.nil_append, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · left
      rcases hubSplit_cases hs with ⟨κ', pU', inv', h', -⟩ | ⟨-, hT⟩
      · cases h'
      · rcases hT with rfl | ⟨rfl, rfl⟩
        · simp only [RTree.readoutsKND, RForest.readoutsKND, List.nil_append, List.mem_append]
          exact hx
        · simp [RForest.readoutsKND] at hx

section Emit

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The items of the record with the emitted vector read the strings they read before the emission**: the readout
leaf keeps the orientations of the crossings. -/
theorem Record.wlpTrackEmit_itemWord (r F : Record) (d : ℕ) :
    (r.wlpTrackEmit ops cT dT d F).itemWord = (r.wlpTrackPre ops cT dT d F).itemWord := by
  have h : ∀ k, (r.wlpTrackEmit ops cT dT d F).rtrees.map (RTree.invOf k) =
      (r.wlpTrackPre ops cT dT d F).rtrees.map (RTree.invOf k) := by
    intro k
    unfold Record.rtrees
    rw [r.wlpTrackEmit_vertexTrees ops cT dT d F]
    simp only [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ rfl
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, Record.wlpEmitTrees]
    split
    · exact RTree.invOf_hubAddReadout _ _ k
    · rfl
  funext it
  unfold Record.itemWord
  rw [h]
  rfl

/-- **The readings of the faces after the two rotations are permutations of the readings before them.** -/
theorem Record.wlpTrackPre_reading_perm {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U)
    (f : ℕ) :
    (Record.faceReading ((r.wlpTrackPre ops cT dT d F).faces.getD f ([], [], 0))).Perm
      (Record.faceReading (r.faces.getD f ([], [], 0))) := by
  have hAl : ∀ g, (Record.faceReading ((r.wlpTrackAlign ops d F).faces.getD g ([], [], 0))).Perm
      (Record.faceReading (r.faces.getD g ([], [], 0))) := by
    intro g
    unfold Record.wlpTrackAlign
    split
    · exact List.Perm.refl _
    · by_cases hg : g = r.wlpBigonIdx d
      · subst hg
        rw [Record.rotWrap_getD_self _ _ (show r.wlpBigonIdx d < (r.withPEOf F).faces.length from hF.bigon_lt),
          faceReading_single]
        unfold Record.wlpAlignedReading Record.wlpBigonReading
        have e := List.take_append_drop (r.bigonPre d).length
          (Record.faceReading (r.faces.getD (r.wlpBigonIdx d) ([], [], 0)))
        exact List.perm_append_comm.trans (List.Perm.of_eq e)
      · rw [Record.rotWrap_getD_ne _ _ _ hg]
        exact List.Perm.refl _
  unfold Record.wlpTrackPre
  split
  · exact hAl f
  · by_cases hf : f = r.wlpBeyondIdx d
    · subst hf
      obtain ⟨-, -, -, -, h5, -⟩ := Record.wlpTrackAlign_fields ops r F d
      rw [Record.rotWrap_getD_self _ _ (show r.wlpBeyondIdx d < (r.wlpTrackAlign ops d F).faces.length by
        rw [h5]; exact hF.beyond_lt), faceReading_single]
      unfold Record.wlpPreReading Record.wlpBeyondReading
      have e := List.take_append_drop (r.wlpPre d).length
        (Record.faceReading (r.faces.getD (r.wlpBeyondIdx d) ([], [], 0)))
      exact List.perm_append_comm.trans (List.Perm.of_eq e)
    · rw [Record.rotWrap_getD_ne _ _ _ hf]
      exact hAl f

/-- **The items after the two rotations are the items of the record before the move.** -/
theorem Record.wlpTrackPre_allItems_perm {r F : Record} {d : ℕ} {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    (r.wlpTrackPre ops cT dT d F).allItems.Perm r.allItems :=
  Record.allItems_perm_of_faces (Record.wlpTrackPre_fields ops cT dT r F d).2.2.2.2
    (Record.wlpTrackPre_reading_perm ops cT dT hF)

/-- **The readout leaves of the record with the emitted vector** are those before the emission and the readout leaf
of (B2). -/
theorem readoutItems_wlpTrackEmit (r F : Record) (d : ℕ) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ Record.readoutItems (r.wlpTrackEmit ops cT dT d F)) :
    x ∈ Record.readoutItems (r.wlpTrackPre ops cT dT d F) ∨
      ∃ key k p, r.leafReadout (leafEmission ops cT dT) d = some (key, k, p) ∧ x = (key, p, 0) := by
  unfold Record.readoutItems at hx ⊢
  obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
  rw [Record.trees_eq] at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v', hv', rfl⟩ := List.mem_map.mp ht
    rw [r.wlpTrackEmit_vertexTrees ops cT dT d F] at hv'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
    have hmem : v.2 ∈ (r.wlpTrackPre ops cT dT d F).trees := by
      rw [Record.trees_eq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
    unfold Record.wlpEmitTrees at hxt
    split at hxt
    · rcases hubAddReadout_readouts_mem _ _ hxt with h | h
      · exact .inl (List.mem_flatMap.mpr ⟨_, hmem, h⟩)
      · exact .inr h
    · exact .inl (List.mem_flatMap.mpr ⟨_, hmem, hxt⟩)
  · refine .inl (List.mem_flatMap.mpr ⟨t, ?_, hxt⟩)
    rw [Record.trees_eq]
    exact List.mem_append_right _ ht

variable {Pd : PlusData} {Cat : PlusCatalogue Pd}

/-- **The record with the emitted vector before its last rotation has the facts of the row** (proof of Lemma 14.23),
given those of the record with the rotated face beyond, the facts of the aligned form used by the emission and the
cover of its faces. -/
theorem Record.wlpTrackEmit_wrapFacts (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters Gen) (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r F : Record} {d : ℕ}
    (W : Record.WrapFacts Cat K (r.wlpTrackPre ops cT dT d F)) (hF : LeafFaces r d (r.leafU d))
    (hx : WlpExt (r.leafRun ops cT d).1 F)
    (hA : Record.WlpAlignedFacts K Kt bank Gen (r.leafAligned ops d).1 (r.leafAligned ops d).2)
    (hcov : FaceCover Cat K (r.wlpTrackEmit ops cT dT d F)) :
    Record.WrapFacts Cat K (r.wlpTrackEmit ops cT dT d F) := by
  obtain ⟨hPp, hPe, -, -, hPl⟩ := Record.wlpTrackPre_fields ops cT dT r F d
  have hEp : (r.wlpTrackEmit ops cT dT d F).program = (r.wlpTrackPre ops cT dT d F).program := rfl
  have hEe : (r.wlpTrackEmit ops cT dT d F).exprs = (r.wlpTrackPre ops cT dT d F).exprs := rfl
  have hiw := Record.wlpTrackEmit_itemWord ops cT dT r F d
  have hb : r.wlpBigonIdx d < (r.wlpTrackPre ops cT dT d F).faces.length := by rw [hPl]; exact hF.bigon_lt
  have hEl := r.wlpTrackEmit_faces_length ops cT dT d F
  have hEb := r.wlpTrackEmit_face_bigon ops cT dT d F hb
  obtain ⟨hPr, hPc⟩ := Record.wlpTrackPre_bigon (ops := ops) (cT := cT) (dT := dT) (F := F) hF
  have hELF : (r.wlpTrackEmit ops cT dT d F).exprLegs K = F.exprLegs K :=
    exprLegs_congr_fc (K := K) (hEp.trans hPp) (hEe.trans hPe)
  have hx2 : WlpExt (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1 F :=
    (leafRun_wlpExt ops cT r d).trans hx
  have hxA : WlpExt (r.leafAligned ops d).1 F := (emitStep_wlpExt ops cT _ _ _).trans hx2
  refine ⟨W.backward, W.exprsBelow, wellTyped_congr_wlp hEp hEe W.typed, W.covered, ?_, ?_, ?_, ?_, hcov⟩
  · -- the words of the faces
    intro f hf
    rw [hEl] at hf
    by_cases hfb : f = r.wlpBigonIdx d
    · subst hfb
      obtain ⟨t, h1, h2⟩ := W.words _ hb
      rw [hPc] at h1
      rw [hPr] at h2
      have hcE : Record.faceContent (r.wlpTrackEmit ops cT dT d F) (r.wlpBigonIdx d) = r.wlpEmitNode ops cT d := by
        unfold Record.faceContent; rw [hEb]
      rcases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
      · -- without an exposed wire the content and the reading stay
        have hro : r.leafReadout (leafEmission ops cT dT) d = none := by
          simp [Record.leafReadout, leafEmission, hM]
        have hnode : r.wlpEmitNode ops cT d = (r.leafAligned ops d).2.node := by
          simp only [Record.wlpEmitNode, emitStep, hM]
        refine ⟨t, ?_, ?_⟩
        · rw [hcE, hnode]; exact h1
        · rw [hEb, faceReading_single, hiw]
          unfold Record.wlpEmitReading
          rw [hro]
          simp only [_root_.SymPlGH.Paper.Section14Record.readoutItems, List.nil_append, List.append_nil, ite_self]
          exact h2
      · -- with an exposed wire the emitted vector reads the aligned items beside its dual
        obtain ⟨S, T, hN, -⟩ := hA.legs
        have hN' : (r.wlpTrackPre ops cT dT d F).exprLegs K (r.leafAligned ops d).2.node = some ([], T) := by
          rw [exprLegs_congr_fc (K := K) hPp hPe, exprLegs_extend hA.old.detached ⟨hxA.1, hxA.2⟩ hA.old.backward
            hA.old.below (itemsOn_of_wellTyped hA.old.typed) _ hA.sound.1]
          exact hN
        have hTt : T = t := by rw [hN'] at h1; simpa using h1
        subst hTt
        obtain ⟨eO, eL⟩ := Record.wlpEmit_legs hdim PL ops MC hbl cT hA (r.hubSide d) hM hN
        have eL' := eL
        rw [← exprLegs_extend eO.detached ⟨hx2.1, hx2.2⟩ eO.backward eO.below (itemsOn_of_wellTyped eO.typed) _
          (emitStep_node_lt ops cT _ _ _ hA.sound.1)] at eL'
        change F.exprLegs K (r.wlpEmitNode ops cT d) = _ at eL'
        refine ⟨if r.hubSide d then [Item.node ((r.leafAligned ops d).1.program.length + 1) false] ++ T
          else T ++ [Item.node ((r.leafAligned ops d).1.program.length + 1) false], ?_, ?_⟩
        · rw [hcE, hELF]; exact eL'
        · have hro : r.leafReadout (leafEmission ops cT dT) d =
              some (r.freshKey, dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1) := by
            simp [Record.leafReadout, leafEmission, hM]
          have hD : ∀ k, itemsWord (r.wlpTrackPre ops cT dT d F).program
              [Item.node ((r.leafAligned ops d).1.program.length + 1) false] =
              (_root_.SymPlGH.Paper.Section14Record.readoutItems
                (some (r.freshKey, k, (r.leafAligned ops d).1.program.length + 1))).flatMap
                (r.wlpTrackPre ops cT dT d F).itemWord := by
            intro k; simp [_root_.SymPlGH.Paper.Section14Record.readoutItems, itemsWord, Item.word, Record.itemWord]
          rw [hEb, faceReading_single, hiw]
          unfold Record.wlpEmitReading
          rw [hro]
          cases hs : r.hubSide d
          · simp only [Bool.false_eq_true, ite_false]
            rw [hEp, itemsWord_app, h2, List.flatMap_append, hD (dT false m)]
          · simp only [ite_true]
            rw [hEp, itemsWord_app, h2, List.flatMap_append, hD (dT true m)]
    · obtain ⟨t, h1, h2⟩ := W.words f hf
      have hfe := r.wlpTrackEmit_face_ne ops cT dT d F hfb
      refine ⟨t, ?_, ?_⟩
      · have hc : Record.faceContent (r.wlpTrackEmit ops cT dT d F) f =
            Record.faceContent (r.wlpTrackPre ops cT dT d F) f := by
          unfold Record.faceContent; rw [hfe]
        rw [hc]; exact h1
      · rw [hfe, hiw]; exact h2
  · -- distinct keys and sides
    have hPflat : ((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).2.1.flatten.Perm
        (r.wlpAlignedReading d) := by
      exact (faceReading_perm _).symm.trans (List.Perm.of_eq hPr)
    have hfl := flatMap_set_perm_wlp (fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten)
      (r.wlpTrackPre ops cT dT d F).faces (r.wlpBigonIdx d)
      (((r.wlpTrackPre ops cT dT d F).faces.getD (r.wlpBigonIdx d) ([], [], 0)).1, [r.wlpEmitReading ops cT dT d],
        r.wlpEmitNode ops cT d) hb
    rw [← List.getD_eq_getElem _ ([], [], 0) hb] at hfl
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfl
    have hR : (r.wlpEmitReading ops cT dT d).Perm
        (_root_.SymPlGH.Paper.Section14Record.readoutItems (r.leafReadout (leafEmission ops cT dT) d) ++
          r.wlpAlignedReading d) := by
      unfold Record.wlpEmitReading
      split
      · exact List.Perm.refl _
      · exact List.perm_append_comm
    have hperm : (r.wlpTrackEmit ops cT dT d F).allItems.Perm
        (_root_.SymPlGH.Paper.Section14Record.readoutItems (r.leafReadout (leafEmission ops cT dT) d) ++
          (r.wlpTrackPre ops cT dT d F).allItems) := by
      rw [← List.perm_append_right_iff (r.wlpAlignedReading d)]
      refine ((hPflat.symm.append_left _).trans hfl).trans ((hR.append_right _).trans ?_)
      classical
      rw [List.perm_iff_count]
      intro x
      simp only [List.count_append, Record.allItems_eq]
      omega
    rw [(hperm.map RItem.vacPair).nodup_iff]
    rcases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
    · have hro : r.leafReadout (leafEmission ops cT dT) d = none := by
        simp [Record.leafReadout, leafEmission, hM]
      rw [hro]
      simpa [_root_.SymPlGH.Paper.Section14Record.readoutItems] using W.keyed
    · have hro : r.leafReadout (leafEmission ops cT dT) d =
          some (r.freshKey, dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1) := by
        simp [Record.leafReadout, leafEmission, hM]
      rw [hro]
      simp only [_root_.SymPlGH.Paper.Section14Record.readoutItems, List.singleton_append, List.map_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, W.keyed⟩
      obtain ⟨y, hy, hyv⟩ := List.mem_map.mp h
      have hk : y.key = r.freshKey := congrArg Prod.fst hyv
      have := Record.item_key_lt_freshKey ((Record.wlpTrackPre_allItems_perm ops cT dT hF).subset hy)
      omega
  · -- the crossings stay
    intro κ p h
    rw [crossingItems_treesMap (s := r.wlpTrackPre ops cT dT d F) (s' := r.wlpTrackEmit ops cT dT d F)
      (r.wlpEmitTrees ops cT dT d) rfl rfl (r.wlpEmitTrees_crossingsKN ops cT dT d)] at h
    exact W.crossLt κ p h
  · -- the readout leaves lie on the program
    intro κ p dd h
    rcases readoutItems_wlpTrackEmit ops cT dT r F d h with h | ⟨key, k, p', hro, he⟩
    · exact W.readLt κ p dd h
    · rcases hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) with _ | m
      · simp [Record.leafReadout, leafEmission, hM] at hro
      · have hro' : r.leafReadout (leafEmission ops cT dT) d =
            some (r.freshKey, dT (r.hubSide d) m, (r.leafAligned ops d).1.program.length + 1) := by
          simp [Record.leafReadout, leafEmission, hM]
        rw [hro'] at hro
        simp only [Option.some.injEq, Prod.mk.injEq] at hro
        obtain ⟨-, -, rfl⟩ := hro
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        rw [hEp, hPp]
        exact lt_of_lt_of_le (r.wlpEmit_dual_lt ops cT d hM) hx2.length_le

end Emit

end SymPlGH.Paper.Section14Record
