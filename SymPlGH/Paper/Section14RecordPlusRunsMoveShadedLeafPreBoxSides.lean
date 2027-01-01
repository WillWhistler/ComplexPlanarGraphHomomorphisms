module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxRow

/-!
# The runs of the shaded doubled leaf: the readings of `W` along the row (Lemma
14.39(d))

The record after the move extends the content of `W` after the two rotations (`Record.slRf₂_extends_out`). The node of
the string of `I` reads the items of `I` (`Record.sI_word_letters`). With the sides of the new keys exchanged, the
blocks of the reading before the box become those written by the cups (`Record.slFlip_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The record after the move extends the content of `W` after the two rotations.** -/
theorem Record.slRf₂_extends_out (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r') : (r.slRf₂ ops d).1.Extends r' := by
  unfold shadedLeafOpAt at hop
  dsimp only at hop
  split at hop
  · cases hop
  · split at hop
    · split at hop
      · cases hop
      · cases hop
        exact ⟨(slExt_trans (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)
            (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)).program,
          (slExt_trans (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)
            (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)).exprs⟩
    · cases hop
      exact ⟨(slExt_trans (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)
          (slExt_trans (slRotItems_extends ops _ _) (slStubCloses_ext _ _ _))).program,
        (slExt_trans (slRetire_ext ops scale _ _ _ _ _ _ _ _ _)
          (slExt_trans (slRotItems_extends ops _ _) (slStubCloses_ext _ _ _))).exprs⟩

variable {r : Record} {d : ℕ}

/-- **The node of the string of `I` reads as many letters as the items of `I`.** -/
theorem Record.sI_word_letters (hI : RunInv K r) {ws : WordProgram}
    (hext : ∃ more, ws = (r.sbParts d).sI.2 ++ more) {p : ℕ} (hp : (r.sbParts d).sI.1 = some p) :
    (ws.word p).length = sbItemsLen ws (stretchItemsOf (r.sbParts d).I) := by
  set l := stretchContour (r.sbParts d).I with hl
  have hlb : ∀ x ∈ l, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
  obtain ⟨⟨mr, hmr⟩, -, hacc, hwY, -⟩ := pushAll_spec hI.backward l hlb
  obtain ⟨more, rfl⟩ := hext
  have hpl : p < (pushAll r.program l).2.length := hacc p hp
  have h1 : (pushAll r.program l).2.word p = itemsString r.program l := by
    rw [← hwY, show (pushAll r.program l).1 = some p from hp]; rfl
  have hnodes : ∀ x ∈ stretchItemsOf (r.sbParts d).I, x.node < r.program.length := by
    intro x hx
    rw [← stretchZ_fst] at hx
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
    have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
    have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    rw [hnode]; exact hlb _ (by rw [hl, ← stretchZ_snd]; exact List.mem_map_of_mem hzm)
  rw [show (r.sbParts d).sI.2 = (pushAll r.program l).2 from rfl, word_prefix _ _ _ hpl, h1,
    show (pushAll r.program l).2 ++ more = r.program ++ (mr ++ more) by rw [hmr, List.append_assoc],
    sbItemsLen_append_prog _ hnodes]
  unfold itemsString sbItemsLen
  rw [List.length_flatMap, ← stretchZ_fst, hl, ← stretchZ_snd, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun z hzm => ?_
  obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
  have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
  have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
  obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
  simp only [Function.comp_apply, hnode]
  unfold crossWord; split <;> simp [dualWord_length]

/-- **The blocks of the reading before the box, with the sides of the new keys exchanged.** -/
theorem Record.slFlip_blocks (hI : RunInv K r) (h : SLShape r d)
    (hJI : ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems) :
    (∀ it ∈ r.allItems, flipItem (r.sbNewKeys d) (relabel r.sbKeyBound (r.sbRrKeys d) it) =
      relabel r.sbKeyBound (r.sbRrKeys d) it) ∧
    (∀ c, ((r.sbSide2b d c).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
      r.sbSide2b d (!c)) ∧
    ((sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
      (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
      farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ∧
    ((sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
      (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem (r.sbNewKeys d)) =
      nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ∧
    (∀ it ∈ r.allItems, (relabel r.sbKeyBound (r.sbRrKeys d) it).key ∉ r.sbNewKeys d) ∧
    (∀ c, ∀ it ∈ r.sbSide2b d c, it.key ∈ r.sbNewKeys d) := by
  set S := r.sbNewKeys d with hSdef
  have hS2 : ∀ κ' ∈ S, 2 * r.sbKeyBound ≤ κ' := by
    intro κ' hκ'
    simp only [hSdef, Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
    rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
  have hN : ∀ x ∈ r.sbRrKeys d, x < 2 * r.sbKeyBound := by
    intro x hx
    unfold Record.sbRrKeys at hx
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hx
    have := sl_path_lt hI h κ hκ; omega
  have hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d := by
    refine leftTaken_sub_keys _ _ ?_
    rw [Record.sbLeftKeys, List.length_map, List.length_range]
    exact (leftNodes_length _ _).2.symm.le
  have hTS : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ S := fun κ hκ => List.mem_cons_of_mem _ (hT κ hκ)
  have hnot : ∀ it ∈ r.allItems, (relabel r.sbKeyBound (r.sbRrKeys d) it).key ∉ S := fun it hit hm => by
    have h1 := hS2 _ hm
    have h2 := relabel_key_lt (B := r.sbKeyBound) (N := r.sbRrKeys d) (key_lt_of_allItems' hit)
    omega
  refine ⟨fun it hit => flipItem_of_not_mem (hnot it hit), fun c => ?_, ?_, ?_, hnot, fun c it hit => ?_⟩
  · unfold Record.sbSide2b
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p =>
      simp only [List.map_cons, List.map_nil]
      rw [relabel_new hN (by simp only; omega), flipItem_of_mem (show 2 * r.sbKeyBound ∈ S from List.mem_cons_self)]
  · have hfarRL : (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
        (relabel r.sbKeyBound (r.sbRrKeys d)) = sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
      conv_rhs => rw [← List.map_id (sbStretchFar _ _ _)]
      refine List.map_congr_left fun it hit => relabel_new hN ?_
      have := hS2 _ (hTS _ (sbStretchFar_keys _ _ _ it hit)); omega
    rw [hfarRL, ← farCup_flip _ _ _ hTS, List.map_map]
    conv_rhs => rw [← List.map_id (farCup _ _ _)]
    exact List.map_congr_left fun it _ => flipItem_flipItem S it
  · rw [← nearCup_flip (relabel r.sbKeyBound (r.sbRrKeys d))
      (fun κ hκ b p => relabel_new hN (by have := hS2 κ hκ; simp only; omega)) _ _ _ hTS
      (fun g hg _ it hit => fun hm => by
        have hit' : it ∈ r.allItems := hJI it (List.mem_flatMap.mpr ⟨g, hg, hit⟩)
        exact hnot it hit' hm), List.map_map]
    conv_rhs => rw [← List.map_id (nearCup _ _ _ _)]
    exact List.map_congr_left fun it _ => flipItem_flipItem S it
  · unfold Record.sbSide2b at hit
    cases hs : (r.sbParts d).sI.1 with
    | none => rw [hs] at hit; simp at hit
    | some p => rw [hs] at hit; simp only [List.mem_singleton] at hit; subst hit; exact List.mem_cons_self

end SymPlGH.Paper.Section14Record
