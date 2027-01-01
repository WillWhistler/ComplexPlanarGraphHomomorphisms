module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockFwd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSideOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccsSup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexStepsDef

/-!
# The chains of the old nodes through the clearing (Theorem 14.10, Lemma 14.23)

The maps of the occurrences back (`Record.cvBlkBack`) and forward (`Record.cvBlkFwd`) are the block fields of the
subdivision of the clearing (`cvBlockFields`): every occurrence of an old node after the clearing goes back to an
occurrence before; every old step goes forward to a chain (inside an old content it stays a step; from an old content
to an item read by the face it continues by the statement `ClearContentSteps`; between the sides of a crossing or the
bends of a readout leaf of the tree of the vertex it goes forward to a chain, `hub_cross_blk`, `hub_read_blk`; at an
item of an other tree it stays a step); and every occurrence after the clearing lies on a chain with the image of its
image back (`cvBlk_seg`; in a placed cup through the statement `ClearContentChains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

section Chain

variable {Cat} (ws : WordProgram)

theorem cv_occAt_chainE_old (x : CExpr Pd.R.signature) (ss : List PlusCatalogue.CupData) {Q : ℕ} {X : OccBlock}
    (h : OccAt (Cat.plusProgram ws) (Cat.chainE ws x ss) Q X) (hl : X.leaf < leafCount x) :
    OccAt (Cat.plusProgram ws) x Q X := by
  obtain ⟨e, he, h1, rest⟩ := h
  rw [PlusCatalogue.chainE_eq_cupChainR] at he
  exact ⟨e, (leaves_cupChainR (Cat := Cat) ws x ss.reverse e).2 he (by rw [h1]; exact hl), h1, rest⟩

theorem cv_occAt_chainE (x : CExpr Pd.R.signature) (ss : List PlusCatalogue.CupData) {Q : ℕ} {X : OccBlock}
    (h : OccAt (Cat.plusProgram ws) x Q X) : OccAt (Cat.plusProgram ws) (Cat.chainE ws x ss) Q X := by
  obtain ⟨e, he, rest⟩ := h
  refine ⟨e, ?_, rest⟩
  rw [PlusCatalogue.chainE_eq_cupChainR]
  exact (leaves_cupChainR (Cat := Cat) ws x ss.reverse e).1 he

theorem cv_chainStep_comp {f g : CExpr Pd.R.signature} {Q : ℕ} {B B' : OccBlock}
    (h : ChainStep (Cat.plusProgram ws) f Q B B') : ChainStep (Cat.plusProgram ws) (.comp f g) Q B B' := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, hk⟩
  · exact .inl ⟨l, s, t, by simp only [leavesFrom, List.mem_append]; exact .inl hl, h1, h2, h3, h4⟩
  · exact .inr ⟨T, Sr, by simp only [compPairs, Nat.zero_add, List.mem_cons, List.mem_append]; exact .inr (.inl hT), hk⟩

theorem cv_chainStep_chainE {Q : ℕ} {B B' : OccBlock} :
    ∀ (ss : List PlusCatalogue.CupData) (x : CExpr Pd.R.signature), ChainStep (Cat.plusProgram ws) x Q B B' →
      ChainStep (Cat.plusProgram ws) (Cat.chainE ws x ss) Q B B'
  | [], _, h => h
  | _ :: ss, _, h => cv_chainStep_chainE ss _ (cv_chainStep_comp ws h)

end Chain

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hS' : StageInv K letters (r.clearVertex x))
include hs hS hd hS'

omit hs hS hS' in
/-- **An occurrence in the old content after the clearing is an occurrence before.** -/
theorem content_blk_back (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {q f : ℕ} {X : OccBlock}
    (h : Record.WBlockAt Cat K (r.clearVertex x) q (.content f X)) (hl : X.leaf < leafCount (r.cvE₀ Cat K x f)) :
    Record.WBlockAt Cat K (r.clearGrown x) q (.content f X) := by
  obtain ⟨hf', ho⟩ := h
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [hE, Record.clearVertex_program hd] at ho
  refine ⟨by rw [clearGrown_faces]; exact hf, ?_⟩
  rw [Record.clearGrown_program_eq hd]
  exact cv_occAt_chainE_old ws _ _ ho hl

omit hs hS hS' in
/-- **An occurrence in an old content stays an occurrence after the clearing.** -/
theorem content_blk_fwd (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {q f : ℕ} {X : OccBlock}
    (h : Record.WBlockAt Cat K (r.clearGrown x) q (.content f X)) :
    Record.WBlockAt Cat K (r.clearVertex x) q (.content f X) := by
  obtain ⟨hf₀, ho⟩ := h
  have hf : f < r.faces.length := by rwa [clearGrown_faces] at hf₀
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [Record.clearGrown_program_eq hd] at ho
  refine ⟨by rw [clearVertex_faces_length]; exact hf, ?_⟩
  rw [hE, Record.clearVertex_program hd]
  exact cv_occAt_chainE ws _ _ ho

/-- An occurrence at a side after the clearing: at an item of the chains, or of an other tree. -/
theorem cv_side_cases {q κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev)) :
    (∃ itN Ch, (CTok.item itN, Ch) ∈ r.hubTok x ∧ itN.key = κ ∧ itN.sideCode = c) ∨
      κ ∈ (r.otherTrees x).flatMap RTree.keys := by
  obtain ⟨hkc, p', hp', -⟩ := hB
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hS'.keysNodup hkc hp'
  rcases (clearVertex_ritems hs hS hd).mp (List.mem_flatMap.mpr ⟨T, hT, hiT⟩) with h | h
  · obtain ⟨T₀, hT₀, hi₀⟩ := List.mem_flatMap.mp h
    exact .inr (List.mem_flatMap.mpr ⟨T₀, hT₀, RTree.ritems_keys _ _ hi₀⟩)
  · obtain ⟨Ch, htok⟩ := (hubTok_item_iff K hs hS hd).mp h
    exact .inl ⟨_, Ch, htok, rfl, sideCode_codeSide κ p' hc2⟩

/-- **An occurrence at an item of an other tree goes back to itself.** -/
theorem cv_back_other {q κ c off : ℕ} {rev : Bool} (hq : q < r.program.length)
    (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys)
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev)) :
    ∀ p < Record.itemLen Cat (r.clearGrown x) q,
      Record.wLetter Cat (r.clearGrown x) q (.side κ c off rev) p =
        r.cvBack Cat K x ws (Record.wLetter Cat (r.clearVertex x) q (.side κ c off rev) p) := by
  intro p hp
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hr := block_letter Cat K hS'.keysNodup hS'.treesBelow hql hB (p := p) (by rw [cv_itemLen Cat hd]; exact hp)
  rw [wLetter_side, cv_itemLen Cat hd] at hr
  rw [wLetter_side, wLetter_side, cv_itemLen Cat hd, cvBack_side Cat K hs hS hd hS' (.inl hr),
    cvBackSide_other Cat K hs hS hd hκ]

/-- **Every occurrence at a side after the clearing goes back to an occurrence before.** -/
theorem cv_block_side (hF : Cat.FlatCat) {q κ c off : ℕ} {rev : Bool} (hq : q < r.program.length)
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev)) :
    Record.WBlockAt Cat K (r.clearGrown x) q (r.cvBlkBackS Cat K x ws q (.side κ c off rev)) := by
  rcases cv_side_cases Cat K hs hS hd hS' hB with ⟨itN, Ch, htok, rfl, rfl⟩ | hκ
  · obtain ⟨it, inv, kd, hmem, hkd, hlet⟩ := chain_block_back Cat K hs hS hd hF hS' htok hq hB
    exact (Record.cvBlkBackS_spec Cat K ⟨oldBlk r.freshKey it kd, trivial,
      grown_old_block Cat K hs hS hd hmem hkd, hlet⟩).2.1
  · exact (Record.cvBlkBackS_spec Cat K ⟨WBlock.side κ c off rev, trivial, (other_block_iff Cat K hs hS hd hS' hκ).mp hB,
      cv_back_other Cat K hs hS hd hS' hq hκ hB⟩).2.1

/-- **Every occurrence at a side after the clearing lies on a chain with the image of its occurrence back.** -/
theorem cv_backFwd_side (hF : Cat.FlatCat) (hCup : ClearCupChains Cat K r x ws) {q κ c off : ℕ} {rev : Bool}
    (hq : q < r.program.length) (hpos : 0 < Record.itemLen Cat (r.clearGrown x) q)
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev)) :
    Record.WChainLinked Cat K (r.clearVertex x) q (.side κ c off rev)
      (r.cvBlkFwd Cat x ws (r.cvBlkBackS Cat K x ws q (.side κ c off rev))) := by
  rcases cv_side_cases Cat K hs hS hd hS' hB with ⟨itN, Ch, htok, rfl, rfl⟩ | hκ
  · exact blk_seg' Cat K hs hS hd hS' hF hCup hq hpos htok hB
  · rw [cvBlkBackS_eq Cat K hS hd hq hpos (T := WBlock.side κ c off rev) trivial ((other_block_iff Cat K hs hS hd hS' hκ).mp hB)
      (cv_back_other Cat K hs hS hd hS' hq hκ hB), cvBlkFwd_other Cat K hs hS hd hκ]
    exact Relation.EqvGen.refl _

omit hS' in
/-- **A join of two sides of an item of an other tree is a join after the clearing.** -/
theorem wJoin_other {κ c k κ' c' k' : ℕ} (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys)
    (h : Record.WJoin Cat K (r.clearGrown x) (.side κ c k) (.side κ' c' k')) :
    Record.WJoin Cat K (r.clearVertex x) (.side κ c k) (.side κ' c' k') := by
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  obtain ⟨rfl, ⟨p, hp, h1, h2, h3, h4⟩ | ⟨p, d, hp, h1, h2, h3⟩⟩ := h
  · unfold Record.crossingItems at hp
    obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hp
    rcases grown_tree_cases hs hT with rfl | hT'
    · exact (other_hub_keys K hs hS hκ (crossingsKN_key hTc)).elim
    · have hp' : (κ, p) ∈ Record.crossingItems (r.clearVertex x) :=
        (clearVertex_crossing_iff hd hs.hub_lt κ p).mpr (.inl ⟨T, hT', hTc⟩)
      exact ⟨rfl, .inl ⟨p, hp', h1, h2, by rw [cv_itemLen Cat hd]; exact h3, by rw [cv_itemLen Cat hd]; exact h4⟩⟩
  · unfold Record.readoutItems at hp
    obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hp
    rcases grown_tree_cases hs hT with rfl | hT'
    · exact (other_hub_keys K hs hS hκ (readoutsKND_key hTc)).elim
    · exact ⟨rfl, .inr ⟨p, d, other_readout_cv hs hd hT' hTc, h1, h2, by rw [readoutPairs_congr Cat hprog]; exact h3⟩⟩

/-- **An occurrence in a placed cup lies on a chain to a side or to the old content.** -/
theorem cv_placed (hF : Cat.FlatCat) (hCC : ClearContentChains Cat K r x ws) :
    ∀ q < r.program.length, 0 < Record.itemLen Cat (r.clearGrown x) q → ∀ f (X : OccBlock),
      Record.WBlockAt Cat K (r.clearVertex x) q (.content f X) → leafCount (r.cvE₀ Cat K x f) ≤ X.leaf →
      (∃ S : WBlock, S.IsSide ∧ Record.WBlockAt Cat K (r.clearVertex x) q S ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) S) ∨
      (∃ Y : OccBlock, Y.leaf < leafCount (r.cvE₀ Cat K x f) ∧
        Record.WBlockAt Cat K (r.clearVertex x) q (.content f Y) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) (.content f Y)) := by
  have hSup := hubTok_occsSup Cat K hF hs hS hd
  intro q hq hpos f X hB hle
  have hql : q < (r.clearVertex x).program.length := by
    rw [Record.clearVertex_program hd]; exact cv_ws_len K hS hd hq
  have hf : f < r.faces.length := by have := hB.1; rwa [clearVertex_faces_length] at this
  obtain ⟨B', hB', hch, hcase⟩ := hCC f hf q hql (fun _ => by rw [cv_itemLen Cat hd]; exact hpos)
    (clearSideHalves Cat K hs hS hd hS' hSup hql) (clearSideOlds Cat K hs hS hd hS' hSup hql f) X hB hle
  rcases hcase with ⟨κ, c, off, rev, rfl⟩ | ⟨Y, rfl, hY⟩
  · exact .inl ⟨WBlock.side κ c off rev, trivial, hB', hch⟩
  · exact .inr ⟨Y, hY, hB', hch⟩

/-- **The chains of the old nodes through the clearing** (Theorem 14.10, Lemma 14.23): the maps of the occurrences
back (`Record.cvBlkBack`) and forward (`Record.cvBlkFwd`) are block fields of the subdivision of the clearing. -/
theorem cvBlockFields (hF : Cat.FlatCat) (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f)
    (hCup : ClearCupChains Cat K r x ws) (hCC : ClearContentChains Cat K r x ws)
    (hCS : ClearContentSteps Cat K r x ws) : CvBlockFields Cat K r x := by
  have placed := cv_placed Cat K hs hS hd hS' hF hCC
  refine ⟨fun q => r.cvBlkBack Cat K x ws q, fun _ => r.cvBlkFwd Cat x ws, ?_, ?_, ?_⟩
  · -- every occurrence after the clearing goes back to an occurrence before
    intro q hq hpos B hB
    dsimp only
    cases B with
    | side κ c off rev => exact cv_block_side Cat K hs hS hd hS' hF hq hB
    | content f X =>
      simp only [Record.cvBlkBack]
      by_cases hl : X.leaf < leafCount (r.cvE₀ Cat K x f)
      · rw [if_pos hl]; exact content_blk_back Cat K hd hAlign hB hl
      · rw [if_neg hl]
        by_cases hside : ∃ S : WBlock, S.IsSide ∧ Record.WBlockAt Cat K (r.clearVertex x) q S ∧
            Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) S
        · rw [dif_pos hside]
          obtain ⟨hs₁, hb₁, -⟩ := hside.choose_spec
          generalize hside.choose = S at hs₁ hb₁
          cases S with
          | content => exact hs₁.elim
          | side κ c off rev => exact cv_block_side Cat K hs hS hd hS' hF hq hb₁
        · rw [dif_neg hside]
          have hcont : ∃ Y : OccBlock, Y.leaf < leafCount (r.cvE₀ Cat K x f) ∧
              Record.WBlockAt Cat K (r.clearVertex x) q (.content f Y) ∧
              Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) (.content f Y) :=
            (placed q hq hpos f X hB (by omega)).resolve_left hside
          rw [dif_pos hcont]
          obtain ⟨hY₁, hY₂, -⟩ := hcont.choose_spec
          exact content_blk_back Cat K hd hAlign hY₂ hY₁
  · -- every old step goes forward to a chain
    intro q hq hpos B B' hB hB' hst
    dsimp only
    cases B with
    | content f X =>
      cases B' with
      | content f' X' =>
        obtain ⟨rfl, hcs⟩ := hst
        have hf : f < r.faces.length := by have := hB.1; rwa [clearGrown_faces] at this
        simp only [Record.cvBlkFwd]
        refine Relation.EqvGen.rel _ _ ⟨content_blk_fwd Cat K hd hAlign hB, content_blk_fwd Cat K hd hAlign hB',
          rfl, ?_⟩
        obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
        rw [hE, Record.clearVertex_program hd]
        rw [Record.clearGrown_program_eq hd] at hcs
        exact cv_chainStep_chainE ws _ _ hcs
      | side κ c off rev =>
        have hf : f < r.faces.length := by have := hB.1; rwa [clearGrown_faces] at this
        obtain ⟨κ', c', off', rev', hS'b, hch, hlet⟩ := hCS f hf q X κ c off rev hq hpos hB hB' hst
        have e := cvBlkBackS_eq Cat K hS hd hq hpos (B := .side κ' c' off' rev') (T := .side κ c off rev) trivial hB'
          (fun p hp => (hlet p (by rw [cv_itemLen Cat hd]; exact hp)).symm)
        have l := cv_backFwd_side Cat K hs hS hd hS' hF hCup hq hpos hS'b
        rw [e] at l
        simp only [Record.cvBlkFwd] at l ⊢
        exact Relation.EqvGen.trans _ _ _ hch l
    | side κ c off rev =>
      cases B' with
      | content f' X' => exact absurd hst (by simp [Record.WStep])
      | side κ' c' off' rev' =>
        have j := hst 0 hpos
        rw [wLetter_side, wLetter_side] at j
        obtain ⟨rfl, ⟨p, -, rfl, rfl, -, -⟩ | ⟨p, d, -, rfl, rfl, -⟩⟩ := j
        · rcases grown_side_key Cat K hs hS hB with hκ | hκ
          · exact hub_cross_blk Cat K hs hS hd hS' hF hCup hq hpos hκ hB hB' hst
          · rw [cvBlkFwd_other Cat K hs hS hd hκ, cvBlkFwd_other Cat K hs hS hd hκ]
            refine Relation.EqvGen.rel _ _ ⟨(other_block_iff Cat K hs hS hd hS' hκ).mpr hB,
              (other_block_iff Cat K hs hS hd hS' hκ).mpr hB', fun p hp => ?_⟩
            rw [cv_itemLen Cat hd] at hp
            have := hst p hp
            rw [wLetter_side, wLetter_side] at this ⊢
            rw [cv_itemLen Cat hd]
            exact wJoin_other Cat K hs hS hd hκ this
        · rcases grown_side_key Cat K hs hS hB with hκ | hκ
          · exact hub_read_blk Cat K hs hS hd hS' hF hCup hq hpos hκ hB hB' hst
          · rw [cvBlkFwd_other Cat K hs hS hd hκ, cvBlkFwd_other Cat K hs hS hd hκ]
            refine Relation.EqvGen.rel _ _ ⟨(other_block_iff Cat K hs hS hd hS' hκ).mpr hB,
              (other_block_iff Cat K hs hS hd hS' hκ).mpr hB', fun p hp => ?_⟩
            rw [cv_itemLen Cat hd] at hp
            have := hst p hp
            rw [wLetter_side, wLetter_side] at this ⊢
            rw [cv_itemLen Cat hd]
            exact wJoin_other Cat K hs hS hd hκ this
  · -- every occurrence after the clearing lies on a chain with the image of its image back
    intro q hq hpos B hB
    dsimp only
    cases B with
    | side κ c off rev => exact cv_backFwd_side Cat K hs hS hd hS' hF hCup hq hpos hB
    | content f X =>
      simp only [Record.cvBlkBack]
      by_cases hl : X.leaf < leafCount (r.cvE₀ Cat K x f)
      · rw [if_pos hl]; simp only [Record.cvBlkFwd]; exact Relation.EqvGen.refl _
      · rw [if_neg hl]
        by_cases hside : ∃ S : WBlock, S.IsSide ∧ Record.WBlockAt Cat K (r.clearVertex x) q S ∧
            Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) S
        · rw [dif_pos hside]
          obtain ⟨hs₁, hb₁, hc₁⟩ := hside.choose_spec
          generalize hside.choose = S at hs₁ hb₁ hc₁
          cases S with
          | content => exact hs₁.elim
          | side κ c off rev =>
            exact Relation.EqvGen.trans _ _ _ hc₁ (cv_backFwd_side Cat K hs hS hd hS' hF hCup hq hpos hb₁)
        · rw [dif_neg hside]
          have hcont : ∃ Y : OccBlock, Y.leaf < leafCount (r.cvE₀ Cat K x f) ∧
              Record.WBlockAt Cat K (r.clearVertex x) q (.content f Y) ∧
              Record.WChainLinked Cat K (r.clearVertex x) q (.content f X) (.content f Y) :=
            (placed q hq hpos f X hB (by omega)).resolve_left hside
          rw [dif_pos hcont]
          obtain ⟨-, -, hY₃⟩ := hcont.choose_spec
          simp only [Record.cvBlkFwd]
          exact hY₃

end Hub

end SymPlGH.Paper.Section14Record
