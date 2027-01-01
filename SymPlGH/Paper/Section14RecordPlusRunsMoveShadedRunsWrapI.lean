module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapString
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapIFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStretch
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSb
public import SymPlGH.Paper.Section14RecordPlusRunsFormNC
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassTail

/-!
# The cup of the string of `I` (Lemma 14.40)

After the two rotations, the second face across the bigon holds the second content and reads the rest of its items;
the first face reads the items of the entries after `Q_y` and then the items of `I`. The cups of the pieces of the
string of `I`, placed at the head of the second content, with the crossing `2b` by the string of `I` taken between
the two faces, are a placed cup with its crossing (`Record.sbWrapI_hyps`): the moved items are the items of `I` at
the end of the first face, the pieces are those of the string of `I`, its nodes those written for the string.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem relabel_key_eq (B : ℕ) (N : List ℕ) (it : RItem) : (relabel B N it).key = rerootKey B N it.key := by
  unfold relabel rerootKey; split_ifs <;> rfl

theorem relabel_side_none (B : ℕ) (N : List ℕ) (it : RItem) : (relabel B N it).side = none ↔ it.side = none := by
  unfold relabel; split_ifs <;> simp

theorem relabel_side_some (B : ℕ) (N : List ℕ) (it : RItem) {b : Bool} (h : (relabel B N it).side = some b) :
    ∃ b', it.side = some b' := by
  cases hs : it.side with
  | none => rw [(relabel_side_none B N it).mpr hs] at h; cases h
  | some b' => exact ⟨b', rfl⟩

section WrapI

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The expansion of the cups of the pieces of the string of `I`** on the second content, in the record after the
move. -/
theorem Record.sbCupI_expAt (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {s : Record} (hp : s.program = (r.sbF d ops).program) (he : s.exprs = (r.sbF d ops).exprs) {ta₂ : List Item}
    (hlegs : s.exprLegs K (Record.faceContent s (r.sbI₂ d)) = some ([], ta₂))
    (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₂ d ops).contentOf 1)
    {p : ℕ} (hsI : (r.sbParts d).sI.1 = some p) :
    ∃ x₀, Record.plusAt Cat (Cat.legTag (r.sbF d ops).program) K (r.sbF d ops)
        (Record.faceContent s (r.sbI₂ d)) = some x₀ ∧
      Record.ExpAt Cat K (r.sbF d ops)
        ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1)
        (Cat.chainE (r.sbF d ops).program x₀ (Cat.cupDatas (r.sbF d ops).program ([], ta₂) (r.sbIPieces d)
          (r.sbIPieces d).length))
        ([] ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ ta₂) := by
  obtain ⟨hn₀, -, -, -, hn₁, -, -, -, hn₂, -, -, -, -, hn₃, hF₃, hfl₃, hc₃, -, -, -, -, -, -, E₃, E₄⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  have S₃ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 hn₃
  have hR₃ : (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).Extends
      (r.sbF d ops) := by
    have e4 : r.sbPr₄ d ops = Record.rotItems ops 1 [.node p false]
        (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)) := by
      unfold Record.sbPr₄; rw [hsI]; rfl
    rw [e4] at E₄
    exact (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 [.node p false] S₃.nodes).ext.trans_mg E₄
  have l₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀).ext.programLength_le
  have l₂ : (r.sbPr₁ d ops).program.length ≤ (r.sbPr₂ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) hn₁).ext.programLength_le
  have l₃ : (r.sbPr₂ d ops).program.length ≤ (r.sbPr₃ d ops).program.length :=
    (Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops hn₂ 0 (r.sbLeftPieces d)
      (r.sbParts d).sLL.1).ext.programLength_le
  have l₀ : (r.sb d).program.length ≤ (r.sbScratch d).program.length := le_refl _
  obtain ⟨-, -, -, hbI⟩ := Record.sb_pieceWords hI d
  obtain ⟨m₃, hm₃⟩ := E₃.program
  have hw : ∀ y ∈ r.sbIPieces d, (r.sbF d ops).program.word y = (r.sbPr₃ d ops).program.word y ∧
      y < (r.sbF d ops).program.length ∧ (r.sbPr₃ d ops).program.word y ≠ [] := by
    intro y hy
    have hy₁ := hbI y hy
    have hy₃ : y < (r.sbPr₃ d ops).program.length := by omega
    have hwe : (r.sbF d ops).program.word y = (r.sbPr₃ d ops).program.word y := by
      rw [hm₃]; exact word_prefix _ _ _ hy₃
    have hyF : y < (r.sbF d ops).program.length := by rw [hm₃, List.length_append]; omega
    exact ⟨hwe, hyF, hwe ▸ hRF.wordsNonempty y hyF⟩
  have hcS : Record.faceContent s (r.sbI₂ d) = (r.sbPr₃ d ops).contentOf 1 := by rw [hc₂, hc₃]
  have hlegF : (r.sbF d ops).exprLegs K ((r.sbPr₃ d ops).contentOf 1) = some ([], ta₂) := by
    rw [← hcS, ← exprLegs_congr hp he]; exact hlegs
  obtain ⟨x₀, hx₀⟩ := Record.plusAt_some (Cat := Cat) hWL hOW hRF.typed hcovF hlegF
  have hx : Record.ExpAt Cat K (r.sbF d ops) ((r.sbPr₃ d ops).contentOf 1) x₀ (([] : List Item) ++ ta₂) :=
    ⟨hx₀, by simpa using hlegF⟩
  refine ⟨x₀, by rw [hcS]; exact hx₀, ?_⟩
  exact Record.sbCupsP_expAt (Cat := Cat) (K := K) hRF.typed (r.sbIPieces d) ([], ta₂) (by simp) hn₃ hF₃
    (by omega) hR₃ hw hx

/-- **The cups of the pieces of the string of `I` on the second content, with the crossing `2b`, are a placed cup
with its crossing**, on a record after the two rotations. -/
theorem Record.sbWrapI_hyps (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {s : Record} (Fs : Record.WrapFacts Cat K s) (hp : s.program = (r.sbF d ops).program)
    (he : s.exprs = (r.sbF d ops).exprs) (hv : s.vertexTrees = r.sbRrTrees d) (hst : s.stretches = r.stretches)
    (hall : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound) {ta₁ ta₂ : List Item}
    (htr₁ : Record.FaceTrack K s (r.sbI₁ d) ((r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
      (r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₁)
    (htr₂ : Record.FaceTrack K s (r.sbI₂ d) (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
      (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
      (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₂)
    (hin₂ : ∀ it ∈ ta₂, it.InProgram r.program)
    (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₂ d ops).contentOf 1)
    (hno : Record.NoOcc Cat K s r.program.length (r.sbF d ops).program.length)
    {p : ℕ} (hsI : (r.sbParts d).sI.1 = some p) :
    Record.CupWrapHyps Cat K s (r.sbI₂ d) (r.sbI₁ d) []
      (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
        (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) []
      ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1)
      (2 * r.sbKeyBound) p ([], ta₂) (r.sbIPieces d)
      (strDelay r.program.length (r.sbParts d).sI.2.length s.program.length) := by
  have hRI := Record.sbRr_rerootItems hI h ops
  set B := r.sbKeyBound with hB
  set N := r.sbRrKeys d with hN
  have hBs : Backward s.program := Fs.backward
  -- the trees of `s` are those after the re-rooting
  have htrees : s.trees = (r.sbRr d ops).trees := by unfold Record.trees; rw [hv, hst]; rfl
  have hcrS : Record.crossingItems s = Record.crossingItems (r.sbRr d ops) := by
    unfold Record.crossingItems; rw [htrees]
  have hrdS : Record.readoutItems s = Record.readoutItems (r.sbRr d ops) := by
    unfold Record.readoutItems; rw [htrees]
  have hinvS : Record.crossingInvs s = Record.crossingInvs (r.sbRr d ops) := by
    unfold Record.crossingInvs; rw [htrees]
  have hsdS : Record.sideDual s = Record.sideDual (r.sbRr d ops) := by
    funext κ c; unfold Record.sideDual; rw [hinvS]
  have hkB : ∀ κ, κ < B → rerootKey B N κ < 2 * B := by
    intro κ hκ; unfold rerootKey; split <;> omega
  have hcrK2 : ∀ x ∈ Record.crossingItems s, x.1 < 2 * B := by
    intro x hx; rw [hcrS] at hx
    obtain ⟨y, -, hyB, rfl⟩ := hRI.cross_of' hx
    exact hkB _ hyB
  have hrdK2 : ∀ x ∈ Record.readoutItems s, x.1 < 2 * B := by
    intro x hx; rw [hrdS] at hx
    obtain ⟨y, -, hyB, rfl⟩ := hRI.read_of' hx
    exact hkB _ hyB
  have hcrN : ∀ x ∈ Record.crossingItems s, x.2 < r.program.length := by
    intro x hx; rw [hcrS] at hx
    obtain ⟨⟨y₁, y₂⟩, hy, -, rfl⟩ := hRI.cross_of' hx
    exact crossNode_lt_core hI.toCore hy
  have hrdN : ∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length := by
    intro x hx; rw [hrdS] at hx
    obtain ⟨⟨y₁, y₂, y₃⟩, hy, -, rfl⟩ := hRI.read_of' hx
    exact readNode_lt_core hI.toCore hy
  have hkey : ∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
      ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q' := by
    intro κ q q' h₁ h₂
    have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
        ∃ κ₀, κ₀ < B ∧ κ = rerootKey B N κ₀ ∧
          ((κ₀, q) ∈ Record.crossingItems r ∨ ∃ e, (κ₀, q, e) ∈ Record.readoutItems r) := by
      intro q hq
      rcases hq with hq | ⟨e, hq⟩
      · rw [hcrS] at hq
        obtain ⟨⟨y₁, y₂⟩, hy, hyB, hyx⟩ := hRI.cross_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inl hy⟩
      · rw [hrdS] at hq
        obtain ⟨⟨y₁, y₂, y₃⟩, hy, hyB, hyx⟩ := hRI.read_of' hq
        simp only [Prod.mk.injEq] at hyx
        obtain ⟨rfl, rfl, rfl⟩ := hyx
        exact ⟨y₁, hyB, rfl, .inr ⟨_, hy⟩⟩
    obtain ⟨κ₁, h₁B, e₁, h₁'⟩ := back h₁
    obtain ⟨κ₂, h₂B, e₂, h₂'⟩ := back h₂
    have e := rerootKey_inj h₁B h₂B (e₁.symm.trans e₂)
    subst e
    exact trees_keyNode_unique (ts := r.trees) hI.keysNodup h₁' h₂'
  -- the string of `I`
  set l := stretchContour (r.sbParts d).I with hl
  have hlb : ∀ x ∈ l, x.1 < r.program.length := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx
  obtain ⟨c, hc, -⟩ := sbF_program r d ops
  obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
  obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
  have hextI : s.program = (r.sbParts d).sI.2 ++ (mI ++ mL ++ c) := by
    rw [hp, hc, hmL, hmI]; simp
  have hext : ∃ more, s.program = (pushAll r.program l).2 ++ more := ⟨_, hextI⟩
  obtain ⟨⟨mr, hmr⟩, -, -⟩ := Record.sb_sI_spec hI d
  have hlohi : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr, List.length_append]; omega
  have hhiF : (r.sbParts d).sI.2.length ≤ (r.sbF d ops).program.length := by
    rw [← hp, hextI, List.length_append]; omega
  obtain ⟨C, off, I⟩ := pushAll_strInv hF hBs hI.backward l hlb hext p hsI
  obtain ⟨-, hspec⟩ := pushAllPieces_spec hI.backward l hlb
  have hpnl : (r.sbIPieces d).length = l.length := length_sbIPieces r d
  have hMvl : ((stretchItemsOf (r.sbParts d).I).map (relabel B N)).length = l.length := by
    rw [List.length_map, length_stretchItemsOf]
  -- the items of `I` with the entries of the contour
  have hzl : (stretchZ (r.sbParts d).I).length = l.length := by
    rw [hl, ← stretchZ_snd, List.length_map]
  have hZ : ∀ j (hj : j < l.length),
      ((stretchItemsOf (r.sbParts d).I).map (relabel B N))[j]'(by rw [hMvl]; exact hj) =
        relabel B N ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hj)).1 ∧
      l.getD j (0, false) = ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hj)).2 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [List.getElem_map]
      congr 1
      rw [List.getElem_of_eq (stretchZ_fst _).symm, List.getElem_map]
    · rw [List.getD_eq_getElem _ _ hj]
      rw [List.getElem_of_eq (stretchZ_snd _).symm, List.getElem_map]
  have hz : ∀ z ∈ stretchZ (r.sbParts d).I, z.1.node = z.2.1 ∧ z.1.key < B ∧
      Record.sideDual s (relabel B N z.1).key (relabel B N z.1).sideCode = z.2.2 ∧
      (∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r) ∧
      (z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r) := by
    intro z hzm
    obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
    have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
    have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    have hsd : Record.sideDual r z.1.key z.1.sideCode = z.2.2 := Record.sideDual_zitems hI.keysNodup hft hzf
    have hritem : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hritem
    have hc' : ∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r :=
      fun b hb => List.mem_flatMap.mpr ⟨f.2, hft, k₁ b hb⟩
    have hr' : z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r := fun hb => by
      obtain ⟨e, he⟩ := k₂ hb; exact ⟨e, List.mem_flatMap.mpr ⟨f.2, hft, he⟩⟩
    have hkey' : z.1.key < B := by
      cases hs : z.1.side with
      | none => obtain ⟨e, he⟩ := hr' hs; exact hRI.readKeys _ he
      | some b => exact hRI.crossKeys _ (hc' b hs)
    refine ⟨hnode, hkey', ?_, hc', hr'⟩
    rw [hsdS, relabel_key_eq, sideCode_relabel, hRI.sideDual hkey']
    exact hsd
  have hMvmem : ∀ it ∈ (stretchItemsOf (r.sbParts d).I).map (relabel B N),
      ∃ z ∈ stretchZ (r.sbParts d).I, it = relabel B N z.1 := by
    intro it hit
    rw [← stretchZ_fst, List.map_map] at hit
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hit
    exact ⟨z, hzm, rfl⟩
  have hlz : ∀ z ∈ stretchZ (r.sbParts d).I, z.2 ∈ l := fun z hzm => by
    rw [hl, ← stretchZ_snd]; exact List.mem_map_of_mem hzm
  obtain ⟨x₀, hx₀, hX⟩ := Record.sbCupI_expAt (Cat := Cat) ops hI hfs hFS hRF hcovF hWL hOW hp he htr₂.legs hc₂
    hsI
  -- the hypotheses of the placed cup
  refine Record.cupString_hyps (lo := r.program.length) (hi := (r.sbParts d).sI.2.length)
    (w' := (r.sbParts d).sI.2) (ws₀ := r.program) Fs hF (Ne.symm hFS.ne) htr₂.fi_lt htr₁.fi_lt
    (by rw [htr₂.reading, List.nil_append]) ?_ (by simpa using htr₂.legs)
    (by simp [PlusCatalogue.pLen, PlusCatalogue.ports, Record.itemSlots]) ?_
    (fun q hm => absurd (hcrK2 _ hm) (lt_irrefl _)) (fun q e hm => absurd (hrdK2 _ hm) (lt_irrefl _))
    (fun it hit => (hall it hit).ne) ?_ ⟨_, hextI⟩ rfl hlohi I (by rw [hpnl, hMvl]) ?_ ?_ ?_ ?_
    hkey ?_ ?_ ?_ hcrN hrdN rfl (fun it hit => hin₂ it (by simpa using hit))
  · -- the first face
    rw [htr₁.reading, Record.sbRot₁_split hI hFS hR.1]
    simp [List.map_append, List.append_assoc]
  · -- the expansion
    rw [nodeTagged_congr hp he, hp, nodeTagged_eq_of_plusAt hX.1, nodeTagged_eq_of_plusAt hx₀]
  · -- the crossing `2b` is new
    intro hm
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
    have keysEq : (Record.crossingInvs s).map Prod.fst = (Record.crossingItems s).map Prod.fst := by
      unfold Record.crossingInvs Record.crossingItems
      rw [List.map_flatMap, List.map_flatMap]
      congr 1; funext t; exact RTree.crossingsKI_map_fst t
    have hx' : x.1 ∈ (Record.crossingItems s).map Prod.fst := by rw [← keysEq]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hx'
    have := hcrK2 y hy
    omega
  · -- the pieces
    intro j hj
    have hjl : j < l.length := by rw [← hMvl]; exact hj
    obtain ⟨e₁, e₂⟩ := hZ j hjl
    have hzm : (stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl) ∈ stretchZ (r.sbParts d).I :=
      List.getElem_mem _
    obtain ⟨hnode, -, hsd, -, -⟩ := hz _ hzm
    have hzl' := hlb _ (hlz _ hzm)
    obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
    rw [e₂] at hsf hstr
    have hpj : j < (r.sbIPieces d).length := by rw [hpnl]; exact hjl
    have epn : (r.sbIPieces d)[j]'hpj = (r.sbIPieces d).getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
    simp only [e₁, epn, relabel_node, hsd, hnode]
    cases hb : ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).2.2 with
    | false => exact .inl ⟨hsf hb, rfl⟩
    | true =>
      obtain ⟨h₁, h₂, h₃⟩ := hstr hb
      have h₁' : r.program.length ≤ (r.sbIPieces d).getD j 0 := h₁
      have h₂' : (r.sbIPieces d).getD j 0 < (r.sbParts d).sI.2.length := h₂
      refine .inr ⟨by omega, by rw [hextI, List.length_append]; omega, ?_, rfl⟩
      rw [getD_of_ext' hextI h₂']; exact h₃
  · -- the duals of the pieces are written for the string
    intro j hj hne
    have hjl : j < l.length := by rw [← hMvl]; exact hj
    obtain ⟨e₁, e₂⟩ := hZ j hjl
    have hzm : (stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl) ∈ stretchZ (r.sbParts d).I :=
      List.getElem_mem _
    obtain ⟨hnode, -, -, -, -⟩ := hz _ hzm
    obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
    rw [e₂] at hsf hstr
    have hpj : j < (r.sbIPieces d).length := by rw [hpnl]; exact hjl
    have epn : (r.sbIPieces d)[j]'hpj = (r.sbIPieces d).getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
    simp only [e₁, epn, relabel_node, hnode] at hne ⊢
    cases hb : ((stretchZ (r.sbParts d).I)[j]'(by rw [hzl]; exact hjl)).2.2 with
    | false => exact absurd (hsf hb) hne
    | true => obtain ⟨h₁, h₂, -⟩ := hstr hb; exact ⟨h₁, h₂⟩
  · -- the moved items are old
    intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    rw [relabel_node, (hz z hzm).1]
    exact hlb _ (hlz z hzm)
  · -- the moved items are crossings and readout leaves
    intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    obtain ⟨-, hkz, -, hcz, hrz⟩ := hz z hzm
    refine ⟨fun b hb => ?_, fun hb => ?_⟩
    · obtain ⟨b', hb'⟩ := relabel_side_some B N z.1 hb
      rw [hcrS, relabel_key_eq, relabel_node]
      exact hRI.cross_of (hcz b' hb')
    · obtain ⟨e, he⟩ := hrz ((relabel_side_none B N z.1).mp hb)
      refine ⟨e, ?_⟩
      rw [hrdS, relabel_key_eq, relabel_node]
      exact hRI.read_of he
  · -- what the string reaches
    intro q hq
    rcases pushAll_reach_back hI.backward l hlb hext p hsI hq with h' | ⟨x, hx, hr⟩
    · exact .inl h'
    · rw [hl, ← stretchZ_snd] at hx
      obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
      refine .inr ⟨relabel B N z.1, ?_, ?_⟩
      · rw [← stretchZ_fst, List.map_map]; exact List.mem_map_of_mem hzm
      · rw [relabel_node, (hz z hzm).1]; exact hr
  · -- the string writes no letters
    intro q h₁ h₂ c' o
    rw [getD_of_ext' hextI h₂]
    exact pushAll_noLetterS r.program l q h₁ h₂ c' o
  · -- the nodes of the string are unused
    exact fun q h₁ h₂ hpos Bk => hno q h₁ (lt_of_lt_of_le h₂ hhiF) hpos Bk

end WrapI

end SymPlGH.Paper.Section14Record
