module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccHub

/-!
# The occurrences of a node off the box and off the tree, chained as before (Lemma 14.40, (R3); Lemma 14.22)

For a tree put into a box, a node with no occurrence in the box and none in the nodes of the items of the tree has the
same occurrences before and after, and every step between them before goes into a chain after; so the chains of the
record before carry over (`Record.TreeBox.newNode_of_old`). A node with no occurrence in the contents of the old faces
and none in the nodes of the crossings and readout leaves of the new record has all its occurrences in the box
(`Record.TreeBox.blocks_in_box`). Together, the chains of the nodes from `n₀` on follow from either case for each node
(`Record.TreeBox.newNodes_of_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
  (hsdF : ∀ i, i < t.ritems.length →
    (Record.crossingInvs r').lookup (kf i) = some (!Record.sideDual r (tItem t i).key (tItem t i).sideCode))
  (hsdO : ∀ κ, κ ∉ t.keys → (∀ i, i < t.ritems.length → κ ≠ kf i) →
    (Record.crossingInvs r').lookup κ = (Record.crossingInvs r).lookup κ)
  (hnd : ∀ i, i < t.ritems.length → (tItem t i).node < r.program.length)
include H hsdF hsdO hnd

/-- **The chains of a node off the box and off the tree carry over** (see the head of the file). -/
theorem newNode_of_old (hr : PlusRunInvW Cat K r) (hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r)
    {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q) (hsh : ¬ Record.SharedLeaf K r' q)
    (hbox0 : ∀ B, ¬ Record.WBlockAt Cat K r' q (.content r.faces.length B))
    (hitem0 : ∀ i, i < t.ritems.length → ∀ b,
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program (tItem t i).node, b) = []) :
    ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B' := by
  -- every new block is an old one, off the keys of the tree
  have back : ∀ B, Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r q B ∧ tbFwdB t kf B = B := by
    intro B hB
    cases B with
    | content f X =>
      by_cases hf : f < r.faces.length
      · exact ⟨(H.block_old_iff hf X).mp hB, rfl⟩
      · have hfe : f = r.faces.length := by have := hB.1; rw [H.flen] at this; omega
        subst hfe; exact absurd hB (hbox0 X)
    | side κ c off rev =>
      by_cases hfr : ∃ i, i < t.ritems.length ∧ kf i = κ
      · obtain ⟨i, hi, rfl⟩ := hfr
        obtain ⟨-, ho⟩ := H.fresh_block hi hB
        rw [hitem0 i hi] at ho; simp at ho
      · obtain ⟨hκ, hb⟩ := H.side_new_block hsdF hsdO hnd hfr hB
        exact ⟨hb, by simp [tbFwdB, hκ]⟩
  -- a side of an old block at a key of the tree cannot carry the node
  have noT : ∀ κ c off rev, κ ∈ t.keys → ¬ Record.WBlockAt Cat K r q (.side κ c off rev) := by
    intro κ c off rev hκ hb
    obtain ⟨hi, hik, hic⟩ := H.item_of_side hκ hb
    obtain ⟨-, p', hp', ho⟩ := hb
    have hpn : p' = (tItem t (tIdx t κ c)).node := H.tkey_node hi (fun _ => by rw [hik]; exact hp')
    rw [hpn, hitem0 _ hi] at ho; simp at ho
  have step : ∀ B B', Record.WBlockAt Cat K r q B → Record.WBlockAt Cat K r q B' → Record.WStep Cat K r q B B' →
      Record.WChainLinked Cat K r' q (tbFwdB t kf B) (tbFwdB t kf B') := by
    intro B B' hb hb' hs
    cases B with
    | content f X =>
      have hf : f < r.faces.length := hb.1
      have hbn := (H.block_old_iff hf X).mpr hb
      cases B' with
      | content f' X' =>
        obtain ⟨rfl, hcs⟩ := hs
        refine Relation.EqvGen.rel _ _ ⟨hbn, (H.block_old_iff hf X').mpr hb', rfl, ?_⟩
        rw [H.prog, H.nodeTagged_eq, H.content f hf]; exact hcs
      | side κ c off rev =>
        have hκ : κ ∉ t.keys := fun hκ => noT κ c off rev hκ hb'
        have hJ : ∀ p < Record.itemLen Cat r' q, Record.WJoin Cat K r'
            (Record.wLetter Cat r' q (tbFwdB t kf (.content f X)) p)
            (Record.wLetter Cat r' q (tbFwdB t kf (.side κ c off rev)) p) := by
          intro p hp
          rw [H.tbItemLen_eq] at hp
          rw [H.wLetter_fwd, H.wLetter_fwd]
          exact H.joinFwd_cs (hs p hp)
        simp only [tbFwdB, if_neg hκ] at hJ ⊢
        exact Relation.EqvGen.rel _ _ ⟨hbn, H.side_old_block hsdF hsdO hnd hκ hb', hJ⟩
    | side κ c off rev =>
      cases B' with
      | content f' X' => exact absurd hs id
      | side κ' c' off' rev' =>
        have hκκ : κ = κ' := (hs 0 hn).1
        subst hκκ
        have hκ : κ ∉ t.keys := fun hκ => noT κ c off rev hκ hb
        simp only [tbFwdB, if_neg hκ]
        refine Relation.EqvGen.rel _ _ ⟨H.side_old_block hsdF hsdO hnd hκ hb,
          H.side_old_block hsdF hsdO hnd hκ hb', fun p hp => ?_⟩
        rw [H.tbItemLen_eq] at hp
        rw [H.wLetter_eq, H.wLetter_eq]
        exact H.joinFwd_ss hκ (hs p hp)
  intro B₁ B₂ h₁ h₂
  obtain ⟨hb₁, hf₁⟩ := back B₁ h₁
  obtain ⟨hb₂, -⟩ := back B₂ h₂
  have hsh' : ¬ Record.SharedLeaf K r q := by rw [← H.tbShared_iff hnodes q]; exact hsh
  have hch := hr.chains q hq hsh' ⟨0, _, wOcc_of_wBlockAt' Cat K hq hb₁ hn⟩ _ _ hb₁ hb₂
  refine wChainLinked_of_maps Cat K id (tbFwdB t kf) step (fun B hB => ?_) h₁ h₂ hch
  show Record.WChainLinked Cat K r' q B (tbFwdB t kf B)
  rw [(back B hB).2]
  exact Relation.EqvGen.refl _

omit hsdF hsdO hnd in
/-- **A node off the old contents and off the items has all its occurrences in the box.** -/
theorem blocks_in_box {q : ℕ}
    (hold : ∀ f, f < r.faces.length → ∀ B,
      ¬ OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q) B)
    (hitems : ∀ κ p', ((κ, p') ∈ Record.crossingItems r' ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r') → ∀ b,
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program p', b) = []) :
    ∀ B, Record.WBlockAt Cat K r' q B → ∃ B₀, B = .content r.faces.length B₀ := by
  intro B hB
  cases B with
  | content f X =>
    obtain ⟨hf, ho⟩ := hB
    rw [H.flen] at hf
    by_cases hf' : f < r.faces.length
    · exfalso
      rw [H.prog, H.nodeTagged_eq, H.content f hf'] at ho
      exact hold f hf' X ho
    · exact ⟨X, by congr 1; omega⟩
  | side κ c off rev =>
    exfalso
    obtain ⟨-, p', hp', ho⟩ := hB
    rw [H.prog, hitems κ p' hp'] at ho
    simp at ho

omit hsdF hsdO hnd in
/-- **The chains of the nodes from `n₀` on, each in the box only or off the box and the tree.** -/
theorem newNodes_of_cases {n₀ : ℕ} (hcase : ∀ q, n₀ ≤ q → q < r'.program.length →
      ((∀ B, Record.WBlockAt Cat K r' q B → ∃ B₀, B = .content r.faces.length B₀) ∧
        ∀ B B', OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B →
          OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B' →
          ChainX Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B B') ∨
      (∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B')) :
    ∀ q, n₀ ≤ q → q < r'.program.length → ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' →
      Record.WChainLinked Cat K r' q B B' := by
  intro q hq hq'
  rcases hcase q hq hq' with ⟨hb, hch⟩ | h
  · exact H.newNode_of_box hb hch
  · exact h

end Record.TreeBox

end SymPlGH.Paper.Section14Record
