module

public import SymPlGH.Paper.Section14RecordMoveSizeClear
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts
public import SymPlGH.Paper.Section14RecordMoveWBClearEmptyStretch
public import SymPlGH.Paper.Section14RecordMoveM2InvProgram
public import SymPlGH.Paper.Section14RecordProgramOpsM2SizePos

/-!
# The numbers written by the pass of a deleted corner (proof of Lemma 14.23)

The pass of the deleted corner at `k` (`Record.passRec`) writes a chain of cups (`cupChain`) at letters of the new
reading of the face of `k` and of the old entry of `k`, plus the letters of the pieces of the moved stretch, so it grows
the record with nodes of free numbers at most `X` when these items times `2^L` are at most `X` (`passRec_grows`). Its
trees have their numbers at most the old bound, the key bound of the record and the nodes of its program
(`passRec_trees`), with at most three times the tokens (`passRec_treesCode`); it keeps the dart code, the exponent and
the number of faces, and the wires of its new form are those of an old one (`passRec_forms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The chain of cups -/

theorem cupChain_sizeOK {X A L : ℕ} (ws : WordProgram) (hws : ws.length ≤ L) :
    ∀ (ps : List ℕ) (a i n : ℕ), i + ps.length * 2 ^ L ≤ X → ∀ e ∈ cupChain ws ps a i n, e.SizeOK X A
  | [], _, _, _, _ => by simp [cupChain]
  | p :: ps, a, i, n, h => by
    intro e he
    simp only [cupChain, List.mem_cons] at he
    have hp := (word_length_le_pow ws p).trans (pow_le_pow_of_le' hws)
    rcases he with rfl | he
    · exact ⟨by simp only [ENode.FreeLe]; simp only [List.length_cons] at h; nlinarith, fun t w h => by simp at h⟩
    · refine cupChain_sizeOK ws hws ps n _ (n + 1) ?_ e he
      simp only [List.length_cons] at h
      nlinarith

/-! ## Trees -/

mutual
theorem RTree.payload_substCorner {P : ℕ} (cn : ℕ) {s : RTree} (hs : s.Payload P) :
    ∀ t : RTree, t.Payload P → (RTree.substCorner cn s t).Payload P
  | .equality cs, h => RForest.payload_substCorner cn hs cs h
  | .crossing _ _ _ c, h => ⟨h.1, h.2.1, RTree.payload_substCorner cn hs c h.2.2⟩
  | .readout _ _ _ _, h => h
  | .corner c, h => by
      simp only [RTree.substCorner]
      split
      · exact hs
      · exact h

theorem RForest.payload_substCorner {P : ℕ} (cn : ℕ) {s : RTree} (hs : s.Payload P) :
    ∀ cs : RForest, cs.Payload P → (RForest.substCorner cn s cs).Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_substCorner cn hs t h.1, RForest.payload_substCorner cn hs rest h.2⟩
end

mutual
theorem RTree.code_substCorner (cn : ℕ) {s : RTree} (hs : s.code.length ≤ 6) :
    ∀ t : RTree, (RTree.substCorner cn s t).code.length ≤ 3 * t.code.length
  | .equality cs => by
      have := RForest.code_substCorner cn hs cs
      simp only [RTree.substCorner, RTree.code, List.length_cons]
      have hl : (RForest.substCorner cn s cs).length = cs.length := RForest.length_substCorner cn s cs
      omega
  | .crossing _ _ _ c => by
      have := RTree.code_substCorner cn hs c
      simp only [RTree.substCorner, RTree.code, List.length_cons]; omega
  | .readout _ _ _ _ => by simp [RTree.substCorner, RTree.code]
  | .corner c => by
      simp only [RTree.substCorner]
      split
      · simp [RTree.code]; omega
      · simp [RTree.code]

theorem RForest.code_substCorner (cn : ℕ) {s : RTree} (hs : s.code.length ≤ 6) :
    ∀ cs : RForest, (RForest.substCorner cn s cs).code.length ≤ 3 * cs.code.length
  | .nil => by simp [RForest.substCorner, RForest.code]
  | .cons t rest => by
      have h₁ := RTree.code_substCorner cn hs t
      have h₂ := RForest.code_substCorner cn hs rest
      simp only [RForest.substCorner, RForest.code, List.length_append]; omega

theorem RForest.length_substCorner (cn : ℕ) (s : RTree) :
    ∀ cs : RForest, (RForest.substCorner cn s cs).length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.substCorner, RForest.length, RForest.length_substCorner cn s rest]
end

mutual
theorem RTree.payload_setNode {P : ℕ} (κ p' : ℕ) (hp : p' ≤ P) :
    ∀ t : RTree, t.Payload P → (t.setNode κ p').Payload P
  | .equality cs, h => RForest.payload_setNode κ p' hp cs h
  | .crossing key p _ c, h => by
      refine ⟨h.1, ?_, RTree.payload_setNode κ p' hp c h.2.2⟩
      split
      · exact hp
      · exact h.2.1
  | .readout _ _ _ _, h => h
  | .corner _, h => h

theorem RForest.payload_setNode {P : ℕ} (κ p' : ℕ) (hp : p' ≤ P) :
    ∀ cs : RForest, cs.Payload P → (cs.setNode κ p').Payload P
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.payload_setNode κ p' hp t h.1, RForest.payload_setNode κ p' hp rest h.2⟩
end

mutual
theorem RTree.code_setNode (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').code.length = t.code.length
  | .equality cs => by
      have := RForest.code_setNode κ p' cs
      have hl := RForest.length_setNode κ p' cs
      simp only [RTree.setNode, RTree.code, List.length_cons, this, hl]
  | .crossing _ _ _ c => by
      have := RTree.code_setNode κ p' c
      simp only [RTree.setNode, RTree.code, List.length_cons, this]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.code_setNode (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').code.length = cs.code.length
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.setNode, RForest.code, List.length_append, RTree.code_setNode κ p' t,
        RForest.code_setNode κ p' rest]

theorem RForest.length_setNode (κ p' : ℕ) : ∀ cs : RForest, (cs.setNode κ p').length = cs.length
  | .nil => rfl
  | .cons _ rest => by simp [RForest.setNode, RForest.length, RForest.length_setNode κ p' rest]
end

/-! ## The stretches moved -/

theorem sum_flatMap_eq {α : Type} (h : α → List RTree) (g : RTree → ℕ) :
    ∀ l : List α, ((l.flatMap h).map g).sum = (l.map fun x => ((h x).map g).sum).sum
  | [] => rfl
  | x :: l => by simp [List.flatMap_cons, sum_flatMap_eq h g l]

theorem sum_ite_key_le (c dst : ℕ) : ∀ ss : List (ℕ × List (Bool × RTree)), (ss.map Prod.fst).Nodup →
    (ss.map fun s => if s.1 = dst then c else 0).sum ≤ c
  | [], _ => by simp
  | s :: ss, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s.1 = dst
    · have : (ss.map fun s => if s.1 = dst then c else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        have : t.1 ≠ dst := fun e => hnd.1 ⟨t, ht, by rw [e, h]⟩
        simp [this]
      rw [if_pos h, this]; omega
    · rw [if_neg h, zero_add]; exact sum_ite_key_le c dst ss hnd.2

theorem sum_moveStretch_le (g : RTree → ℕ) (ss : List (ℕ × List (Bool × RTree))) (src dst : ℕ)
    (hnd : (ss.map Prod.fst).Nodup) :
    (((moveStretch ss src dst).flatMap fun s => s.2.map Prod.snd).map g).sum ≤
      3 * ((ss.flatMap fun s => s.2.map Prod.snd).map g).sum := by
  obtain ⟨X, hXd⟩ : ∃ X, X = (ss.lookup src).getD [] := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = ((X.map Prod.snd).map g).sum := ⟨_, rfl⟩
  set w : ℕ × List (Bool × RTree) → ℕ := fun s => ((s.2.map Prod.snd).map g).sum
  have hS : ((ss.flatMap fun s => s.2.map Prod.snd).map g).sum = (ss.map w).sum := sum_flatMap_eq _ g ss
  have hX : c ≤ (ss.map w).sum := by
    rcases h : ss.lookup src with _ | xs
    · simp [hcd, hXd, h]
    · have hm := mem_of_lookup_eq_some h
      have : w (src, xs) ≤ (ss.map w).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
      simpa [hcd, hXd, h, w] using this
  have hk := sum_ite_key_le c dst ss hnd
  unfold moveStretch
  rw [← hXd, List.flatMap_append, List.map_append, List.sum_append, sum_flatMap_eq _ g, sum_flatMap_eq _ g, hS,
    List.map_map]
  have h₁ : ((ss.map fun s => (s.1, if s.1 = src then [] else s.2 ++ if s.1 = dst then X else [])).map
      (fun x => ((x.2.map Prod.snd).map g).sum)).sum ≤ (ss.map w).sum +
        (ss.map fun s => if s.1 = dst then c else 0).sum := by
    rw [List.map_map, ← List.sum_map_add]
    refine List.sum_le_sum fun s _ => ?_
    simp only [Function.comp_apply, w]
    split_ifs <;> simp [hcd]
  have h₂ : ((if dst ∈ ss.map Prod.fst then [] else [(dst, X)]).map
      (fun x => ((x.2.map Prod.snd).map g).sum)).sum ≤ c := by
    split_ifs <;> simp [hcd]
  rw [List.map_map] at h₁
  omega

/-! ## The program of the pass -/

theorem writePiece_snd_le {P : ℕ} (s : WordProgram × ℕ) (x : ℕ × Bool) (h : s.2 ≤ P + s.1.length) :
    (writePiece s x).2 ≤ P + (writePiece s x).1.length ∧ s.1.length ≤ (writePiece s x).1.length := by
  unfold writePiece; split <;> simp <;> omega

theorem foldl_writePiece_snd_le {P : ℕ} : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ), s.2 ≤ P + s.1.length →
    (ps.foldl writePiece s).2 ≤ P + (ps.foldl writePiece s).1.length
  | [], _, h => h
  | x :: ps, s, h => foldl_writePiece_snd_le ps _ (writePiece_snd_le s x h).1

theorem writePieces_snd_le {P : ℕ} (ws : WordProgram) (ps : List (ℕ × Bool)) (hps : ∀ x ∈ ps, x.1 ≤ P) :
    (writePieces ws ps).2 ≤ P + (writePieces ws ps).1.length := by
  rcases ps with _ | ⟨x, ps⟩
  · simp only [writePieces, List.length_append, List.length_singleton]; omega
  · refine foldl_writePiece_snd_le ps _ ?_
    unfold firstPiece; split
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only; have := hps x (by simp); omega

/-! ## The pass -/

variable {r : Record} {k : ℕ}

theorem passWs_ext (r : Record) (k : ℕ) : ∃ m, r.passWs k = r.program ++ m := by
  obtain ⟨m₁, h₁⟩ := writePieces_grow r.program (intervalPieces (r.passFz k))
  unfold Record.passWs Record.passPc passCrossing
  split
  · exact ⟨m₁, h₁⟩
  · exact ⟨m₁ ++ _, by rw [Record.passWy, h₁, List.append_assoc]⟩
  · exact ⟨m₁ ++ _, by rw [Record.passWy, h₁, List.append_assoc]⟩

theorem passCupFace_mem_or (r : Record) (k : ℕ) :
    r.passCupFace k ∈ r.faces ∨ r.passCupFace k = ([], [], 0) := by
  unfold Record.passCupFace
  rcases h : r.faces.find? (fun f => decide (k ∈ f.1)) with _ | f
  · rw [h]; right; rfl
  · rw [h, Option.getD_some]; left; exact List.mem_of_find?_eq_some h

theorem getD_length_le_sum' {α : Type} (l : List (List α)) (k : ℕ) :
    (l.getD k []).length ≤ (l.map List.length).sum := by
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem flatMap_drop_reverse_length {α : Type} (E : ℕ → List α) (l : List ℕ) (n : ℕ) :
    ((l.drop n).reverse.flatMap E).length ≤ ((l.map E).flatten).length := by
  rw [List.length_flatMap, List.length_flatten, List.map_reverse, List.sum_reverse, List.map_map]
  have := (List.drop_sublist n l).map (fun i => (E i).length)
  simpa [Function.comp_def] using this.sum_le_sum (fun _ _ => Nat.zero_le _)

/-- **The letter of the cups of the pass** is at most the items of the new record and of the old one, times
`2^|ws|`. -/
theorem passPos_le (hne : r.passFz k ≠ []) :
    r.passPos k ≤ ((r.passRec k).items + r.items) * 2 ^ (r.passWs k).length := by
  unfold Record.passPos
  have h₁ := itemLetters_le (r.passWs k) (((r.passCupFace k).1.drop ((r.passCupFace k).1.idxOf k + 1)).reverse.flatMap
      (r.passE k (r.passCupFace k)))
  have h₂ := itemLetters_le (r.passWs k) ((faceItems (r.passCupFace k) k).take (r.passNR k))
  have hA : (((r.passCupFace k).1.drop ((r.passCupFace k).1.idxOf k + 1)).reverse.flatMap
      (r.passE k (r.passCupFace k))).length ≤ (r.passRec k).items := by
    refine (flatMap_drop_reverse_length _ _ _).trans ?_
    rcases passCupFace_mem_or r k with hm | he
    · have hmem : ((r.passCupFace k).1, (r.passCupFace k).1.map (r.passE k (r.passCupFace k)),
          if k ∈ (r.passCupFace k).1 then cupChainTop (r.passPn k) (r.passCupFace k).2.2 r.exprs.length
          else (r.passCupFace k).2.2) ∈ (r.passRec k).faces := by
        rw [passRec_faces hne]; exact List.mem_map.2 ⟨_, hm, rfl⟩
      exact items_le_of_mem hmem
    · rw [he]; simp
  have hB : ((faceItems (r.passCupFace k) k).take (r.passNR k)).length ≤ r.items := by
    refine (List.length_take_le' _ _).trans ?_
    rcases passCupFace_mem_or r k with hm | he
    · unfold faceItems
      exact (getD_length_le_sum' _ _).trans (by
        have := items_le_of_mem hm
        rw [List.length_flatten] at this; exact this)
    · rw [he]; simp [faceItems]
  calc _ ≤ _ := Nat.add_le_add h₁ h₂
    _ ≤ (r.passRec k).items * 2 ^ (r.passWs k).length + r.items * 2 ^ (r.passWs k).length :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = _ := by ring

/-- **The pass grows the record** when the items of the new and old records and the pieces of the moved stretch, times
`2^L`, are at most `X`, and the content of the face of `k` has its form. -/
theorem passRec_grows {X A L : ℕ} (r : Record) (k : ℕ)
    (hX : ((r.passRec k).items + r.items + (intervalPieces (r.passFz k)).length) * 2 ^ L ≤ X)
    (hF : ∃ g ∈ r.forms, g.node = (r.passCupFace k).2.2) :
    Grows L (ENode.SizeOK X A) r (r.passRec k) := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; exact Grows.refl L _ r
  obtain ⟨m, hm⟩ := passWs_ext r k
  refine ⟨⟨m, by rw [passRec_program hne, hm]⟩, ?_, _, by rw [passRec_exprs hne, List.append_assoc], fun hL e he => ?_⟩
  · rw [passRec_forms hne, List.length_append, List.length_singleton]
    obtain ⟨g, hg, hgn⟩ := hF
    have := (List.length_filter_lt_length_iff_exists
      (p := fun fm : BVForm => decide (fm.node ≠ (r.passCupFace k).2.2)) (l := r.forms)).2 ⟨g, hg, by simp [hgn]⟩
    omega
  · have hL' : (r.passWs k).length ≤ L := by rw [← passRec_program hne]; exact hL
    have hpos := passPos_le hne
    have hpos' : r.passPos k + (r.passPn k).length * 2 ^ L ≤ X := by
      have e : (r.passPn k).length = (intervalPieces (r.passFz k)).length := length_pieceNodes _ _
      have h2 := pow_le_pow_of_le' hL'
      have := Nat.mul_le_mul_left ((r.passRec k).items + r.items) h2
      rw [e]; nlinarith
    rcases List.mem_append.1 he with he | he
    · exact cupChain_sizeOK _ hL' _ _ _ _ hpos' e he
    · exact cupChain_sizeOK _ hL' _ _ _ _ hpos' e he

/-! ## The trees and the forms after the pass -/

theorem passNode_le {P : ℕ} (r : Record) (k : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P) :
    r.passNode k ≤ P + (r.passWs k).length := by
  have hps : ∀ x ∈ intervalPieces (r.passFz k), x.1 ≤ P := by
    intro x hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    refine pieces_payload f.2 ?_ x hx
    unfold Record.passFz Record.stretchOf at hf
    rcases h : r.stretches.lookup (r.graph.L k) with _ | ss
    · rw [h] at hf; simp at hf
    · rw [h, Option.getD_some] at hf
      exact hP _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem_of_lookup_eq_some h, List.mem_map_of_mem hf⟩))
  have hw := writePieces_snd_le r.program _ hps
  unfold Record.passNode Record.passWs Record.passPc passCrossing
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;>
    simp only [Record.passWy] at hw ⊢ <;> omega

/-- **The numbers of the trees after the pass.** -/
theorem passRec_trees {P : ℕ} (r : Record) (k : ℕ) (hP : ∀ t ∈ r.rtrees, t.Payload P)
    (hn : ∀ i, r.graph.cornerNames.getD i 0 ≤ P) :
    ∀ t ∈ (r.passRec k).rtrees, t.Payload (P + r.keyBound + (r.passRec k).program.length) := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; intro t ht; exact (hP t ht).mono (by omega)
  have hnode := passNode_le r k hP
  rw [passRec_program hne]
  have hpt : ∀ t, t.Payload P → (r.passTree k t).Payload (P + r.keyBound + (r.passWs k).length) := by
    intro t ht
    unfold Record.passTree
    split
    · next hf =>
      have hkey : r.passKey k = r.keyBound := by
        unfold Record.passFresh Record.passPc at hf
        unfold Record.passKey Record.passPc
        revert hf; unfold passCrossing; split <;> simp
      refine RTree.payload_substCorner _ ?_ t (ht.mono (by omega))
      refine ⟨by rw [hkey]; omega, by omega, ?_⟩
      show r.graph.cornerNames.getD k 0 ≤ _
      have := hn k; omega
    · exact RTree.payload_setNode _ _ (by omega) t (ht.mono (by omega))
  intro t ht
  unfold Record.rtrees at ht
  rw [passRec_vertexTrees hne, passRec_stretches hne] at ht
  rcases List.mem_append.1 ht with ht | ht
  · simp only [List.map_map, List.mem_map, Function.comp_apply] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    exact hpt v.2 (hP _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
  · obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨s₀, hs₀, hu₀⟩ := moveStretch_mem s hs u hu
    exact (hP _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨s₀, hs₀, List.mem_map_of_mem hu₀⟩))).mono (by omega)

/-- **The tokens of the trees after the pass** are at most three times as many. -/
theorem passRec_treesCode (r : Record) (k : ℕ) (hnd : (r.stretches.map Prod.fst).Nodup) :
    treesCode (r.passRec k).trees ≤ 3 * treesCode r.trees := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; omega
  have hcode : ∀ t, (r.passTree k t).code.length ≤ 3 * t.code.length := by
    intro t
    unfold Record.passTree
    split
    · exact RTree.code_substCorner _ (by simp [RTree.code]) t
    · rw [RTree.code_setNode]; omega
  set g : RTree → ℕ := fun t => t.code.length
  have T1 := Record.trees_sum (r.passRec k) g
  have T2 := Record.trees_sum r g
  rw [passRec_vertexTrees hne, passRec_stretches hne] at T1
  have hv : (((r.vertexTrees.map fun v => (v.1, r.passTree k v.2)).map Prod.snd).map g).sum ≤
      3 * ((r.vertexTrees.map Prod.snd).map g).sum := by
    simp only [List.map_map]
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun v _ => hcode v.2
  have hs := sum_moveStretch_le g r.stretches (r.graph.L k) (r.graph.R k) hnd
  have e₁ : treesCode (r.passRec k).trees = ((r.passRec k).trees.map g).sum := rfl
  have e₂ : treesCode r.trees = (r.trees.map g).sum := rfl
  omega

theorem passRec_faces_length (r : Record) (k : ℕ) : (r.passRec k).faces.length = r.faces.length := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]
  · rw [passRec_faces hne, List.length_map]

theorem passRec_formsWiresLe {Z : ℕ} (r : Record) (k : ℕ) (h : r.FormsWiresLe Z) :
    (r.passRec k).FormsWiresLe Z := by
  by_cases hne : r.passFz k = []
  · rw [passRec_of_eq r k hne]; exact h
  intro g hg
  rw [passRec_forms hne] at hg
  rcases List.mem_append.1 hg with hg | hg
  · exact h g (List.mem_filter.1 hg).1
  · simp only [List.mem_singleton] at hg
    subst hg
    have hw : (r.passForm k).WiresLe Z := by
      unfold Record.passForm
      rcases hf : r.forms.find? (fun fm => fm.node == (r.passCupFace k).2.2) with _ | g₀
      · simp only [hf, Option.getD_none]; exact wiresLe_none Z _ _
      · simp only [hf, Option.getD_some]; exact h g₀ (List.mem_of_find?_eq_some hf)
    exact ⟨hw.1, hw.2⟩

end SymPlGH.Paper.Section14Record
