module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSplit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexContentChain

/-!
# The tokens of a face after the clearing, with their atoms (Theorem 14.10, Lemma 14.23)

The contour of the cleared tree with the atoms of its tokens (`Record.hubTok`) has gaps and corners spelling
themselves (`RTree.ptoks_shape`). Cut at its corners (`Record.hubSecTok`), a white corner seen from `x` is read by the
darts of a face whose sector it is; with the stretch items and the old items of the other darts, each spelling itself
as an old atom, this gives the tokens of the face (`Record.faceTok`). They spell the atoms of the face
(`faceTok_atoms`) and their items are its reading (`faceTok_items`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A token that spells itself**: a gap its gap, a corner its corner. -/
def TokShape (tk : CTok × List PAtom) : Prop :=
  (∀ g, tk.1 = .gap g → tk.2 = [.gapM g]) ∧ (∀ c, tk.1 = .corner c → tk.2 = [.corner c])

mutual
theorem RTree.ptoks_shape : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    ∀ tk ∈ t.ptoks S L R acc s, TokShape tk
  | _, _, _, none, .equality .nil, _, tk, h => by simp [RTree.ptoks] at h
  | _, _, _, some P, .equality .nil, _, tk, h => by
    simp [RTree.ptoks] at h; rcases h with rfl | rfl <;> exact ⟨by simp, by simp⟩
  | S, L, R, acc, .equality (.cons t rest), s, tk, h => by
    rw [RTree.ptoks] at h; exact RForest.ptoks_shape S L R acc (.cons t rest) s tk h
  | S, L, R, acc, .crossing key p inv c, s, tk, h => by
    rw [RTree.ptoks] at h; exact RTree.ptoks_shape _ _ _ _ c _ tk h
  | _, _, _, none, .readout _ _ _ _, _, tk, h => by
    simp [RTree.ptoks] at h; subst h; exact ⟨by simp, by simp⟩
  | _, _, _, some _, .readout _ _ _ _, _, tk, h => by
    simp [RTree.ptoks] at h; subst h; exact ⟨by simp, by simp⟩
  | _, _, _, none, .corner _, _, tk, h => by
    simp [RTree.ptoks] at h; subst h; exact ⟨by simp, by simp⟩
  | _, _, _, some _, .corner _, _, tk, h => by
    simp [RTree.ptoks] at h; rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

theorem RForest.ptoks_shape : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    ∀ tk ∈ cs.ptoks S L R acc s, TokShape tk
  | _, _, _, _, .nil, _, tk, h => by simp [RForest.ptoks] at h
  | S, L, R, acc, .cons t .nil, s, tk, h => by
    rw [RForest.ptoks] at h; exact RTree.ptoks_shape S L R acc t s tk h
  | S, L, R, acc, .cons t (.cons t' rest), s, tk, h => by
    rw [RForest.ptoks] at h
    rcases List.mem_append.mp h with h | h
    · exact RTree.ptoks_shape _ _ _ _ t _ tk h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp, by simp⟩
      · exact RForest.ptoks_shape _ _ _ _ _ _ tk h
end

/-- **The sectors of the cleared tree, with the atoms of their tokens.** -/
def Record.hubSecTok (r : Record) (x : ℕ) : List (List (CTok × List PAtom)) :=
  splitBy (fun tk => tk.1.isCornerB) (r.hubTok x)

/-- **The tokens of a slot after the clearing**: its stretch items, each its old atom, then the tokens of the sector
`j` of the cleared tree when its sector is the white corner `j` seen from `x` (among `n`); its old items otherwise. -/
def Record.slotTok (r : Record) (x n : ℕ) (q : (ℕ × ℕ) × List RItem) : List (CTok × List PAtom) :=
  match r.graph.sectorOf x n (r.graph.R q.1.2) with
  | some j => (q.2.take (r.slotK q)).map (fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])) ++
      (r.hubSecTok x).getD j []
  | none => q.2.map fun it => (CTok.item it, [PAtom.old it (invR r.rtrees it.key)])

/-- **The tokens of a face after the clearing**: those of its slots, against the order of its darts. -/
def Record.faceTok (r : Record) (x n : ℕ) (f : List ℕ × List (List RItem) × ℕ) : List (CTok × List PAtom) :=
  (faceSlots f).reverse.flatMap (r.slotTok x n)

theorem flatMap_single {α β : Type} (g : α → β) : ∀ L : List α, L.flatMap (fun a => [g a]) = L.map g
  | [] => rfl
  | a :: L => by simp [flatMap_single g L]

theorem splitBy_sub {α : Type} (p : α → Bool) (L : List α) (j : ℕ) : ∀ a ∈ (splitBy p L).getD j [], a ∈ L := by
  intro a ha
  by_cases hj : j < (splitBy p L).length
  · obtain ⟨b, c, h₁, -, -, -, -⟩ := splitBy_piece p L j hj
    rw [h₁]; exact List.mem_append_left _ (List.mem_append_right _ ha)
  · rw [List.getD_eq_default _ _ (by omega)] at ha; simp at ha

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **The letters read at a token**: at an item, its key, its side code and each letter of its atoms. -/
def tokSlots (ws : WordProgram) (tk : CTok × List PAtom) : List (ℕ × ℕ × ℕ) :=
  match tk.1 with
  | .item it => (List.range (patomsFlen Cat ws tk.2)).map fun k => (it.key, it.sideCode, k)
  | _ => []

theorem flatW_itemWordS_length (ws : WordProgram) (it : RItem) (inv : Bool) :
    (Cat.flatW (itemWordS ws it inv)).length = (Cat.flatW (ws.word it.node)).length := by
  unfold itemWordS crossWord
  split <;> (try split) <;> simp [length_flatW_dualWord]

/-- **The clearing gives each face its new entries.** -/
theorem clearFaces_entries (r : Record) (ws : WordProgram) (x : ℕ) (secs : List (List CTok)) :
    ∀ (fs : List (List ℕ × List (List RItem) × ℕ)) (s : List ENode × List BVForm) (k : ℕ) (hk : k < fs.length),
      ((clearFaces r ws x secs fs s).1.getD k ([], [], 0)).1 = fs[k].1 ∧
        ((clearFaces r ws x secs fs s).1.getD k ([], [], 0)).2.1 = clearEntries r x secs fs[k]
  | [], _, k, hk => absurd hk (by simp)
  | f :: fs, s, k, hk => by
    rcases k with _ | k
    · exact ⟨rfl, rfl⟩
    · exact clearFaces_entries r ws x secs fs _ k (by simpa using hk)

theorem secItems_flatMap (g : RItem → List (ℕ × ℕ × ℕ)) : ∀ T : List (CTok × List PAtom),
    (secItems (T.map Prod.fst)).flatMap g =
      T.flatMap fun tk => match tk.1 with
        | .item it => g it
        | _ => []
  | [] => rfl
  | ⟨t, C⟩ :: T => by
    have ih := secItems_flatMap g T
    unfold secItems at ih ⊢
    cases t <;> simp only [List.map_cons, List.filterMap_cons, List.flatMap_cons, ih] <;> rfl

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **A token of the cleared tree**: a gap spelling its gap, a corner its corner, or an item spelling its string
forwards with letter atoms, at least one. -/
theorem hubTok_shape {tk : CTok × List PAtom} (htk : tk ∈ r.hubTok x) :
    (∃ g, tk = (CTok.gap g, [PAtom.gapM g])) ∨ (∃ c, tk = (CTok.corner c, [PAtom.corner c])) ∨
      ∃ it, tk.1 = CTok.item it ∧ tk.2 ≠ [] ∧ (∀ a ∈ tk.2, a.erase.IsLetter) ∧
        patomsWord ws tk.2 = itemWordS ws it false := by
  have hsh : TokShape tk := RTree.ptoks_shape _ _ _ _ _ _ tk htk
  obtain ⟨t, C⟩ := tk
  cases t with
  | gap g => exact Or.inl ⟨g, by rw [show C = [PAtom.gapM g] from hsh.1 g rfl]⟩
  | corner c => exact Or.inr (Or.inl ⟨c, by rw [show C = [PAtom.corner c] from hsh.2 c rfl]⟩)
  | item it =>
    obtain ⟨hw, hl⟩ := hubTok_words hs hS hd _ htk it rfl
    refine Or.inr (Or.inr ⟨it, rfl, ?_, hl, hw⟩)
    rintro rfl
    have hmem : CTok.item it ∈ chainToks ch gp := by
      rw [← hubTok_fst hs hS hd]; exact List.mem_map_of_mem htk
    obtain ⟨c, hc, hic⟩ := chainToks_items ch gp hmem
    obtain ⟨inv, hio⟩ := RTree.cvMem_ritems hic
    obtain ⟨-, -, hcb⟩ := chains_ext hs hS hd
    have hlt := RTree.oatoms_node_lt c (hcb c hc).1 hio
    have hne := (clear_progOK hs hS hd it.node hlt).2
    have hlen := congrArg List.length hw
    simp only [patomsWord, atomsWord, List.map_nil, List.flatMap_nil, List.length_nil, length_itemWordS] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)

theorem hubTok_split_atoms :
    (r.hubSecTok x).map (List.flatMap Prod.snd) = splitAP ((r.hubTok x).flatMap Prod.snd) := by
  unfold Record.hubSecTok
  rw [splitAP_eq_splitBy]
  refine splitBy_flatMap _ _ _ _ (fun tk htk hc => ?_) (fun tk htk hc => ?_)
  · rcases hubTok_shape hs hS hd htk with ⟨g, rfl⟩ | ⟨c, rfl⟩ | ⟨it, h₁, -, -, -⟩
    · simp [CTok.isCornerB] at hc
    · exact ⟨_, rfl, rfl⟩
    · rw [h₁] at hc; simp [CTok.isCornerB] at hc
  · intro b hb
    rcases hubTok_shape hs hS hd htk with ⟨g, rfl⟩ | ⟨c, rfl⟩ | ⟨it, h₁, -, h₃, -⟩
    · simp at hb; subst hb; rfl
    · simp [CTok.isCornerB] at hc
    · have := h₃ b hb
      cases b <;> simp_all [PAtom.erase, CAtom.IsLetter, PAtom.isCornerB]

theorem hubTok_split_toks :
    (r.hubSecTok x).map (List.map Prod.fst) = splitCorners (chainToks ch gp) := by
  unfold Record.hubSecTok
  rw [splitBy_map _ CTok.isCornerB Prod.fst (fun _ => rfl), hubTok_fst hs hS hd, splitCorners_eq_splitBy]

/-- **The tokens of a face spell its atoms with stacks.** -/
theorem faceTok_atoms (f : List ℕ × List (List RItem) × ℕ) :
    (r.faceTok x (splitCorners (chainToks ch gp)).length f).flatMap Prod.snd =
      r.faceAtomsP x (splitCorners (chainToks ch gp)) (splitAP ((r.hubTok x).flatMap Prod.snd)) f := by
  unfold Record.faceTok Record.faceAtomsP
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun q _ => ?_
  unfold Record.slotTok Record.slotAtomsP
  cases r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none =>
    dsimp only
    generalize q.2 = L
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  | some j =>
    dsimp only
    rw [List.flatMap_append, ← hubTok_split_atoms hs hS hd, getD_map_nil _ _ _ rfl]
    congr 1
    generalize List.take (r.slotK q) q.2 = L
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]

/-- **The items of the tokens of a face are its new reading.** -/
theorem faceTok_items (f : List ℕ × List (List RItem) × ℕ) (c : ℕ) :
    secItems ((r.faceTok x (splitCorners (chainToks ch gp)).length f).map Prod.fst) =
      Record.faceReading (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f, c) := by
  have hread : Record.faceReading (f.1, clearEntries r x (splitCorners (chainToks ch gp)) f, c) =
      (faceSlots f).reverse.flatMap fun q => clearEntry r x (splitCorners (chainToks ch gp)) q.1.1 q.1.2 q.2 := by
    simp [Record.faceReading, clearEntries, List.flatMap_def, List.map_reverse]
  rw [hread]
  unfold Record.faceTok secItems
  rw [List.map_flatMap, List.filterMap_flatMap]
  refine List.flatMap_congr fun q _ => ?_
  unfold Record.slotTok clearEntry
  cases r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none => simp [List.filterMap_map, Function.comp_def]
  | some j =>
    dsimp only
    rw [List.map_append, List.filterMap_append, ← hubTok_split_toks hs hS hd, getD_map_nil _ _ _ rfl]
    congr 1
    simp only [Record.slotK]
    generalize List.take (r.stretchItems (r.graph.R q.1.1)).length q.2 = L
    induction L with
    | nil => rfl
    | cons a L ih => simp

/-- **A token of a face is a token of the cleared tree, or an item outside the sectors of the vertex** spelling its
old atom. -/
theorem faceTok_mem {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {tk : CTok × List PAtom} (htk : tk ∈ r.faceTok x (splitCorners (chainToks ch gp)).length f) :
    tk ∈ r.hubTok x ∨ ∃ it ∈ r.restItems x, tk = (CTok.item it, [PAtom.old it (invR r.rtrees it.key)]) := by
  obtain ⟨m, hm, hx⟩ := hs.x_at
  obtain ⟨hl₁, -⟩ := hub_secs_length hs hS hd hm hx
  unfold Record.faceTok at htk
  obtain ⟨q, hq, htq⟩ := List.mem_flatMap.mp htk
  have hq' := List.mem_reverse.mp hq
  have hrest : ∀ it ∈ r.restPart x q, it ∈ r.restItems x := fun it hit =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨q, hq', hit⟩⟩
  unfold Record.slotTok at htq
  cases hsx : r.graph.sectorOf x (splitCorners (chainToks ch gp)).length (r.graph.R q.1.2) with
  | none =>
    rw [hsx] at htq
    have hρ : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) = none := by
      cases h : r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R q.1.2) with
      | none => rfl
      | some j₀ =>
        have := sectorOf_back hs.orbit hm hx h
        rw [← hl₁, hsx] at this; simp at this
    have hr : r.restPart x q = q.2 := by unfold Record.restPart; rw [hρ]
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp htq
    exact Or.inr ⟨it, hrest it (hr ▸ hit), rfl⟩
  | some j =>
    rw [hsx] at htq
    rcases List.mem_append.mp htq with htq | htq
    · have hρ := sectorOf_shift hs.orbit hs.orbit_inj hx (by rw [← hl₁]; exact hsx)
      have hr : r.restPart x q = q.2.take (r.slotK q) := by unfold Record.restPart; rw [hρ]
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp htq
      exact Or.inr ⟨it, hrest it (hr ▸ hit), rfl⟩
    · exact Or.inl (splitBy_sub _ _ _ tk htq)

/-- **The letters of the reading of a face after the clearing are read at its tokens.** -/
theorem faceTok_slots {f : ℕ} (hf : f < r.faces.length) :
    Record.readingSlots Cat (r.clearVertex x) f =
      (r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f]).flatMap (tokSlots Cat ws) := by
  obtain ⟨-, hprog, -, hfaces⟩ := clearVertex_extends hS hd
  obtain ⟨hlen, -, -⟩ := clearFaces_placed r ws x (splitCorners (chainToks ch gp)) r.faces r.exprs r.forms
  obtain ⟨-, hent⟩ := clearFaces_entries r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms) f hf
  have hread : Record.faceReading ((r.clearVertex x).faces.getD f ([], [], 0)) =
      Record.faceReading (r.faces[f].1, clearEntries r x (splitCorners (chainToks ch gp)) r.faces[f], 0) := by
    unfold Record.faceReading; rw [hfaces, hent]
  unfold Record.readingSlots
  rw [hread, ← faceTok_items hs hS hd r.faces[f] 0, secItems_flatMap]
  refine List.flatMap_congr fun tk htk => ?_
  obtain ⟨t, C⟩ := tk
  cases t with
  | gap g => rfl
  | corner c => rfl
  | item it =>
    simp only [tokSlots]
    congr 2
    unfold Record.itemLen patomsFlen
    rw [hprog]
    rcases faceTok_mem hs hS hd (List.getElem_mem hf) htk with hh | ⟨it', -, e⟩
    · rcases hubTok_shape hs hS hd hh with ⟨g, e⟩ | ⟨c, e⟩ | ⟨it'', e₁, -, -, e₂⟩
      · simp at e
      · simp at e
      · simp only at e₁; cases e₁
        simp only at e₂
        rw [e₂, flatW_itemWordS_length]
    · simp only [Prod.mk.injEq, CTok.item.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [patomsWord, atomsWord, PAtom.erase, CAtom.word, flatW_itemWordS_length]

end Hub

end SymPlGH.Paper.Section14Record
