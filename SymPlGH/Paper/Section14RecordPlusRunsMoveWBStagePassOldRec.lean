module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassMerge

/-!
# The pass of a deleted corner below a crossing, from a pass by a new crossing (Theorem 14.10, `Clearing`;
Lemma 14.23)

Let a crossing `κ` (by the node `p`) lie directly above the corner leaf of `k`, and let a record `B` with the
program, the expressions and the forms of the pass at `k` read the pass by a new crossing with the key `K' =
r.keyBound` on a node `P₂` (`Record.passFreshE`), carry the crossings of `r` and the crossing `K'` by `P₂` (with the
passage of `κ`), and the readout leaves of `r`. When the node `n` of the pass is the concatenation of `p` and `P₂`
in the order of the passage and occurs nowhere in `B`, the record `Record.passOldMerged` with the crossings `κ` and
`K'` merged into the key `K' + 1` by `n` is a merging of `Record.MergeItems` (`passOld_mergeItems`), and it is the
record after the pass with the key `K' + 1` renamed `κ` (`passOld_keySwap`). So the pass keeps the invariant of the
expansion and the cover of the faces when `B` does (`plusInvCover_passRec_of_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.passReadouts_keys : ∀ t : RTree, t.readoutsKND.map Prod.fst = t.readoutKeys
  | .equality cs => RForest.passReadouts_keys cs
  | .crossing _ _ _ c => RTree.passReadouts_keys c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.passReadouts_keys : ∀ cs : RForest, cs.readoutsKND.map Prod.fst = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.readoutsKND, RForest.readoutKeys, RTree.passReadouts_keys t, RForest.passReadouts_keys rest]
end

theorem crossingItems_crossT (r : Record) :
    Record.crossingItems r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
  unfold Record.crossingItems; rw [List.map_flatMap]; simp only [RTree.crossT_kn]

theorem crossingInvs_crossT (r : Record) :
    Record.crossingInvs r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
  unfold Record.crossingInvs; rw [List.map_flatMap]; simp only [RTree.crossT_ki]

theorem getD_faces_map {L : List (List ℕ × List (List RItem) × ℕ)}
    (F : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) (f : ℕ) (hf : f < L.length) :
    (L.map F).getD f ([], [], 0) = F (L.getD f ([], [], 0)) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hf), List.getElem_map, List.getD_eq_getElem _ _ hf]

/-- The crossings after merging `κ` and `K'` into the key `Kq` by the node `n`. -/
def Record.passOldState (B : Record) (Kq κ K' n : ℕ) (v : Bool) : NState :=
  ⟨(Kq, n, v) :: (B.trees.flatMap RTree.crossT).filter (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ K')),
    Record.readoutItems B, [], B.program, 0⟩

/-- **The record with the crossings `κ` and `K'` merged into the key `Kq` by the node `n`.** -/
def Record.passOldMerged (B : Record) (Kq κ K' n : ℕ) (v : Bool) : Record :=
  B.withState (B.passOldState Kq κ K' n v) (stepFaces (NormStep.merge Kq κ K' 0 0 n) B.faces)

section Rec

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- **The pass below a crossing keeps the invariant of the expansion and the cover of the faces**, from a record
that reads the pass by a new crossing. -/
theorem plusInvCover_passRec_of_fresh (hF : Cat.FlatCat) (hS : StageInv K letters r) (hs : PassSpot r k) {κ p : ℕ}
    {inv : Bool} (hfd : r.passFound k = some (κ, p, inv)) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (B : Record) (P₂ : ℕ) (hB : PlusInv Cat K B ∧ FaceCover Cat K B)
    (hprog : B.program = (r.passRec k).program) (hexpr : B.exprs = (r.passRec k).exprs)
    (hforms : B.forms = (r.passRec k).forms)
    (hfaces : B.faces = r.faces.map fun f => (f.1, f.1.map (r.passFreshE k P₂ f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2))
    (hcross : ∀ c, c ∈ B.trees.flatMap RTree.crossT ↔ c ∈ r.trees.flatMap RTree.crossT ∨ c = (r.keyBound, P₂, inv))
    (hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup)
    (hreads : ∀ x, x ∈ Record.readoutItems B ↔ x ∈ Record.readoutItems r)
    (hnode : B.program.getD (r.passNode k) .empty = if inv then .cat p P₂ else .cat P₂ p)
    (hP₂ : P₂ < r.passNode k) (hpn : p < r.passNode k) (hnl : r.passNode k < B.program.length)
    (hBack : Backward B.program)
    (habs : (∀ q x, ¬ Record.WOcc Cat K B (r.passNode k) q x) ∧ ∀ X, ¬ Record.WBlockAt Cat K B (r.passNode k) X) :
    (PlusInv Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k)) ∧
      ∀ q, Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K B q := by
  set K' := r.keyBound with hK'
  set n := r.passNode k with hn
  set C := B.passOldMerged (K' + 1) κ K' n inv with hC
  obtain ⟨-, -, -, -, -, -, -, hfr, hkey, -⟩ := passWs_facts hS hs
  have hκ : r.passKey k = κ := hkey κ p inv hfd
  have hfresh : r.passFresh k = false := by rw [hfr, hfd]; rfl
  -- the crossings of `r`
  set rX := r.trees.flatMap RTree.crossT with hrX
  have hkeys : (r.trees.flatMap RTree.crossingKeys).Nodup :=
    (List.nodup_append.mp ((flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup)).1
  have rXnd : (rX.map Prod.fst).Nodup := by
    rw [hrX, List.map_flatMap]; simp only [RTree.passCrossT_keys]; exact hkeys
  have rXk : ∀ c ∈ rX, c.1 < K' := by
    intro c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hct
    exact lt_keyBound_of_tree r ht (RTree.crossingKeys_sub_keys t _ h1)
  have hκm : (κ, p, inv) ∈ rX := by
    obtain ⟨v, hv, hcc, -, -⟩ := passFound_spec hS hfd
    exact List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv),
      RTree.cornerCrossing_mem_crossT _ _ hcc⟩
  have hκK : κ < K' := rXk _ hκm
  have rdk : ∀ x ∈ Record.readoutItems r, x.1 < K' ∧ x.1 ≠ κ := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.passReadouts_keys]; exact List.mem_map_of_mem hxt
    have h2 : x.1 ∈ r.trees.flatMap RTree.readoutKeys := List.mem_flatMap.mpr ⟨t, ht, h1⟩
    refine ⟨lt_keyBound_of_mem r ?_, fun e => ?_⟩
    · simp only [Record.usedKeys, List.mem_append]
      exact Or.inl ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr (List.mem_append_right _ h2))
    · have hnd := (flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup
      exact (List.nodup_append.mp hnd).2.2 _ (kappa_crossKey hS hs hfd) _ h2 e.symm
  -- the crossings of `B`
  have hBκ : (κ, p, inv) ∈ B.trees.flatMap RTree.crossT := (hcross _).mpr (.inl hκm)
  have hBK : (K', P₂, inv) ∈ B.trees.flatMap RTree.crossT := (hcross _).mpr (.inr rfl)
  have lookκ : (Record.crossingInvs B).lookup κ = some inv := by rw [crossingInvs_crossT]; exact lookup_of_mem_cross hkB hBκ
  have lookK : (Record.crossingInvs B).lookup K' = some inv := by rw [crossingInvs_crossT]; exact lookup_of_mem_cross hkB hBK
  have hσC : (B.passOldState (K' + 1) κ K' n inv).cross = (K' + 1, n, inv) ::
      (B.trees.flatMap RTree.crossT).filter (fun c => decide (c.1 ≠ κ) && decide (c.1 ≠ K')) := rfl
  have hcrC : Record.crossingItems C = (B.passOldState (K' + 1) κ K' n inv).cross.map fun c => (c.1, c.2.1) :=
    Record.withState_cross _ _ _
  have hciC : Record.crossingInvs C = (B.passOldState (K' + 1) κ K' n inv).cross.map fun c => (c.1, c.2.2) :=
    Record.withState_invs _ _ _
  have hrdC : Record.readoutItems C = Record.readoutItems B := Record.withState_reads _ _ _
  have lookC : (Record.crossingInvs C).lookup (K' + 1) = some inv := by rw [hciC, hσC]; simp [List.lookup]
  have hO := mergeOcc_same (Cat := Cat) (r := B) (r' := C) (key := K' + 1) (k₁ := κ) (k₂ := K') hF hBack inv
    ⟨hpn, hP₂, hnl⟩ (by rw [hnode]) lookκ lookK lookC
  have hBf : ∀ x ∈ B.trees.flatMap RTree.crossT, x.1 ≠ K' + 1 := by
    intro x hx e
    rcases (hcross x).mp hx with h | rfl
    · have := rXk x h; omega
    · simp at e
  -- the merge
  have hfacesB : ∀ g ∈ B.faces, ∃ f ∈ r.faces, g = (f.1, f.1.map (r.passFreshE k P₂ f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2) := by
    intro g hg; rw [hfaces] at hg; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg; exact ⟨f, hf, rfl⟩
  have hitemsB : ∀ it ∈ B.allItems, it.key < K' ∨ (it.key = K' ∧ it.side.isSome = true ∧ it.node = P₂) := by
    intro it hit
    obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
    obtain ⟨f, hf, rfl⟩ := hfacesB g hg
    obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
    exact passFreshE_keys hS hs hkW P₂ hf hi it hit
  have hMI : Record.MergeItems Cat K B C (K' + 1) κ K' 0 0 p P₂ n n :=
    { program := rfl
      exprs := rfl
      forms := rfl
      faces := rfl
      segs := by
        intro g hg its hits
        obtain ⟨f, hf, rfl⟩ := hfacesB g hg
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
        exact passFreshE_segs hS hs hfd hkW P₂ hf hi
      ne₁ := by omega
      ne₂ := by omega
      ne₁₂ := by omega
      itemFresh := fun it hit => by rcases hitemsB it hit with h | h <;> omega
      crossFresh := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨c, hcm, e⟩ := List.mem_map.mp hq
        exact hBf c hcm (congrArg Prod.fst e)
      readFresh := fun κ' q d h => by
        obtain ⟨h1, h2⟩ := rdk _ ((hreads _).mp h)
        simp only at h1 h2
        exact ⟨by omega, h2, by omega⟩
      cross₁ := by rw [crossingItems_crossT]; exact List.mem_map.mpr ⟨_, hBκ, rfl⟩
      cross₂ := by rw [crossingItems_crossT]; exact List.mem_map.mpr ⟨_, hBK, rfl⟩
      uniq₁ := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨⟨a, q', v⟩, hcm, e⟩ := List.mem_map.mp hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hkB hcm hBκ rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      uniq₂ := fun q hq => by
        rw [crossingItems_crossT] at hq
        obtain ⟨⟨a, q', v⟩, hcm, e⟩ := List.mem_map.mp hq
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have := List.inj_on_of_nodup_map hkB hcm hBK rfl
        simp only [Prod.mk.injEq] at this
        exact this.2.1
      crossings := fun x => by
        rw [hcrC, crossingItems_crossT, hσC]
        simp only [List.map_cons, List.mem_cons, List.mem_map, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro (rfl | ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩)
          · exact .inl rfl
          · exact .inr ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩
        · rintro (rfl | ⟨⟨c, hc', rfl⟩, hn₁, hn₂⟩)
          · exact .inl rfl
          · exact .inr ⟨c, ⟨hc', hn₁, hn₂⟩, rfl⟩
      readouts := fun x => by rw [hrdC]
      invs := fun κ' h0 h1 h2 => by
        rw [hciC, crossingInvs_crossT, hσC]
        simp only [List.map_cons, List.lookup]
        rw [show (κ' == K' + 1) = false by simpa using h0]
        exact lookup_filter fun c _ hc' => by simp [hc', h1, h2]
      inProg := ⟨by omega, by omega, hnl, hnl⟩
      lenP := hO.lenP
      nodeP := by cases inv <;> simp at hnode <;> exact ⟨_, _, hnode⟩
      nodeD := .inl rfl
      reachP := fun q hq _ => by
        cases inv
        · simp only [Bool.false_eq_true, ite_false] at hnode
          rw [progReach_cat_iff hnode]; simp only [hq, false_or]; exact or_comm
        · simp only [ite_true] at hnode
          rw [progReach_cat_iff hnode]; simp only [hq, false_or]
      occNear := hO.occNear
      occFar := hO.occFar
      newAbsent := fun q hq => by rcases hq with rfl | rfl <;> exact habs
      newKey := hO.newKey }
  have hCc : PlusInv Cat K C ∧ FaceCover Cat K C := ⟨plusInv_merge Cat K hMI hB.1, faceCover_merge hMI hB.2⟩
  -- the record after the pass
  have hfz := hs.fz_ne
  set σ : ℕ → ℕ := ⇑(Equiv.swap (K' + 1) κ) with hσ
  have hσ₁ : σ (K' + 1) = κ := Equiv.swap_apply_left _ _
  have hσ₂ : σ κ = K' + 1 := Equiv.swap_apply_right _ _
  have hσ₃ : ∀ a, a ≠ K' + 1 → a ≠ κ → σ a = a := fun a h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hstr : (r.stretchTrees.flatMap RTree.crossT).map (setNodeC κ n) = r.stretchTrees.flatMap RTree.crossT := by
    refine (List.map_congr_left (g := fun x => x) fun c hc => ?_).trans (List.map_id' _)
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hct
    have h2 : c.1 ≠ κ := fun e => passKey_not_stretch hS hs t ht (by rw [hκ, ← e]; exact RTree.crossingKeys_sub_keys t _ h1)
    simp [setNodeC, h2]
  have pXp : ((r.passRec k).trees.flatMap RTree.crossT).Perm (rX.map (setNodeC κ n)) := by
    refine ((passRec_trees_perm hS hs).flatMap_right _).trans ?_
    rw [List.flatMap_append, hrX, Record.trees_split, List.flatMap_append, List.map_append, hstr, List.flatMap_map]
    simp only [passTree_false hfresh, hκ, RTree.setNode_crossT, ← List.map_flatMap]
    rfl
  have pX : ∀ c, c ∈ (r.passRec k).trees.flatMap RTree.crossT ↔ ∃ c₀ ∈ rX, c = setNodeC κ n c₀ := by
    intro c; rw [pXp.mem_iff, List.mem_map]; exact ⟨fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩, fun ⟨c₀, h, e⟩ => ⟨c₀, h, e.symm⟩⟩
  have pXnd : (((r.passRec k).trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [(pXp.map Prod.fst).nodup_iff, List.map_map]
    have : (Prod.fst ∘ setNodeC κ n) = Prod.fst := by funext c; simp only [Function.comp, setNodeC]; split <;> rfl
    rw [this]; exact rXnd
  have pRd : ∀ x, x ∈ Record.readoutItems (r.passRec k) ↔ x ∈ Record.readoutItems r := by
    intro x
    unfold Record.readoutItems
    rw [((passRec_trees_perm hS hs).flatMap_right _).mem_iff, Record.trees_split, List.flatMap_append,
      List.flatMap_append, List.flatMap_map]
    simp only [passTree_false hfresh, RTree.setNode_readoutsKND]
  have uniqκ : ∀ c ∈ rX, c.1 = κ → c = (κ, p, inv) := fun c hc e => List.inj_on_of_nodup_map rXnd hc hκm e
  have mem_r : ∀ a q, (a, q) ∈ Record.crossingItems (r.passRec k) ↔
      (a = κ ∧ q = n) ∨ ∃ c ∈ rX, c.1 = a ∧ c.2.1 = q ∧ a ≠ κ := by
    intro a q
    rw [crossingItems_crossT, List.mem_map]
    constructor
    · rintro ⟨c, hc, e⟩
      obtain ⟨c₀, hc₀, rfl⟩ := (pX c).mp hc
      simp only [Prod.mk.injEq] at e
      unfold setNodeC at e
      split at e
      · next h => exact .inl ⟨e.1 ▸ h, e.2.symm⟩
      · next h => exact .inr ⟨c₀, hc₀, e.1, e.2, e.1 ▸ h⟩
    · rintro (⟨ha, hq⟩ | ⟨c, hc, rfl, rfl, h⟩)
      · subst a; subst q
        exact ⟨(κ, n, inv), (pX _).mpr ⟨_, hκm, by simp [setNodeC]⟩, rfl⟩
      · exact ⟨c, (pX _).mpr ⟨c, hc, by simp [setNodeC, h]⟩, rfl⟩
  have memC : ∀ a q, (a, q) ∈ Record.crossingItems C ↔ (a = K' + 1 ∧ q = n) ∨ ∃ c ∈ rX, c.1 = a ∧ c.2.1 = q ∧ a ≠ κ := by
    intro a q
    rw [hcrC, hσC]
    simp only [List.map_cons, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_filter, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro (h | ⟨c, ⟨hc, h1, h2⟩, e⟩)
      · exact .inl h
      · rcases (hcross c).mp hc with hc | rfl
        · exact .inr ⟨c, hc, e.1, e.2, e.1 ▸ h1⟩
        · exact absurd rfl h2
    · rintro (h | ⟨c, hc, rfl, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨c, ⟨(hcross c).mpr (.inl hc), h, by have := rXk c hc; omega⟩, rfl, rfl⟩
  have rdr : ∀ a q d, (a, q, d) ∈ Record.readoutItems r → a ≠ κ ∧ a ≠ K' + 1 := fun a q d h =>
    ⟨(rdk _ h).2, by have := (rdk _ h).1; simp only at this; omega⟩
  -- the readings
  have hlenR : (r.passRec k).faces.length = r.faces.length := by rw [passRec_faces hfz, List.length_map]
  have hlenB : B.faces.length = r.faces.length := by rw [hfaces, List.length_map]
  have hlenC : C.faces.length = r.faces.length := by
    show (stepFaces _ B.faces).length = _; unfold stepFaces; rw [List.length_map, hlenB]
  have getR : ∀ f < r.faces.length, (r.passRec k).faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).1.map (r.passE k (r.faces.getD f ([], [], 0))),
        if k ∈ (r.faces.getD f ([], [], 0)).1 then cupChainTop (r.passPn k) (r.faces.getD f ([], [], 0)).2.2 r.exprs.length
        else (r.faces.getD f ([], [], 0)).2.2) := fun f hf => by
    rw [passRec_faces hfz, getD_faces_map _ f hf]
  have getC : ∀ f < r.faces.length, C.faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1,
        ((r.faces.getD f ([], [], 0)).1.map (r.passFreshE k P₂ (r.faces.getD f ([], [], 0)))).map
          (NormStep.merge (K' + 1) κ K' 0 0 n).applyItems,
        if k ∈ (r.faces.getD f ([], [], 0)).1 then cupChainTop (r.passPn k) (r.faces.getD f ([], [], 0)).2.2 r.exprs.length
        else (r.faces.getD f ([], [], 0)).2.2) := fun f hf => by
    show (stepFaces _ B.faces).getD f ([], [], 0) = _
    unfold stepFaces
    rw [getD_faces_map _ f (by rw [hlenB]; exact hf), hfaces, getD_faces_map _ f hf]
  have hread : ∀ f, Record.faceReading ((r.passRec k).faces.getD f ([], [], 0)) =
      (Record.faceReading (C.faces.getD f ([], [], 0))).map (keySwapI σ) := by
    intro f
    by_cases hf : f < r.faces.length
    · rw [getR f hf, getC f hf]
      unfold Record.faceReading
      simp only
      rw [List.map_flatten, List.map_reverse, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun i hi => ?_
      have hg : r.faces.getD f ([], [], 0) ∈ r.faces := by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
      exact passE_eq_merge hS hs hfd hkW P₂ hg hi
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; rfl
  have hcont : ∀ f, Record.faceContent (r.passRec k) f = Record.faceContent C f := by
    intro f
    unfold Record.faceContent
    by_cases hf : f < r.faces.length
    · rw [getR f hf, getC f hf]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hprC : C.program = (r.passRec k).program := hprog
  have hexC : C.exprs = (r.passRec k).exprs := hexpr
  -- the key renamed
  have hlookC : ∀ a, (Record.crossingInvs (r.passRec k)).lookup a = (Record.crossingInvs C).lookup (σ a) := by
    intro a
    have hndC : ((B.passOldState (K' + 1) κ K' n inv).cross.map Prod.fst).Nodup := by
      rw [hσC, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, (hkB.sublist ((List.filter_sublist).map Prod.fst))⟩
      obtain ⟨c, hcm, e⟩ := List.mem_map.mp hm
      exact hBf c (List.mem_filter.mp hcm).1 e
    rw [crossingInvs_crossT, hciC]
    refine passLookup_eq pXnd hndC fun v => ?_
    rw [hσC]
    simp only [List.mem_cons, Prod.mk.injEq, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨c₀, hc₀, e⟩ := (pX _).mp hq
      unfold setNodeC at e
      split at e
      · next h =>
        rw [uniqκ c₀ hc₀ h] at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, -, rfl⟩ := e
        exact ⟨n, .inl ⟨hσ₂, rfl, rfl⟩⟩
      · next h =>
        have hne : c₀.1 ≠ K' + 1 := by have := rXk c₀ hc₀; omega
        obtain ⟨a', q', v'⟩ := c₀
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        simp only at h hne
        refine ⟨q, .inr ⟨?_, ?_, ?_⟩⟩
        · rw [hσ₃ a hne h]; exact (hcross _).mpr (.inl hc₀)
        · rw [hσ₃ a hne h]; exact h
        · rw [hσ₃ a hne h]; have := rXk _ hc₀; simp only at this; omega
    · rintro ⟨q, h | ⟨hq, h1, h2⟩⟩
      · obtain ⟨e1, -, rfl⟩ := h
        have ha : a = κ := by rw [← hσ₂] at e1; exact (Equiv.injective (Equiv.swap (K' + 1) κ)) e1
        subst ha
        exact ⟨n, (pX _).mpr ⟨_, hκm, by simp [setNodeC]⟩⟩
      · rcases (hcross _).mp hq with hq | e
        · have ha1 : a ≠ K' + 1 := by
            intro e; rw [e, hσ₁] at h1; exact h1 rfl
          have ha2 : a ≠ κ := by
            intro e; rw [e, hσ₂] at hq; have := rXk _ hq; simp only at this; omega
          rw [hσ₃ a ha1 ha2] at hq
          exact ⟨q, (pX _).mpr ⟨_, hq, by simp [setNodeC, ha2]⟩⟩
        · simp only [Prod.mk.injEq] at e; exact absurd e.1 h2
  have hKS : Record.KeySwap Cat K C (r.passRec k) σ :=
    { invol := fun x => Equiv.swap_apply_self _ _ _
      same := ⟨hprC.symm, hexC.symm, by rw [hlenR, hlenC], hcont, hforms.symm⟩
      slots := fun f => by
        rw [readingSlots_eq, readingSlots_eq, hread]
        unfold slotsOf
        rw [List.flatMap_map, List.map_flatMap]
        refine List.flatMap_congr fun it _ => ?_
        simp only [keySwapI, List.map_map, Function.comp_def, RItem.sideCode]
        unfold Record.itemLen
        rw [hprC]
      crossings := fun a q => by
        rw [mem_r, memC]
        by_cases h1 : a = κ
        · subst h1; rw [hσ₂]
          constructor
          · rintro (⟨-, rfl⟩ | ⟨c, -, -, -, h⟩)
            · exact .inl ⟨rfl, rfl⟩
            · exact absurd rfl h
          · rintro (⟨-, rfl⟩ | ⟨c, hc, e, -, -⟩)
            · exact .inl ⟨rfl, rfl⟩
            · have := rXk c hc; omega
        by_cases h2 : a = K' + 1
        · subst h2; rw [hσ₁]
          constructor
          · rintro (⟨e, -⟩ | ⟨c, hc, e, -, -⟩)
            · omega
            · have := rXk c hc; omega
          · rintro (⟨e, -⟩ | ⟨c, -, -, -, h⟩)
            · omega
            · exact absurd rfl h
        · rw [hσ₃ a h2 h1]
          constructor
          · rintro (⟨e, -⟩ | h)
            · exact absurd e h1
            · exact .inr h
          · rintro (⟨e, -⟩ | h)
            · exact absurd e h2
            · exact .inr h
      readouts := fun a q d => by
        rw [pRd, hrdC, hreads]
        by_cases h1 : a = κ
        · subst h1; rw [hσ₂]
          exact ⟨fun h => absurd rfl (rdr _ _ _ h).1, fun h => absurd rfl (rdr _ _ _ h).2⟩
        by_cases h2 : a = K' + 1
        · subst h2; rw [hσ₁]
          exact ⟨fun h => absurd rfl (rdr _ _ _ h).2, fun h => absurd rfl (rdr _ _ _ h).1⟩
        · rw [hσ₃ a h2 h1]
      sideDual := fun a c => by
        unfold Record.sideDual; rw [hlookC]
      shared := fun q => by
        refine sharedLeaf_of_nodes hprC.symm hexC.symm (fun x => ?_) q
        unfold Record.itemNodes
        simp only [List.mem_append, List.mem_map]
        have hitems : (∃ it ∈ (r.passRec k).allItems, it.node = x) ↔ ∃ it ∈ C.allItems, it.node = x := by
          constructor
          · rintro ⟨it, hit, rfl⟩
            obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
            rw [hread] at hg'
            obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hg'
            exact ⟨it', (mem_allItems_reading _ it').mpr ⟨g, by rw [hlenC, ← hlenR]; exact hg, hit'⟩, rfl⟩
          · rintro ⟨it, hit, rfl⟩
            obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
            refine ⟨keySwapI σ it, (mem_allItems_reading _ _).mpr ⟨g, by rw [hlenR, ← hlenC]; exact hg, ?_⟩, rfl⟩
            rw [hread]; exact List.mem_map_of_mem hg'
        have hcr : (∃ c ∈ Record.crossingItems (r.passRec k), c.2 = x) ↔ ∃ c ∈ Record.crossingItems C, c.2 = x := by
          constructor
          · rintro ⟨⟨a, q⟩, hc, rfl⟩
            rcases (mem_r a q).mp hc with ⟨-, rfl⟩ | h
            · exact ⟨(K' + 1, n), (memC _ _).mpr (.inl ⟨rfl, rfl⟩), rfl⟩
            · exact ⟨(a, q), (memC _ _).mpr (.inr h), rfl⟩
          · rintro ⟨⟨a, q⟩, hc, rfl⟩
            rcases (memC a q).mp hc with ⟨-, rfl⟩ | h
            · exact ⟨(κ, n), (mem_r _ _).mpr (.inl ⟨rfl, rfl⟩), rfl⟩
            · exact ⟨(a, q), (mem_r _ _).mpr (.inr h), rfl⟩
        have hrd : (∃ c ∈ Record.readoutItems (r.passRec k), c.2.1 = x) ↔ ∃ c ∈ Record.readoutItems C, c.2.1 = x := by
          simp only [pRd, hrdC, hreads]
        rw [hitems, hcr, hrd] }
  exact ⟨hKS.swapPlusInvCover hCc, fun q => (hKS.shared q).trans (hMI.shared q)⟩

end Rec

end SymPlGH.Paper.Section14Record
