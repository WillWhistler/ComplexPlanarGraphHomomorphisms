module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassBelow
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageFlip

/-!
# The pass of a deleted corner below a crossing by the passage (Theorem 14.10, `Clearing`; Lemma 14.23)

Let a crossing `κ` by the passage on the node `p` lie directly above the corner leaf of `k`. The pass of the record
with the corner leaf set apart is a pass by a new crossing `K'` by the inverse passage on the string `Y` of the
moved stretch; with the nodes `Y^∨` and `cat Y^∨ p` written after its program, the new crossing read by the passage
on `Y^∨` (`Record.FlipSpot`) reads the pass by a new crossing on `Y^∨` (`passFreshE_rename`), carries the crossings of
`r` and `K'`, and the concatenation occurs nowhere in it. So the pass at `k` keeps the invariant of the expansion
and the cover of the faces (`plusInvCover_passRec_pass`), and so does every pass at a place of the pass
(`plusInvCover_passRec_spot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- A crossing with the key `κ` by the passage on the node `p'`. -/
def passFlipC (κ p' : ℕ) (c : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := if c.1 = κ then (κ, p', false) else c

mutual
theorem RTree.flipKey_crossT (κ p' : ℕ) : ∀ t : RTree, (t.flipKey κ p').crossT = t.crossT.map (passFlipC κ p')
  | .equality cs => by simp only [RTree.flipKey, RTree.crossT]; exact RForest.flipKey_crossT κ p' cs
  | .crossing k q b c => by
    simp only [RTree.flipKey]
    by_cases h : k = κ
    · subst h; simp [RTree.crossT, passFlipC, RTree.flipKey_crossT k p' c]
    · simp [RTree.crossT, passFlipC, h, RTree.flipKey_crossT κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.flipKey_crossT (κ p' : ℕ) : ∀ cs : RForest, (cs.flipKey κ p').crossT = cs.crossT.map (passFlipC κ p')
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.flipKey, RForest.crossT, List.map_append]
    rw [RTree.flipKey_crossT κ p' t, RForest.flipKey_crossT κ p' rest]
end

mutual
theorem RTree.keyAt_of_crossT {κ p : ℕ} : ∀ {t : RTree}, (∀ c ∈ t.crossT, c.1 = κ → c.2.1 = p ∧ c.2.2 = true) →
    t.KeyAt κ p
  | .equality cs, h => RForest.keyAt_of_crossT (cs := cs) h
  | .crossing k q b c, h => ⟨fun e => h (k, q, b) (by simp [RTree.crossT]) e,
      RTree.keyAt_of_crossT fun x hx => h x (by simp [RTree.crossT, hx])⟩
  | .readout _ _ _ _, _ => trivial
  | .corner _, _ => trivial
theorem RForest.keyAt_of_crossT {κ p : ℕ} : ∀ {cs : RForest}, (∀ c ∈ cs.crossT, c.1 = κ → c.2.1 = p ∧ c.2.2 = true) →
    cs.KeyAt κ p
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.keyAt_of_crossT fun x hx => h x (by simp [RForest.crossT, hx]),
      RForest.keyAt_of_crossT fun x hx => h x (by simp [RForest.crossT, hx])⟩
end

mutual
theorem RTree.passCrossInvs_crossT : ∀ t : RTree, t.crossInvs = t.crossT.map fun c => (c.1, c.2.2)
  | .equality cs => RForest.passCrossInvs_crossT cs
  | .crossing key p inv c => by simp [RTree.crossInvs, RTree.crossT, RTree.passCrossInvs_crossT c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.passCrossInvs_crossT : ∀ cs : RForest, cs.crossInvs = cs.crossT.map fun c => (c.1, c.2.2)
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossInvs, RForest.crossT, RTree.passCrossInvs_crossT t, RForest.passCrossInvs_crossT rest]
end

section Flip

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {k : ℕ}

theorem renameItem_of_key_ne {κ p' : ℕ} {it : RItem} (h : it.key ≠ κ) : renameItem κ p' it = it := by
  unfold renameItem; rw [if_neg (fun h' => h h'.1)]

theorem map_renameItem_of_keys {κ p' : ℕ} {l : List RItem} (h : ∀ it ∈ l, it.key ≠ κ) :
    l.map (renameItem κ p') = l :=
  (List.map_congr_left (g := fun x => x) fun it hit => renameItem_of_key_ne (h it hit)).trans (List.map_id' _)

/-- **The pass by a new crossing, its sides renamed to the node `P`, is the pass by a new crossing on `P`.** -/
theorem passFreshE_rename (hS : StageInv K letters r) (hs : PassSpot r k)
    (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1) (Y P : ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    (r.passFreshE k Y f i).map (renameItem r.keyBound P) = r.passFreshE k P f i := by
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  have hbk := passB_ne_k hS hs hkW
  have hO : ∀ Q, (faceItems f i).map (passRel r.keyBound Q) = faceItems f i := fun Q =>
    map_passRel_of_keys fun it hit e => by have := key_lt_of_faceItems hS hff hi hit; omega
  have hR : (faceItems f i).map (renameItem r.keyBound P) = faceItems f i :=
    map_renameItem_of_keys fun it hit e => by have := key_lt_of_faceItems hS hff hi hit; omega
  have hM : (r.passMoved k).map (renameItem r.keyBound P) = r.passMoved k :=
    map_renameItem_of_keys fun it hit e => by have := (passMoved_keys_old hS hs it hit).2; omega
  by_cases h₁ : i = k
  · subst h₁
    rw [passFreshE_k Y f (Ne.symm hak) (Ne.symm hbk), passFreshE_k P f (Ne.symm hak) (Ne.symm hbk), hO, hO]
    simp only [List.map_append, ← List.map_take, ← List.map_drop, hM]
    simp [renameItem]
    rw [hR]
  by_cases h₂ : i = r.passB k
  · subst h₂
    rw [passFreshE_b Y f hbk (Ne.symm hab), passFreshE_b P f hbk (Ne.symm hab), hO, hO]
    simp only [List.map_append, hR]
    simp [renameItem]
  by_cases h₃ : i = r.passA k
  · subst h₃
    rw [passFreshE_a Y f hak hab, passFreshE_a P f hak hab, hO, hO, List.map_drop, hR]
  · rw [passFreshE_other Y f h₁ h₃ h₂, passFreshE_other P f h₁ h₃ h₂, hO, hO, hR]

/-- **The pass below a crossing by the passage keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_passRec_pass (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    {κ p : ℕ} (hfd : r.passFound k = some (κ, p, false)) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    (PlusInv Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k)) ∧
      ∀ q < r.program.length, Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K r q := by
  have hS₀ := passHidden_stageInv (k := k) hS
  have hs₀ := passHidden_spot hs hcn
  have hf₀ : (r.passHidden k).passFresh k = true := passHidden_passFresh
  have hSP₀ := (passRec_stageInv_off hS₀ (passHidden_formsSoundOff (k := k) hFs) hs₀ hc hK hdim PL M).1
  have hR₀ := plusInvCover_passRec_fresh hS₀ hs₀ hf₀ hF htr hCat hNew hK (hWL _) (hOW _) hSP₀ hform hkW
    (passHidden_plusInvCover hP)
  set ws := (r.passWy k).1 with hws
  set Y := (r.passWy k).2 with hYdef
  have hpc : r.passPc k = (ws ++ [.dual Y, .cat ws.length p], κ, ws.length + 1, false) := by
    unfold Record.passPc; rw [hfd]; rfl
  have hWs : r.passWs k = ws ++ [.dual Y, .cat ws.length p] := by unfold Record.passWs; rw [hpc]
  have hnode' : r.passNode k = ws.length + 1 := by unfold Record.passNode; rw [hpc]
  have hR₀prog : ((r.passHidden k).passRec k).program = ws := by rw [passRec_program hs₀.fz_ne, passHidden_passWs]
  set A := ((r.passHidden k).passRec k).pushWords [.dual Y, .cat ws.length p] with hAdef
  have hGrow : Record.ProgGrow ((r.passHidden k).passRec k) A := ⟨⟨_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hA := plusInvCover_extend hCat hNew hK hSP₀.growInv hGrow hR₀
  have E : Record.ExtOK Cat K ((r.passHidden k).passRec k) A := ⟨hCat, hNew, hK, hSP₀.growInv, hR₀.1.covered, hGrow⟩
  have hAprog : A.program = ws ++ [.dual Y, .cat ws.length p] := by
    show ((r.passHidden k).passRec k).program ++ _ = _; rw [hR₀prog]
  obtain ⟨⟨m, hm⟩, -, hY, -, -⟩ := passWy_facts hS hs
  obtain ⟨-, -, -, -, hp⟩ := passFound_spec hS hfd
  have hcrossA : ∀ x, x ∈ A.trees.flatMap RTree.crossT ↔ x ∈ r.trees.flatMap RTree.crossT ∨ x = (r.keyBound, Y, true) := by
    intro x
    show x ∈ ((r.passHidden k).passRec k).trees.flatMap RTree.crossT ↔ _
    rw [(passHidden_passRec_crossT hS hs hcn).mem_iff, List.mem_append, List.mem_singleton]
  have rXk : ∀ x ∈ r.trees.flatMap RTree.crossT, x.1 < r.keyBound := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.crossingKeys := by rw [← RTree.passCrossT_keys]; exact List.mem_map_of_mem hxt
    exact lt_keyBound_of_tree r ht (RTree.crossingKeys_sub_keys t _ h1)
  have hkeyA : ∀ t ∈ A.rtrees, ∀ x ∈ t.crossT, x.1 = r.keyBound → x.2.1 = Y ∧ x.2.2 = true := by
    intro t ht x hx e
    rcases (hcrossA x).mp (List.mem_flatMap.mpr ⟨t, ht, hx⟩) with h | rfl
    · have := rXk x h; omega
    · exact ⟨rfl, rfl⟩
  have hfacesA : A.faces = r.faces.map fun f => (f.1, f.1.map (r.passFreshE k Y f),
      if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2) := by
    show ((r.passHidden k).passRec k).faces = _
    rw [passRec_faces hs₀.fz_ne]; simp only [show ∀ g, (r.passHidden k).passE k g = r.passFreshE k (r.passWy k).2 g from fun g => funext (passHidden_passE g)]; rfl
  have H : A.FlipSpot r.keyBound Y ws.length :=
    { backward := by rw [hAprog, ← hWs]; exact (passWs_facts hS hs).2.1
      node := by rw [hAprog]; simp
      word := by
        have e : A.program = (ws ++ [.dual Y]) ++ [.cat ws.length p] := by rw [hAprog]; simp
        rw [e, WordProgram.word_append (ws ++ ([.dual Y] : WordProgram)) ([.cat ws.length p] : WordProgram) (i := ws.length)
          (by simp),
          WordProgram.word_append (ws ++ ([.dual Y] : WordProgram)) ([.cat ws.length p] : WordProgram) (i := Y)
          (Nat.lt_of_lt_of_le hY (by simp [hws])),
          word_snoc, WordProgram.word_append ws ([.dual Y] : WordProgram) hY]
        rfl
      lt := by rw [hAprog]; simp
      plt := hY
      keys := hSP₀.keysNodup
      key := fun t ht => RTree.keyAt_of_crossT (hkeyA t ht)
      inv := by
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp ((hcrossA _).mpr (.inr rfl))
        refine ⟨t, ht, ?_⟩
        rw [RTree.invOf_eq_lookup, RTree.passCrossInvs_crossT]
        refine lookup_eq_true_of ⟨true, List.mem_map.mpr ⟨_, hxt, rfl⟩⟩ fun x hx e => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact (hkeyA t ht y hy e).2
      items := fun it hit hk _ => by
        obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
        rw [hfacesA] at hg
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨its, hits, hit⟩ := List.mem_flatten.mp hit
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hits
        rcases passFreshE_keys hS hs hkW Y hf hi it hit with h | h
        · omega
        · exact h.2.2
      faceItems := fun f hf it hit => by
        unfold Record.faceReading at hit
        exact List.mem_flatMap.mpr ⟨f, hf, (List.reverse_perm _).flatten.subset hit⟩ }
  have hAbs := E.absent (q := ws.length) (by rw [hR₀prog]) (by rw [hAprog]; simp)
  have hB := H.plusInvCover hF hAbs hA
  set B := A.renameKey r.keyBound ws.length with hBdef
  have hprog : B.program = (r.passRec k).program := by
    show A.program = _; rw [hAprog, passRec_program hs.fz_ne, hWs]
  have hkB : ((B.trees.flatMap RTree.crossT).map Prod.fst).Nodup := by
    rw [Record.trees_renameKey, List.flatMap_map]
    simp only [RTree.flipKey_crossT, ← List.map_flatMap, List.map_map]
    have : (Prod.fst ∘ passFlipC r.keyBound ws.length) = Prod.fst := by
      funext x; simp only [Function.comp, passFlipC]; split <;> simp_all
    rw [List.map_flatMap, this, ← List.map_flatMap]
    rw [List.map_flatMap]; simp only [RTree.passCrossT_keys]
    exact (List.nodup_append.mp ((flatMap_keys_perm_split _).nodup_iff.mp hSP₀.keysNodup)).1
  have hsh₀ : ∀ q < r.program.length, Record.SharedLeaf K B q ↔ Record.SharedLeaf K r q := by
    intro q hq
    have hq₀ : q < ((r.passHidden k).passRec k).program.length := by
      rw [hR₀prog, hws, hm, List.length_append]; omega
    exact (H.shared_rename q).trans ((E.shared hq₀).trans ((passRec_shared_grown hS₀ hs₀ hf₀ q).trans
      ((passGrown_shared hS₀ hs₀ hf₀ hCat hNew hK (passHidden_plusInvCover (Cat := Cat) hP).1.covered hq).trans
        (passHidden_shared q))))
  refine (fun H => ⟨H.1, fun q hq => (H.2 q).trans (hsh₀ q hq)⟩) (plusInvCover_passRec_of_fresh hF hS hs hfd hkW B ws.length hB hprog
    (passRec_exprs_hidden hS hs hcn hfd hkW).symm ?_ ?_ ?_ hkB ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · show ((r.passHidden k).passRec k).forms = _
    rw [passRec_forms hs₀.fz_ne, passRec_forms hs.fz_ne]; rfl
  · show A.faces.map _ = _
    rw [hfacesA, List.map_map]
    refine List.map_congr_left fun f hf => ?_
    simp only [Function.comp_apply, List.map_map, Prod.mk.injEq, and_true, true_and]
    exact List.map_congr_left fun i hi => passFreshE_rename hS hs hkW Y ws.length hf hi
  · intro x
    rw [Record.trees_renameKey, List.flatMap_map]
    simp only [RTree.flipKey_crossT, ← List.map_flatMap, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (hcrossA y).mp hy with h | rfl
      · have := rXk y h
        left; unfold passFlipC; rw [if_neg (by omega)]; exact h
      · right; simp [passFlipC]
    · rintro (h | rfl)
      · refine ⟨x, (hcrossA x).mpr (.inl h), ?_⟩
        have := rXk x h
        unfold passFlipC; rw [if_neg (by omega)]
      · exact ⟨_, (hcrossA _).mpr (.inr rfl), by simp [passFlipC]⟩
  · intro x; rw [Record.readoutItems_renameKey]; exact passHidden_readouts hS hs hcn x
  · rw [hnode']; show A.program.getD _ _ = _; rw [hAprog]; simp
  · rw [hnode']; omega
  · rw [hnode']
    have h1 : ws.length = r.program.length + m.length := by rw [hws, hm, List.length_append]
    omega
  · rw [hnode']; show _ < A.program.length; rw [hAprog]; simp
  · rw [hprog, passRec_program hs.fz_ne]; exact (passWs_facts hS hs).2.1
  · rw [hnode']
    have hq : ws.length + 1 < A.program.length := by rw [hAprog]; simp
    have hA2 := E.absent (q := ws.length + 1) (by rw [hR₀prog]; omega) hq
    exact ⟨fun pp x hx => hA2.1 pp x ((H.wOcc_iff hF hq (by omega) pp x).mp hx),
      fun X hX => hA2.2 X ((H.wBlock_iff hF hq (by omega) X).mp hX)⟩

/-- **Every pass at a place of the pass keeps the invariant of the expansion and the cover of the faces.** -/
theorem plusInvCover_passRec_spot (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hS : StageInv K letters r) (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    {c : ℕ} (hFs : r.FormsSoundOff K Kt c) (hc : (r.passCupFace k).2.2 ≠ c)
    (hform : ∃ fm ∈ r.forms, fm.node = (r.passCupFace k).2.2) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    (PlusInv Cat K (r.passRec k) ∧ FaceCover Cat K (r.passRec k)) ∧
      ∀ q < r.program.length, Record.SharedLeaf K (r.passRec k) q ↔ Record.SharedLeaf K r q := by
  cases hfd : r.passFound k with
  | none =>
    have hf : r.passFresh k = true := by
      obtain ⟨-, -, -, -, -, -, -, hfr, -, -⟩ := passWs_facts hS hs
      rw [hfr, hfd]; rfl
    have hSP := (passRec_stageInv_off hS hFs hs hc hK hdim PL M).1
    exact ⟨plusInvCover_passRec_fresh hS hs hf hF htr hCat hNew hK (hWL _) (hOW _) hSP hform hkW hP,
      fun q hq => (passRec_shared_grown hS hs hf q).trans (passGrown_shared hS hs hf hCat hNew hK hP.1.covered hq)⟩
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    cases inv
    · exact plusInvCover_passRec_pass hF htr hCat hNew hK hdim PL M hWL hOW hS hs hcn hFs hc hform hkW hfd hP
    · exact plusInvCover_passRec_inv hF htr hCat hNew hK hdim PL M hWL hOW hS hs hcn hFs hc hform hkW hfd hP

end Flip

end SymPlGH.Paper.Section14Record
