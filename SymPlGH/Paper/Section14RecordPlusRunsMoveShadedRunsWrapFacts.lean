module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink
public import SymPlGH.Paper.Section14RecordPlusRunsCupSubFaceCover

/-!
# A placed cup with its crossing keeps the facts of the row (Lemma 14.40)

The record of a placed cup with its crossing (`Record.cupWrap`) keeps the facts of the row of the runs
(`Record.cupWrap_facts`): its faces read the strings of their items (the moved items read at `fa` the first halves of
the cups, the near side of `K₀` their duals, the far side at `fW` the string of `Y`, which is that of the moved items),
its items keep distinct keys and sides (the moved items leave `fW`, the two sides of `K₀` are new), and its faces stay
covered (`Record.CupChain.face_cover`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem ports_dualRevItems_fwd (ws : WordProgram) (pn : List ℕ) :
    Cat.ports ws (dualRevItems pn) = dualPorts (Cat.ports ws (fwdItems pn)) := by
  induction pn with
  | nil => rfl
  | cons p pn ih =>
    simp only [dualRevItems, fwdItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    simp [PlusCatalogue.ports, dualPorts, PlusCatalogue.itemPorts] at ih ⊢
    exact ih

theorem itemsWord_dualRevItems_fwd (ws : WordProgram) (pn : List ℕ) :
    itemsWord ws (dualRevItems pn) = WordNode.dualWord (itemsWord ws (fwdItems pn)) := by
  rw [itemsWord_dualRevItems_eq]
  congr 1
  simp [itemsWord, fwdItems, List.flatMap_map, Item.word]

/-- A list with one entry replaced, flattened, with the old entry, is a permutation of the old one with the new
entry. -/
theorem flatMap_set_append_perm {α β : Type} (g : α → List β) : ∀ (l : List α) {i : ℕ} (hi : i < l.length) (x : α),
    ((l.set i x).flatMap g ++ g l[i]).Perm (l.flatMap g ++ g x)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, 0, _, x => by
    simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero]
    rw [← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add]
    abel
  | a :: l, i + 1, hi, x => by
    simp only [List.set_cons_succ, List.flatMap_cons, List.getElem_cons_succ, List.append_assoc]
    exact (flatMap_set_append_perm g l (by simpa using hi) x).append_left (g a)

section Facts

variable {r : Record} {fa fW : ℕ} {Pre Rest Pw Mv Qw : List RItem} {c' K₀ Y : ℕ} {s : List Item × List Item}
  {pn : List ℕ} {delay : ℕ → ℕ}

/-- **The items of the record of a placed cup** are the old ones with the two sides of the new crossing. -/
theorem Record.cupWrap_allItems (hne : fa ≠ fW) (hfa : fa < r.faces.length) (hfW : fW < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw) :
    (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y).allItems.Perm
      (r.allItems ++ [⟨K₀, some false, Y⟩, ⟨K₀, some true, Y⟩]) := by
  set g : List ℕ × List (List RItem) × ℕ → List RItem := fun f => f.2.1.flatten with hg
  set F := r.faces with hF
  set A' : List ℕ × List (List RItem) × ℕ :=
    ((F.getD fa ([], [], 0)).1, [Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest], c') with hA'
  set W' : List ℕ × List (List RItem) × ℕ :=
    ((F.getD fW ([], [], 0)).1, [Pw ++ [⟨K₀, some true, Y⟩] ++ Qw], (F.getD fW ([], [], 0)).2.2) with hW'
  have hall : (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c'
      K₀ Y).allItems = ((F.set fa A').set fW W').flatMap g := rfl
  have hfW' : fW < (F.set fa A').length := by rw [List.length_set]; exact hfW
  have e₁ := flatMap_set_append_perm g (F.set fa A') hfW' W'
  have e₂ := flatMap_set_append_perm g F hfa A'
  have hgW : (F.set fa A')[fW]'hfW' = F[fW] := by rw [List.getElem_set_ne hne]
  rw [hgW] at e₁
  have hpa : (g F[fa]).Perm (Pre ++ Rest) := by
    rw [← hrA, List.getD_eq_getElem _ _ hfa]; exact (faceReading_perm _).symm
  have hpw : (g F[fW]).Perm (Pw ++ Mv ++ Qw) := by
    rw [← hrW, List.getD_eq_getElem _ _ hfW]; exact (faceReading_perm _).symm
  have hgA : g A' = Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest := by simp [hg, hA']
  have hgWW : g W' = Pw ++ [⟨K₀, some true, Y⟩] ++ Qw := by simp [hg, hW']
  rw [hall]
  rw [← Multiset.coe_eq_coe] at e₁ e₂ hpa hpw ⊢
  simp only [← Multiset.coe_add] at e₁ e₂ hpa hpw ⊢
  rw [hgA] at e₂
  rw [hgWW] at e₁
  simp only [← Multiset.coe_add] at e₁ e₂
  set S2 : Multiset RItem := ↑(((F.set fa A').set fW W').flatMap g)
  set S1 : Multiset RItem := ↑((F.set fa A').flatMap g)
  have key : S2 + (↑(g F[fW]) + ↑(g F[fa])) =
      (↑(F.flatMap g) + ↑[(⟨K₀, some false, Y⟩ : RItem), ⟨K₀, some true, Y⟩]) + (↑(g F[fW]) + ↑(g F[fa])) := by
    calc S2 + (↑(g F[fW]) + ↑(g F[fa])) = (S2 + ↑(g F[fW])) + ↑(g F[fa]) := by abel
      _ = (S1 + ↑(g F[fa])) + (↑Pw + ↑[(⟨K₀, some true, Y⟩ : RItem)] + ↑Qw) := by rw [e₁]; abel
      _ = ↑(F.flatMap g) + (↑Pre + ↑Mv + ↑[(⟨K₀, some false, Y⟩ : RItem)] + ↑Rest) +
          (↑Pw + ↑[(⟨K₀, some true, Y⟩ : RItem)] + ↑Qw) := by rw [e₂]
      _ = (↑(F.flatMap g) + ↑[(⟨K₀, some false, Y⟩ : RItem), ⟨K₀, some true, Y⟩]) +
          ((↑Pw + ↑Mv + ↑Qw) + (↑Pre + ↑Rest)) := by
        have : (↑[(⟨K₀, some false, Y⟩ : RItem), ⟨K₀, some true, Y⟩] : Multiset RItem) =
            ↑[(⟨K₀, some false, Y⟩ : RItem)] + ↑[(⟨K₀, some true, Y⟩ : RItem)] := by
          rw [Multiset.coe_add]; rfl
        rw [this]; abel
      _ = _ := by rw [hpa, hpw]
  exact add_right_cancel key


/-- **The record of a placed cup with its crossing keeps the facts of the row.** -/
theorem Record.cupWrap_facts (F : Record.WrapFacts Cat K r) (hK : K.DetachedLocal)
    (hWL : Cat.WordsListed r.program) (hOW : Cat.OldWords r.program)
    (Hy : Record.CupWrapHyps Cat K r fa fW Pre Rest Pw Mv Qw c' K₀ Y s pn delay)
    (hlegs' : r.exprLegs K c' = some ([], s.1 ++ fwdItems pn ++ dualRevItems pn ++ s.2))
    (hs1w : itemsWord r.program s.1 = Pre.flatMap r.itemWord)
    (hs2w : itemsWord r.program s.2 = Rest.flatMap r.itemWord)
    (hpnw : itemsWord r.program (fwdItems pn) = Mv.flatMap r.itemWord)
    (hYw : r.program.word Y = Mv.flatMap r.itemWord) :
    Record.WrapFacts Cat K (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) := by
  obtain ⟨H, C⟩ := Record.cupWrap_data F hK hWL hOW Hy
  obtain ⟨hne, hfa, hfW, hrA, hrW, hlegs, hA, htag, hY, hLY, hLM, hcrK, hrdK, hitK, hinvK, -, -, -, -, -, -, -, -, -, -⟩ :=
    Hy
  set r' := r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y
    with hr'
  have hp : r'.program = r.program := rfl
  have he : r'.exprs = r.exprs := rfl
  have hlen : r'.faces.length = r.faces.length := Record.cupWrap_faces_length _ _ _ _ _ _ _ _ hfa hfW
  have hlg : r'.exprLegs K = r.exprLegs K := exprLegs_congr hp he
  have hmemR : ∀ {f : ℕ}, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it ∈ r.allItems :=
    fun {f} hf it hit => by
      rw [List.getD_eq_getElem _ _ hf] at hit
      exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (faceReading_mem_iff _ _).mp hit⟩
  have hiw : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) → l.flatMap r'.itemWord = l.flatMap r.itemWord :=
    fun l hl => List.flatMap_congr fun it hit => Record.cupWrap_itemWord_ne _ _ _ _ _ _ _ _ (hitK it (hl it hit))
  have hnone : ∀ t ∈ r.rtrees, RTree.invOf K₀ t = none := by
    intro t ht
    rw [RTree.invOf_eq_lookupKI]
    refine lookup_eq_none_of_not_mem fun hm => hinvK ?_
    unfold Record.crossingInvs
    rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨t, ht, by simpa using hm⟩
  have hpass : ∀ b : Bool, r'.itemWord ⟨K₀, some b, Y⟩ = crossWord r.program Y (!b) := by
    intro b
    unfold Record.itemWord
    rw [Record.cupWrap_invOf_self _ _ _ _ _ _ _ _ hnone]
    cases b <;> rfl
  refine ⟨F.backward, F.exprsBelow, wellTyped_congr_wlp hp he F.typed, F.covered, ?_, ?_, ?_, ?_, ?_⟩
  · -- the words
    intro f hf
    rw [hlen] at hf
    by_cases hfa' : f = fa
    · subst hfa'
      refine ⟨_, by rw [Record.cupWrap_content_A _ _ _ _ _ _ _ _ hne hf, hlg]; exact hlegs', ?_⟩
      rw [Record.cupWrap_getD_A _ _ _ _ _ _ _ _ hne hf, faceReading_single, hp]
      have hPre := hiw Pre fun it h => hmemR hf it (by rw [hrA]; exact List.mem_append_left _ h)
      have hRest := hiw Rest fun it h => hmemR hf it (by rw [hrA]; exact List.mem_append_right _ h)
      have hMv := hiw Mv fun it h => hmemR hfW it (by rw [hrW]; simp [h])
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hPre, hRest, hMv,
        hpass, Bool.not_false, itemsWord_append_cc, hs1w, hs2w, hpnw, itemsWord_dualRevItems_fwd]
      rw [show crossWord r.program Y true = WordNode.dualWord (r.program.word Y) from rfl, hYw]
    · by_cases hfW' : f = fW
      · subst hfW'
        obtain ⟨t, ht, hw⟩ := F.words f hf
        refine ⟨t, by rw [Record.cupWrap_content_W _ _ _ _ _ _ _ _ hfa hf, hlg]; exact ht, ?_⟩
        rw [Record.cupWrap_getD_W _ _ _ _ _ _ _ _ hfa hf, faceReading_single, hp, hw, hrW]
        have hPw := hiw Pw fun it h => hmemR hf it (by rw [hrW]; simp [h])
        have hQw := hiw Qw fun it h => hmemR hf it (by rw [hrW]; simp [h])
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hPw, hQw, hpass,
          Bool.not_true]
        rw [show crossWord r.program Y false = r.program.word Y from rfl, hYw]
      · obtain ⟨t, ht, hw⟩ := F.words f hf
        refine ⟨t, by rw [Record.cupWrap_content_O _ _ _ _ _ _ _ _ hfa' hfW', hlg]; exact ht, ?_⟩
        rw [Record.cupWrap_getD_O _ _ _ _ _ _ _ _ hfa' hfW', hp, hw]
        exact (hiw _ (hmemR hf)).symm
  · -- the keys and sides
    rw [((Record.cupWrap_allItems hne hfa hfW hrA hrW).map _).nodup_iff, List.map_append]
    refine List.nodup_append.mpr ⟨F.keyed, by simp [RItem.vacPair], ?_⟩
    intro a ha b hb e
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact hitK it hit (congrArg Prod.fst e)
  · intro κ p h
    rcases (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mp h with e | h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj e; exact hY
    · exact F.crossLt κ p h
  · intro κ p d h
    rw [Record.cupWrap_reads] at h
    exact F.readLt κ p d h
  · -- the cover of the faces
    have hports : Cat.ports r.program (s.1 ++ s.2) = Cat.ports r.program s.1 ++ Cat.ports r.program s.2 := by
      unfold PlusCatalogue.ports; rw [List.flatMap_append]
    refine C.face_cover H (fun t ht => ?_) ?_ (fun f hf hfa' t ht => ?_)
    · rw [Record.cupWrap_content_A _ _ _ _ _ _ _ _ hne hfa, hlg, hlegs'] at ht
      cases ht
      rw [Record.CupChain.seqPorts_full, hp]
      unfold PlusCatalogue.ports
      simp only [List.flatMap_append]
      rw [← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports, ← PlusCatalogue.ports,
        ports_dualRevItems_fwd]
    · obtain ⟨t, ht, hw⟩ := F.words fa hfa
      rw [hlegs] at ht
      cases ht
      rw [hp, ← hports, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered hlegs 0).2]
      exact length_runTgt_of_words hWL hOW F.typed F.covered hlegs hw
    · have hcf : Record.faceContent r' f = Record.faceContent r f := by
        by_cases hW : f = fW
        · subst hW; exact Record.cupWrap_content_W _ _ _ _ _ _ _ _ hfa hfW
        · exact Record.cupWrap_content_O _ _ _ _ _ _ _ _ hfa' hW
      rw [hcf, hlg] at ht
      obtain ⟨t', ht', hw⟩ := F.words f hf
      rw [ht'] at ht
      cases ht
      refine ⟨?_, fun q hq => ?_, fun q hq hq' => by rw [hp] at hq'; omega⟩
      · rw [hp, ← (Record.nodeTagged_lengths hWL hOW F.typed F.covered ht' 0).2]
        exact length_runTgt_of_words hWL hOW F.typed F.covered ht' hw
      · have h := slotOcc_portCoverB (Cat := Cat) (K := K) (r := r) (ws' := r.program) (σ := id)
          (progRename_id _) hq rfl (F.cover f hf _ ht')
        have e : ∀ W : List (ℕ × Bool), W.map (renamePort id) = W := fun W => by
          induction W with
          | nil => rfl
          | cons a W ih => simp only [List.map_cons, ih]; rfl
        rw [e] at h
        rw [hp]
        exact h

end Facts

end SymPlGH.Paper.Section14Record
