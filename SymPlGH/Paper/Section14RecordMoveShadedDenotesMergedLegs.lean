module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesRunLegs
public import SymPlGH.Paper.Section14RecordMoveShadedOtherContent
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseOK

/-!
# The legs of the entries of the merged face after the shaded bigon, on the record (proof of Lemma 14.23)

A run of a grafted tree keeps, through the steps of the normal forms, the legs it reads without its removed crossings
(`Record.sb_x_run_legs_off`, `Record.sb_y_run_legs_off`); so does an entry of the right shape
(`Record.sb_entry_steps_legs_off`). On the items of the merged reading before the normal forms, dropping the removed
crossings drops exactly the legs of their closings (`Record.sb_filter_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open Record

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ) (h : SBShape r d)
include hI h

/-- **A run of the grafted tree of `x` keeps through the normal forms the legs it reads without its removed
crossings.** -/
theorem sb_x_run_legs_off (nm : Naming) (zpx zpy zLx zLy : List ℕ) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hG : Delim c₁ c₂ G (r.sbTx d).citems) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps G) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) := by
  set t := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2 with ht
  set s : WordProgram × ℕ := ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) with hs
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy with hnm₀
  have hdead : r.sbStubKeys d = (t.deadCross ++ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d))
      (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hB := (Record.sb_sLL_spec hI d).2.1
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ t s hB hf.1 hf.2.1 hf.2.2 (sb_pre_x_keys hI h).1 nm₀ hG
  have sx := RTree.norm_spec shadedKit₀ false t s hB hf.1 hf.2.1 hf.2.2
  have hnxe : t.norm s = (r.sbParts d).nx := rfl
  rw [hnxe] at hIC hmem sx
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ t.keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  set G' := NormStep.applyAll (r.sbParts d).nx.2.2 G with hG'
  have hG'i : ∀ it ∈ G', it ∈ (r.sbParts d).nx.1.ritems := fun it hit => mem_ritems_of_citems (hmem it hit)
  have hG'k : ∀ it ∈ G', it.key < (r.sbParts d).nx.2.1.2 := fun it hit =>
    sx.2.2.1 _ (RTree.key_mem_of_ritems_norm _ it (hG'i it hit))
  have e1 : G.filter (fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) =
      G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) := by
    refine List.filter_congr fun it hit => ?_
    rw [hdead, List.map_append]
    have hny : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (hGk it hit) _ (RTree.mem_deadCross_keys hm) rfl
    simp only [List.mem_append, hny, or_false]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append]
    refine applyAll_of_free fun it hit x hx hr => ?_
    obtain ⟨nxk, -⟩ := RTree.norm_keys_sub t s
    rw [hnxe] at nxk
    have hk := RTree.key_mem_of_ritems_norm _ it (hG'i it hit)
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2) (r.sbParts d).nx.2.1 (sb_pre_y_keys hI h).1 hfy.2.1 x hx it.key hr with h₁ | h₁
    · rcases nxk it.key hk with h₂ | h₂
      · exact hknd.2.2 _ h₂ _ h₁ rfl
      · have := hylt _ h₁; have hs2 : s.2 = 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := rfl; omega
    · have := hG'k it hit
      exact absurd h₁ (by omega)
  obtain ⟨-, hL⟩ := ICoarse.eq hIC
  rw [e1] at hL
  rw [e2]
  have hy := Record.sb_norm_y hI d shadedKit₀ false
  obtain ⟨mny, hmny⟩ := hy.grow
  have lhs : readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G' =
      readingLegs (r.sbParts d).nx.2.1.1 (normNaming (r.sbParts d).nx.2.2 nm₀) G' := by
    refine readingLegs_congr G' fun it hit => ⟨?_, ?_⟩
    · unfold sbNaming
      rw [SBParts.steps, normNaming_append, hy.naming _ it.key (.inl (hG'k it hit))]
    · rw [Record.sb_program, hmny]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ sx.2.1 it (hG'i it hit)).2
  obtain ⟨more, hmore⟩ := sb_program_grow_sLL hI d
  have rhs : readingLegs (r.sbParts d).sLL.2 nm₀ (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) := by
    refine (readingLegs_congr _ fun it hit => ⟨?_, ?_⟩).symm
    · have hit' := (List.mem_filter.mp hit).1
      exact sbNaming_low hI d nm zpx zpy zLx zLy (hf.2.1 _ (hGk it hit'))
    · have hit' := (List.mem_filter.mp hit).1
      rw [hmore]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ hf.1 it (hGi it hit')).2
  rw [lhs, hL, rhs]

/-- **A run of the grafted tree of `y` keeps through the normal forms the legs it reads without its removed
crossings.** -/
theorem sb_y_run_legs_off (nm : Naming) (zpx zpy zLx zLy : List ℕ) {c₁ c₂ : Option ℕ} {G : List RItem}
    (hG : Delim c₁ c₂ G (r.sbTy d).citems) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) (NormStep.applyAll (r.sbParts d).steps G) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) := by
  set t := RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2 with ht
  set nm₀ := sbNaming₀ r d nm zpx zpy zLx zLy with hnm₀
  set nm₁ := normNaming (r.sbParts d).nx.2.2 nm₀ with hnm₁
  have hdead : r.sbStubKeys d = ((RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).deadCross ++ t.deadCross).map Prod.fst := by
    unfold Record.sbStubKeys; rw [sb_stubs_dead]
  have hf := Record.sb_pre_x hI d
  have hfy := Record.sb_pre_y hI d
  have hknd := List.nodup_append.mp (sb_pre_keys_nodup hI d h)
  have hylt := sb_y_keys_lt hI d h
  have hokx := Record.sb_norm_x hI d shadedKit₀ false
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept shadedKit₀ t (r.sbParts d).nx.2.1 hokx.backward hfy.1 hfy.2.1
    hfy.2.2 (sb_pre_y_keys hI h).1 nm₁ hG
  have hnye : t.norm (r.sbParts d).nx.2.1 = (r.sbParts d).ny := rfl
  rw [hnye] at hIC hmem
  have hGi := mem_ritems_of_delim hG
  have hGk : ∀ it ∈ G, it.key ∈ t.keys := fun it hit => RTree.key_mem_of_ritems_norm _ it (hGi it hit)
  set G' := NormStep.applyAll (r.sbParts d).ny.2.2 G with hG'
  have e1 : G.filter (fun it => decide (it.key ∉ t.deadCross.map Prod.fst)) =
      G.filter (fun it => decide (it.key ∉ r.sbStubKeys d)) := by
    refine List.filter_congr fun it hit => ?_
    rw [hdead, List.map_append]
    have hnx : it.key ∉ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).deadCross.map Prod.fst := fun hm =>
      hknd.2.2 _ (RTree.mem_deadCross_keys hm) _ (hGk it hit) rfl
    simp only [List.mem_append, hnx, false_or]
  have e2 : NormStep.applyAll (r.sbParts d).steps G = G' := by
    unfold SBParts.steps
    rw [NormStep.applyAll_append, applyAll_of_free (s := (r.sbParts d).nx.2.2) fun it hit x hx hr => ?_]
    have hk := hGk it hit
    rcases RTree.norm_reads (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2) ((r.sbParts d).sLL.2, (2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length))
      (sb_pre_x_keys hI h).1 hf.2.1 x hx it.key hr with h₁ | h₁
    · exact hknd.2.2 _ h₁ _ hk rfl
    · have := hylt _ hk; simp at h₁; omega
  obtain ⟨-, hL⟩ := ICoarse.eq hIC
  rw [e1] at hL
  rw [e2]
  have lhs : readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy) G' =
      readingLegs (r.sbParts d).ny.2.1.1 (normNaming (r.sbParts d).ny.2.2 nm₁) G' := by
    refine readingLegs_congr G' fun it _ => ⟨?_, ?_⟩
    · unfold sbNaming; rw [SBParts.steps, normNaming_append]
    · rw [Record.sb_program]
  obtain ⟨more, hmore⟩ := Record.sb_program_grow_nx hI d
  have rhs : readingLegs (r.sbParts d).nx.2.1.1 nm₁ (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (G.filter fun it => decide (it.key ∉ r.sbStubKeys d)) := by
    refine (readingLegs_congr _ fun it hit => ⟨?_, ?_⟩).symm
    · have hit' := (List.mem_filter.mp hit).1
      have hk := hylt _ (hGk it hit')
      rw [sbNaming_low hI d nm zpx zpy zLx zLy (by have := hokx.keys; omega)]
      exact (hokx.naming nm₀ it.key (.inl hk)).symm
    · have hit' := (List.mem_filter.mp hit).1
      rw [hmore]
      exact WordProgram.word_append _ _ (RTree.mem_ritems _ hfy.1 it (hGi it hit')).2
  rw [lhs, hL, rhs]

/-- **An entry of the right shape keeps through the normal forms the legs it reads without the removed
crossings**, under the program and the naming after the move. -/
theorem sb_entry_steps_legs_off (nm : Naming) (zpx zpy zLx zLy : List ℕ) {l : List RItem} (hl : r.SbEntryOK d l) :
    readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        ((NormStep.applyAll (r.sbParts d).steps l).filter fun it => decide (it.key ∉ r.sbStubKeys d)) =
      readingLegs (r.sb d).program (sbNaming r d nm zpx zpy zLx zLy)
        (l.filter fun it => decide (it.key ∉ r.sbStubKeys d)) := by
  rw [sb_entry_clean hI d h hl]
  obtain ⟨S, G, rfl, hS, hG⟩ := hl
  obtain ⟨a₁, a₂⟩ := sb_untouched_clean hI d h hS
  rw [NormStep.applyAll_append_items, List.filter_append, readingLegs_append, readingLegs_append, a₁, a₂]
  congr 1
  rcases hG with hG | ⟨c₁, c₂, hG⟩ | ⟨c₁, c₂, hG⟩
  · obtain ⟨b₁, b₂⟩ := sb_untouched_clean hI d h hG
    rw [b₁, b₂]
  · exact sb_x_run_legs_off hI d h nm zpx zpy zLx zLy (G := G) (c₁ := c₁) (c₂ := c₂) hG
  · exact sb_y_run_legs_off hI d h nm zpx zpy zLx zLy (G := G) (c₁ := c₁) (c₂ := c₂) hG

end Record

/-- Two members of a list at different places have disjoint images when the flattened images have no repeats. -/
theorem flatMap_disjoint_sb {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) :
    ∀ {a b : α}, a ∈ l → b ∈ l → a ≠ b → ∀ x ∈ f a, x ∉ f b := by
  intro a b ha hb hab x hxa hxb
  have hp := (List.nodup_flatMap.mp h).2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hij : i ≠ j := fun e => hab (by subst e; rfl)
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact (List.pairwise_iff_getElem.mp hp i j hi hj h') hxa hxb
  · exact (List.pairwise_iff_getElem.mp hp j i hj hi h') hxb hxa

/-- A member of a list whose image holds a value is unique when the flattened images have no repeats. -/
theorem flatMap_unique_sb {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) : a = b := by
  by_contra hab
  exact flatMap_disjoint_sb h ha hb hab x hxa hxb

theorem mem_closeNames_sb (ws : WordProgram) (nm : Naming) :
    ∀ {l : List (ℕ × ℕ × Bool)} {n : ℕ}, n ∈ closeNames ws nm l →
      ∃ x ∈ l, n ∈ stubNear ws nm x ∨ n ∈ stubFar ws nm x
  | [], _, h => absurd h List.not_mem_nil
  | x :: rest, n, h => by
    simp only [closeNames, List.mem_append] at h
    rcases h with h | h | h
    · obtain ⟨y, hy, hn⟩ := mem_closeNames_sb ws nm h
      exact ⟨y, List.mem_cons_of_mem _ hy, hn⟩
    · exact ⟨x, List.mem_cons_self, .inl h⟩
    · exact ⟨x, List.mem_cons_self, .inr h⟩

theorem mem_closeNames_of_sb (ws : WordProgram) (nm : Naming) :
    ∀ {l : List (ℕ × ℕ × Bool)} {x : ℕ × ℕ × Bool}, x ∈ l → ∀ {n : ℕ},
      (n ∈ stubNear ws nm x ∨ n ∈ stubFar ws nm x) → n ∈ closeNames ws nm l
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | y :: rest, x, h, n, hn => by
    simp only [closeNames, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · rcases hn with hn | hn
      · exact .inr (.inl hn)
      · exact .inr (.inr hn)
    · exact .inl (mem_closeNames_of_sb ws nm h hn)

section Filter

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The sides of a removed crossing stand in the merged reading before the normal forms.** -/
theorem sb_stub_sides_mem
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {x : ℕ × ℕ × Bool} (hx : x ∈ NormStep.stubs (r.sbParts d).steps) :
    nearI x ∈ r.sbReading₀ d ∧ farI x ∈ r.sbReading₀ d := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨A, B, C, hrd, -, -⟩ := hblk j hj
  rw [hrd]
  exact ⟨by simp, by simp⟩

/-- **The only items of the merged reading before the normal forms with the key of a removed crossing are its two
sides.** -/
theorem sb_stub_key_item
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    {x : ℕ × ℕ × Bool} (hx : x ∈ NormStep.stubs (r.sbParts d).steps) {it : RItem} (hit : it ∈ r.sbReading₀ d)
    (hk : it.key = x.1) : it = nearI x ∨ it = farI x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨A, B, C, hrd, hkey, -⟩ := hblk j hj
  rw [hrd] at hit
  simp only [List.mem_append, List.mem_cons] at hit
  rcases hit with h | h | h | h | h
  · exact absurd hk (hkey it (by simp [h]))
  · exact .inl h
  · exact absurd hk (hkey it (by simp [h]))
  · exact .inr h
  · exact absurd hk (hkey it (by simp [h]))

/-- **Dropping the removed crossings from items of the merged reading before the normal forms drops exactly the legs
of their closings.** -/
theorem sb_filter_legs (ws : WordProgram) (g : Naming)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (hnd : (readingLegs ws g (r.sbReading₀ d)).Nodup) :
    ∀ l : List RItem, (∀ it ∈ l, it ∈ r.sbReading₀ d) →
      readingLegs ws g (l.filter fun it => decide (it.key ∉ r.sbStubKeys d)) =
        (readingLegs ws g l).filter fun n => decide (n ∉ closeNames ws g (NormStep.stubs (r.sbParts d).steps))
  | [], _ => rfl
  | it :: l, hl => by
    have ih := sb_filter_legs ws g hblk hnd l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hit := hl it List.mem_cons_self
    have hsplit : ∀ m : List RItem, readingLegs ws g (it :: m) = it.legs ws g ++ readingLegs ws g m := fun m => by
      simp [readingLegs]
    rw [hsplit, List.filter_append, ← ih, List.filter_cons]
    by_cases hk : it.key ∈ r.sbStubKeys d
    · -- a side of a removed crossing: all its legs are closed
      have hdec : decide (it.key ∉ r.sbStubKeys d) = false := decide_eq_false (not_not.mpr hk)
      rw [hdec]
      simp only [Bool.false_eq_true, if_false]
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hk
      have hone := sb_stub_key_item hblk hx hit hxk.symm
      have hnil : (it.legs ws g).filter (fun n => decide (n ∉ closeNames ws g (NormStep.stubs (r.sbParts d).steps)))
          = [] := by
        refine List.filter_eq_nil_iff.mpr fun n hn => ?_
        simp only [decide_eq_true_eq, not_not]
        refine mem_closeNames_of_sb ws g hx ?_
        rcases hone with rfl | rfl
        · exact .inl hn
        · exact .inr hn
      rw [hnil, List.nil_append]
    · -- no leg of another item is closed
      have hdec : decide (it.key ∉ r.sbStubKeys d) = true := decide_eq_true hk
      rw [hdec, if_pos rfl, hsplit]
      congr 1
      refine (List.filter_eq_self.mpr fun n hn => ?_).symm
      simp only [decide_eq_true_eq]
      intro hc
      obtain ⟨x, hx, hnx⟩ := mem_closeNames_sb ws g hc
      have hsides := sb_stub_sides_mem hblk hx
      have hkx : x.1 ∈ r.sbStubKeys d := List.mem_map_of_mem hx
      rcases hnx with hnx | hnx
      · have : it = nearI x := flatMap_unique_sb hnd hit hsides.1 hn (by exact hnx)
        exact hk (by rw [this]; exact hkx)
      · have : it = farI x := flatMap_unique_sb hnd hit hsides.2 hn (by exact hnx)
        exact hk (by rw [this]; exact hkx)

end Filter

end SymPlGH.Paper.Section14Record
