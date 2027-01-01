module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesRest
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvEntries
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages

/-!
# The entries of the faces after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The items of a face of the record after the pass at `k` (`Record.passE`) read, under the naming after the pass, the
legs of the old entries changed in three places (`PassAt.entry_legs`), as the entries of the state change:

* the entry of `a = R (L k)` loses the old legs `OL` of the moved stretch at its start;
* the entry of `b = L (L k)` ends with `OL` (the near side of the crossing of the pass);
* the entry of `k` reads, after the legs of the stretch of `R k`, the renamed legs `yf` and the strip legs `ys`
  reversed (the moved items and the far side of the crossing of the pass);

every other entry, and every other item, keeps its legs (`PassAt.item_legs_keep`): its key is neither a key of the
moved stretch (`PassAt.IK_items`) nor the key of a side of the crossing of the pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem passNaming_read_self (nm : Naming) (κ m n : ℕ) (IK OL yf ys : List ℕ) (i : ℕ) :
    passNaming nm κ m n IK OL yf ys κ readSide i = nm κ readSide i := by
  have hn : ¬ (readSide = nearSide) := by decide
  have hf : ¬ (readSide = farSide) := by decide
  simp [passNaming, hn, hf]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

/-- **An item off the moved stretch and off the sides of the crossing of the pass keeps its legs.** -/
theorem item_legs_keep {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1)
    {it : RItem} (hit : it ∈ faceItems f j) (hIK : it.key ∉ intervalKeys (r.passFz (e k).val))
    (hk : ¬ (it.key = r.passKey (e k).val ∧ it.side.isSome = true)) :
    RItem.legs (r.passWs (e k).val) P.nm' (passRel (r.passKey (e k).val) (r.passNode (e k).val) it) =
      RItem.legs r.program nm it := by
  have hrel : passRel (r.passKey (e k).val) (r.passNode (e k).val) it = it := by
    unfold passRel; rw [if_neg hk]
  rw [hrel]
  obtain ⟨more, hmore⟩ := P.ws_ext
  have hlt := node_lt_of_entry P.stage hff hj hit
  unfold RItem.legs
  rw [hmore, WordProgram.word_append _ _ hlt]
  refine names_congr _ _ _ _ _ _ fun i => ?_
  by_cases hκ : it.key = r.passKey (e k).val
  · have hs : it.side = none := by
      cases h : it.side with
      | none => rfl
      | some b => exact absurd ⟨hκ, by rw [h]; rfl⟩ hk
    have hsc : it.sideCode = readSide := by unfold RItem.sideCode; rw [hs]
    rw [hsc]
    unfold nm'
    rw [hκ]
    exact passNaming_read_self _ _ _ _ _ _ _ _ _
  · exact passNaming_of_ne _ _ _ _ _ _ _ _ hκ hIK _ _

/-- The legs of a list of items off the moved stretch and off the sides of the crossing of the pass. -/
theorem readingLegs_keep {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1)
    {l : List RItem} (hl : ∀ it ∈ l, it ∈ faceItems f j) (hIK : ∀ it ∈ l, it.key ∉ intervalKeys (r.passFz (e k).val))
    (hk : KFree (r.passKey (e k).val) l) :
    readingLegs (r.passWs (e k).val) P.nm' (l.map (passRel (r.passKey (e k).val) (r.passNode (e k).val))) =
      readingLegs r.program nm l := by
  unfold readingLegs
  rw [List.flatMap_map]
  exact List.flatMap_congr fun it hit => P.item_legs_keep hff hj (hl it hit) (hIK it hit) (hk it hit)

/-- **The items with a key of the moved stretch are the moved items, in the entry of `a`.** -/
theorem IK_items {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1) {it : RItem}
    (hit : it ∈ faceItems f j) (hIK : it.key ∈ intervalKeys (r.passFz (e k).val)) :
    j = r.passA (e k).val ∧ it ∈ r.passMoved (e k).val := by
  have hS := P.stage
  have hs := P.spot
  have hall : it ∈ r.allItems := by
    rw [allItems_eq_faceDarts hS]
    exact List.mem_flatMap.mpr ⟨(f, j), mem_faceDarts hff hj, hit⟩
  obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hall)
  obtain ⟨g, hg, hgκ⟩ := List.mem_flatMap.mp hIK
  have hgt : g.2 ∈ r.rtrees := stretchOf_trees _ g hg
  have htg : t = g.2 := SymPlGH.Decision.Even.Open.eq_of_mem_flatMap_nodup RTree.keys P.keys_nodup ht hgt
    (RTree.key_mem_ritems t it hitt) hgκ
  subst htg
  have hmov : it ∈ r.passMoved (e k).val := List.mem_flatMap.mpr ⟨g, hg, hitt⟩
  refine ⟨?_, hmov⟩
  by_contra hja
  obtain ⟨fa, hfa, pre, post, hfe⟩ := hs.face_a
  have hafa : r.passA (e k).val ∈ fa.1 := by rw [hfe]; simp
  have hO := passO_a hS hs hfa hafa
  have hmem : it ∈ r.passO (e k).val fa (r.passA (e k).val) := by rw [hO]; exact List.mem_append_left _ hmov
  obtain ⟨it₀, hit₀, he⟩ := List.mem_map.mp hmem
  have hpair : it.pair = it₀.pair := by
    rw [← he]; unfold RItem.pair passRel; split <;> rfl
  exact pair_ne_of_dart_ne hS hff hfa hj hafa hja hit hit₀ hpair

/-- **The moved items read the renamed legs `yf` after the pass.** -/
theorem moved_legs : readingLegs (r.passWs (e k).val) P.nm' (r.passMoved (e k).val) = yf := by
  obtain ⟨more, hmore⟩ := P.ws_ext
  have hS := P.stage
  have e₁ : readingLegs (r.passWs (e k).val) P.nm' (r.passMoved (e k).val) =
      (readingLegs r.program nm (r.passMoved (e k).val)).map
        (renameTo (intervalLegs (st.fringes (st.S.left k))) yf) := by
    unfold readingLegs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
    have hκ : it.key ∈ g.2.keys := RTree.key_mem_ritems _ it hitg
    have hlt := passMoved_node_lt hS it hit
    unfold RItem.legs
    rw [hmore, WordProgram.word_append _ _ hlt]
    simp only [SymPlGH.Paper.Section14Record.names, List.map_map, Function.comp_def]
    refine List.map_congr_left fun i _ => ?_
    exact passNaming_moved _ _ _ _ _ _ _ _ (P.stretch_not_key hg hκ) (List.mem_flatMap.mpr ⟨g, hg, hκ⟩) _ _
  rw [e₁]
  have hOL : readingLegs r.program nm (r.passMoved (e k).val) = intervalLegs (st.fringes (st.S.left k)) :=
    P.legs_eq.symm
  rw [hOL]
  refine map_renameTo _ _ P.OL_nodup ?_
  have h₁ := P.yf_letters
  have := congrArg List.length h₁
  simp only [List.length_map] at this
  exact this.symm

/-- **The near side of the crossing of the pass** reads the old near side followed by the old legs `OL`. -/
theorem near_legs : RItem.legs (r.passWs (e k).val) P.nm' (r.passNear (e k).val) =
    ((r.passFound (e k).val).elim [] fun x => RItem.legs r.program nm (oldNear x.1 x.2.1)) ++
      intervalLegs (st.fringes (st.S.left k)) := by
  obtain ⟨more, hmore, hj⟩ := P.join
  obtain ⟨-, -, -, -, -, -, -, -, hks, -⟩ := passWs_facts P.stage P.spot
  have h2 := hj.2.1
  rw [length_crossWord] at h2
  unfold RItem.legs Record.passNear
  simp only [RItem.sideCode]
  rw [hmore]
  show SymPlGH.Paper.Section14Record.names P.nm' (r.passKey (e k).val) nearSide 0 _ = _
  rw [h2]
  congr 1
  cases hf : r.passFound (e k).val with
  | none => rfl
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    simp only [Option.map_some, Option.elim, oldNear, RItem.legs, RItem.sideCode, length_crossWord]
    rw [hks κ p inv hf]

/-- **The far side of the crossing of the pass** reads the strip legs `ys` reversed followed by the old far side. -/
theorem far_legs : RItem.legs (r.passWs (e k).val) P.nm' (r.passFar (e k).val) =
    ys.reverse ++ ((r.passFound (e k).val).elim [] fun x => RItem.legs r.program nm (oldFar x.1 x.2.1)) := by
  obtain ⟨more, hmore, hj⟩ := P.join
  obtain ⟨-, -, -, -, -, -, -, -, hks, -⟩ := passWs_facts P.stage P.spot
  have h3 := hj.2.2
  rw [length_crossWord] at h3
  unfold RItem.legs Record.passFar
  simp only [RItem.sideCode]
  rw [hmore]
  show SymPlGH.Paper.Section14Record.names P.nm' (r.passKey (e k).val) farSide 0 _ = _
  rw [h3]
  congr 1
  cases hf : r.passFound (e k).val with
  | none => rfl
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    simp only [Option.map_some, Option.elim, oldFar, RItem.legs, RItem.sideCode, length_crossWord]
    rw [hks κ p inv hf]

/-- The entry of a dart other than `b` and `k` reads no side of the crossing of the pass. -/
theorem kfree_entry {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1)
    (hb : j ≠ r.passB (e k).val) (hk : j ≠ (e k).val) : KFree (r.passKey (e k).val) (faceItems f j) := by
  obtain ⟨-, -, -, -, -, -, -, hfr, hks, -⟩ := passWs_facts P.stage P.spot
  cases hf : r.passFound (e k).val with
  | none =>
    have hfresh : r.passFresh (e k).val = true := by rw [hfr, hf]; rfl
    exact passO_fresh P.stage P.spot hfresh hff hj
  | some x =>
    obtain ⟨κ, p, inv⟩ := x
    rw [hks κ p inv hf]
    exact passO_eq_of_ne P.stage P.spot hf hff hj hb hk

/-- An item of an entry other than that of `a` has no key of the moved stretch. -/
theorem not_IK_of_ne {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {j : ℕ} (hj : j ∈ f.1)
    (ha : j ≠ r.passA (e k).val) : ∀ it ∈ faceItems f j, it.key ∉ intervalKeys (r.passFz (e k).val) :=
  fun it hit hIK => ha (P.IK_items hff hj hit hIK).1

/-- **The entries of the faces after the pass**, read on legs, when `b ≠ k`. -/
theorem entry_legs (hbk : r.passB (e k).val ≠ (e k).val) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces)
    {j : ℕ} (hj : j ∈ f.1) :
    readingLegs (r.passWs (e k).val) P.nm' (r.passE (e k).val f j) =
      if j = r.passA (e k).val then
        (readingLegs r.program nm (faceItems f j)).drop (intervalLegs (st.fringes (st.S.left k))).length
      else if j = r.passB (e k).val then
        readingLegs r.program nm (faceItems f j) ++ intervalLegs (st.fringes (st.S.left k))
      else if j = (e k).val then
        readingLegs r.program nm ((faceItems f j).take (r.passNR (e k).val)) ++ (yf ++ ys.reverse) ++
          readingLegs r.program nm ((faceItems f j).drop (r.passNR (e k).val))
      else readingLegs r.program nm (faceItems f j) := by
  have hS := P.stage
  have hs := P.spot
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  obtain ⟨-, -, -, -, -, -, -, hfr, hks, -⟩ := passWs_facts hS hs
  have hrl : ∀ l : List RItem, KFree (r.passKey (e k).val) l →
      l.map (passRel (r.passKey (e k).val) (r.passNode (e k).val)) = l := fun l h => map_passRel_of_kfree h
  by_cases ha : j = r.passA (e k).val
  · subst ha
    rw [if_pos rfl, passE_a f hak hab]
    have hkf := P.kfree_entry hff hj hab hak
    have hO := passO_a hS hs hff hj
    unfold Record.passO at hO ⊢
    rw [hrl _ hkf] at hO ⊢
    set O := faceItems f (r.passA (e k).val)
    have hdrop : ∀ it ∈ O.drop (r.passMoved (e k).val).length, it.key ∉ intervalKeys (r.passFz (e k).val) := by
      intro it hit hIK
      have hmov := (P.IK_items hff hj (List.mem_of_mem_drop hit) hIK).2
      have hnd : (O.map RItem.pair).Nodup := entry_nodup hS hff hj
      rw [hO, List.map_append, List.nodup_append] at hnd
      exact hnd.2.2 _ (List.mem_map_of_mem hmov) _ (List.mem_map_of_mem hit) rfl
    have hk' : KFree (r.passKey (e k).val) (O.drop (r.passMoved (e k).val).length) :=
      fun it hit => hkf it (List.mem_of_mem_drop hit)
    rw [← hrl _ hk', P.readingLegs_keep hff hj (fun it hit => List.mem_of_mem_drop hit) hdrop hk']
    have hsplit : readingLegs r.program nm O = readingLegs r.program nm (r.passMoved (e k).val) ++
        readingLegs r.program nm (O.drop (r.passMoved (e k).val).length) := by
      conv_lhs => rw [hO]
      exact readingLegs_cat _ _ _ _
    rw [hsplit]
    have hl : (readingLegs r.program nm (r.passMoved (e k).val)).length =
        (intervalLegs (st.fringes (st.S.left k))).length := by rw [P.legs_eq]; rfl
    rw [← hl, List.drop_left]
  · rw [if_neg ha]
    by_cases hb : j = r.passB (e k).val
    · subst hb
      rw [if_pos rfl, passE_b f hbk (Ne.symm hab)]
      unfold Record.passO
      cases hf : r.passFound (e k).val with
      | none =>
        have hfresh : r.passFresh (e k).val = true := by rw [hfr, hf]; rfl
        have hkf : KFree (r.passKey (e k).val) (faceItems f (r.passB (e k).val)) :=
          passO_fresh hS hs hfresh hff hj
        rw [hfresh, if_pos rfl, readingLegs_cat, P.readingLegs_keep hff hj (fun _ h => h)
          (P.not_IK_of_ne hff hj (Ne.symm hab)) hkf]
        simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [P.near_legs, hf]
        rfl
      | some x =>
        obtain ⟨κ, p, inv⟩ := x
        have hfresh : r.passFresh (e k).val = false := by rw [hfr, hf]; rfl
        have hκ := hks κ p inv hf
        obtain ⟨l, hl, hlk⟩ := passO_b hS hs hf hff hj
        rw [hfresh, if_neg (by simp), List.append_nil, hl, List.map_append, readingLegs_cat]
        have hlk' := hlk hbk
        rw [← hκ] at hlk'
        have hsub : ∀ it ∈ l, it ∈ faceItems f (r.passB (e k).val) := fun it hit => by
          rw [hl]; exact List.mem_append_left _ hit
        rw [P.readingLegs_keep hff hj hsub (fun it hit => P.not_IK_of_ne hff hj (Ne.symm hab) it (hsub it hit)) hlk']
        have hnear : List.map (passRel (r.passKey (e k).val) (r.passNode (e k).val)) [oldNear κ p] =
            [r.passNear (e k).val] := by
          simp [passRel, oldNear, Record.passNear, hκ]
        rw [hnear]
        simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append,
          List.append_assoc]
        rw [P.near_legs, hf]
        rfl
    · rw [if_neg hb]
      by_cases hk : j = (e k).val
      · subst hk
        rw [if_pos rfl, passE_k f (Ne.symm hak)]
        unfold Record.passO
        have hnb : ¬ (r.passFresh (e k).val = true ∧ (e k).val = r.passB (e k).val) := fun h => hbk h.2.symm
        rw [if_neg hnb, List.append_nil]
        cases hf : r.passFound (e k).val with
        | none =>
          have hfresh : r.passFresh (e k).val = true := by rw [hfr, hf]; rfl
          have hkf : KFree (r.passKey (e k).val) (faceItems f (e k).val) := passO_fresh hS hs hfresh hff hj
          rw [hfresh, if_pos rfl, hrl _ hkf]
          have hT := P.not_IK_of_ne hff hj (Ne.symm hak)
          have e₁ : readingLegs (r.passWs (e k).val) P.nm' ((faceItems f (e k).val).take (r.passNR (e k).val)) =
              readingLegs r.program nm ((faceItems f (e k).val).take (r.passNR (e k).val)) := by
            have hk₁ : KFree (r.passKey (e k).val) ((faceItems f (e k).val).take (r.passNR (e k).val)) :=
              fun it hit => hkf it (List.mem_of_mem_take hit)
            conv_lhs => rw [← hrl _ hk₁]
            exact P.readingLegs_keep hff hj (fun it hit => List.mem_of_mem_take hit)
              (fun it hit => hT it (List.mem_of_mem_take hit)) hk₁
          have e₂ : readingLegs (r.passWs (e k).val) P.nm' ((faceItems f (e k).val).drop (r.passNR (e k).val)) =
              readingLegs r.program nm ((faceItems f (e k).val).drop (r.passNR (e k).val)) := by
            have hk₂ : KFree (r.passKey (e k).val) ((faceItems f (e k).val).drop (r.passNR (e k).val)) :=
              fun it hit => hkf it (List.mem_of_mem_drop hit)
            conv_lhs => rw [← hrl _ hk₂]
            exact P.readingLegs_keep hff hj (fun it hit => List.mem_of_mem_drop hit)
              (fun it hit => hT it (List.mem_of_mem_drop hit)) hk₂
          simp only [readingLegs_cat]
          rw [e₁, e₂, P.moved_legs]
          simp only [readingLegs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [P.far_legs, hf]
          simp [List.append_assoc]
        | some x =>
          obtain ⟨κ, p, inv⟩ := x
          have hfresh : r.passFresh (e k).val = false := by rw [hfr, hf]; rfl
          have hκ := hks κ p inv hf
          obtain ⟨l, hl, hT, hlk⟩ := passO_k hS hs hf hff hj
          have hlk' := hlk hbk
          rw [hfresh, if_neg (by simp), List.append_nil]
          set A := (faceItems f (e k).val).take (r.passNR (e k).val)
          have hAl : A.length = r.passNR (e k).val := by
            simp only [A, List.length_take]
            exact Nat.min_eq_left (passNR_le hS hff hj)
          have hmap : (faceItems f (e k).val).map (passRel (r.passKey (e k).val) (r.passNode (e k).val)) =
              A ++ r.passFar (e k).val :: l := by
            conv_lhs => rw [hl]
            rw [List.map_append, List.map_cons, hrl _ (by rw [hκ]; exact hT), hrl _ (by rw [hκ]; exact hlk')]
            simp [passRel, oldFar, Record.passFar, hκ]
          have hdrop : (faceItems f (e k).val).drop (r.passNR (e k).val) = oldFar κ p :: l := by
            conv_lhs => rw [hl]
            rw [← hAl, List.drop_left]
          rw [hmap, hdrop, ← hAl, List.take_left, List.drop_left]
          have hTn := P.not_IK_of_ne hff hj (Ne.symm hak)
          have hsubA : ∀ it ∈ A, it ∈ faceItems f (e k).val := fun it hit => List.mem_of_mem_take hit
          have hsubl : ∀ it ∈ l, it ∈ faceItems f (e k).val := fun it hit => by
            rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hit)
          have hTκ : KFree (r.passKey (e k).val) A := by rw [hκ]; exact hT
          have hlκ : KFree (r.passKey (e k).val) l := by rw [hκ]; exact hlk'
          have e₁ := P.readingLegs_keep hff hj hsubA (fun it hit => hTn it (hsubA it hit)) hTκ
          have e₂ := P.readingLegs_keep hff hj hsubl (fun it hit => hTn it (hsubl it hit)) hlκ
          rw [hrl _ hTκ] at e₁
          rw [hrl _ hlκ] at e₂
          simp only [readingLegs_cat]
          rw [e₁, P.moved_legs]
          simp only [readingLegs, List.flatMap_cons] at e₂ ⊢
          rw [e₂, P.far_legs, hf]
          simp [List.append_assoc]
      · rw [if_neg hk, passE_other f hk ha hb]
        unfold Record.passO
        have hkf := P.kfree_entry hff hj hb hk
        exact P.readingLegs_keep hff hj (fun _ h => h) (P.not_IK_of_ne hff hj ha) hkf

end PassAt

end SymPlGH.Paper.Section14Record
