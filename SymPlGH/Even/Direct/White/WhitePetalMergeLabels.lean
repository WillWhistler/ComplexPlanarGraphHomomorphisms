module

public import SymPlGH.Even.Direct.MergeRegionLabels
public import SymPlGH.Even.Direct.LabelCarrySteps

/-!
# The labels through a step that merges ribbons and adds coupons

Lemmas 14.11 and 14.34. A step
without events that removes a region of coupons and strips, keeps the other nodes with pairs of ribbons merged, and
adds coupons that pass no letter and start strands only at old letters at which the state starts them, keeps the
labels: every old letter of the new drawing is a letter of the drawing with its label, every passage of the drawing is
a passage of the new drawing up to the identification, and every node start is a start of the state
(`ReplayTable.mergeLike_labels`); it keeps the owner labels (`ReplayTable.mergeLike_owners`) and the replay facts
(`ReplayTable.LabelReplay.merge_like`). This is the merge of ribbons (`ReplayTable.mergeRegion_labels`) with new coupons
and new ribbons of letters that are not old.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The labelled segments of a renamed port** of a kept node, in a step that keeps the record: a port read at `b` of
a merged pair `(a, b)` reads `a`, which has the replay of `b`, unless only coupons read `b` and the port carries no old
letter. -/
theorem mergeLike_portLabels {st st' : MacroState} (hstr : st'.strands = st.strands) (hwir : st'.wiring = st.wiring)
    {X : List MacroVertex} {pairs : List (ℕ × ℕ)} (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (ok : ∀ p ∈ pairs, MergedPairLabels T st X p) {v : MacroVertex} (hv : v ∈ X) {q : ℕ × Bool} (hq : q ∈ v.2)
    (hqo : (∀ l, v.1 ≠ .inl l) ∨ ∃ c ∈ macroWord st.1 q.1, c.1 ∈ T.oldLetters) :
    portLabels st' (mergeRename pairs q.1, q.2) = portLabels st q := by
  rw [portLabels_congr hstr hwir]
  show portLabels st (mergeRename pairs q.1, q.2) = portLabels st (q.1, q.2)
  by_cases qS : q.1 ∈ pairs.map Prod.snd
  · obtain ⟨p, hp, hpq⟩ := List.mem_map.mp qS
    rw [← hpq, mergeRename_snd pairs nd p hp]
    rcases (ok p hp).2 with hr | ⟨phys, coup, -⟩
    · exact portLabels_of_replay hr.symm q.2
    · exfalso
      rcases hqo with hinr | ⟨c, hc, hold⟩
      · obtain ⟨l, hl⟩ := coup v hv q hq hpq.symm
        exact hinr l hl
      · rw [← hpq, (ok p hp).1] at hc
        exact phys c hc hold
  · rw [mergeRename_off_snd pairs q.1 qS]

/-- **A step that merges ribbons, removes a region and adds coupons keeps the labels** (Section 14): the
step writes no event and keeps the record and the word program; it removes a region `R` of coupons and strips, every
strip of `R` passing the letters of one merged pair, keeps the nodes `X` with their ports renamed by the merge, each
port keeping its word, and adds coupons `N` that are no owner and no strip and start strands only at
old letters at which the state starts them, outside the merged ribbons; every ribbon of the new drawing is a ribbon of
the drawing outside the merged ribbons with its word, or carries letters that are not old. Every old letter of the new
drawing is a letter of the drawing with its label, every passage of the drawing is a passage of the new drawing up to
the identification, the starts are those of the state, and the strips keep their replays. -/
theorem mergeLike_labels (st st' : MacroState) (R X N : List MacroVertex) (pairs : List (ℕ × ℕ))
    (hn : st.1.2.2.Perm (R ++ X))
    (nodes' : ∀ v' ∈ st'.1.2.2, (∃ v ∈ X, v' = renameNode (mergeRename pairs) v) ∨ v' ∈ N)
    (inS' : ∀ v ∈ X, renameNode (mergeRename pairs) v ∈ st'.1.2.2)
    (names' : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ e ∉ pairs.map Prod.snd ∧
      macroWord st'.1 e = macroWord st.1 e) ∨ (∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters))
    (wordX : ∀ v ∈ X, ∀ q ∈ v.2, macroWord st'.1 (mergeRename pairs q.1) = macroWord st.1 q.1)
    (prog : st'.1.1 = st.1.1) (hstr : st'.strands = st.strands) (hwir : st'.wiring = st.wiring)
    (kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ pairs)
    (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (ok : ∀ p ∈ pairs, MergedPairLabels T st X p)
    (newKinds : ∀ v ∈ N, (∀ recipe, v.1 ≠ .inr recipe) ∧ ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v ≠ stripNode (T.strip sh) legIn yIn yOut legOut)
    (newStarts : ∀ v ∈ N, ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x →
      x ∈ oldStarts T listOne tsrc st ∧ x.1 ∉ pairs.map Prod.snd) :
    OriginsInDrawing T st st' [] ∧ OriginJoins T listOne tsrc st st' [] ∧ NewNodeStarts T listOne tsrc st st' ∧
      (StripLabels T st → StripLabels T st') := by
  set ρ := mergeRename pairs with hρ
  have ndS : (pairs.map Prod.snd).Nodup := (List.nodup_append.mp nd).2.1
  have apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd := fun p hp h =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hp) _ h rfl
  have ρsnd : ∀ p ∈ pairs, ρ p.2 = p.1 := fun p hp => mergeRename_snd pairs nd p hp
  have ρoff : ∀ e, e ∉ pairs.map Prod.snd → ρ e = e := fun e he => mergeRename_off_snd pairs e he
  have injS : ∀ p ∈ pairs, ∀ p' ∈ pairs, p.2 = p'.2 → p = p' := fun p hp p' hp' h =>
    List.inj_on_of_nodup_map ndS hp hp' h
  -- the labels and the old letters
  have repl : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (startsLabelled st.strands) st.wiring y := fun y => by rw [hstr, hwir]
  have label : ∀ x, positionLabel st' x = positionLabel st x := fun x => by
    unfold positionLabel
    rw [repl]
  have oldX : ∀ v ∈ X, ∀ q ∈ v.2, ∀ x : ℕ × ℕ, x.1 = q.1 →
      (OldPlace T st' (renamePlace ρ x) ↔ OldPlace T st x) := fun v hv q hq x hx => by
    unfold OldPlace renamePlace
    rw [hx, wordX v hv q hq]
  have positions : ∀ x ∈ drawingPositions st'.1, OldPlace T st' x →
      x ∈ drawingPositions st.1 ∧ x.1 ∉ pairs.map Prod.snd ∧ OldPlace T st x := by
    intro x hx old
    obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
    rcases names' e he with ⟨heS, heP, hw⟩ | hphys
    · refine ⟨mem_drawingPositions heS (by rw [← hw]; exact List.mem_range.mp hjr), heP, ?_⟩
      obtain ⟨c, hc, hold⟩ := old
      exact ⟨c, by rw [← hw]; exact hc, hold⟩
    · exfalso
      obtain ⟨c, hc, hold⟩ := old
      exact hphys c (List.mem_of_getElem? hc) hold
  have placeOff : ∀ x : ℕ × ℕ, x.1 ∉ pairs.map Prod.snd → renamePlace ρ x = x := fun x hx => by
    unfold renamePlace
    rw [ρoff x.1 hx]
  -- the nodes
  have memS : ∀ v ∈ st.1.2.2, v ∈ R ∨ v ∈ X := fun v hv => List.mem_append.mp (hn.subset hv)
  have inS : ∀ v ∈ X, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  -- the labelled segments of a renamed port
  have labelρ : ∀ v ∈ X, ∀ q ∈ v.2, (∀ l, v.1 ≠ .inl l) ∨ (∃ c ∈ macroWord st.1 q.1, c.1 ∈ T.oldLetters) →
      portLabels st' (ρ q.1, q.2) = portLabels st q := fun v hv q hq hqo =>
    mergeLike_portLabels T hstr hwir nd ok hv hq hqo
  -- a passage of the drawing is a passage of the new drawing, up to the identification
  have mapPasses : ∀ x y, Relation.EqvGen (Passes T listOne tsrc st) x y →
      Relation.EqvGen (Passes T listOne tsrc st') (renamePlace ρ x) (renamePlace ρ y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        obtain ⟨ox, oy, v, hv, hp⟩ := hxy
        rcases memS v hv with hR | hX'
        · obtain ⟨notOwner, notPass, strips⟩ := kinds v hR
          rcases hp with ⟨recipe, hrec, -⟩ | ⟨yIn, yOut, k, hvk, rfl, rfl, -⟩
          · exact absurd hrec (notOwner recipe)
          · rcases hvk with ⟨s, legIn, legOut, rfl⟩ | ⟨g, -, -, rfl⟩
            · have hpair := strips s legIn yIn yOut legOut rfl
              have e₁ : ρ yOut = yIn := ρsnd _ hpair
              have e₂ : ρ yIn = yIn := ρoff yIn (apart _ hpair)
              have : renamePlace ρ (yIn, k) = renamePlace ρ (yOut, k) := by
                unfold renamePlace
                rw [e₁, e₂]
              rw [this]
              exact Relation.EqvGen.refl _
            · exact absurd rfl (notPass g)
        · obtain ⟨⟨qx, hqx, ex⟩, ⟨qy, hqy, ey⟩⟩ := passesAt_ports T listOne tsrc hp
          exact Relation.EqvGen.rel _ _ ⟨(oldX v hX' qx hqx x ex.symm).mpr ox,
            (oldX v hX' qy hqy y ey.symm).mpr oy, renameNode ρ v, inS' v hX',
            passesAt_rename ρ (wordX v hX') prog hp⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  -- the origin of a letter without events is the letter itself
  have origin : ∀ x z, MoveOrigin [] x z → z = x := by
    intro x z hz
    rcases hz with ⟨-, rfl⟩ | ⟨ht, -⟩
    · rfl
    · exfalso
      cases ht with
      | single h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
      | tail _ h =>
          obtain ⟨ev, hev, -⟩ := h
          exact absurd hev List.not_mem_nil
  -- an old start of a kept node of the new drawing is a start of the node it renames, renamed
  have startKept : ∀ v ∈ X, ∀ x ∈ nodeStartsAt T listOne tsrc st' (renameNode ρ v), OldPlace T st' x →
      ∃ y ∈ nodeStartsAt T listOne tsrc st v, OldPlace T st y ∧ x = renamePlace ρ y := by
    intro v hv x hx old
    obtain ⟨v₁, ports⟩ := v
    cases v₁ with
    | inr recipe =>
        rw [nodeStartsAt_rename ρ (wordX _ hv) (fun q hq => labelρ _ hv q hq (Or.inl fun l h => by cases h))
          prog] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, hyq⟩ := mem_nodeStartsAt T listOne tsrc hy
        exact ⟨y, hy, (oldX _ hv q hq y (mem_portPlaces hyq).1).mp old, rfl⟩
    | inl l =>
        simp only [nodeStartsAt, renameNode] at hx ⊢
        split_ifs at hx ⊢ with hl
        · exact absurd hx List.not_mem_nil
        · obtain ⟨q', hq', hxq⟩ := List.mem_flatMap.mp hx
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
          obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hxq
          have hz₁ : z.1 ∈ portPlaces st' (ρ q.1, q.2) := (List.of_mem_zip hz).1
          rw [portPlaces_rename ρ (wordX _ hv q hq)] at hz₁
          obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hz₁
          have hxz : x = z.1 := by
            split_ifs at hzx
            exact (Option.some.inj hzx).symm
          have oy : OldPlace T st y := by
            rw [← oldX _ hv q hq y (mem_portPlaces hy).1, hyz, ← hxz]
            exact old
          have hqo : ∃ c ∈ macroWord st.1 q.1, c.1 ∈ T.oldLetters := by
            obtain ⟨c, hc, hold⟩ := oy
            rw [(mem_portPlaces hy).1] at hc
            exact ⟨c, List.mem_of_getElem? hc, hold⟩
          rw [leavingPlaces_rename ρ (wordX _ hv q hq) (labelρ _ hv q hq (Or.inr hqo))] at hxq
          obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hxq
          refine ⟨y', List.mem_flatMap.mpr ⟨q, hq, hy'⟩, ?_, rfl⟩
          obtain ⟨z', hz', hzy'⟩ := List.mem_filterMap.mp hy'
          have hy'z : y' = z'.1 := by
            split_ifs at hzy'
            exact (Option.some.inj hzy').symm
          have hy'q : y' ∈ portPlaces st q := by rw [hy'z]; exact (List.of_mem_zip hz').1
          rw [← oldX _ hv q hq y' (mem_portPlaces hy'q).1]
          exact old
  refine ⟨fun x hx old _ => ?_, fun x hx y hy ox oy zx zy hzx hzy hz => ?_, ?_, fun hs => ?_⟩
  · -- the labelled old letters are letters of the drawing with their labels
    obtain ⟨hxs, -, ox⟩ := positions x hx old
    exact ⟨x, Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩, hxs, ox, label x⟩
  · -- the passages of the drawing are passages of the new drawing
    rw [origin x zx hzx, origin y zy hzy] at hz
    obtain ⟨-, hxS, -⟩ := positions x hx ox
    obtain ⟨-, hyS, -⟩ := positions y hy oy
    have h := mapPasses x y hz
    rwa [placeOff x hxS, placeOff y hyS] at h
  · -- every old start of the new state is a start of the state with its label, read at `b` for a merged `a`
    classical
    have startSnd : ∀ x ∈ oldStarts T listOne tsrc st', x.1 ∉ pairs.map Prod.snd := by
      intro x hx
      obtain ⟨hxs, old⟩ := List.mem_filter.mp hx
      rw [nodeStartPlaces_eq] at hxs
      obtain ⟨v', hv', hxv⟩ := List.mem_flatMap.mp hxs
      rcases nodes' v' hv' with ⟨v, -, rfl⟩ | hN
      · obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxv
        obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
        rw [(mem_portPlaces hxq).1]
        exact mergeRename_not_snd pairs apart q₀.1
      · exact (newStarts v' hN x hxv (of_decide_eq_true old)).2
    have injF : ∀ p ∈ pairs, ∀ p' ∈ pairs, p.1 = p'.1 → p = p' := fun p hp p' hp' h =>
      List.inj_on_of_nodup_map (List.nodup_append.mp nd).1 hp hp' h
    have key : ∀ w y, (if w ∈ oldStarts T listOne tsrc st then some w else
        (pairs.find? fun p => p.1 = w.1).bind fun p =>
          if (p.2, w.2) ∈ oldStarts T listOne tsrc st then some (p.2, w.2) else none) = some y →
        (w ∈ oldStarts T listOne tsrc st ∧ y = w) ∨
          ∃ p ∈ pairs, p.1 = w.1 ∧ y = (p.2, w.2) ∧ (p.2, w.2) ∈ oldStarts T listOne tsrc st := by
      intro w y hw
      by_cases h₁ : w ∈ oldStarts T listOne tsrc st
      · rw [ite_eq_left h₁] at hw
        exact Or.inl ⟨h₁, (Option.some.inj hw).symm⟩
      · rw [ite_eq_right h₁] at hw
        cases hfind : pairs.find? (fun p => p.1 = w.1) with
        | none =>
            rw [hfind] at hw
            cases hw
        | some p =>
            rw [hfind, Option.bind_some] at hw
            by_cases h₂ : (p.2, w.2) ∈ oldStarts T listOne tsrc st
            · rw [ite_eq_left h₂] at hw
              exact Or.inr ⟨p, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind,
                (Option.some.inj hw).symm, h₂⟩
            · rw [ite_eq_right h₂] at hw
              cases hw
    refine ⟨fun x => if x ∈ oldStarts T listOne tsrc st then some x else
      (pairs.find? fun p => p.1 = x.1).bind fun p =>
        if (p.2, x.2) ∈ oldStarts T listOne tsrc st then some (p.2, x.2) else none, ?_, ?_, ?_⟩
    · intro x _ y hy
      rcases key x y hy with ⟨h₁, hyx⟩ | ⟨p, hp, hp1, hyx, hp2⟩
      · rw [hyx]
        exact ⟨h₁, label x⟩
      · rw [hyx]
        refine ⟨hp2, ?_⟩
        rcases (ok p hp).2 with hr | ⟨phys, -, -⟩
        · rw [label x]
          unfold positionLabel
          dsimp only
          rw [← hp1, hr]
        · exfalso
          obtain ⟨-, old⟩ := List.mem_filter.mp hp2
          obtain ⟨c, hc, hold⟩ := of_decide_eq_true old
          rw [(ok p hp).1] at hc
          exact phys c (List.mem_of_getElem? hc) hold
    · intro x hx x' hx' y hy hy'
      have hxS := startSnd x hx
      have hx'S := startSnd x' hx'
      rcases key x y hy with ⟨-, hyx⟩ | ⟨p, hp, hp1, hyx, -⟩ <;>
        rcases key x' y hy' with ⟨-, hyx'⟩ | ⟨p', hp', hp1', hyx', -⟩
      · exact hyx.symm.trans hyx'
      · have hx1 : x.1 = p'.2 := by rw [← hyx, hyx']
        exact absurd (hx1 ▸ List.mem_map_of_mem hp') hxS
      · have hx1 : x'.1 = p.2 := by rw [← hyx', hyx]
        exact absurd (hx1 ▸ List.mem_map_of_mem hp) hx'S
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hyx.symm.trans hyx')
        obtain rfl := injS p hp p' hp' h₁
        exact Prod.ext (hp1.symm.trans hp1') h₂
    · intro x hx hnone
      exfalso
      obtain ⟨hxs, old⟩ := List.mem_filter.mp hx
      have old' : OldPlace T st' x := of_decide_eq_true old
      rw [nodeStartPlaces_eq] at hxs
      obtain ⟨v', hv', hxv⟩ := List.mem_flatMap.mp hxs
      rcases nodes' v' hv' with ⟨v, hvX, rfl⟩ | hN
      · obtain ⟨y, hy, oy, rfl⟩ := startKept v hvX x hxv old'
        have hyst : y ∈ oldStarts T listOne tsrc st := List.mem_filter.mpr ⟨by
          rw [nodeStartPlaces_eq]
          exact List.mem_flatMap.mpr ⟨v, inS v hvX, hy⟩, decide_eq_true oy⟩
        by_cases yS : y.1 ∈ pairs.map Prod.snd
        · obtain ⟨p, hp, hpy⟩ := List.mem_map.mp yS
          have e : renamePlace ρ y = (p.1, y.2) := by
            unfold renamePlace
            rw [← hpy, ρsnd p hp]
          rw [e] at hnone
          dsimp only at hnone
          by_cases h₁ : (p.1, y.2) ∈ oldStarts T listOne tsrc st
          · rw [ite_eq_left h₁] at hnone
            cases hnone
          · rw [ite_eq_right h₁] at hnone
            cases hfind : pairs.find? (fun p' => p'.1 = (p.1, y.2).1) with
            | none =>
                have := List.find?_eq_none.mp hfind p hp
                simp at this
            | some p' =>
                rw [hfind, Option.bind_some] at hnone
                have hp'1 : p'.1 = p.1 := by simpa using List.find?_some hfind
                obtain rfl := injF p' (List.mem_of_find?_eq_some hfind) p hp hp'1
                have hin : (p'.2, (p'.1, y.2).2) ∈ oldStarts T listOne tsrc st := by
                  show (p'.2, y.2) ∈ oldStarts T listOne tsrc st
                  rw [hpy]
                  exact hyst
                rw [ite_eq_left hin] at hnone
                cases hnone
        · rw [placeOff y yS] at hnone
          dsimp only at hnone
          rw [ite_eq_left hyst] at hnone
          cases hnone
      · have hxst := (newStarts v' hN x hxv old').1
        dsimp only at hnone
        rw [ite_eq_left hxst] at hnone
        cases hnone
  · -- the strips are renamed strips whose `Y` ribbons keep their replays
    intro v' hv' sh legIn yIn yOut legOut hst
    rcases nodes' v' hv' with ⟨v, hvX, rfl⟩ | hN
    · obtain ⟨legIn₀, yIn₀, yOut₀, legOut₀, rfl, h₁, h₂⟩ := renameNode_eq_stripNode hst
      have replY : ∀ e, (e = yIn₀ ∨ e = yOut₀) →
          replayRecord (startsLabelled st.strands) st.wiring (ρ e) =
            replayRecord (startsLabelled st.strands) st.wiring e := by
        intro e he
        by_cases eS : e ∈ pairs.map Prod.snd
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp eS
          rw [ρsnd p hp]
          rcases (ok p hp).2 with hr | ⟨-, -, strips⟩
          · exact hr.symm
          · exfalso
            obtain ⟨n₁, n₂⟩ := strips _ hvX sh legIn₀ yIn₀ yOut₀ legOut₀ rfl
            rcases he with h | h
            · exact n₁ h.symm
            · exact n₂ h.symm
        · rw [ρoff e eS]
      rw [repl, repl, ← h₁, ← h₂, replY yIn₀ (Or.inl rfl), replY yOut₀ (Or.inr rfl)]
      exact hs _ (inS _ hvX) sh legIn₀ yIn₀ yOut₀ legOut₀ rfl
    · exact absurd hst ((newKinds v' hN).2 sh legIn yIn yOut legOut)

/-- **A step that merges ribbons, removes a region and adds coupons keeps the owner labels**
(Lemma 14.34): every owner of
the new drawing renames an owner that the step keeps, and reads the labelled segments of its ports. -/
theorem mergeLike_owners (st st' : MacroState) (X N : List MacroVertex) (pairs : List (ℕ × ℕ))
    (inS : ∀ v ∈ X, v ∈ st.1.2.2)
    (nodes' : ∀ v' ∈ st'.1.2.2, (∃ v ∈ X, v' = renameNode (mergeRename pairs) v) ∨ v' ∈ N)
    (prog : st'.1.1 = st.1.1) (hstr : st'.strands = st.strands) (hwir : st'.wiring = st.wiring)
    (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) (ok : ∀ p ∈ pairs, MergedPairLabels T st X p)
    (newOwners : ∀ v ∈ N, ∀ recipe, v.1 ≠ .inr recipe) (hs : OwnerLabels listOne tsrc st) :
    OwnerLabels listOne tsrc st' := by
  intro v' hv' recipe hrec
  rcases nodes' v' hv' with ⟨v, hvX, rfl⟩ | hN
  · have hv1 : v.1 = .inr recipe := hrec
    have hpl : (renameNode (mergeRename pairs) v).2.flatMap (portLabels st') = v.2.flatMap (portLabels st) := by
      show (v.2.map fun q => (mergeRename pairs q.1, q.2)).flatMap _ = _
      rw [List.flatMap_map]
      exact List.flatMap_congr fun q hq =>
        mergeLike_portLabels T hstr hwir nd ok hvX hq (Or.inl fun l h => by rw [hv1] at h; cases h)
    rw [hpl, prog]
    exact hs v (inS v hvX) recipe hv1
  · exact absurd hrec (newOwners v' hN recipe)

variable {T} in
/-- **A step that merges ribbons, removes a region and adds coupons keeps the replay facts**: it keeps the record,
every ribbon of the new drawing is a ribbon of the drawing with its word or carries letters that are not old, every
kept node reads its ports, renamed, with their words, and the new nodes are no owner and no strip. -/
theorem LabelReplay.merge_like {st st' : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw)
    {X N : List MacroVertex} {pairs : List (ℕ × ℕ)} (inS : ∀ v ∈ X, v ∈ st.1.2.2)
    (nodes' : ∀ v' ∈ st'.1.2.2, (∃ v ∈ X, v' = renameNode (mergeRename pairs) v) ∨ v' ∈ N)
    (names' : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ macroWord st'.1 e = macroWord st.1 e) ∨
      (macroWord st'.1 e ≠ [] ∧ ∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters))
    (wordX : ∀ v ∈ X, ∀ q ∈ v.2, macroWord st'.1 (mergeRename pairs q.1) = macroWord st.1 q.1)
    (hstr : st'.strands = st.strands) (hwir : st'.wiring = st.wiring)
    (newKinds : ∀ v ∈ N, (∀ recipe, v.1 ≠ .inr recipe) ∧ ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v ≠ stripNode (T.strip sh) legIn yIn yOut legOut) :
    LabelReplay T st' Lw where
  replays := fun e he hold => by
    rcases names' e he with ⟨heS, hw⟩ | ⟨ne, phys⟩
    · rw [hw] at hold ⊢
      exact h.replays e heS hold
    · exfalso
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ ne
      exact phys c hc (hold c hc)
  lengths := fun e => by
    rw [hstr, hwir]
    exact h.lengths e
  owners := fun u hu recipe hr q hq a ha => by
    rcases nodes' u hu with ⟨v, hvX, rfl⟩ | hN
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      change a ∈ macroWord st'.1 (mergeRename pairs q₀.1) at ha
      rw [wordX v hvX q₀ hq₀] at ha
      exact h.owners v (inS v hvX) recipe hr q₀ hq₀ a ha
    · exact absurd hr ((newKinds u hN).1 recipe)
  strip_ys := fun v' hv' sh legIn yIn yOut legOut hvs => by
    rcases nodes' v' hv' with ⟨v, hvX, rfl⟩ | hN
    · obtain ⟨legIn₀, yIn₀, yOut₀, legOut₀, rfl, h₁, h₂⟩ := renameNode_eq_stripNode hvs
      obtain ⟨o₁, o₂⟩ := h.strip_ys _ (inS _ hvX) sh legIn₀ yIn₀ yOut₀ legOut₀ rfl
      rw [← h₁, ← h₂]
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · rw [wordX _ hvX (yIn₀, false) (by simp [stripNode])] at ha
        exact o₁ a ha
      · rw [wordX _ hvX (yOut₀, true) (by simp [stripNode])] at ha
        exact o₂ a ha
    · exact absurd hvs ((newKinds v' hN).2 sh legIn yIn yOut legOut)

end ReplayTable

end SymPlGH.Record.Direct
