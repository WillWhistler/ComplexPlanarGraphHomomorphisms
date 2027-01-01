module

public import SymPlGH.Even.Direct.CloseCarries
public import SymPlGH.Even.Direct.MergeWell
public import SymPlGH.Even.Direct.NodeStartLeaving
public import SymPlGH.Even.Direct.LabelCarryOn

/-!
# The labels through a merge of ribbons

Lemmas 14.8, 14.9, 14.23 and 14.34. A merge removes a
region of the drawing with its internal ribbons and identifies each ribbon `b` of a list of pairs `(a, b)` with `a`
(`Macro.mergeRegion`), without events: the contraction of a stem (Section 14) and the merge of a two-leg COPY node
(Lemma 14.9). A node the merge keeps reads the same places renamed, so its passages and its starts are those of the node
it renames (`passesAt_rename`, `nodeStartsAt_rename`). When each merged pair has one word, and either one labelled
replay or letters that are not old read by coupons only (`MergedPairLabels`), and every strip of the region passes the
letters of one merged pair, the merge carries the labels (`mergeRegion_labels`): a strip of the region passes a letter
of `b` to the same letter of `a`, which the merge identifies. The merge of a two-leg COPY node after the black bigon
move is the merge of one pair of ribbons of the host letter (`ReplayTable.mergeHostCopy_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The place of a letter after a renaming of the ribbons. -/
def renamePlace (σ : ℕ → ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (σ x.1, x.2)

/-- The port places of a renamed port are the renamed port places. -/
theorem portPlaces_rename {p p' : MacroState} (σ : ℕ → ℕ) {q : ℕ × Bool}
    (h : macroWord p'.1 (σ q.1) = macroWord p.1 q.1) :
    portPlaces p' (σ q.1, q.2) = (portPlaces p q).map (renamePlace σ) := by
  unfold portPlaces
  dsimp only
  rw [h]
  split_ifs <;> simp [renamePlace]

/-- The port places of renamed ports are the renamed port places. -/
theorem flatMap_portPlaces_rename {p p' : MacroState} (σ : ℕ → ℕ) {ports : List (ℕ × Bool)}
    (hw : ∀ q ∈ ports, macroWord p'.1 (σ q.1) = macroWord p.1 q.1) :
    (ports.map fun q => (σ q.1, q.2)).flatMap (portPlaces p') = (ports.flatMap (portPlaces p)).map (renamePlace σ) := by
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun q hq => portPlaces_rename σ (hw q hq)

/-- **The leaving places of a port read under another name are renamed**, when the port keeps its word and its
labelled segments. -/
theorem leavingPlaces_rename {p p' : MacroState} (σ : ℕ → ℕ) {q : ℕ × Bool}
    (hw : macroWord p'.1 (σ q.1) = macroWord p.1 q.1) (hl : portLabels p' (σ q.1, q.2) = portLabels p q) :
    ((portPlaces p' (σ q.1, q.2)).zip (portLabels p' (σ q.1, q.2))).filterMap
        (fun z => if z.2.2.2 then some z.1 else none) =
      (((portPlaces p q).zip (portLabels p q)).filterMap fun z => if z.2.2.2 then some z.1 else none).map
        (renamePlace σ) := by
  rw [portPlaces_rename σ hw, hl, List.zip_map_left, List.filterMap_map, List.map_filterMap]
  congr 1
  funext z
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
  split <;> rfl

/-- The labelled segments of a port read only the labelled replay of its ribbon. -/
theorem portLabels_of_replay {p : MacroState} {e e' : ℕ}
    (h : replayRecord (startsLabelled p.strands) p.wiring e' = replayRecord (startsLabelled p.strands) p.wiring e)
    (b : Bool) : portLabels p (e', b) = portLabels p (e, b) := by
  unfold portLabels
  rw [h]

/-- A node of a merged drawing renames a node the merge keeps. -/
theorem Macro.mem_nodes_mergeRegion {m : Macro} {R X : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)}
    (hn : m.2.2.Perm (R ++ X)) {v' : MacroVertex} (hv' : v' ∈ (m.mergeRegion R I pairs).2.2) :
    ∃ v ∈ X, v' = renameNode (mergeRename pairs) v := by
  have hX : (eraseAll m.2.2 R).Perm X := by
    have := eraseAll_perm R hn
    rwa [eraseAll_append_left] at this
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
  exact ⟨v, hX.subset hv, rfl⟩

/-- A node the merge keeps is a node of the merged drawing, renamed. -/
theorem Macro.renameNode_mem_mergeRegion {m : Macro} {R X : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)}
    (hn : m.2.2.Perm (R ++ X)) {v : MacroVertex} (hv : v ∈ X) :
    renameNode (mergeRename pairs) v ∈ (m.mergeRegion R I pairs).2.2 := by
  have hX : (eraseAll m.2.2 R).Perm X := by
    have := eraseAll_perm R hn
    rwa [eraseAll_append_left] at this
  exact List.mem_map_of_mem (hX.symm.subset hv)

/-- **A ribbon outside the internal ribbons keeps its word under its merged name**, when each merged pair has one
word. -/
theorem Macro.macroWord_mergeRegion_rename (m : Macro) (R : List MacroVertex) {I : List ℕ} {pairs : List (ℕ × ℕ)}
    (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) (fstI : ∀ p ∈ pairs, p.1 ∉ I)
    (words : ∀ p ∈ pairs, macroWord m p.2 = macroWord m p.1) {e : ℕ} (eI : e ∉ I) :
    macroWord (m.mergeRegion R I pairs) (mergeRename pairs e) = macroWord m e := by
  have apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd := fun p hp h =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hp) _ h rfl
  by_cases eS : e ∈ pairs.map Prod.snd
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp eS
    rw [mergeRename_snd pairs nd p hp, Macro.macroWord_mergeRegion m R I pairs p.1 (fstI p hp) (apart p hp),
      words p hp]
  · rw [mergeRename_off_snd pairs e eS, Macro.macroWord_mergeRegion m R I pairs e eI eS]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

variable {T listOne tsrc}

/-- **A renamed node passes the renamed letters** when it keeps the words of its ports and the word program. -/
theorem passesAt_rename {p p' : MacroState} (σ : ℕ → ℕ) {v : MacroVertex}
    (hw : ∀ q ∈ v.2, macroWord p'.1 (σ q.1) = macroWord p.1 q.1) (hprog : p'.1.1 = p.1.1) {x y : ℕ × ℕ}
    (h : PassesAt T listOne tsrc p v x y) :
    PassesAt T listOne tsrc p' (renameNode σ v) (renamePlace σ x) (renamePlace σ y) := by
  rcases h with ⟨recipe, hrec, j, j', hx, hy, hc⟩ | ⟨yIn, yOut, k, hv, rfl, rfl, hk⟩
  · have e : (renameNode σ v).2.flatMap (portPlaces p') = (v.2.flatMap (portPlaces p)).map (renamePlace σ) :=
      flatMap_portPlaces_rename σ hw
    refine Or.inl ⟨recipe, hrec, j, j', ?_, ?_, ?_⟩
    · rw [e, List.getElem?_map, hx]
      rfl
    · rw [e, List.getElem?_map, hy]
      rfl
    · rw [hprog]
      exact hc
  · rcases hv with ⟨s, legIn, legOut, rfl⟩ | ⟨g, rfl, rfl, rfl⟩
    · have hk' : k < (macroWord p'.1 (σ yIn)).length := by
        rw [hw (yIn, false) (by simp [stripNode])]
        exact hk
      exact Or.inr ⟨σ yIn, σ yOut, k, Or.inl ⟨s, σ legIn, σ legOut, by simp [renameNode, stripNode]⟩, rfl, rfl,
        hk'⟩
    · have hk' : k < (macroWord p'.1 (σ g.yIn)).length := by
        rw [hw (g.yIn, false) (by simp [hostPassNode])]
        exact hk
      exact Or.inr ⟨σ g.yIn, σ g.yOut, k, Or.inr ⟨⟨σ g.hostIn, σ g.segIn, σ g.segOut, σ g.hostOut, σ g.yIn,
        σ g.yOut⟩, rfl, rfl, by simp [renameNode, hostPassNode]⟩, rfl, rfl, hk'⟩

/-- **A renamed node starts strands at the renamed places** when it keeps the words and the labelled segments of its
ports and the word program. -/
theorem nodeStartsAt_rename {p p' : MacroState} (σ : ℕ → ℕ) :
    ∀ {v : MacroVertex}, (∀ q ∈ v.2, macroWord p'.1 (σ q.1) = macroWord p.1 q.1) →
      (∀ q ∈ v.2, portLabels p' (σ q.1, q.2) = portLabels p q) → p'.1.1 = p.1.1 →
      nodeStartsAt T listOne tsrc p' (renameNode σ v) = (nodeStartsAt T listOne tsrc p v).map (renamePlace σ)
  | (.inl l, ports), hw, hl, _ => by
      simp only [nodeStartsAt, renameNode]
      split_ifs
      · rfl
      · rw [List.flatMap_map, List.map_flatMap]
        exact List.flatMap_congr fun q hq => leavingPlaces_rename σ (hw q hq) (hl q hq)
  | (.inr recipe, ports), hw, hl, hprog => by
      have e₁ : (ports.map fun q => (σ q.1, q.2)).flatMap (portPlaces p') =
          (ports.flatMap (portPlaces p)).map (renamePlace σ) := flatMap_portPlaces_rename σ hw
      have e₂ : (ports.map fun q => (σ q.1, q.2)).flatMap (portLabels p') = ports.flatMap (portLabels p) := by
        rw [List.flatMap_map]
        exact List.flatMap_congr hl
      simp only [nodeStartsAt, renameNode, e₁, e₂, List.length_map, hprog, List.map_filterMap, List.getElem?_map]
      congr 1
      exact List.filter_congr fun j _ => decide_eq_decide.mpr (by simp only [e₁, e₂, List.length_map, hprog])

variable (T)

/-- **The facts of a merged pair `(a, b)` for the labels**: the two ribbons carry one word, and either one labelled
replay, or letters that are not old with only coupons among the kept nodes `X` reading `b` and no strip among them
reading `b` as a `Y` ribbon. -/
def MergedPairLabels (st : MacroState) (X : List MacroVertex) (p : ℕ × ℕ) : Prop :=
  macroWord st.1 p.2 = macroWord st.1 p.1 ∧
    (replayRecord (startsLabelled st.strands) st.wiring p.2 = replayRecord (startsLabelled st.strands) st.wiring p.1 ∨
      (∀ c ∈ macroWord st.1 p.1, c.1 ∉ T.oldLetters) ∧ (∀ v ∈ X, ∀ q ∈ v.2, q.1 = p.2 → ∃ l, v.1 = .inl l) ∧
        ∀ v ∈ X, ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
          yIn ≠ p.2 ∧ yOut ≠ p.2)

/-- **The labelled segments of a renamed port** of a node the merge keeps are those of the port: a port read at `b`
of a merged pair `(a, b)` reads `a`, which has the replay of `b`, unless only coupons read `b` and the port carries no
old letter. -/
theorem mergeRegion_portLabels (st : MacroState) (R : List MacroVertex) {X : List MacroVertex} (I : List ℕ)
    {pairs : List (ℕ × ℕ)} (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (ok : ∀ p ∈ pairs, MergedPairLabels T st X p) {v : MacroVertex} (hv : v ∈ X) {q : ℕ × Bool} (hq : q ∈ v.2)
    (hqo : (∀ l, v.1 ≠ .inl l) ∨ ∃ c ∈ macroWord st.1 q.1, c.1 ∈ T.oldLetters) :
    portLabels (st.afterMove (st.1.mergeRegion R I pairs) []) (mergeRename pairs q.1, q.2) = portLabels st q := by
  have hw : (st.afterMove (st.1.mergeRegion R I pairs) []).wiring = st.wiring := by
    rw [MacroState.wiring_afterMove, List.append_nil]
  have hl : ∀ q', portLabels (st.afterMove (st.1.mergeRegion R I pairs) []) q' = portLabels st q' :=
    portLabels_congr rfl hw
  rw [hl]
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

variable (listOne tsrc)

/-- **A merge of ribbons keeps the labels** (Section 14): a step without events that removes a region
of coupons and strips with its internal ribbons, which carry no old letter and which only the region reads, and merges
pairs of ribbons with the facts of `MergedPairLabels`, every strip of the region passing the letters of one pair.
Every old letter of the new drawing is a letter of the drawing with its label, every passage of the drawing is a
passage of the new drawing up to the identification, the starts are those of the state, and the strips keep their
replays: the items of the per-writer template for a step outside region form. -/
theorem mergeRegion_labels (st : MacroState) (R X : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hn : st.1.2.2.Perm (R ++ X))
    (kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ pairs)
    (outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ I) (physI : ∀ e ∈ I, ∀ c ∈ macroWord st.1 e, c.1 ∉ T.oldLetters)
    (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) (fstI : ∀ p ∈ pairs, p.1 ∉ I)
    (ok : ∀ p ∈ pairs, MergedPairLabels T st X p) :
    OriginsInDrawing T st (st.afterMove (st.1.mergeRegion R I pairs) []) [] ∧
      OriginJoins T listOne tsrc st (st.afterMove (st.1.mergeRegion R I pairs) []) [] ∧
      NewNodeStarts T listOne tsrc st (st.afterMove (st.1.mergeRegion R I pairs) []) ∧
      (StripLabels T st → StripLabels T (st.afterMove (st.1.mergeRegion R I pairs) [])) := by
  set ρ := mergeRename pairs with hρ
  set st' := st.afterMove (st.1.mergeRegion R I pairs) [] with hst'
  have ndS : (pairs.map Prod.snd).Nodup := (List.nodup_append.mp nd).2.1
  have apart : ∀ p ∈ pairs, p.1 ∉ pairs.map Prod.snd := fun p hp h =>
    (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem hp) _ h rfl
  have ρsnd : ∀ p ∈ pairs, ρ p.2 = p.1 := fun p hp => mergeRename_snd pairs nd p hp
  have ρoff : ∀ e, e ∉ pairs.map Prod.snd → ρ e = e := fun e he => mergeRename_off_snd pairs e he
  have injS : ∀ p ∈ pairs, ∀ p' ∈ pairs, p.2 = p'.2 → p = p' := fun p hp p' hp' h =>
    List.inj_on_of_nodup_map ndS hp hp' h
  -- the words, the labels and the old letters
  have word' : ∀ e, e ∉ I → e ∉ pairs.map Prod.snd → macroWord st'.1 e = macroWord st.1 e := fun e eI eS =>
    Macro.macroWord_mergeRegion st.1 R I pairs e eI eS
  have wordρ : ∀ e, e ∉ I → macroWord st'.1 (ρ e) = macroWord st.1 e := fun e eI =>
    Macro.macroWord_mergeRegion_rename st.1 R nd fstI (fun p hp => (ok p hp).1) eI
  have repl : ∀ y, replayRecord (startsLabelled st'.strands) st'.wiring y =
      replayRecord (startsLabelled st.strands) st.wiring y := fun y => by
    simp only [hst', MacroState.afterMove, MacroState.strands, MacroState.wiring, List.append_nil]
  have label : ∀ x, positionLabel st' x = positionLabel st x := fun x => by
    unfold positionLabel
    rw [repl]
  have oldρ : ∀ x, x.1 ∉ I → (OldPlace T st' (renamePlace ρ x) ↔ OldPlace T st x) := fun x hx => by
    unfold OldPlace renamePlace
    rw [wordρ x.1 hx]
  have oldNotI : ∀ x, OldPlace T st x → x.1 ∉ I := fun x ⟨c, hc, hold⟩ hxI =>
    physI x.1 hxI c (List.mem_of_getElem? hc) hold
  have names' : ∀ e ∈ st'.1.2.1.map Prod.fst, e ∈ st.1.2.1.map Prod.fst ∧ e ∉ I ∧ e ∉ pairs.map Prod.snd :=
    fun e he => (Macro.mem_names_mergeRegion st.1 R I pairs e).mp he
  have positions : ∀ x ∈ drawingPositions st'.1, x ∈ drawingPositions st.1 ∧ x.1 ∉ I ∧
      x.1 ∉ pairs.map Prod.snd := by
    intro x hx
    obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hjr, rfl⟩ := List.mem_map.mp hj
    obtain ⟨heS, heI, heP⟩ := names' e he
    exact ⟨mem_drawingPositions heS (by rw [← word' e heI heP]; exact List.mem_range.mp hjr), heI, heP⟩
  have placeOff : ∀ x : ℕ × ℕ, x.1 ∉ pairs.map Prod.snd → renamePlace ρ x = x := fun x hx => by
    unfold renamePlace
    rw [ρoff x.1 hx]
  -- the nodes
  have nodes' : ∀ v' ∈ st'.1.2.2, ∃ v ∈ X, v' = renameNode ρ v := fun v' hv' => Macro.mem_nodes_mergeRegion hn hv'
  have inS' : ∀ v ∈ X, renameNode ρ v ∈ st'.1.2.2 := fun v hv => Macro.renameNode_mem_mergeRegion hn hv
  have memS : ∀ v ∈ st.1.2.2, v ∈ R ∨ v ∈ X := fun v hv => List.mem_append.mp (hn.subset hv)
  have inS : ∀ v ∈ X, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  have wordX : ∀ v ∈ X, ∀ q ∈ v.2, macroWord st'.1 (ρ q.1) = macroWord st.1 q.1 :=
    fun v hv q hq => wordρ q.1 (outside v hv q hq)
  have prog : st'.1.1 = st.1.1 := rfl
  -- the labelled segments of a renamed port
  have labelρ : ∀ v ∈ X, ∀ q ∈ v.2, (∀ l, v.1 ≠ .inl l) ∨ (∃ c ∈ macroWord st.1 q.1, c.1 ∈ T.oldLetters) →
      portLabels st' (ρ q.1, q.2) = portLabels st q := fun v hv q hq hqo =>
    T.mergeRegion_portLabels st R I nd ok hv hq hqo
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
        · exact Relation.EqvGen.rel _ _ ⟨(oldρ x (oldNotI x ox)).mpr ox, (oldρ y (oldNotI y oy)).mpr oy,
            renameNode ρ v, inS' v hX', passesAt_rename ρ (wordX v hX') prog hp⟩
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
  -- an old start of a node of the new drawing is a start of the node it renames, renamed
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
        exact ⟨y, hy, (oldρ y (by rw [(mem_portPlaces hyq).1]; exact outside _ hv q hq)).mp old, rfl⟩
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
            have hyI : y.1 ∉ I := by rw [(mem_portPlaces hy).1]; exact outside _ hv q hq
            rw [← oldρ y hyI, hyz, ← hxz]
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
          rw [← oldρ y' (by rw [(mem_portPlaces hy'q).1]; exact outside _ hv q hq)]
          exact old
  refine ⟨fun x hx old _ => ?_, fun x hx y hy ox oy zx zy hzx hzy hz => ?_, ?_, fun hs => ?_⟩
  · -- the labelled old letters are letters of the drawing with their labels
    obtain ⟨hxs, hxI, hxS⟩ := positions x hx
    refine ⟨x, Or.inl ⟨fun _ h => absurd h List.not_mem_nil, rfl⟩, hxs, ?_, label x⟩
    rw [← oldρ x hxI, placeOff x hxS]
    exact old
  · -- the passages of the drawing are passages of the new drawing
    rw [origin x zx hzx, origin y zy hzy] at hz
    obtain ⟨-, -, hxS⟩ := positions x hx
    obtain ⟨-, -, hyS⟩ := positions y hy
    have h := mapPasses x y hz
    rwa [placeOff x hxS, placeOff y hyS] at h
  · -- every old start of the new state is a start of the state with its label, read at `b` for a merged `a`
    classical
    have startSnd : ∀ x ∈ oldStarts T listOne tsrc st', x.1 ∉ pairs.map Prod.snd := by
      intro x hx
      obtain ⟨hxs, -⟩ := List.mem_filter.mp hx
      rw [nodeStartPlaces_eq] at hxs
      obtain ⟨v', hv', hxv⟩ := List.mem_flatMap.mp hxs
      obtain ⟨v, -, rfl⟩ := nodes' v' hv'
      obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hxv
      obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hq
      rw [(mem_portPlaces hxq).1]
      exact mergeRename_not_snd pairs apart q₀.1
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
      obtain ⟨v, hvX, rfl⟩ := nodes' v' hv'
      obtain ⟨y, hy, oy, rfl⟩ := startKept v hvX x hxv old'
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
  · -- the strips are renamed strips whose `Y` ribbons keep their replays
    intro v' hv' sh legIn yIn yOut legOut hst
    obtain ⟨v, hvX, rfl⟩ := nodes' v' hv'
    obtain ⟨legIn₀, yIn₀, yOut₀, legOut₀, rfl, h₁, h₂⟩ := renameNode_eq_stripNode hst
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

/-- **A merge of ribbons keeps the owner labels** (Lemma 14.34): every owner of the new drawing
renames an owner the merge
keeps, and reads the labelled segments of its ports. -/
theorem ownerLabels_mergeRegion (st : MacroState) (R X : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hn : st.1.2.2.Perm (R ++ X)) (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (ok : ∀ p ∈ pairs, MergedPairLabels T st X p) (hs : OwnerLabels listOne tsrc st) :
    OwnerLabels listOne tsrc (st.afterMove (st.1.mergeRegion R I pairs) []) := by
  intro v' hv' recipe hrec
  obtain ⟨v, hvX, rfl⟩ := Macro.mem_nodes_mergeRegion hn hv'
  have hv1 : v.1 = .inr recipe := hrec
  have hpl : (renameNode (mergeRename pairs) v).2.flatMap
      (portLabels (st.afterMove (st.1.mergeRegion R I pairs) [])) = v.2.flatMap (portLabels st) := by
    show (v.2.map fun q => (mergeRename pairs q.1, q.2)).flatMap _ = _
    rw [List.flatMap_map]
    exact List.flatMap_congr fun q hq =>
      T.mergeRegion_portLabels st R I nd ok hvX hq (Or.inl fun l h => by rw [hv1] at h; cases h)
  rw [hpl]
  exact hs v (hn.symm.subset (List.mem_append_right _ hvX)) recipe hv1

variable {T} in
/-- **A merge of ribbons keeps the replay facts**: it writes no event, keeps every remaining name with its word, and
every node it keeps reads its ports, renamed, with their words. -/
theorem LabelReplay.mergeRegion {st : MacroState} {Lw : ℕ → LabelledWord} (h : LabelReplay T st Lw)
    {R X : List MacroVertex} {I : List ℕ} {pairs : List (ℕ × ℕ)} (hn : st.1.2.2.Perm (R ++ X))
    (outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ I) (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup)
    (fstI : ∀ p ∈ pairs, p.1 ∉ I) (words : ∀ p ∈ pairs, macroWord st.1 p.2 = macroWord st.1 p.1) :
    LabelReplay T (st.afterMove (st.1.mergeRegion R I pairs) []) Lw where
  replays := h.replays.mergeRegion _ _ _
  lengths := fun e => by
    rw [MacroState.wiring_afterMove, List.append_nil]
    exact h.lengths e
  owners := fun u hu recipe hr q hq a ha => by
    obtain ⟨v, hvX, rfl⟩ := Macro.mem_nodes_mergeRegion hn hu
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    change a ∈ macroWord (st.1.mergeRegion R I pairs) (mergeRename pairs q₀.1) at ha
    rw [Macro.macroWord_mergeRegion_rename st.1 R nd fstI words (outside v hvX q₀ hq₀)] at ha
    exact h.owners v (hn.symm.subset (List.mem_append_right _ hvX)) recipe hr q₀ hq₀ a ha
  strip_ys := fun v' hv' sh legIn yIn yOut legOut hvs => by
    obtain ⟨v, hvX, rfl⟩ := Macro.mem_nodes_mergeRegion hn hv'
    obtain ⟨legIn₀, yIn₀, yOut₀, legOut₀, rfl, h₁, h₂⟩ := renameNode_eq_stripNode hvs
    obtain ⟨o₁, o₂⟩ := h.strip_ys _ (hn.symm.subset (List.mem_append_right _ hvX)) sh legIn₀ yIn₀ yOut₀ legOut₀ rfl
    have yI : yIn₀ ∉ I := outside _ hvX (yIn₀, false) (by simp [stripNode])
    have yI' : yOut₀ ∉ I := outside _ hvX (yOut₀, true) (by simp [stripNode])
    rw [← h₁, ← h₂]
    change (∀ a ∈ macroWord (st.1.mergeRegion R I pairs) (mergeRename pairs yIn₀), a.1 ∈ T.oldLetters) ∧
      ∀ a ∈ macroWord (st.1.mergeRegion R I pairs) (mergeRename pairs yOut₀), a.1 ∈ T.oldLetters
    rw [Macro.macroWord_mergeRegion_rename st.1 R nd fstI words yI,
      Macro.macroWord_mergeRegion_rename st.1 R nd fstI words yI']
    exact ⟨o₁, o₂⟩

/-- **A merge of ribbons carries the labels on states whose strips carry equal replays, and the owner labels**
(Lemmas 14.8, 14.9, 14.23 and 14.34), when the facts of the merged pairs hold on such states. -/
theorem mergeRegion_carriesOwners (st : MacroState) (R X : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ))
    (hn : st.1.2.2.Perm (R ++ X))
    (kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ pairs)
    (outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ I) (physI : ∀ e ∈ I, ∀ c ∈ macroWord st.1 e, c.1 ∉ T.oldLetters)
    (nd : (pairs.map Prod.fst ++ pairs.map Prod.snd).Nodup) (fstI : ∀ p ∈ pairs, p.1 ∉ I)
    (ok : StripLabels T st → ∀ p ∈ pairs, MergedPairLabels T st X p) :
    CarriesLabelsOn T listOne tsrc st (st.afterMove (st.1.mergeRegion R I pairs) []) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (st.1.mergeRegion R I pairs) []) :=
  ⟨fun I3 => (CarriesLabels.of_moves (T.mergeRegion_labels listOne tsrc st R X I pairs hn kinds outside physI nd fstI
    (ok I3))).on I3, fun I3 hs => T.ownerLabels_mergeRegion listOne tsrc st R X I pairs hn nd (ok I3) hs⟩

/-- **The contraction of a stem carries the labels on states whose strips carry equal replays, keeps the replay facts
and carries the owner labels** (Lemmas 14.8, 14.23 and 14.34): the region of the stem, its COPY node of one leg, its
strips and its corner, goes with the legs of the stem, and the two host ribbons of the corner and the two `Y` ribbons of
each strip merge. The strips give each merged pair of `Y` ribbons one replay, and only coupons read the host ribbon. -/
theorem mergeStem_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (r₀ a b : ℕ)
    (L : List StripLink) (X : List MacroVertex) (hn : st.1.2.2.Perm (T.stemRegion s r₀ a b L ++ X))
    (nd : (a :: b :: (linkLegs r₀ L ++ L.flatMap fun l => [l.1,l.2.1])).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) r₀ L)
    (wa : macroWord st.1 a = [(T.L.host,false)]) (wb : macroWord st.1 b = [(T.L.host,false)])
    {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw) :
    (CarriesLabelsOn T listOne tsrc st
        (st.afterMove (st.1.mergeRegion (T.stemRegion s r₀ a b L) (linkLegs r₀ L) (stemPairs a b L)) []) ∧
      LabelReplay T (st.afterMove (st.1.mergeRegion (T.stemRegion s r₀ a b L) (linkLegs r₀ L) (stemPairs a b L)) [])
        Lw) ∧
      CarriesOwners T listOne tsrc st
        (st.afterMove (st.1.mergeRegion (T.stemRegion s r₀ a b L) (linkLegs r₀ L) (stemPairs a b L)) []) := by
  obtain ⟨nd', internal⟩ := T.stemRegion_internal s r₀ a b L nd
  obtain ⟨-, ndP, disLP⟩ := List.nodup_append.mp nd'
  have fstI : ∀ p ∈ stemPairs a b L, p.1 ∉ linkLegs r₀ L := fun p hp h =>
    disLP _ h _ (List.mem_append_left _ (List.mem_map_of_mem hp)) rfl
  have sub : (T.stemRegion s r₀ a b L).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hX : (eraseAll st.1.2.2 (T.stemRegion s r₀ a b L)).Perm X := by
    have := eraseAll_perm (T.stemRegion s r₀ a b L) hn
    rwa [eraseAll_append_left] at this
  have outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ linkLegs r₀ L := fun v hv q hq hqI =>
    eraseAll_away st.1 wf _ sub q.1 (internal q.1 hqI) v (hX.symm.subset hv) (List.mem_map_of_mem hq)
  have physI : ∀ e ∈ linkLegs r₀ L, ∀ c ∈ macroWord st.1 e, c.1 ∉ T.oldLetters := fun e he c hc hold => by
    rw [cw.1 e he, List.mem_singleton] at hc
    rw [hc] at hold
    exact T.strand_not_old s hold
  have words : ∀ p ∈ stemPairs a b L, macroWord st.1 p.2 = macroWord st.1 p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact wb.trans wa.symm
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      exact (cw.2 l hl).1
  obtain ⟨coupB, stripB⟩ := lr.readers (T.host_not_allOld wb)
  have kinds : ∀ v ∈ T.stemRegion s r₀ a b L, (∀ recipe, v.1 ≠ .inr recipe) ∧
      (∀ g, v ≠ hostPassNode T.hostPass g) ∧ ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
        v = stripNode (T.strip sh) legIn yIn yOut legOut → (yIn, yOut) ∈ stemPairs a b L := by
    intro v hv
    simp only [stemRegion, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | hv | rfl
    · refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [copyNode, hostPassNode] at this
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [copyNode, stripNode] at this
    · obtain ⟨l, hl, legIn₀, legOut₀, -, -, rfl⟩ := mem_linkNodes (T.strip s) r₀ L v hv
      refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [stripNode, hostPassNode] at this
      · obtain ⟨-, hports⟩ := Prod.mk.inj h
        simp only [List.cons.injEq, Prod.mk.injEq] at hports
        obtain ⟨-, ⟨h₁, -⟩, -, ⟨h₂, -⟩, -⟩ := hports
        rw [← h₁, ← h₂]
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun l : StripLink => (l.1, l.2.1)) hl)
    · refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [cornerNode, hostPassNode] at this
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [cornerNode, stripNode] at this
  have ok : StripLabels T st → ∀ p ∈ stemPairs a b L, MergedPairLabels T st X p := by
    intro I3 p hp
    refine ⟨words p hp, ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · refine Or.inr ⟨fun c hc hold => ?_, fun v hv => coupB v (hn.symm.subset (List.mem_append_right _ hv)),
        fun v hv => stripB v (hn.symm.subset (List.mem_append_right _ hv))⟩
      rw [wa, List.mem_singleton] at hc
      rw [hc] at hold
      exact T.host_not_old hold
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
      obtain ⟨legIn, legOut, hstrip⟩ := linkNodes_of_link (T.strip s) r₀ L l hl
      have hvS : stripNode (T.strip s) legIn l.1 l.2.1 legOut ∈ st.1.2.2 :=
        sub.subset (List.mem_cons_of_mem _ (List.mem_append_left _ hstrip))
      exact Or.inl (I3 _ hvS s legIn l.1 l.2.1 legOut rfl).symm
  have c := T.mergeRegion_carriesOwners listOne tsrc st _ X _ _ hn kinds outside physI ndP fstI ok
  exact ⟨⟨c.1, lr.mergeRegion hn outside ndP fstI words⟩, c.2⟩

/-- **The merge of a two-leg COPY node on two ribbons of the host letter carries the labels and the owner labels and
keeps the replay facts** (Lemmas 14.9, 14.23 and 14.34): the merge of the one pair `(a, u)` of ribbons with one word of
letters that are not old, the merged leg `u` read by coupons only and by no strip at a `Y` port, with the region of the
COPY node when the drawing holds it and the empty region otherwise. -/
theorem mergeHostCopy_carriesOwners (st : MacroState) (a u : ℕ) (au : a ≠ u)
    (wa : macroWord st.1 a = [(T.L.host,false)]) (wu : macroWord st.1 u = [(T.L.host,false)])
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabels T listOne tsrc st (st.afterMove (st.1.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) []) ∧
      LabelReplay T (st.afterMove (st.1.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) []) (replayRecord L [])) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (st.1.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) []) := by
  obtain ⟨coup, ys⟩ := lr.readers (T.host_not_allOld wu)
  -- the region of the merge: the COPY node when the drawing holds it
  obtain ⟨R, X, hn, hR, eR⟩ : ∃ R X : List MacroVertex, st.1.2.2.Perm (R ++ X) ∧ (∀ v ∈ R, v = copyNode T.L [a,u]) ∧
      st.1.mergeRegion [copyNode T.L [a,u]] [] [(a,u)] = st.1.mergeRegion R [] [(a,u)] := by
    by_cases hc : copyNode T.L [a,u] ∈ st.1.2.2
    · exact ⟨[copyNode T.L [a,u]], st.1.2.2.erase (copyNode T.L [a,u]), List.perm_cons_erase hc,
        fun v hv => List.mem_singleton.mp hv, rfl⟩
    · refine ⟨[], st.1.2.2, List.Perm.refl _, fun v hv => absurd hv List.not_mem_nil, ?_⟩
      simp only [Macro.mergeRegion, eraseAll]
      rw [@List.erase_of_not_mem _ instBEqOfDecidableEq _ _ _ hc]
  rw [eR]
  have inS : ∀ v ∈ X, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  have kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ [(a,u)] := by
    intro v hv
    rw [hR v hv]
    refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
    · have := congrArg (fun v : MacroVertex => v.2.length) h
      simp [copyNode, hostPassNode] at this
    · have := congrArg (fun v : MacroVertex => v.2.length) h
      simp [copyNode, stripNode] at this
  have nd : ([(a,u)].map Prod.fst ++ [(a,u)].map Prod.snd).Nodup := by simp [au]
  have words : ∀ p ∈ [(a,u)], macroWord st.1 p.2 = macroWord st.1 p.1 := fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact wu.trans wa.symm
  have ok : ∀ p ∈ [(a,u)], MergedPairLabels T st X p := by
    intro p hp
    refine ⟨words p hp, ?_⟩
    rw [List.mem_singleton.mp hp]
    refine Or.inr ⟨fun c hc hold => ?_, fun v hv => coup v (inS v hv), fun v hv => ys v (inS v hv)⟩
    rw [wa, List.mem_singleton] at hc
    rw [hc] at hold
    exact T.host_not_old hold
  have outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ ([] : List ℕ) := fun _ _ _ _ => List.not_mem_nil
  have fstI : ∀ p ∈ [(a,u)], p.1 ∉ ([] : List ℕ) := fun _ _ => List.not_mem_nil
  exact ⟨⟨CarriesLabels.of_moves (T.mergeRegion_labels listOne tsrc st R X [] [(a,u)] hn kinds outside
      (fun _ h => absurd h List.not_mem_nil) nd fstI ok), lr.mergeRegion hn outside nd fstI words⟩,
    fun _ ho => T.ownerLabels_mergeRegion listOne tsrc st R X [] [(a,u)] hn nd ok ho⟩

end ReplayTable

end SymPlGH.Record.Direct
