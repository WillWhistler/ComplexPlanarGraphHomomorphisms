module

public import SymPlGH.Even.Direct.Leaf.LeafDrawing
public import SymPlGH.Even.Direct.Degree.DegreeTwoStateMove
public import SymPlGH.Even.Direct.White.WhiteBigonBareState
public import SymPlGH.Even.Direct.RetireState
public import SymPlGH.Even.Direct.Seed.SeedReplays
public import SymPlGH.Even.Direct.Seed.SeedShape

/-!
# The history of the leaves through the seed, the degree-two moves, the bare white bigons and the retirements

Lemma 14.23 (the history of the wiring, in which the entrance lists every ribbon
`r` of the seed once, as the continuation `[r, r]`), for the writers of
Lemma 14.8 (the degree-two moves), Theorem 14.10 (a bare white bigon) and Lemma 14.22 (the retirement of a root tree).

A part of a word program without dual nodes reads its letters forward (`WordProgram.leafWord_forward`); the seed
spells its words letter by letter (`spellAll_nodes`), so the leaf-labelled words of its ribbons read their letters
forward (`SeedPlan.leafWord_forward`), and they have its starts as positions: the seed has the history of its leaves
with its own leaf-labelled words (`SeedPlan.seed_leafHistory`). A move that records no event, extends the program
and whose ribbons of old letters are ribbons of the old drawing at the same addresses keeps it
(`MacroState.LeafHistory.withSubdrawing`): the degree-two moves of cases B and C (`tag0StateB_leafHistory`,
`tag0StateC_leafHistory`; case C renames only the leg and host ribbons, whose letters are physical), the move on a bare
white bigon (`tag3StateBare_leafHistory`) and the retirement of a root tree (`retireState_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {oldLetters : List ℕ}

/-- **A move to a subdrawing keeps the history of the leaves** when its program extends the program and its ribbons
of old letters are ribbons of the old drawing with the same leaf-labelled words. -/
theorem MacroState.LeafHistory.withSubdrawing {s : MacroState} (d : Macro) (h : s.LeafHistory oldLetters)
    (ext : ∃ more, d.1 = s.1.1 ++ more)
    (sub : ∀ e ∈ d.2.1.map Prod.fst, (∀ a ∈ macroWord d e, a.1 ∈ oldLetters) →
      e ∈ s.1.2.1.map Prod.fst ∧ d.leafWord e = s.1.leafWord e) :
    (s.withSubdrawing d).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hist⟩ := h
  exact ⟨L₀, starts, fw.of_prefix ext, MacroState.LeafReplaysOld.of_sub (m' := s.withSubdrawing d) hist sub⟩

/-- Setting the nesting keeps the leaf history. -/
theorem MacroState.LeafHistory.withNesting {s : MacroState} (nest : List NestingEntry)
    (h : s.LeafHistory oldLetters) : (s.withNesting nest).LeafHistory oldLetters := h

/-! ## Programs without dual nodes -/

/-- **A part of a word program without dual nodes reads its letters forward**: when every node from the address `n` on
is no dual node and concatenates nodes from `n` on, every letter of the leaf-labelled word of a node from `n` on is
the letter node it reads (Lemma 14.23: a word spelled letter by letter by `Cat` nodes). -/
theorem WordProgram.leafWord_forward (ws : WordProgram) (n : ℕ)
    (hreg : ∀ i, n ≤ i → (∀ x, ws.getD i .empty ≠ .dual x) ∧ ∀ x y, ws.getD i .empty = .cat x y → n ≤ x ∧ n ≤ y) :
    ∀ i, n ≤ i → ∀ t ∈ ws.leafWord i, ws.getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi t ht
  obtain ⟨hnd, hcat⟩ := hreg i hi
  rw [WordProgram.leafWord_node] at ht
  generalize hnode : ws.getD i .empty = nd at ht hnd hcat
  cases nd with
  | empty => simp [liftWordNode, DecoNode.labelAt, DecoNode.read] at ht
  | letter a o =>
      simp only [liftWordNode, DecoNode.labelAt, DecoNode.read, List.map_cons, List.map_nil,
        List.mem_singleton] at ht
      subst ht
      exact hnode
  | cat x y =>
      obtain ⟨hx, hy⟩ := hcat x y rfl
      simp only [liftWordNode, DecoNode.labelAt, DecoNode.read, List.map_append, List.mem_append] at ht
      rcases ht with ht | ht
      · split_ifs at ht with hxi
        · exact ih x hxi hx t ht
        · simp at ht
      · split_ifs at ht with hyi
        · exact ih y hyi hy t ht
        · simp at ht
  | dual x => exact absurd rfl (hnd x)

/-- The nodes spelling a word from the address `p` are no dual nodes and concatenate nodes from `p` on. -/
theorem spell_nodes : ∀ (p : ℕ) (w : Word), ∀ nd ∈ spell p w,
    (∀ x, nd ≠ .dual x) ∧ ∀ x y, nd = .cat x y → p ≤ x ∧ p ≤ y
  | p, [] => by
      intro nd hnd
      simp only [spell, List.mem_singleton] at hnd
      subst hnd
      exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | p, a :: w => by
      intro nd hnd
      simp only [spell, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | hnd | rfl
      · exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · obtain ⟨h₁, h₂⟩ := spell_nodes (p + 1) w nd hnd
        exact ⟨h₁, fun x y h => by have := h₂ x y h; omega⟩
      · refine ⟨fun _ h => (nomatch h), fun x y h => ?_⟩
        simp only [WordNode.cat.injEq] at h
        omega

/-- The nodes spelling a list of words from the address `p` are no dual nodes and concatenate nodes from `p` on. -/
theorem spellAll_nodes : ∀ (p : ℕ) (ws : List Word), ∀ nd ∈ spellAll p ws,
    (∀ x, nd ≠ .dual x) ∧ ∀ x y, nd = .cat x y → p ≤ x ∧ p ≤ y
  | _, [] => by simp [spellAll]
  | p, w :: ws => by
      intro nd hnd
      simp only [spellAll, List.mem_append] at hnd
      rcases hnd with hnd | hnd
      · exact spell_nodes p w nd hnd
      · obtain ⟨h₁, h₂⟩ := spellAll_nodes (p + 2 * w.length + 1) ws nd hnd
        exact ⟨h₁, fun x y h => by have := h₂ x y h; omega⟩

/-- The address of a spelled word lies in the spelled part. -/
theorem spellAddr_ge_start : ∀ (p : ℕ) (ws : List Word) (k : ℕ), p ≤ spellAddr p ws k
  | _, [], _ => by simp [spellAddr]
  | p, w :: _, 0 => by simp only [spellAddr]; omega
  | p, w :: ws, k + 1 => by
      have := spellAddr_ge_start (p + 2 * w.length + 1) ws k
      simp only [spellAddr]
      omega

/-! ## The seed -/

section Seed

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- **The ribbons of the seed read its spelled words**: their addresses lie in the spelled part of the program. -/
theorem SeedPlan.le_ribbonAddr (S : SeedPlan) : ∀ r ∈ (S.macro T E nm).2.1, E.fixedWords.length ≤ r.2 := by
  intro r hr
  simp only [SeedPlan.macro, List.mem_map] at hr
  obtain ⟨p, -, rfl⟩ := hr
  exact spellAddr_ge_start _ _ _

/-- **The seed reads the letters of its ribbons forward** (Section 14): the spelled part of the seed program has no
dual node. -/
theorem SeedPlan.leafWord_forward (S : SeedPlan) {e : ℕ} (he : e ∈ (S.macro T E nm).2.1.map Prod.fst) :
    ∀ t ∈ (S.macro T E nm).leafWord e, (seedProgram T E).getD t.2.1 .empty = .letter t.1.1 t.1.2 := by
  obtain ⟨a, ha⟩ := lookup_isSome he
  have hl : ((S.macro T E nm).2.1.lookup e).getD 0 ≥ E.fixedWords.length := by
    rw [ha, Option.getD_some]
    exact S.le_ribbonAddr T E nm (e, a) (mem_of_lookup ha)
  refine WordProgram.leafWord_forward (seedProgram T E) E.fixedWords.length (fun i hi => ?_) _ hl
  unfold seedProgram
  rw [List.getD_append_right _ _ _ _ hi]
  by_cases hlt : i - E.fixedWords.length < (spellAll E.fixedWords.length (seedWordList T E)).length
  · rw [List.getD_eq_getElem _ _ hlt]
    exact spellAll_nodes _ _ _ (List.getElem_mem hlt)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    exact ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- **The seed has the history of its leaves** (Lemmas 14.23 and 14.34): the leaf-labelled words of its
ribbons have its starts as positions and read their letters forward, and the replay of its continuations gives every
ribbon the leaf-labelled word of its source, which the output of a strip of a tail shares with its input. -/
theorem SeedPlan.seed_leafHistory (S : SeedPlan) (inj : NamesInj seedName)
    (darts : (S.verts.flatMap SeedVertex.darts).Nodup) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    (S.state T E seedName).LeafHistory oldLetters := by
  classical
  set st := S.state T E seedName with hst
  set L₀ : ℕ → LabelledWord := fun e => if e ∈ st.1.2.1.map Prod.fst then st.1.leafWord e else [] with hL₀
  have names : st.1.2.1.map Prod.fst = (S.ribbonWords T E seedName).map Prod.fst := by
    simp [hst, SeedPlan.state, SeedPlan.macro, List.map_map, Function.comp_def]
  have hW : (fun e => (L₀ e).map Prod.fst) = entranceWords st := by
    funext e
    simp only [hL₀, entranceWords]
    split_ifs with he
    · exact Macro.map_fst_leafWord st.1 e
    · rfl
  refine ⟨L₀, by rw [hW]; exact S.seed_startsOf T E inj darts states, fun e t ht => ?_, fun e he _ => ?_⟩
  · simp only [hL₀] at ht
    split_ifs at ht with he
    · exact S.leafWord_forward T E seedName he t ht
    · exact absurd ht List.not_mem_nil
  · have he' := he
    rw [names] at he'
    rw [S.replay_state T E seedName inj darts states _ (fun r hr => by
        have h := congrArg List.length (Macro.map_fst_leafWord st.1 r)
        rw [List.length_map] at h
        rw [← names] at hr
        simp only [hL₀, hr, ↓reduceIte]
        exact h) e]
    have hlk := S.lookup_stripSource T E seedName inj darts e
    have hsrc : S.stripSource seedName e ∈ st.1.2.1.map Prod.fst := by
      obtain ⟨a, ha⟩ := lookup_isSome he
      have hs : (S.macro T E seedName).2.1.lookup (S.stripSource seedName e) = some a := hlk.trans ha
      exact List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup hs)
    simp only [he', ↓reduceIte, hL₀, hsrc]
    unfold Macro.leafWord
    rw [show st.1 = S.macro T E seedName from rfl, hlk]

end Seed

/-! ## The degree-two moves -/

section DegreeTwo

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Every name after the move of case B is old and keeps its leaf word. -/
theorem tag0WriteB_leafSub (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (wf : m.WellFormed) (e : ℕ) (he : e ∈ (T.tag0WriteB M hostIn root stem d m).2.1.map Prod.fst) :
    e ∈ m.2.1.map Prod.fst ∧ (T.tag0WriteB M hostIn root stem d m).leafWord e = m.leafWord e := by
  unfold ReplayTable.tag0WriteB ReplayTable.degreeTwoWriteLeaf at *
  dsimp only at he ⊢
  obtain ⟨he₁, hx₁, hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he
  obtain ⟨he₂, hz₁, hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ e).mp he₁
  refine ⟨?_, ?_⟩
  · simpa [Macro.extendWords] using he₂
  · rw [Macro.leafWord_mergeRegion _ _ _ _ e hx₁ hx₂, Macro.leafWord_mergeRegion _ _ _ _ e hz₁ hz₂,
      Macro.leafWord_extendEmpty m wf e]

/-- **The move of case B keeps the history of the leaves** (for Lemma 14.13). -/
theorem tag0StateB_leafHistory (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ)
    (s : MacroState) (wf : s.1.WellFormed) (h : s.LeafHistory oldLetters) :
    (T.tag0StateB M hostIn root stem d s).LeafHistory oldLetters :=
  h.withSubdrawing _ ⟨[.empty], rfl⟩ fun e he _ => tag0WriteB_leafSub T M hostIn root stem d s.1 wf e he

/-- In case C every ribbon of old letters of the new drawing is a ribbon of the old drawing with the same
leaf-labelled word: the renaming exchanges only the leg and host ribbons of `x` and `x'`, which carry physical
letters. -/
theorem tag0WriteC_leafSub (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) (m : Macro)
    (wf : m.WellFormed)
    (legPhys : ∃ a ∈ macroWord m (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))), a.1 ∉ oldLetters)
    (hostPhys : ∃ a ∈ macroWord m (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))), a.1 ∉ oldLetters)
    (aIn : legName (M.name (M.face (M.degreeTwoBlack d))) ∈
      linkLegs (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))))
    (e' : ℕ) (he : e' ∈ (T.tag0WriteC M hostIn root stem d m).2.1.map Prod.fst)
    (old : ∀ a ∈ macroWord (T.tag0WriteC M hostIn root stem d m) e', a.1 ∈ oldLetters) :
    e' ∈ m.2.1.map Prod.fst ∧ (T.tag0WriteC M hostIn root stem d m).leafWord e' = m.leafWord e' := by
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set σ := (Equiv.swap (legName (M.name dx)) (legName (M.name dx'))).trans
    (Equiv.swap (hostName (M.name dx)) (hostName (M.name dx'))) with hσ
  set m₁ := T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore dz) (root dx') (stem dx') (hostIn dx')
    (hostName (M.name dx')) (root dz) (stem dz) (hostIn dz) (hostName (M.name dz)) with hm₁
  have eq : T.tag0WriteC M hostIn root stem d m = m₁.rename σ := rfl
  rw [eq] at he old ⊢
  simp only [Macro.rename, List.map_map, List.mem_map, Function.comp_def] at he
  obtain ⟨r, hr, rfl⟩ := he
  have hr' : r.1 ∈ m₁.2.1.map Prod.fst := List.mem_map_of_mem hr
  have w₁ : (m₁.rename σ).leafWord (σ r.1) = m₁.leafWord r.1 := Macro.leafWord_rename σ.injective m₁ r.1
  have wo₁ : macroWord (m₁.rename σ) (σ r.1) = macroWord m₁ r.1 := macroWord_rename σ.injective m₁ r.1
  rw [hm₁] at hr'
  unfold ReplayTable.degreeTwoWriteLeaf at hr'
  obtain ⟨he₁, hz₁, hz₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp hr'
  obtain ⟨he₂, hx₁, hx₂⟩ := (Macro.mem_names_mergeRegion _ _ _ _ _).mp he₁
  have inM : r.1 ∈ m.2.1.map Prod.fst := by simpa [Macro.extendWords] using he₂
  have wm : m₁.leafWord r.1 = m.leafWord r.1 := by
    rw [hm₁]; unfold ReplayTable.degreeTwoWriteLeaf
    rw [Macro.leafWord_mergeRegion _ _ _ _ _ hz₁ hz₂, Macro.leafWord_mergeRegion _ _ _ _ _ hx₁ hx₂,
      Macro.leafWord_extendEmpty m wf]
  have wom : macroWord m₁ r.1 = macroWord m r.1 := by
    rw [hm₁]; unfold ReplayTable.degreeTwoWriteLeaf
    rw [Macro.macroWord_mergeRegion _ _ _ _ _ hz₁ hz₂, Macro.macroWord_mergeRegion _ _ _ _ _ hx₁ hx₂,
      macroWord_extendEmpty m wf]
  have na : r.1 ≠ legName (M.name dx') := fun h => hx₁ (h ▸ aIn)
  have nh : r.1 ≠ hostName (M.name dx') := fun h => hx₂ (by rw [h]; exact List.mem_cons_self)
  rw [wo₁, wom] at old
  by_cases ea : r.1 = legName (M.name dx)
  · obtain ⟨a, ha, hna⟩ := legPhys
    rw [← ea] at ha
    exact absurd (old a ha) hna
  · by_cases eh : r.1 = hostName (M.name dx)
    · obtain ⟨a, ha, hna⟩ := hostPhys
      rw [← eh] at ha
      exact absurd (old a ha) hna
    · have : σ r.1 = r.1 := by
        rw [hσ, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ea na, Equiv.swap_apply_of_ne_of_ne eh nh]
      show σ r.1 ∈ _ ∧ (m₁.rename σ).leafWord (σ r.1) = _
      rw [w₁, wm, this]
      exact ⟨inM, rfl⟩

/-- **The move of case C keeps the history of the leaves** (for Lemma 14.13). -/
theorem tag0StateC_leafHistory (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d : ℕ) (z : M.DegreeTwoAt d) (s : MacroState)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag0StateC M hostIn root stem d s).LeafHistory T.oldLetters := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-, dxB, dx'B, -⟩ := D
  have physStrand : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh; cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  refine h.withSubdrawing _ ⟨[.empty], rfl⟩ fun e he hold =>
    tag0WriteC_leafSub T M hostIn root stem d s.1 W.wf ?_ ?_ ?_ e he hold
  · refine ⟨(T.L.strand (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))), false), ?_, physStrand _⟩
    rw [W.legWord T dxB]
    exact List.mem_singleton_self _
  · refine ⟨(T.L.host, false), ?_, T.physicalLetters.2.2⟩
    rw [W.hostWord _ dxB]
    exact List.mem_singleton_self _
  · rw [← W.ends _ dx'B]
    exact linkEnd_mem _ _

end DegreeTwo

/-! ## The bare white bigons and the retirements -/

section Bare

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The ribbons of the retired drawing are the ribbons of the drawing off the tree, with their leaf-labelled words. -/
theorem RootTree.retire_leafNames (lab : IslandShape → ℕ) {t : RootTree} {m : Macro} (wf : m.WellFormed)
    (N chartL ω ℓ : ℕ) :
    ∀ e ∈ (t.retire T lab m N chartL ω ℓ).2.1.map Prod.fst,
      e ∈ m.2.1.map Prod.fst ∧ (t.retire T lab m N chartL ω ℓ).leafWord e = m.leafWord e := by
  intro e he
  simp only [RootTree.retire, Macro.replaceRegion, Macro.extendWords, List.append_nil, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at he
  obtain ⟨r, ⟨hr, hI⟩, rfl⟩ := he
  refine ⟨List.mem_map_of_mem hr, ?_⟩
  rw [RootTree.retire, Macro.leafWord_replaceRegion _ _ _ _ _ _ hI (by simp)]
  exact Macro.leafWord_extendWords m wf _ _ (List.mem_map_of_mem hr)

/-- **The retirement of a root tree keeps the history of the leaves** (for Lemma 14.13). -/
theorem retireState_leafHistory (lab : IslandShape → ℕ) (s : MacroState)
    (wf : s.1.WellFormed) (t : RootTree) (N chartL ω ℓ : ℕ) (h : s.LeafHistory oldLetters) :
    (T.retireState lab s t N chartL ω ℓ).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hist⟩ := h
  exact ⟨L₀, starts, fw.of_prefix ⟨_, rfl⟩, MacroState.LeafReplaysOld.of_sub
    (m' := T.retireState lab s t N chartL ω ℓ) hist fun e he _ => RootTree.retire_leafNames T lab wf N chartL ω ℓ e he⟩

end Bare

end SymPlGH.Record.Direct
