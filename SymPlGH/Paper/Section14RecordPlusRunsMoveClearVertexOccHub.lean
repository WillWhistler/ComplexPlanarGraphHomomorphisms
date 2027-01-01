module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccFwd

/-!
# The occurrences of the old nodes through the clearing (Theorem 14.10, Lemma 14.23)

An occurrence of an old node goes forward through the clearing to an occurrence (`cvOcc_fwd`) and back to itself
(`cvOcc_fb`); an occurrence after the clearing lies on the run of a letter that goes back to an occurrence before
(`cvOcc_back`): at an old atom, its old occurrence; at a half of a cup, the occurrence in the near side of a crossing
of its stack (`hubTok_cup_occs`); in a placed cup of a content, through a chain of steps to an item (the statement
`ClearContentChains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd)

/-- **An occurrence ends inside the string it lies in.** -/
theorem occ_bound' {r : Record} {q p : ℕ} (hq : q < r.program.length) (hp : p < r.program.length) {b : Bool}
    {kd : ℕ × Bool} (hkd : kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
      (Cat.flatAddr r.program p, b)) : kd.1 + Record.itemLen Cat r q ≤ Record.itemLen Cat r p := by
  have := portOccs_bound (Cat.plusProgram r.program) (Cat.flatAddr r.program q) _ kd hkd
  unfold portWordAt at this
  simp only [] at this
  rw [Cat.word_flatAddr _ _ hq] at this
  unfold Record.itemLen PlusCatalogue.flatW
  split_ifs at this
  · rw [length_dualWord, Cat.word_flatAddr _ _ hp] at this; exact this
  · rw [Cat.word_flatAddr _ _ hp] at this; exact this

variable (K : RecordKit)

/-- **The occurrences in the items of the chains are those of their atoms** (the statement of `hubTok_occs`). -/
def HubOccs (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ itN Ch, (CTok.item itN, Ch) ∈ r.hubTok x → ∀ q < r.program.length, ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws itN.node, itemFlag itN false) ↔
      kd ∈ atomOccs Cat ws q Ch 0

/-- **The occurrences in the node of a cup are those of its stack** (the statement of `hubTok_cup_occs`). -/
def HubCupOccs (r : Record) (x : ℕ) (ws : WordProgram) : Prop :=
  ∀ tk ∈ r.hubTok x, ∀ a ∈ tk.2, ∀ P S, a.cupOf = some (P, S) → ∀ q < r.program.length, ∀ kd : ℕ × Bool,
    kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) ↔ kd ∈ catomOccs Cat ws q S 0

theorem wOcc_of_wBlockAt' {r : Record} {q p : ℕ} (hq : q < r.program.length) {B : WBlock}
    (hB : Record.WBlockAt Cat K r q B) (hp : p < Record.itemLen Cat r q) :
    Record.WOcc Cat K r q p (Record.wLetter Cat r q B p) := by
  cases B with
  | content f X =>
    refine ⟨hB.1, (occLetter_iff _ _ _ _ _).mpr ⟨?_, X, hB.2, rfl⟩⟩
    rw [Cat.word_flatAddr _ _ hq]; exact hp
  | side κ c off rev =>
    obtain ⟨hkc, p', hp', ho⟩ := hB
    exact ⟨hp, hkc, p', hp', (off, rev), ho, rfl⟩

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hO : HubOccs Cat r x ws) (hCO : HubCupOccs Cat r x ws) (hS' : StageInv K letters (r.clearVertex x))
include hs hS hd hO hCO hS'

/-- **An occurrence of an old node at a side goes forward to an occurrence.** -/
theorem cvOcc_side_fwd {q : ℕ} (hq : q < r.program.length) {p κ c k : ℕ}
    (hy : Record.WOcc Cat K (r.clearGrown x) q p (.side κ c k)) :
    Record.WOcc Cat K (r.clearVertex x) q p (r.cvFwd Cat x ws (.side κ c k)) := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  have hl : Record.itemLen Cat (r.clearVertex x) q = Record.itemLen Cat (r.clearGrown x) q := by
    simp [Record.itemLen, hws₀, hws']
  obtain ⟨hp, hkc, p', hp', kd, hkd, hk⟩ := hy
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  have hfw : r.cvFwd Cat x ws (.side κ c k) = r.cvFwdSide Cat x ws κ c k := by
    simp only [Record.cvFwd, show ¬ 3 ≤ c by omega, ↓reduceIte]
  rw [hfw]
  have hiT₁ := hiT
  rcases grown_tree_cases hs hT with rfl | hTo
  · rw [RTree.ritems_oatoms] at hiT
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT
    cases a₀ with
    | old it₀ inv₀ =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      obtain ⟨a, ha, e⟩ := hub_atom_cv K hs hS ha₀
      cases a with
      | old it inv =>
        have huit : it.unren r.freshKey = ⟨κ, codeSide c, p'⟩ := by
          by_cases hb : r.freshKey ≤ it.key
          · simp only [CAtom.unren, if_pos hb, CAtom.old.injEq] at e; exact e.1
          · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq] at e; rw [← e.1]; simp [RItem.unren, hb]
        obtain ⟨itN, A₁, inv'', A₂, htok⟩ := hubTok_atom_exists hs hS hd (mem_oatoms_ritems ha)
        have hm'' := hub_old_mem K hs hS hd htok (it := it) (inv := inv'') (by simp)
        have hu := cvTree_unren_mem hs hS hm'' rfl (fun c h => by cases h)
        obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv'') = .old (it.unren r.freshKey) inv₃ := by
          by_cases hb : r.freshKey ≤ it.key
          · exact ⟨!inv'', by simp [CAtom.unren, hb]⟩
          · exact ⟨inv'', by simp [CAtom.unren, RItem.unren, hb]⟩
        rw [e₃] at hu
        have hsd₀ := hub_sideDual K hs hS hu
        have hfl := itemFlag_unren r.freshKey e₃
        rw [huit] at hsd₀ hfl
        simp only [sideCode_codeSide κ p' hc2] at hsd₀
        have hnode : it.node = p' := by rw [← RItem.unren_node r.freshKey it, huit]
        have hkey : (it.unren r.freshKey).key = κ := by rw [huit]
        have hsc : (it.unren r.freshKey).sideCode = c := by rw [huit]; exact sideCode_codeSide κ p' hc2
        rw [← hkey, ← hsc, cvFwdSide_eq Cat hs hS hd htok k]
        have hchain := (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
        have hsd' := chain_sideDual K hs hS hd hS' hchain
        refine ⟨by rw [hl]; exact hp, ?_, itN.node, ?_, (patomsFlen Cat ws A₁ + kd.1, kd.2), ?_, ?_⟩
        · rcases hub_item_mem K hs hS hd htok with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
          · exact .inl ⟨_, h1, h2⟩
          · exact .inr ⟨_, d, h1, h2⟩
        · rcases hub_item_mem K hs hS hd htok with ⟨h1, -⟩ | ⟨d, h1, -⟩
          · exact .inl h1
          · exact .inr ⟨d, h1⟩
        · rw [hws', hsd', hO _ _ htok q hq]
          have := mem_atomOccs_of ws q (a := PAtom.old it inv'') (pb := (it.node, itemFlag it inv'')) rfl
            (kd := kd) (by rw [hnode, ← hfl, ← hsd₀]; rw [hws₀] at hkd; exact hkd) A₂ A₁ 0
          simpa using this
        · rw [hk, hl]
          split <;> omega
      | _ => simp [CAtom.unren] at e
    | _ => simp [oldItem] at e₀
  · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hTo, RTree.ritems_keys T _ hiT⟩
    rw [cvFwdSide_other Cat K hs hS hd hκ]
    rw [RTree.ritems_oatoms] at hiT
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT
    cases a₀ with
    | old it₀ inv₀ =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      have hT₀ : T ∈ (r.clearGrown x).rtrees := otherTrees_sub K hs hS hd hTo
      have hT' : T ∈ (r.clearVertex x).rtrees := by
        rw [Record.clearVertex_rtrees hd]
        exact (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).mem_iff.mpr
          (List.mem_append_left _ hTo)
      have s₀ := sideDual_of_atom hnd₀ hT₀ ha₀
      have s' := sideDual_of_atom hS'.keysNodup hT' ha₀
      simp only [sideCode_codeSide κ p' hc2] at s₀ s'
      have hmem : ((κ, p') ∈ Record.crossingItems (r.clearVertex x) ∧ c < 2) ∨
          (∃ d, (κ, p', d) ∈ Record.readoutItems (r.clearVertex x) ∧ c = 2) := by
        rcases c with _ | _ | _ | c
        · exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt κ p').mpr
            (.inl ⟨T, hTo, (RTree.near_mem_ritems_iff T κ p').mp hiT₁⟩), by omega⟩
        · exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt κ p').mpr
            (.inl ⟨T, hTo, (RTree.far_mem_ritems_iff T κ p').mp hiT₁⟩), by omega⟩
        · obtain ⟨d, hd'⟩ := (RTree.readout_mem_ritems T κ p').mp hiT₁
          exact .inr ⟨d, other_readout_cv hs hd hTo hd', rfl⟩
        · omega
      refine ⟨by rw [hl]; exact hp, ?_, p', ?_, kd, ?_, by rw [hk, hl]⟩
      · rcases hmem with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
        · exact .inl ⟨_, h1, h2⟩
        · exact .inr ⟨_, d, h1, h2⟩
      · rcases hmem with ⟨h1, -⟩ | ⟨d, h1, -⟩
        · exact .inl h1
        · exact .inr ⟨d, h1⟩
      · rw [hws', s', ← s₀, ← hws₀]; exact hkd
    | _ => simp [oldItem] at e₀

omit hO hCO hS' in
/-- **The image back of a letter of an atom of a token** is the old letter the atom reads there. -/
theorem cvBackSide_tok {itN : RItem} {A₁ A₂ : List PAtom} {a : PAtom}
    (htok : (CTok.item itN, A₁ ++ a :: A₂) ∈ r.hubTok x) {o : ℕ} (ho : o < a.flen Cat ws) {v : RItem × Bool × ℕ}
    (hv : a.back Cat ws o = some v) :
    r.cvBackSide Cat x ws itN.key itN.sideCode (patomsFlen Cat ws A₁ + o) = oldPos r.freshKey v := by
  have hc := cvChunk_eq hs hS hd htok
  unfold Record.cvBackSide
  rw [codeSide_sideCode, hc]
  simp only [backL_at Cat ws A₁ A₂ a ho, hv]

omit hO hCO hS' in
/-- **An occurrence in an old atom of the re-rooted tree is an occurrence before the clearing.** -/
theorem hub_old_wOcc {q : ℕ} (hq : q < r.program.length) {it : RItem} {inv : Bool}
    (ha : CAtom.old it inv ∈ (r.cvTree x).oatoms) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws it.node, itemFlag it inv))
    {p : ℕ} (hp : p < Record.itemLen Cat (r.clearGrown x) q) :
    Record.WOcc Cat K (r.clearGrown x) q p
      (oldPos r.freshKey (it, inv, if kd.2 then kd.1 + Record.itemLen Cat (r.clearGrown x) q - 1 - p else kd.1 + p)) := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hu := cvTree_unren_mem hs hS ha rfl (fun c h => by cases h)
  obtain ⟨inv₃, e₃⟩ : ∃ inv₃, CAtom.unren r.freshKey (.old it inv) = .old (it.unren r.freshKey) inv₃ := by
    by_cases hb : r.freshKey ≤ it.key
    · exact ⟨!inv, by simp [CAtom.unren, hb]⟩
    · exact ⟨inv, by simp [CAtom.unren, RItem.unren, hb]⟩
  rw [e₃] at hu
  have hsd₀ := hub_sideDual K hs hS hu
  have hfl := itemFlag_unren r.freshKey e₃
  have hnode := RItem.unren_node r.freshKey it
  generalize hg : it.unren r.freshKey = it' at hu hsd₀ hfl hnode
  unfold oldPos
  rw [hg]
  obtain ⟨κ, s, p'⟩ := it'
  simp only at hnode hsd₀ ⊢
  have hmem : ((κ, p') ∈ Record.crossingItems (r.clearGrown x) ∧ (⟨κ, s, p'⟩ : RItem).sideCode < 2) ∨
      (∃ d, (κ, p', d) ∈ Record.readoutItems (r.clearGrown x) ∧ (⟨κ, s, p'⟩ : RItem).sideCode = 2) := by
    rcases s with _ | s'
    · obtain ⟨d, hdm⟩ := (RTree.readout_mem_ritems _ κ p').mp (mem_oatoms_ritems hu)
      exact .inr ⟨d, (hub_readout_grown hs hS hd hdm).1, rfl⟩
    · exact .inl ⟨hub_crossing_grown hs hS hd hu, by cases s' <;> simp [RItem.sideCode, nearSide, farSide]⟩
  refine ⟨hp, ?_, p', ?_, kd, ?_, rfl⟩
  · rcases hmem with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
    · exact .inl ⟨_, h1, h2⟩
    · exact .inr ⟨_, d, h1, h2⟩
  · rcases hmem with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · exact .inl h1
    · exact .inr ⟨d, h1⟩
  · rw [hws₀, hsd₀, hfl, hnode]; exact hkd

omit hs hS hd hO hCO hS' in
/-- **An occurrence at a side is a letter of the diagram.** -/
theorem wLetter_of_wOcc_side {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hB : ∀ t ∈ r.trees, t.NodesBelow r.program.length) {q p κ c k : ℕ} (hq : q < r.program.length)
    (hz : Record.WOcc Cat K r q p (.side κ c k)) :
    Record.WLetter Cat K r (.side κ c k) ∧ c ≤ 2 ∧ ∃ T ∈ r.rtrees, ∃ p', (⟨κ, codeSide c, p'⟩ : RItem) ∈ T.ritems ∧
      ∃ kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program p', Record.sideDual r κ c),
        k = if kd.2 then kd.1 + Record.itemLen Cat r q - 1 - p else kd.1 + p := by
  obtain ⟨hp, hkc, p', hp', kd, hkd, hk⟩ := hz
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd hkc hp'
  have hiT' := hiT
  rw [RTree.ritems_oatoms] at hiT'
  obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT'
  have hpl : p' < r.program.length := by
    cases a₀ with
    | old it inv =>
      simp only [oldItem, Option.some.injEq] at e₀
      have := RTree.oatoms_node_lt T (hB T hT) ha₀
      rw [e₀] at this; exact this
    | _ => simp [oldItem] at e₀
  have hb := occ_bound' Cat hq hpl hkd
  have hkl : k < Record.itemLen Cat r p' := by rw [hk]; split <;> omega
  refine ⟨?_, hc2, T, hT, p', hiT, kd, hkd, hk⟩
  rcases c with _ | _ | _ | c
  · exact .inl ⟨p', List.mem_flatMap.mpr ⟨T, hT, (RTree.near_mem_ritems_iff T κ p').mp hiT⟩, by omega, hkl⟩
  · exact .inl ⟨p', List.mem_flatMap.mpr ⟨T, hT, (RTree.far_mem_ritems_iff T κ p').mp hiT⟩, by omega, hkl⟩
  · obtain ⟨d, hd'⟩ := (RTree.readout_mem_ritems T κ p').mp hiT
    exact .inr ⟨p', d, List.mem_flatMap.mpr ⟨T, hT, hd'⟩, rfl, hkl⟩
  · omega

/-- **An occurrence of an old node at a side of the cleared record goes back to an occurrence.** -/
theorem cvOcc_side_back {q : ℕ} (hq : q < r.program.length) {p κ c k : ℕ}
    (hz : Record.WOcc Cat K (r.clearVertex x) q p (.side κ c k)) :
    Record.WOcc Cat K (r.clearGrown x) q p (r.cvBack Cat K x ws (.side κ c k)) := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  have hext := clearData_cdExt hs.hub_lt hd
  have hql : q < (r.clearVertex x).program.length := by
    obtain ⟨m, hm, -⟩ := hext; rw [hws', hm]; simp; omega
  have hl : Record.itemLen Cat (r.clearVertex x) q = Record.itemLen Cat (r.clearGrown x) q := by
    simp [Record.itemLen, hws₀, hws']
  have hp : p < Record.itemLen Cat (r.clearVertex x) q := hz.1
  obtain ⟨hlet, hc2, T, hT, p', hiT, kd, hkd, hk⟩ :=
    wLetter_of_wOcc_side Cat K hS'.keysNodup hS'.treesBelow hql hz
  rw [cvBack_side Cat K hs hS hd hS' (.inl hlet)]
  have hit : (⟨κ, codeSide c, p'⟩ : RItem) ∈ (r.clearVertex x).rtrees.flatMap RTree.ritems :=
    List.mem_flatMap.mpr ⟨T, hT, hiT⟩
  rcases (clearVertex_ritems hs hS hd).mp hit with ho | hch
  · -- an item of the other trees
    obtain ⟨T₀, hT₀, hiT₀⟩ := List.mem_flatMap.mp ho
    have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys :=
      List.mem_flatMap.mpr ⟨T₀, hT₀, RTree.ritems_keys T₀ _ hiT₀⟩
    rw [cvBackSide_other Cat K hs hS hd hκ]
    have hiT₀' := hiT₀
    rw [RTree.ritems_oatoms] at hiT₀'
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT₀'
    cases a₀ with
    | old it₀ inv₀ =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      have hTg : T₀ ∈ (r.clearGrown x).rtrees := otherTrees_sub K hs hS hd hT₀
      have hTv : T₀ ∈ (r.clearVertex x).rtrees := by
        rw [Record.clearVertex_rtrees hd]
        exact (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).mem_iff.mpr
          (List.mem_append_left _ hT₀)
      have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
        rw [Record.clearGrown_rtrees]; exact hS.keysNodup
      have s₀ := sideDual_of_atom hnd₀ hTg ha₀
      have s' := sideDual_of_atom hS'.keysNodup hTv ha₀
      simp only [sideCode_codeSide κ p' hc2] at s₀ s'
      have hmem : ((κ, p') ∈ Record.crossingItems (r.clearGrown x) ∧ c < 2) ∨
          (∃ d, (κ, p', d) ∈ Record.readoutItems (r.clearGrown x) ∧ c = 2) := by
        rcases c with _ | _ | _ | c
        · exact .inl ⟨List.mem_flatMap.mpr ⟨T₀, hTg, (RTree.near_mem_ritems_iff T₀ κ p').mp hiT₀⟩, by omega⟩
        · exact .inl ⟨List.mem_flatMap.mpr ⟨T₀, hTg, (RTree.far_mem_ritems_iff T₀ κ p').mp hiT₀⟩, by omega⟩
        · obtain ⟨d, hd'⟩ := (RTree.readout_mem_ritems T₀ κ p').mp hiT₀
          exact .inr ⟨d, List.mem_flatMap.mpr ⟨T₀, hTg, hd'⟩, rfl⟩
        · omega
      refine ⟨by rw [← hl]; exact hp, ?_, p', ?_, kd, ?_, by rw [hk, hl]⟩
      · rcases hmem with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
        · exact .inl ⟨_, h1, h2⟩
        · exact .inr ⟨_, d, h1, h2⟩
      · rcases hmem with ⟨h1, -⟩ | ⟨d, h1, -⟩
        · exact .inl h1
        · exact .inr ⟨d, h1⟩
      · rw [hws₀, s₀, ← s', ← hws']; exact hkd
    | _ => simp [oldItem] at e₀
  · -- an item of the chains: through the atom of the occurrence
    obtain ⟨Ch, htok⟩ := (hubTok_item_iff K hs hS hd).mp hch
    have hsd' := chain_sideDual K hs hS hd hS' hch
    simp only [sideCode_codeSide κ p' hc2] at hsd'
    rw [hws', hsd', hO _ _ htok q hq] at hkd
    obtain ⟨A₁, a, A₂, pb, rfl, hpb, hle, hkd'⟩ := mem_atomOccs_split Cat ws q Ch 0 kd hkd
    simp only [Nat.zero_add] at hle hkd'
    have hqw : q < ws.length := by rw [← hws']; exact hql
    have hL : ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length = Record.itemLen Cat (r.clearGrown x) q := by
      rw [Cat.word_flatAddr _ _ hqw]; unfold Record.itemLen PlusCatalogue.flatW; rw [hws₀]
    rw [hl] at hk hp
    -- the position in the atom
    set L := Record.itemLen Cat (r.clearGrown x) q with hLdef
    set kd' : ℕ × Bool := (kd.1 - patomsFlen Cat ws A₁, kd.2) with hkd'def
    set o := if kd'.2 then kd'.1 + L - 1 - p else kd'.1 + p with ho
    have hko : k = patomsFlen Cat ws A₁ + o := by
      rw [hk, ho, hkd'def]; simp only; split <;> omega
    have hmA : a ∈ (CTok.item (⟨κ, codeSide c, p'⟩ : RItem), A₁ ++ a :: A₂).2 := by simp
    -- the bound of an occurrence in the atom
    have hbound : ∀ n, n < ws.length → a.flen Cat ws = Record.itemLen Cat (r.clearGrown x) n →
        ∀ b, kd' ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws n, b) → kd'.1 + L ≤ a.flen Cat ws := by
      intro n hn hfl b h
      have := occ_bound' Cat (r := r.clearGrown x) (by rw [hws₀]; exact hqw) (by rw [hws₀]; exact hn)
        (b := b) (by rw [hws₀]; exact h)
      rw [hfl]; exact this
    have htokR : ∀ {o' : ℕ}, o' < a.flen Cat ws → ∀ {v : RItem × Bool × ℕ}, a.back Cat ws o' = some v →
        r.cvBackSide Cat x ws κ c (patomsFlen Cat ws A₁ + o') = oldPos r.freshKey v := by
      intro o' ho' v hv
      have := cvBackSide_tok Cat K hs hS hd htok ho' hv
      simpa only [sideCode_codeSide κ p' hc2] using this
    rw [hko]
    cases a with
    | old it inv =>
      simp only [PAtom.port, Option.some.injEq] at hpb
      subst hpb
      have hmem := hub_old_mem K hs hS hd htok (it := it) (inv := inv) (by simp)
      have hnl : it.node < ws.length := by
        obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
        have := RTree.oatoms_node_lt _ hn hmem
        obtain ⟨m, hm, -⟩ := hext; rw [hm]; simp; omega
      have hfl : (PAtom.old it inv).flen Cat ws = Record.itemLen Cat (r.clearGrown x) it.node := by
        rw [flen_old_any Cat ws it inv, Record.itemLen, hws₀]
      have hb := hbound it.node hnl hfl _ hkd'
      have hoo : o < (PAtom.old it inv).flen Cat ws := by rw [ho]; split <;> omega
      rw [htokR hoo rfl]
      exact hub_old_wOcc Cat K hs hS hd hq hmem hkd' hp
    | cupB P S =>
      simp only [PAtom.port, Option.some.injEq] at hpb
      subst hpb
      have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupB P S) (by simp) P S rfl
      have hfl : (PAtom.cupB P S).flen Cat ws = Record.itemLen Cat (r.clearGrown x) P := by
        simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, Record.itemLen, hws₀, flatW_dualWord_length]
      have hb := hbound P hPl hfl _ hkd'
      have hoo : o < (PAtom.cupB P S).flen Cat ws := by rw [ho]; split <;> omega
      have hS₁ := (hCO _ htok (PAtom.cupB P S) (by simp) P S rfl q hq kd').mp hkd'
      obtain ⟨S₁, it, inv, S₂, rfl, hle₂, hkd''⟩ := mem_catomOccs_split Cat ws q _ 0 kd' hS₁
      simp only [Nat.zero_add] at hle₂ hkd''
      have hmem := (hubTok_cup_stack hs hS hd htok (a := .cupB P (S₁ ++ CAtom.old it inv :: S₂)) (by simp) rfl
        (CAtom.old it inv) (by simp)).1
      have hnl : it.node < ws.length := by
        obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
        have := RTree.oatoms_node_lt _ hn hmem
        obtain ⟨m, hm, -⟩ := hext; rw [hm]; simp; omega
      have hfl' : (CAtom.old it inv).flen Cat ws = Record.itemLen Cat (r.clearGrown x) it.node := by
        have := flen_old_any Cat ws it inv
        simp only [PAtom.flen, PAtom.erase] at this
        rw [this, Record.itemLen, hws₀]
      have hb₂ := occ_bound' Cat (r := r.clearGrown x) (by rw [hws₀]; exact hqw) (by rw [hws₀]; exact hnl)
        (b := itemFlag it inv) (by rw [hws₀]; exact hkd'')
      have hloc : locateA Cat ws (S₁ ++ CAtom.old it inv :: S₂) o =
          some (it, inv, if kd'.2 then (kd'.1 - atomsFlen Cat ws S₁) + L - 1 - p else (kd'.1 - atomsFlen Cat ws S₁) + p) := by
        rw [locateA_append, if_neg (by rw [ho]; split <;> omega)]
        simp only [locateA]
        rw [if_pos (by rw [hfl', ho]; split <;> omega)]
        congr 3
        rw [ho]; split <;> omega
      rw [htokR hoo (by simp only [PAtom.back]; exact hloc)]
      exact hub_old_wOcc Cat K hs hS hd hq hmem hkd'' hp
    | cupA P S =>
      simp only [PAtom.port, Option.some.injEq] at hpb
      subst hpb
      have hPl : P < ws.length := hubTok_cup_lt K hs hS hd _ htok (PAtom.cupA P S) (by simp) P S rfl
      have hnP : ((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length = Record.itemLen Cat (r.clearGrown x) P := by
        rw [Cat.word_flatAddr _ _ hPl]; unfold Record.itemLen PlusCatalogue.flatW; rw [hws₀]
      have hfl : (PAtom.cupA P S).flen Cat ws = Record.itemLen Cat (r.clearGrown x) P := by
        simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, Record.itemLen, hws₀]
      have hb := hbound P hPl hfl _ hkd'
      have hoo : o < (PAtom.cupA P S).flen Cat ws := by rw [ho]; split <;> omega
      set nP := Record.itemLen Cat (r.clearGrown x) P with hnPdef
      -- the occurrence read as the dual of the node of the cup
      set kdm : ℕ × Bool := (nP - kd'.1 - L, !kd'.2) with hkdm
      have hkm : kdm ∈ portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) := by
        have e : portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, true) =
            (portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws P, false)).map fun kd =>
              (((Cat.plusProgram ws).word (Cat.flatAddr ws P)).length - kd.1 -
                ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length, !kd.2) := by
          simp [portOccs]
        rw [e]
        exact List.mem_map.mpr ⟨kd', hkd', by rw [hnP, hL]⟩
      have hS₁ := (hCO _ htok (PAtom.cupA P S) (by simp) P S rfl q hq kdm).mp hkm
      obtain ⟨S₁, it, inv, S₂, rfl, hle₂, hkd''⟩ := mem_catomOccs_split Cat ws q _ 0 kdm hS₁
      simp only [Nat.zero_add] at hle₂ hkd''
      have hmem := (hubTok_cup_stack hs hS hd htok (a := .cupA P (S₁ ++ CAtom.old it inv :: S₂)) (by simp) rfl
        (CAtom.old it inv) (by simp)).1
      have hnl : it.node < ws.length := by
        obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
        have := RTree.oatoms_node_lt _ hn hmem
        obtain ⟨m, hm, -⟩ := hext; rw [hm]; simp; omega
      have hfl' : (CAtom.old it inv).flen Cat ws = Record.itemLen Cat (r.clearGrown x) it.node := by
        have := flen_old_any Cat ws it inv
        simp only [PAtom.flen, PAtom.erase] at this
        rw [this, Record.itemLen, hws₀]
      have hb₂ := occ_bound' Cat (r := r.clearGrown x) (by rw [hws₀]; exact hqw) (by rw [hws₀]; exact hnl)
        (b := itemFlag it inv) (by rw [hws₀]; exact hkd'')
      have hnPw : (Cat.flatW (ws.word P)).length = nP := by rw [hnPdef, Record.itemLen, hws₀]
      have hloc : locateA Cat ws (S₁ ++ CAtom.old it inv :: S₂) ((Cat.flatW (ws.word P)).length - 1 - o) =
          some (it, inv, if kdm.2 then (kdm.1 - atomsFlen Cat ws S₁) + L - 1 - p
            else (kdm.1 - atomsFlen Cat ws S₁) + p) := by
        simp only at hb₂
        have hj : (if kdm.2 then (kdm.1 - atomsFlen Cat ws S₁) + L - 1 - p else (kdm.1 - atomsFlen Cat ws S₁) + p) <
            Record.itemLen Cat (r.clearGrown x) it.node := by split <;> omega
        have hb' : kd'.1 + L ≤ nP := by rw [hfl] at hb; exact hb
        have e1 : (Cat.flatW (ws.word P)).length - 1 - o = atomsFlen Cat ws S₁ +
            (if kdm.2 then (kdm.1 - atomsFlen Cat ws S₁) + L - 1 - p else (kdm.1 - atomsFlen Cat ws S₁) + p) := by
          rw [hnPw, ho]
          cases hb1 : kd'.2 <;> simp only [hkdm, hb1, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, if_true, if_false] at hle₂ ⊢ <;> omega
        rw [e1, locateA_append, if_neg (by omega), Nat.add_sub_cancel_left]
        simp only [locateA]
        rw [if_pos (by rw [hfl']; exact hj)]
      rw [htokR hoo (by simp only [PAtom.back]; exact hloc)]
      exact hub_old_wOcc Cat K hs hS hd hq hmem hkd'' hp
    | gapM g => simp [PAtom.port] at hpb
    | corner cn => simp [PAtom.port] at hpb

omit hO hCO in
/-- **An occurrence of an old node at a side goes forward and back to itself.** -/
theorem cvOcc_side_fb {q : ℕ} (hq : q < r.program.length) {p κ c k : ℕ}
    (hy : Record.WOcc Cat K (r.clearGrown x) q p (.side κ c k))
    (hz : Record.WOcc Cat K (r.clearVertex x) q p (r.cvFwd Cat x ws (.side κ c k))) :
    r.cvBack Cat K x ws (r.cvFwd Cat x ws (.side κ c k)) = .side κ c k := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  have hext := clearData_cdExt hs.hub_lt hd
  have hqw : q < ws.length := by obtain ⟨m, hm, -⟩ := hext; rw [hm]; simp; omega
  have hnd₀ : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  obtain ⟨hp, hkc, p', hp', kd, hkd, hk⟩ := hy
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hnd₀ hkc hp'
  have hiT₁ := hiT
  rcases grown_tree_cases hs hT with rfl | hTo
  · rw [RTree.ritems_oatoms] at hiT
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT
    cases a₀ with
    | old it₀ inv₀ =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      obtain ⟨a, ha, e⟩ := hub_atom_cv K hs hS ha₀
      cases a with
      | old it inv =>
        have huit : it.unren r.freshKey = ⟨κ, codeSide c, p'⟩ := by
          by_cases hb : r.freshKey ≤ it.key
          · simp only [CAtom.unren, if_pos hb, CAtom.old.injEq] at e; exact e.1
          · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq] at e; rw [← e.1]; simp [RItem.unren, hb]
        have hnode : it.node = p' := by rw [← RItem.unren_node r.freshKey it, huit]
        have hpl : p' < ws.length := by
          obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
          have := RTree.oatoms_node_lt _ hn ha
          rw [hnode] at this
          obtain ⟨m, hm, -⟩ := hext; rw [hm]; simp; omega
        have hb := occ_bound' Cat (r := r.clearGrown x) (by rw [hws₀]; exact hqw) (by rw [hws₀]; exact hpl) hkd
        have hkl : k < (Cat.flatW (ws.word it.node)).length := by
          rw [hnode]
          have : k < Record.itemLen Cat (r.clearGrown x) p' := by rw [hk]; split <;> omega
          rwa [Record.itemLen, hws₀] at this
        have := cv_fb_hub Cat K hs hS hd hS' (mem_oatoms_ritems ha) hkl
        rw [huit] at this
        simpa only [sideCode_codeSide κ p' hc2] using this
      | _ => simp [CAtom.unren] at e
    | _ => simp [oldItem] at e₀
  · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hTo, RTree.ritems_keys T _ hiT₁⟩
    have hfw : r.cvFwd Cat x ws (.side κ c k) = .side κ c k := by
      simp only [Record.cvFwd, show ¬ 3 ≤ c by omega, ↓reduceIte]
      exact cvFwdSide_other Cat K hs hS hd hκ
    rw [hfw] at hz ⊢
    have hql : q < (r.clearVertex x).program.length := by rw [hws']; exact hqw
    have hlet := (wLetter_of_wOcc_side Cat K hS'.keysNodup hS'.treesBelow hql hz).1
    rw [cvBack_side Cat K hs hS hd hS' (.inl hlet), cvBackSide_other Cat K hs hS hd hκ]

omit hO hCO in
/-- **An occurrence of an old node in an old content stays.** -/
theorem cvOcc_content_fwd (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {q : ℕ}
    {p f : ℕ} {z : ℕ × ℕ} (hy : Record.WOcc Cat K (r.clearGrown x) q p (.content f z)) :
    r.cvFwd Cat x ws (.content f z) = .content f z ∧ Record.WOcc Cat K (r.clearVertex x) q p (.content f z) ∧
      r.cvBack Cat K x ws (.content f z) = .content f z := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  obtain ⟨hf₀, hoc⟩ := hy
  have hf : f < r.faces.length := by rwa [clearGrown_faces] at hf₀
  have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  rw [hws₀] at hoc
  have hoc' : OccLetter (Cat.plusProgram ws) (Cat.chainE ws (r.cvE₀ Cat K x f) (r.cvSS Cat K x ws f))
      (Cat.flatAddr ws q) p z := occLetter_chainE (Cat.plusProgram ws) ws _ _ _ _ _ hoc
  have hW : Record.WOcc Cat K (r.clearVertex x) q p (.content f z) := ⟨hf', by rw [hws', hE]; exact hoc'⟩
  refine ⟨by simp [Record.cvFwd, Nat.not_le.mpr hf], hW, ?_⟩
  have hreg : Record.WRegular Cat K (r.clearVertex x) (.content f z) :=
    .inl ⟨hf', by rw [hws', hE]; exact runLetter_of_occ _ _ _ _ _ hoc'⟩
  rw [cvBack_content Cat K hd hreg]
  have hl := occLetter_lt (Cat.plusProgram ws) _ _ _ _ hoc
  simp only [Record.cvBackContent, PlusCatalogue.traceR_old _ _ _ _ hl]

omit hO hCO in
/-- **An occurrence of an old node in the old part of a content after the clearing is one before.** -/
theorem cvOcc_content_old (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) {q : ℕ}
    {p f : ℕ} {z : ℕ × ℕ} (hz : Record.WOcc Cat K (r.clearVertex x) q p (.content f z))
    (hlz : z.1 < leafCount (r.cvE₀ Cat K x f)) :
    r.cvBack Cat K x ws (.content f z) = .content f z ∧ Record.WOcc Cat K (r.clearGrown x) q p (.content f z) := by
  have hws₀ := Record.clearGrown_program_eq hd
  have hws' := Record.clearVertex_program hd
  obtain ⟨hf', hoc⟩ := hz
  have hf : f < r.faces.length := by rwa [clearVertex_faces_length] at hf'
  obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
  have hreg : Record.WRegular Cat K (r.clearVertex x) (.content f z) :=
    .inl ⟨hf', runLetter_of_occ _ _ _ _ _ hoc⟩
  rw [hws', hE] at hoc
  refine ⟨?_, by rw [clearGrown_faces]; exact hf, by rw [hws₀]; exact occLetter_chainE_old _ ws _ _ _ _ _ hoc hlz⟩
  rw [cvBack_content Cat K hd hreg]
  simp only [Record.cvBackContent, PlusCatalogue.traceR_old _ _ _ _ hlz]

/-- **The occurrences of the old nodes through the clearing, letter by letter**, given that the occurrences in the
placed cups lie on chains to items or to old contents. -/
theorem cvLetterOccs (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f)
    (hCC : ∀ f < r.faces.length, ∀ q < r.program.length, 0 < Record.itemLen Cat (r.clearVertex x) q →
      ∀ B : OccBlock,
      Record.WBlockAt Cat K (r.clearVertex x) q (.content f B) → leafCount (r.cvE₀ Cat K x f) ≤ B.leaf →
      (∃ κ c off rev, Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.side κ c off rev)) ∨
      (∃ X : OccBlock, X.leaf < leafCount (r.cvE₀ Cat K x f) ∧
        Record.WBlockAt Cat K (r.clearVertex x) q (.content f X) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.content f X))) :
    CvLetterOccs Cat K r x ws := by
  have hws' := Record.clearVertex_program hd
  have hext := clearData_cdExt hs.hub_lt hd
  refine ⟨?_, ?_, ?_⟩
  · intro q hq p y hy
    cases y with
    | content f z =>
      obtain ⟨e, h, -⟩ := cvOcc_content_fwd Cat K hs hS hd hS' hAlign hy
      rw [e]; exact h
    | side κ c k => exact cvOcc_side_fwd Cat K hs hS hd hO hCO hS' hq hy
  · intro q hq p y hy
    cases y with
    | content f z =>
      obtain ⟨e, -, h⟩ := cvOcc_content_fwd Cat K hs hS hd hS' hAlign hy
      rw [e]; exact h
    | side κ c k => exact cvOcc_side_fb Cat K hs hS hd hS' hq hy (cvOcc_side_fwd Cat K hs hS hd hO hCO hS' hq hy)
  · intro q hq p z hz
    have hql : q < (r.clearVertex x).program.length := by
      obtain ⟨m, hm, -⟩ := hext; rw [hws', hm]; simp; omega
    cases z with
    | side κ c k => exact ⟨_, Relation.EqvGen.refl _, cvOcc_side_back Cat K hs hS hd hO hCO hS' hq hz⟩
    | content f z₀ =>
      have hf : f < r.faces.length := by have := hz.1; rwa [clearVertex_faces_length] at this
      by_cases hlz : z₀.1 < leafCount (r.cvE₀ Cat K x f)
      · have := cvOcc_content_old Cat K hs hS hd hS' hAlign hz hlz
        exact ⟨_, Relation.EqvGen.refl _, by rw [this.1]; exact this.2⟩
      · obtain ⟨hp, B, hB, hzB⟩ := block_of_wOcc Cat K hql hz
        cases B with
        | side κ c off rev => cases hzB
        | content f' B' =>
          simp only [Record.wLetter, WPos.content.injEq] at hzB
          obtain ⟨rfl, rfl⟩ := hzB
          rcases hCC f hf q hq (by omega) B' hB (by simp [blockLetter] at hlz; omega) with
            ⟨κ, c, off, rev, hSB, hlk⟩ | ⟨X, hX, hXB, hlk⟩
          · have l := link_of_wChain Cat K hql hp hlk
            refine ⟨_, l, cvOcc_side_back Cat K hs hS hd hO hCO hS' hq ?_⟩
            exact wOcc_of_wBlockAt' Cat K hql hSB hp
          · have l := link_of_wChain Cat K hql hp hlk
            have hXo := wOcc_of_wBlockAt' Cat K hql hXB hp
            refine ⟨_, l, ?_⟩
            simp only [Record.wLetter] at hXo ⊢
            have := cvOcc_content_old Cat K hs hS hd hS' hAlign hXo (by simp only [blockLetter]; exact hX)
            rw [this.1]; exact this.2

end Hub

end SymPlGH.Paper.Section14Record
