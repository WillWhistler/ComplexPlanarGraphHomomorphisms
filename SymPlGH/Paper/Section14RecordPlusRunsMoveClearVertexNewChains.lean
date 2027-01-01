module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNewNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccHub

/-!
# The chains of the new nodes of the clearing (Theorem 14.10, Lemma 14.23)

A new node of the clearing occurs only in the items of the chains below the place where it is written and in the
placed cups. Along the contour with the atoms (`RTree.cv_newConn`): at a chain end the stack node has at most one
occurrence of it, read on the near side as the dual, joined by the sides of the new crossing (`wStep_cross_mirror`);
a readout leaf absorbing the stack has it in the dual of the stack and in the stack, joined by its bends; at a gap of a
forest the cup of the stack carries it from the item before to the item after (the statement `ClearCupChains`). So any
two occurrences of a new node lie on one chain of steps (`cvNewOccs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The two sides of a crossing carry an occurrence and its mirror, letter by letter.** -/
theorem wStep_cross_mirror {r : Record} {q κ P : ℕ} (hc : (κ, P) ∈ Record.crossingItems r)
    (hq : q < r.program.length) (hP : P < r.program.length) {kd : ℕ × Bool}
    (hkd : kd ∈ occN Cat r.program q P false) :
    Record.WStep Cat K r q (.side κ 0 (mirrorN Cat r.program q P kd).1 (mirrorN Cat r.program q P kd).2)
      (.side κ 1 kd.1 kd.2) := by
  intro p hp
  have hb := occ_bound' Cat (r := r) hq hP hkd
  have e₁ := itemLen_plus (Cat := Cat) (r := r) hq
  have e₂ := itemLen_plus (Cat := Cat) (r := r) hP
  obtain ⟨k, d⟩ := kd
  simp only [mirrorN, plusLen] at e₁ e₂ ⊢
  simp only at hb
  rw [← e₁, ← e₂]
  refine ⟨rfl, .inl ⟨P, hc, rfl, rfl, ?_, ?_⟩⟩ <;> cases d <;> simp only [Record.wLetter, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The block of an occurrence in the item of a token. -/
abbrev tokBlock (itN : RItem) (kd : ℕ × Bool) : WBlock := .side itN.key itN.sideCode kd.1 kd.2

/-- **The occurrences of the new nodes in a contour, joined** (see the head of the file): the nodes of its items lie
below `b`; any two occurrences of a new node of the stack or written between `a` and `b` lie on a chain of steps; a
new node written before `a` outside the stack occurs in no item. -/
def NewConnD (r : Record) (x : ℕ) (ws : WordProgram) (T : List (CTok × List PAtom)) (acc : Option ℕ) (a b : ℕ) : Prop :=
  (∀ itN Ch, (CTok.item itN, Ch) ∈ T → itN.node < b) ∧
  (∀ q, r.program.length ≤ q → q < ws.length →
    ((∃ P, acc = some P ∧ SubN Cat ws q P) ∨ (a ≤ q ∧ q < b)) →
    ∀ itN Ch kd itN' Ch' kd', (CTok.item itN, Ch) ∈ T → (CTok.item itN', Ch') ∈ T →
      kd ∈ occN Cat ws q itN.node (itemFlag itN false) → kd' ∈ occN Cat ws q itN'.node (itemFlag itN' false) →
      Record.WChainLinked Cat K (r.clearVertex x) q (tokBlock itN kd) (tokBlock itN' kd')) ∧
  (∀ q, r.program.length ≤ q → q < a → q < ws.length → (∀ P, acc = some P → ¬ SubN Cat ws q P) →
    ∀ itN Ch kd, (CTok.item itN, Ch) ∈ T → kd ∉ occN Cat ws q itN.node (itemFlag itN false))

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
  (hF : Cat.FlatCat) (hS' : StageInv K letters (r.clearVertex x)) (hSup : HubOccsSup Cat r x ws)
  (hCup : ClearCupChains Cat K r x ws)
include hs hS hd hF hS' hSup hCup

omit hF hSup hCup in
/-- **An occurrence in the item of a token is an occurrence of the cleared diagram.** -/
theorem tok_block {itN : RItem} {Ch : List PAtom} (htok : (CTok.item itN, Ch) ∈ r.hubTok x) {q : ℕ}
    {kd : ℕ × Bool} (hkd : kd ∈ occN Cat ws q itN.node (itemFlag itN false)) :
    Record.WBlockAt Cat K (r.clearVertex x) q (tokBlock itN kd) := by
  have hws' := Record.clearVertex_program hd
  have hsd := chain_sideDual K hs hS hd hS' ((hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩)
  refine ⟨?_, itN.node, ?_, ?_⟩
  · rcases hub_item_mem K hs hS hd htok with ⟨h1, h2⟩ | ⟨d, h1, h2⟩
    · exact .inl ⟨_, h1, h2⟩
    · exact .inr ⟨_, d, h1, h2⟩
  · rcases hub_item_mem K hs hS hd htok with ⟨h1, -⟩ | ⟨d, h1, -⟩
    · exact .inl h1
    · exact .inr ⟨d, h1⟩
  · rw [hws', hsd]; exact hkd


/-- At a chain end on the stack node `P`, the occurrences of a new node of the stack in the two sides are joined. -/
theorem newConn_end {κ P : ℕ} {L R : List PAtom} (hP : P < ws.length)
    (hL : (CTok.item ⟨κ, some false, P⟩, L) ∈ r.hubTok x) (hR : (CTok.item ⟨κ, some true, P⟩, R) ∈ r.hubTok x)
    (hLin : LinN Cat ws r.program.length P) {q : ℕ} (hq₀ : r.program.length ≤ q) (hq : q < ws.length)
    {itN itN' : RItem} {kd kd' : ℕ × Bool}
    (hi : itN = ⟨κ, some false, P⟩ ∨ itN = ⟨κ, some true, P⟩) (hi' : itN' = ⟨κ, some false, P⟩ ∨ itN' = ⟨κ, some true, P⟩)
    (hk : kd ∈ occN Cat ws q itN.node (itemFlag itN false)) (hk' : kd' ∈ occN Cat ws q itN'.node (itemFlag itN' false)) :
    Record.WChainLinked Cat K (r.clearVertex x) q (tokBlock itN kd) (tokBlock itN' kd') := by
  have hws' := Record.clearVertex_program hd
  have hcr : (κ, P) ∈ Record.crossingItems (r.clearVertex x) :=
    (clearVertex_crossing_iff hd hs.hub_lt κ P).mpr (.inr ((hubTok_item_iff K hs hS hd).mpr ⟨L, hL⟩))
  -- the occurrences on the two sides
  have near : ∀ k, k ∈ occN Cat ws q P true → ∃ k₁ ∈ occN Cat ws q P false, k = mirrorN Cat ws q P k₁ := by
    intro k h
    rw [occN_true] at h
    obtain ⟨k₁, h₁, rfl⟩ := List.mem_map.mp h
    exact ⟨k₁, h₁, rfl⟩
  have step : ∀ k₁ ∈ occN Cat ws q P false, Record.WChainLinked Cat K (r.clearVertex x) q
      (tokBlock ⟨κ, some false, P⟩ (mirrorN Cat ws q P k₁)) (tokBlock ⟨κ, some true, P⟩ k₁) := by
    intro k₁ h₁
    have hm : mirrorN Cat ws q P k₁ ∈ occN Cat ws q P true := by rw [occN_true]; exact List.mem_map.mpr ⟨k₁, h₁, rfl⟩
    refine Relation.EqvGen.rel _ _ ⟨tok_block Cat K hs hS hd hS' hL (by simpa [itemFlag] using hm),
      tok_block Cat K hs hS hd hS' hR (by simpa [itemFlag] using h₁), ?_⟩
    have := wStep_cross_mirror Cat K (r := r.clearVertex x) hcr (by rw [hws']; exact hq) (by rw [hws']; exact hP)
      (kd := k₁) (by rw [hws']; exact h₁)
    rw [hws'] at this
    exact this
  rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
  · obtain ⟨k₁, h₁, rfl⟩ := near kd (by simpa [itemFlag] using hk)
    obtain ⟨k₂, h₂, rfl⟩ := near kd' (by simpa [itemFlag] using hk')
    rw [hLin q hq₀ hq _ _ h₁ h₂]
    exact Relation.EqvGen.refl _
  · obtain ⟨k₁, h₁, rfl⟩ := near kd (by simpa [itemFlag] using hk)
    have hk₂ : kd' ∈ occN Cat ws q P false := by simpa [itemFlag] using hk'
    rw [hLin q hq₀ hq _ _ h₁ hk₂]
    exact step kd' hk₂
  · obtain ⟨k₂, h₂, rfl⟩ := near kd' (by simpa [itemFlag] using hk')
    have hk₁ : kd ∈ occN Cat ws q P false := by simpa [itemFlag] using hk
    rw [hLin q hq₀ hq _ _ h₂ hk₁]
    exact Relation.EqvGen.symm _ _ (step kd hk₁)
  · have hk₁ : kd ∈ occN Cat ws q P false := by simpa [itemFlag] using hk
    have hk₂ : kd' ∈ occN Cat ws q P false := by simpa [itemFlag] using hk'
    rw [hLin q hq₀ hq _ _ hk₁ hk₂]
    exact Relation.EqvGen.refl _

/-- At a readout leaf absorbing the stack on the node `P`, any two occurrences of a new node are joined. -/
theorem newConn_readout {s₀ : WordProgram} {P z key κ d : ℕ} {L R : List PAtom}
    (hW : ∃ m, ws = (s₀ ++ absorbNodes s₀ P z false) ++ m) (hn₀ : r.program.length ≤ s₀.length)
    (hz : z < r.program.length) (hP : P < s₀.length)
    (htok : (CTok.item ⟨κ, none, s₀.length + 2⟩, L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) ∈ r.hubTok x)
    (hmem : (κ, s₀.length + 2, d + 1) ∈ Record.readoutItems (r.clearVertex x))
    (hLin : LinN Cat ws r.program.length P) {q : ℕ} (hq₀ : r.program.length ≤ q) (hq : q < ws.length)
    {kd kd' : ℕ × Bool} (hk : kd ∈ occN Cat ws q (s₀.length + 2) false)
    (hk' : kd' ∈ occN Cat ws q (s₀.length + 2) false) :
    Record.WChainLinked Cat K (r.clearVertex x) q (tokBlock ⟨κ, none, s₀.length + 2⟩ kd)
      (tokBlock ⟨κ, none, s₀.length + 2⟩ kd') := by
  have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
  have hws' := Record.clearVertex_program hd
  obtain ⟨A₁, A₂⟩ := absorb_occ (Cat := Cat) (ws := ws) (r.program.length) hF hb hW hn₀ hz hP
  by_cases hnew : q = s₀.length ∨ q = s₀.length + 1 ∨ q = s₀.length + 2
  · rw [A₂ q hnew hq kd kd' hk hk']
    exact Relation.EqvGen.refl _
  push_neg at hnew
  obtain ⟨hq0, hq1, hq2⟩ := hnew
  have g := fun i (hi : i < 3) => getD_ext_append' (ws := ws) (s := s₀) (more := absorbNodes s₀ P z false) hW (i := i)
    (by simp [absorbNodes]; omega)
  obtain ⟨hn0, hl0⟩ := g 0 (by omega)
  obtain ⟨hn1, hl1⟩ := g 1 (by omega)
  obtain ⟨hn2, hl2⟩ := g 2 (by omega)
  simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.getD_cons_zero,
    List.getD_cons_succ] at hn0 hn1 hn2
  have pl0 : plusLen Cat ws s₀.length = plusLen Cat ws P := plusLen_dual hl0 hP hn0
  have pl1 : plusLen Cat ws (s₀.length + 1) = plusLen Cat ws s₀.length + plusLen Cat ws z :=
    plusLen_cat hl1 (by omega) (by omega) hn1
  -- the bends of the readout leaf
  have hn₁ : nodeAt (r.clearVertex x).program (s₀.length + 2) = .cat (s₀.length + 2 - 1) P := by
    rw [hws']; simpa [nodeAt] using hn2
  have hn₂ : nodeAt (r.clearVertex x).program (s₀.length + 2 - 1) = .cat (s₀.length + 2 - 2) z := by
    rw [hws']; simpa [nodeAt] using hn1
  have hpairs := readoutPairs_absorb Cat (r.clearVertex x) (d := d) hn₁ hn₂
  have iP : Record.itemLen Cat (r.clearVertex x) P = plusLen Cat ws P := by
    rw [itemLen_plus (Cat := Cat) (r := r.clearVertex x) (by rw [hws']; omega), hws']
  have iD : Record.itemLen Cat (r.clearVertex x) (s₀.length + 2 - 2) = plusLen Cat ws P := by
    rw [show s₀.length + 2 - 2 = s₀.length by omega, itemLen_plus (Cat := Cat) (r := r.clearVertex x)
      (by rw [hws']; exact hl0), hws', pl0]
  have iZ : Record.itemLen Cat (r.clearVertex x) z = plusLen Cat ws z := by
    rw [itemLen_plus (Cat := Cat) (r := r.clearVertex x) (by rw [hws']; omega), hws']
  have iQ : Record.itemLen Cat (r.clearVertex x) q = ((Cat.plusProgram ws).word (Cat.flatAddr ws q)).length := by
    rw [itemLen_plus (Cat := Cat) (r := r.clearVertex x) (by rw [hws']; exact hq), hws']
  rw [iP, iD, iZ] at hpairs
  -- the two places of the new node of the stack
  have place : ∀ k, k ∈ occN Cat ws q (s₀.length + 2) false → ∃ k₀ ∈ occN Cat ws q P false,
      k = mirrorN Cat ws q P k₀ ∨ k = (k₀.1 + plusLen Cat ws (s₀.length + 1), k₀.2) := by
    intro k h
    rcases (A₁ q hq₀ hq hq0 hq1 hq2 k).mp h with h | ⟨hle, h⟩
    · rw [occN_true] at h
      obtain ⟨k₀, h₀, rfl⟩ := List.mem_map.mp h
      exact ⟨k₀, h₀, .inl rfl⟩
    · refine ⟨_, h, .inr ?_⟩
      obtain ⟨k1, k2⟩ := k
      simp only [Prod.mk.injEq, and_true] at hle ⊢
      omega
  have bend : ∀ k₀ ∈ occN Cat ws q P false, Record.WChainLinked Cat K (r.clearVertex x) q
      (tokBlock ⟨κ, none, s₀.length + 2⟩ (mirrorN Cat ws q P k₀))
      (tokBlock ⟨κ, none, s₀.length + 2⟩ (k₀.1 + plusLen Cat ws (s₀.length + 1), k₀.2)) := by
    intro k₀ h₀
    have hbd := plusOcc_bound Cat h₀
    have hm : mirrorN Cat ws q P k₀ ∈ occN Cat ws q (s₀.length + 2) false :=
      (A₁ q hq₀ hq hq0 hq1 hq2 _).mpr (.inl (by rw [occN_true]; exact List.mem_map.mpr ⟨k₀, h₀, rfl⟩))
    have hf : (k₀.1 + plusLen Cat ws (s₀.length + 1), k₀.2) ∈ occN Cat ws q (s₀.length + 2) false :=
      (A₁ q hq₀ hq hq0 hq1 hq2 _).mpr (.inr ⟨by simp, by simpa using h₀⟩)
    refine Relation.EqvGen.rel _ _ ⟨tok_block Cat K hs hS hd hS' htok (by simpa [itemFlag] using hm),
      tok_block Cat K hs hS hd hS' htok (by simpa [itemFlag] using hf), ?_⟩
    intro p hp
    rw [iQ] at hp
    refine ⟨rfl, .inr ⟨s₀.length + 2, d + 1, hmem, rfl, rfl, ?_⟩⟩
    rw [hpairs]
    obtain ⟨k1, k2⟩ := k₀
    simp only at hbd
    rw [pl1, pl0]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨(if (mirrorN Cat ws q P (k1, k2)).2 = true then
      (mirrorN Cat ws q P (k1, k2)).1 + Record.itemLen Cat (r.clearVertex x) q - 1 - p
      else (mirrorN Cat ws q P (k1, k2)).1 + p), List.mem_range.mpr ?_, ?_⟩)
    · simp only [Record.wLetter, mirrorN, iQ, iZ, plusLen] at hbd ⊢
      cases k2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [Record.wLetter, mirrorN, iQ, iZ, plusLen, Prod.mk.injEq, true_and] at hbd ⊢
      cases k2 <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨k₀, h₀, e₀⟩ := place kd hk
  obtain ⟨k₀', h₀', e₀'⟩ := place kd' hk'
  rw [hLin q hq₀ hq _ _ h₀' h₀] at e₀'
  rcases e₀ with rfl | rfl <;> rcases e₀' with rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact bend k₀ h₀
  · exact Relation.EqvGen.symm _ _ (bend k₀ h₀)
  · exact Relation.EqvGen.refl _

omit hS' hSup hCup in
theorem newConn_nil {acc : Option ℕ} {a b : ℕ} : NewConnD Cat K r x ws [] acc a b :=
  ⟨fun _ _ h => by simp at h, fun _ _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ _ h => by simp at h⟩

mutual
/-- **The occurrences of the new nodes along the contour of a cleared tree** (see the head of the file). -/
theorem RTree.cv_newConn : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    r.program.length ≤ s.1.length → (∀ P, acc = some P → P < s.1.length) → t.NodesBelow r.program.length →
    (∃ more, ws = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ P, acc = some P → LinN Cat ws r.program.length P) → (∀ c ∈ (t.bare acc s).1, c ∈ ch) →
    (∃ pre post, r.hubTok x = pre ++ t.ptoks S L R acc s ++ post) →
    NewConnD Cat K r x ws (t.ptoks S L R acc s) acc s.1.length (t.bare acc s).2.1.length
  | .equality .nil, none, s, S, L, R, _, _, _, _, _, _, _, _ => by
    simp only [RTree.ptoks, RTree.bare]
    exact newConn_nil Cat K hs hS hd hF
  | .equality .nil, some P, s, S, L, R, h0, hacc, hn₀, hW, _, hLin, _, ⟨pre, post, hseg⟩ => by
    have hP := hacc P rfl
    have hPw : P < ws.length := by obtain ⟨m, hm⟩ := hW; rw [hm]; simp [RTree.bare]; omega
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := by rw [hseg]; simp [RTree.ptoks]
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := by rw [hseg]; simp [RTree.ptoks]
    have hmem : ∀ itN Ch, (CTok.item itN, Ch) ∈ RTree.ptoks S L R (some P) (.equality .nil) s →
        itN = ⟨s.2, some false, P⟩ ∨ itN = ⟨s.2, some true, P⟩ := by
      intro itN Ch h
      simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl rfl
      · exact .inr rfl
    simp only [RTree.bare]
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h
      rcases hmem itN Ch h with rfl | rfl <;> exact hP
    · intro q hq₀ hq hcond itN Ch kd itN' Ch' kd' h h' hk hk'
      have hsub : SubN Cat ws q P := by
        rcases hcond with ⟨P', e, hs'⟩ | ⟨h1, h2⟩
        · cases e; exact hs'
        · omega
      exact newConn_end Cat K hs hS hd hF hS' hSup hCup hPw hL hR (hLin P rfl) hq₀ hq (hmem _ _ h) (hmem _ _ h')
        hk hk'
    · intro q hq₀ hqa hq hns itN Ch kd h hk
      have hns' := hns P rfl
      rcases hmem itN Ch h with rfl | rfl
      · simp only [itemFlag, Bool.not_false] at hk
        rw [occN_true] at hk
        obtain ⟨k₁, h₁, -⟩ := List.mem_map.mp hk
        exact hns' ⟨k₁, h₁⟩
      · exact hns' ⟨kd, by simpa [itemFlag] using hk⟩
  | .equality (.cons t rest), acc, s, S, L, R, h0, hacc, hn₀, hW, hLR, hLin, hch, hseg => by
    rw [RTree.bare_equality_cons] at hW hch ⊢
    rw [RTree.ptoks] at hseg ⊢
    exact RForest.cv_newConn (.cons t rest) acc s S L R (fun h => by cases h) h0 hacc hn₀ hW hLR hLin hch hseg
  | .crossing key p inv c, acc, s, S, L, R, h0, hacc, hn₀, hW, _, hLin, hch, hseg => by
    have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    rw [RTree.bare_crossing] at hW hch ⊢
    rw [RTree.ptoks] at hseg ⊢
    obtain ⟨m₁, hm₁, -⟩ := pushNode_cdExt s.1 acc p inv
    obtain ⟨m₂, hm₂, -⟩ := RTree.bare_cdExt c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    have hWp : ∃ more, ws = (pushNode s.1 acc p inv).2 ++ more := by
      obtain ⟨m, hm⟩ := hW; exact ⟨m₂ ++ m, by rw [hm, hm₂]; simp⟩
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hm₁]; simp
    have hpn : p < s.1.length := by have := hn₀.1; omega
    obtain ⟨O₁, O₂, O₃, O₄⟩ := pushNode_occ (Cat := Cat) (ws := ws) (r.program.length) hF hb hWp h0 hn₀.1 hacc hLin
    have IH := RTree.cv_newConn c _ _ _ _ _ (by simp only; omega) (fun P h => by cases h; exact pushNode_lt inv hpn hacc)
      hn₀.2 hW (fun h => by cases h) (fun P h => by cases h; exact O₁) hch hseg
    obtain ⟨I₁, I₂, I₃⟩ := IH
    refine ⟨I₁, ?_, ?_⟩
    · intro q hq₀ hq hcond
      apply I₂ q hq₀ hq
      rcases hcond with ⟨P, e, hsP⟩ | ⟨h1, h2⟩
      · exact .inl ⟨_, rfl, O₂ q hq₀ hq P e hsP⟩
      · by_cases h3 : q < (pushNode s.1 acc p inv).2.length
        · exact .inl ⟨_, rfl, O₃ q h1 h3⟩
        · exact .inr ⟨by simp only; omega, h2⟩
    · intro q hq₀ hqa hq hns
      exact I₃ q hq₀ (by simp only; omega) hq (fun P e => by cases e; exact O₄ q hq₀ hqa hq hns)
  | .readout key k z d, none, s, S, L, R, h0, _, hn₀, _, _, _, _, _ => by
    have hz : z < r.program.length := hn₀
    have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    simp only [RTree.bare]
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only; omega
    · intro q hq₀ hq _ itN Ch kd itN' Ch' kd' h _ hk _
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [occN_lt hF hb hq (by simp only; omega)] at hk
      simp at hk
    · intro q hq₀ _ hq _ itN Ch kd h hk
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [occN_lt hF hb hq (by simp only; omega)] at hk
      simp at hk
  | .readout key k z d, some P, s, S, L, R, h0, hacc, hn₀, hW, _, hLin, hch, ⟨pre, post, hseg⟩ => by
    have hz : z < r.program.length := hn₀
    have hP := hacc P rfl
    have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    simp only [RTree.bare] at hW hch ⊢
    have htok : (CTok.item ⟨s.2, none, s.1.length + 2⟩, L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R) ∈ r.hubTok x := by
      rw [hseg]; simp [RTree.ptoks]
    have hmem : (s.2, s.1.length + 2, d + 1) ∈ Record.readoutItems (r.clearVertex x) :=
      clearVertex_readout_mem hd hs.hub_lt
        (List.mem_flatMap.mpr ⟨_, hch _ (List.mem_singleton_self _), by simp [RTree.readoutsKND]⟩)
    obtain ⟨A₁, -⟩ := absorb_occ (Cat := Cat) (ws := ws) (r.program.length) hF hb hW h0 hz hP
    have hone : ∀ itN Ch, (CTok.item itN, Ch) ∈ RTree.ptoks S L R (some P) (.readout key k z d) s →
        itN = ⟨s.2, none, s.1.length + 2⟩ := by
      intro itN Ch h
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      exact h.1
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h
      rw [hone itN Ch h]; simp [absorbNodes]
    · intro q hq₀ hq _ itN Ch kd itN' Ch' kd' h h' hk hk'
      obtain rfl := hone itN Ch h
      obtain rfl := hone itN' Ch' h'
      exact newConn_readout Cat K hs hS hd hF hS' hSup hCup hW h0 hz hP htok hmem (hLin P rfl) hq₀ hq
        (by simpa [itemFlag] using hk) (by simpa [itemFlag] using hk')
    · intro q hq₀ hqa hq hns itN Ch kd h hk
      obtain rfl := hone itN Ch h
      have hk' : kd ∈ occN Cat ws q (s.1.length + 2) false := by simpa [itemFlag] using hk
      rcases (A₁ q hq₀ hq (by omega) (by omega) (by omega) kd).mp hk' with h₁ | ⟨-, h₁⟩
      · rw [occN_true] at h₁
        obtain ⟨k₁, h₂, -⟩ := List.mem_map.mp h₁
        exact hns P rfl ⟨k₁, h₂⟩
      · exact hns P rfl ⟨_, h₁⟩
  | .corner c, none, s, S, L, R, _, _, _, _, _, _, _, _ => by
    simp only [RTree.bare]
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h; simp [RTree.ptoks] at h
    · intro _ _ _ _ itN Ch _ _ _ _ h; simp [RTree.ptoks] at h
    · intro _ _ _ _ _ itN Ch _ h; simp [RTree.ptoks] at h
  | .corner cn, some P, s, S, L, R, h0, hacc, hn₀, hW, _, hLin, _, ⟨pre, post, hseg⟩ => by
    have hP := hacc P rfl
    have hPw : P < ws.length := by obtain ⟨m, hm⟩ := hW; rw [hm]; simp [RTree.bare]; omega
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := by rw [hseg]; simp [RTree.ptoks]
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := by rw [hseg]; simp [RTree.ptoks]
    have hmem : ∀ itN Ch, (CTok.item itN, Ch) ∈ RTree.ptoks S L R (some P) (.corner cn) s →
        itN = ⟨s.2, some false, P⟩ ∨ itN = ⟨s.2, some true, P⟩ := by
      intro itN Ch h
      simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        reduceCtorEq, false_and, false_or, CTok.item.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact .inl rfl
      · exact .inr rfl
    simp only [RTree.bare]
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h
      rcases hmem itN Ch h with rfl | rfl <;> exact hP
    · intro q hq₀ hq hcond itN Ch kd itN' Ch' kd' h h' hk hk'
      have hsub : SubN Cat ws q P := by
        rcases hcond with ⟨P', e, hs'⟩ | ⟨h1, h2⟩
        · cases e; exact hs'
        · omega
      exact newConn_end Cat K hs hS hd hF hS' hSup hCup hPw hL hR (hLin P rfl) hq₀ hq (hmem _ _ h) (hmem _ _ h')
        hk hk'
    · intro q hq₀ hqa hq hns itN Ch kd h hk
      have hns' := hns P rfl
      rcases hmem itN Ch h with rfl | rfl
      · simp only [itemFlag, Bool.not_false] at hk
        rw [occN_true] at hk
        obtain ⟨k₁, h₁, -⟩ := List.mem_map.mp hk
        exact hns' ⟨k₁, h₁⟩
      · exact hns' ⟨kd, by simpa [itemFlag] using hk⟩

theorem RForest.cv_newConn : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    cs ≠ .nil → r.program.length ≤ s.1.length → (∀ P, acc = some P → P < s.1.length) →
    cs.NodesBelow r.program.length →
    (∃ more, ws = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    (∀ P, acc = some P → LinN Cat ws r.program.length P) → (∀ c ∈ (cs.bare acc s).1, c ∈ ch) →
    (∃ pre post, r.hubTok x = pre ++ cs.ptoks S L R acc s ++ post) →
    NewConnD Cat K r x ws (cs.ptoks S L R acc s) acc s.1.length (cs.bare acc s).2.1.length
  | .nil, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, S, L, R, _, h0, hacc, hn₀, hW, hLR, hLin, hch, hseg => by
    rw [RForest.bare_cons] at hW hch ⊢
    simp only [RForest.bare, List.append_nil] at hW hch ⊢
    rw [RForest.ptoks] at hseg ⊢
    exact RTree.cv_newConn t acc s S L R h0 hacc hn₀.1 hW hLR hLin hch hseg
  | .cons t (.cons t' rest), acc, s, S, L, R, _, h0, hacc, hn₀, hW, hLR, hLin, hch, ⟨pre, post, hseg⟩ => by
    have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
    have hws' := Record.clearVertex_program hd
    rw [RForest.bare_cons] at hW hch ⊢
    rw [RForest.ptoks] at hseg ⊢
    obtain ⟨m₁, hm₁, -⟩ := RTree.bare_cdExt t acc s
    obtain ⟨m₂, hm₂, -⟩ := RForest.bare_cdExt (.cons t' rest) acc (t.bare acc s).2
    have hWt : ∃ more, ws = (t.bare acc s).2.1 ++ more := by
      obtain ⟨m, hm⟩ := hW; exact ⟨m₂ ++ m, by rw [hm, hm₂]; simp⟩
    have hl : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    have hl₂ : (t.bare acc s).2.1.length ≤ (RForest.bare acc (.cons t' rest) (t.bare acc s).2).2.1.length := by
      rw [hm₂]; simp
    simp only at hW hch ⊢
    obtain ⟨t₁, t₂, t₃⟩ := RTree.cv_newConn t acc s S L (cupHalfA S acc) h0 hacc hn₀.1 hWt
      (fun h => ⟨(hLR h).1, by subst h; rfl⟩) hLin (fun c h => hch c (List.mem_append_left _ h))
      ⟨pre, (CTok.gap acc, [PAtom.gapM acc]) :: RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest)
        (t.bare acc s).2 ++ post, by rw [hseg]; simp⟩
    obtain ⟨r₁, r₂, r₃⟩ := RForest.cv_newConn (.cons t' rest) acc (t.bare acc s).2 S (cupHalfB S acc) R
      (fun h => by cases h) (by omega) (fun P h => by have := hacc P h; omega) hn₀.2 hW
      (fun h => ⟨by subst h; rfl, (hLR h).2⟩) hLin (fun c h => hch c (List.mem_append_right _ h))
      ⟨pre ++ t.ptoks S L (cupHalfA S acc) acc s ++ [(CTok.gap acc, [PAtom.gapM acc])], post, by rw [hseg]; simp⟩
    have hmem : ∀ itN Ch, (CTok.item itN, Ch) ∈ t.ptoks S L (cupHalfA S acc) acc s ++
        (CTok.gap acc, [PAtom.gapM acc]) :: RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (t.bare acc s).2 →
        (CTok.item itN, Ch) ∈ t.ptoks S L (cupHalfA S acc) acc s ∨
          (CTok.item itN, Ch) ∈ RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (t.bare acc s).2 := by
      intro itN Ch h
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · simp at h
        · exact .inr h
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h
      rcases hmem itN Ch h with h | h
      · have := t₁ itN Ch h; omega
      · exact r₁ itN Ch h
    · intro q hq₀ hq hcond itN Ch kd itN' Ch' kd' h h' hk hk'
      by_cases hsub : ∃ P, acc = some P ∧ SubN Cat ws q P
      · obtain ⟨P, rfl, kd₀, hkd₀⟩ := hsub
        have hT := t₂ q hq₀ hq (.inl ⟨P, rfl, kd₀, hkd₀⟩)
        have hRr := r₂ q hq₀ hq (.inl ⟨P, rfl, kd₀, hkd₀⟩)
        obtain ⟨-, itA, Y, Tt', eA⟩ := RTree.ptoks_ends S L (cupHalfA S (some P)) P t s
        obtain ⟨⟨itB, X, Tr', eB⟩, -⟩ := RForest.ptoks_ends S (cupHalfB S (some P)) R P (.cons t' rest)
          (t.bare (some P) s).2 (fun h => by cases h)
        simp only [cupHalfA, cupHalfB] at eA eB
        have hdec : r.hubTok x = (pre ++ Tt') ++ (CTok.item itA, Y ++ [PAtom.cupA P S]) ::
            (CTok.gap (some P), [PAtom.gapM (some P)]) :: (CTok.item itB, PAtom.cupB P S :: X) :: (Tr' ++ post) := by
          rw [hseg]; simp only [cupHalfA, cupHalfB] at eA eB ⊢; rw [eA, eB]; simp
        have hA : (CTok.item itA, Y ++ [PAtom.cupA P S]) ∈ r.hubTok x := by rw [hdec]; simp
        have hBm : (CTok.item itB, PAtom.cupB P S :: X) ∈ r.hubTok x := by rw [hdec]; simp
        have hAo : (patomsFlen Cat ws Y + kd₀.1, kd₀.2) ∈ occN Cat ws q itA.node (itemFlag itA false) := by
          refine hSup itA _ hA q hq _ ?_
          have := mem_atomOccs_of ws q (a := PAtom.cupA P S) (pb := (P, false)) rfl hkd₀ [] Y 0
          simpa using this
        have hm : mirrorN Cat ws q P kd₀ ∈ occN Cat ws q P true := by
          rw [occN_true]; exact List.mem_map.mpr ⟨kd₀, hkd₀, rfl⟩
        have hBo : mirrorN Cat ws q P kd₀ ∈ occN Cat ws q itB.node (itemFlag itB false) := by
          refine hSup itB _ hBm q hq _ ?_
          have := mem_atomOccs_of ws q (a := PAtom.cupB P S) (pb := (P, true)) rfl hm X [] 0
          simpa [patomsFlen_nil] using this
        have hlink : Record.WChainLinked Cat K (r.clearVertex x) q (tokBlock itA (patomsFlen Cat ws Y + kd₀.1, kd₀.2))
            (tokBlock itB (mirrorN Cat ws q P kd₀)) :=
          (show ClearCupChains Cat K r x ws from hCup) (pre ++ Tt') (Tr' ++ post) itA itB Y X P S hdec q (by rw [hws']; exact hq) kd₀ hkd₀
            (tok_block Cat K hs hS hd hS' hA hAo) (tok_block Cat K hs hS hd hS' hBm hBo)
        have eAm : (CTok.item itA, Y ++ [PAtom.cupA P S]) ∈ t.ptoks S L [PAtom.cupA P S] (some P) s := by rw [eA]; simp
        have eBm : (CTok.item itB, PAtom.cupB P S :: X) ∈
            RForest.ptoks S [PAtom.cupB P S] R (some P) (.cons t' rest) (t.bare (some P) s).2 := by rw [eB]; simp
        simp only [cupHalfA, cupHalfB] at hT hRr hmem h h'
        rcases hmem itN Ch h with h₁ | h₁ <;> rcases hmem itN' Ch' h' with h₂ | h₂
        · exact hT _ _ _ _ _ _ h₁ h₂ hk hk'
        · exact Relation.EqvGen.trans _ _ _ (hT _ _ _ _ _ _ h₁ eAm hk hAo)
            (Relation.EqvGen.trans _ _ _ hlink (hRr _ _ _ _ _ _ eBm h₂ hBo hk'))
        · exact Relation.EqvGen.trans _ _ _ (hRr _ _ _ _ _ _ h₁ eBm hk hBo)
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hlink) (hT _ _ _ _ _ _ eAm h₂ hAo hk'))
        · exact hRr _ _ _ _ _ _ h₁ h₂ hk hk'
      · have hns : ∀ P, acc = some P → ¬ SubN Cat ws q P := fun P e hs' => hsub ⟨P, e, hs'⟩
        rcases hcond with hc | ⟨hqa, hqb⟩
        · exact absurd hc hsub
        by_cases hqt : q < (t.bare acc s).2.1.length
        · have noR : ∀ itN Ch kd, (CTok.item itN, Ch) ∈
              RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (t.bare acc s).2 →
              kd ∉ occN Cat ws q itN.node (itemFlag itN false) := r₃ q hq₀ hqt hq hns
          rcases hmem itN Ch h with h₁ | h₁
          · rcases hmem itN' Ch' h' with h₂ | h₂
            · exact t₂ q hq₀ hq (.inr ⟨hqa, hqt⟩) _ _ _ _ _ _ h₁ h₂ hk hk'
            · exact absurd hk' (noR _ _ _ h₂)
          · exact absurd hk (noR _ _ _ h₁)
        · have noT : ∀ itN Ch kd, (CTok.item itN, Ch) ∈ t.ptoks S L (cupHalfA S acc) acc s →
              kd ∉ occN Cat ws q itN.node (itemFlag itN false) := by
            intro itN Ch kd h hk
            have := t₁ itN Ch h
            rw [occN_lt hF hb hq (by omega)] at hk
            simp at hk
          rcases hmem itN Ch h with h₁ | h₁
          · exact absurd hk (noT _ _ _ h₁)
          · rcases hmem itN' Ch' h' with h₂ | h₂
            · exact absurd hk' (noT _ _ _ h₂)
            · exact r₂ q hq₀ hq (.inr ⟨by omega, hqb⟩) _ _ _ _ _ _ h₁ h₂ hk hk'
    · intro q hq₀ hqa hq hns itN Ch kd h hk
      rcases hmem itN Ch h with h | h
      · exact t₃ q hq₀ hqa hq hns itN Ch kd h hk
      · exact r₃ q hq₀ (by omega) hq hns itN Ch kd h hk
end

/-- **The occurrences of the new nodes in the cleared tree, joined.** -/
theorem hubTok_newConn : NewConnD Cat K r x ws (r.hubTok x) none r.program.length ws.length := by
  obtain ⟨-, hch, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  have := RTree.cv_newConn Cat K hs hS hd hF hS' hSup hCup (r.cvTree x) none r.cvState [] [] [] (le_refl _)
    (fun _ h => by cases h) hn ⟨[], by rw [hws]; simp⟩ (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases h)
    (fun c h => by rw [hch]; exact h) ⟨[], [], by simp [Record.hubTok]⟩
  rw [← hws] at this
  exact this

omit hSup hCup in
/-- **An occurrence of a new node at a side of the cleared record is an occurrence in the item of a token.** -/
theorem new_side_tok {q : ℕ} (hq₀ : r.program.length ≤ q) (hq : q < ws.length) {κ c off : ℕ} {rev : Bool}
    (hB : Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev)) :
    ∃ itN Ch kd, (CTok.item itN, Ch) ∈ r.hubTok x ∧ kd ∈ occN Cat ws q itN.node (itemFlag itN false) ∧
      (WBlock.side κ c off rev : WBlock) = tokBlock itN kd := by
  have hws' := Record.clearVertex_program hd
  obtain ⟨hkc, p', hp', ho⟩ := hB
  obtain ⟨hc2, T, hT, hiT⟩ := occ_side_item hS'.keysNodup hkc hp'
  have hit : (⟨κ, codeSide c, p'⟩ : RItem) ∈ (r.clearVertex x).rtrees.flatMap RTree.ritems :=
    List.mem_flatMap.mpr ⟨T, hT, hiT⟩
  rcases (clearVertex_ritems hs hS hd).mp hit with h | h
  · -- the items of the other trees are on old nodes
    exfalso
    obtain ⟨T₀, hT₀, hiT₀⟩ := List.mem_flatMap.mp h
    rw [RTree.ritems_oatoms] at hiT₀
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hiT₀
    cases a₀ with
    | old it inv =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      have hTr : T₀ ∈ r.trees := by
        have := otherTrees_sub K hs hS hd hT₀
        rw [Record.clearGrown_rtrees] at this; exact this
      have hpl := RTree.oatoms_node_lt T₀ (hS.treesBelow T₀ hTr) ha₀
      simp only at hpl
      have hb : Backward ws := (clearData_program hd hS.backward hS.treesBelow hS.fit).1
      rw [hws'] at ho
      rw [portOccs_of_lt _ ((hF ws hb p' (by omega) q hq).2.2 (by omega))] at ho
      simp at ho
    | _ => simp [oldItem] at e₀
  · obtain ⟨Ch, htok⟩ := (hubTok_item_iff K hs hS hd).mp h
    have hsd := chain_sideDual K hs hS hd hS' h
    simp only [sideCode_codeSide κ p' hc2] at hsd
    refine ⟨⟨κ, codeSide c, p'⟩, Ch, (off, rev), htok, ?_, ?_⟩
    · rw [hws', hsd] at ho; exact ho
    · simp only [tokBlock, sideCode_codeSide κ p' hc2]

/-- **Any two occurrences of a new node of the clearing lie on one chain of steps, and their letters on one run**,
given that the occurrences of a new node in the placed cups lie on chains to items. -/
theorem cvNewOccs (hCCn : ∀ f < r.faces.length, ∀ q, r.program.length ≤ q → q < ws.length → ∀ B : OccBlock,
      Record.WBlockAt Cat K (r.clearVertex x) q (.content f B) →
      ∃ κ c off rev, Record.WBlockAt Cat K (r.clearVertex x) q (.side κ c off rev) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q (.content f B) (.side κ c off rev)) :
    CvNewOccs Cat K r x := by
  have hws' := Record.clearVertex_program hd
  obtain ⟨-, N₂, -⟩ := hubTok_newConn Cat K hs hS hd hF hS' hSup hCup
  have toTok : ∀ q, r.program.length ≤ q → q < ws.length → ∀ B, Record.WBlockAt Cat K (r.clearVertex x) q B →
      ∃ itN Ch kd, (CTok.item itN, Ch) ∈ r.hubTok x ∧ kd ∈ occN Cat ws q itN.node (itemFlag itN false) ∧
        Record.WChainLinked Cat K (r.clearVertex x) q B (tokBlock itN kd) := by
    intro q hq₀ hq B hB
    cases B with
    | side κ c off rev =>
      obtain ⟨itN, Ch, kd, h1, h2, e⟩ := new_side_tok Cat K hs hS hd hF hS' hq₀ hq hB
      exact ⟨itN, Ch, kd, h1, h2, by rw [e]; exact Relation.EqvGen.refl _⟩
    | content f B₀ =>
      have hf : f < r.faces.length := by have := hB.1; rwa [clearVertex_faces_length] at this
      obtain ⟨κ, c, off, rev, hSB, hl⟩ := hCCn f hf q hq₀ hq B₀ hB
      obtain ⟨itN, Ch, kd, h1, h2, e⟩ := new_side_tok Cat K hs hS hd hF hS' hq₀ hq hSB
      exact ⟨itN, Ch, kd, h1, h2, by rw [← e]; exact hl⟩
  have chains : ∀ q, r.program.length ≤ q → q < ws.length → ∀ B B',
      Record.WBlockAt Cat K (r.clearVertex x) q B → Record.WBlockAt Cat K (r.clearVertex x) q B' →
      Record.WChainLinked Cat K (r.clearVertex x) q B B' := by
    intro q hq₀ hq B B' hB hB'
    obtain ⟨itN, Ch, kd, h1, h2, l1⟩ := toTok q hq₀ hq B hB
    obtain ⟨itN', Ch', kd', h1', h2', l2⟩ := toTok q hq₀ hq B' hB'
    exact Relation.EqvGen.trans _ _ _ l1 (Relation.EqvGen.trans _ _ _
      (N₂ q hq₀ hq (.inr ⟨hq₀, hq⟩) itN Ch kd itN' Ch' kd' h1 h1' h2 h2') (Relation.EqvGen.symm _ _ l2))
  refine ⟨?_, ?_⟩
  · intro q hq hnew p y z hy hz
    have hq' : q < ws.length := by rw [← hws']; exact hq
    obtain ⟨hp, B, hB, rfl⟩ := block_of_wOcc Cat K hq hy
    obtain ⟨-, B', hB', rfl⟩ := block_of_wOcc Cat K hq hz
    exact link_of_wChain Cat K hq hp (chains q (by omega) hq' B B' hB hB')
  · intro q hq hnew B B' hB hB'
    exact chains q (by omega) (by rw [← hws']; exact hq) B B' hB hB'

end Hub

end SymPlGH.Paper.Section14Record
