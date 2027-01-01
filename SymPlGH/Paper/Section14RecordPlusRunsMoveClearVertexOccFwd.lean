module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccLetters

@[expose] public section

-- import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccs

/-!
# An occurrence of an old node goes forward through the clearing (Theorem 14.10, Lemma 14.23)

An occurrence of an old node at a side of an old item of the tree of the vertex is an occurrence at the letters of
its atom in the item of its token (`hubTok_occs`), since both read the node of the item by the flag of its side and
passage (`sideDual_of_atom`, `hub_sideDual`, `chain_sideDual`); at an item of the other trees it stays; in a content
it stays, the old content being the first factor of the content with the placed cups (`cvOcc_fwd`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem itemFlag_unren (b : ℕ) {it it' : RItem} {inv inv' : Bool}
    (h : CAtom.unren b (.old it inv) = .old it' inv') : itemFlag it' inv' = itemFlag it inv := by
  by_cases hb : b ≤ it.key
  · simp only [CAtom.unren, if_pos hb, CAtom.old.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨κ, s, p⟩ := it
    rcases s with _ | _ | _ <;> simp [itemFlag, RItem.unren, hb]
  · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- The side and node of an occurrence at a side: an item of a tree. -/
theorem occ_side_item {r : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup) {κ c p' : ℕ}
    (hkc : (∃ p'', (κ, p'') ∈ Record.crossingItems r ∧ c < 2) ∨ (∃ p'' d, (κ, p'', d) ∈ Record.readoutItems r ∧ c = 2))
    (hp' : (κ, p') ∈ Record.crossingItems r ∨ ∃ d, (κ, p', d) ∈ Record.readoutItems r) :
    c ≤ 2 ∧ ∃ T ∈ r.rtrees, (⟨κ, codeSide c, p'⟩ : RItem) ∈ T.ritems := by
  obtain ⟨u₁, u₂⟩ := items_key_unique hnd
  rcases hkc with ⟨p'', hc, hlt⟩ | ⟨p'', d, hr, rfl⟩
  · rcases hp' with hp' | ⟨d, hr⟩
    · obtain rfl := u₁ κ p'' p' hc hp'
      unfold Record.crossingItems at hc
      obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hc
      refine ⟨by omega, T, hT, ?_⟩
      rcases c with _ | _ | c
      · exact (RTree.near_mem_ritems_iff T κ p'').mpr hTc
      · exact (RTree.far_mem_ritems_iff T κ p'').mpr hTc
      · omega
    · exact absurd (u₂ κ p'' p' d hc hr) id
  · rcases hp' with hp' | ⟨d', hr'⟩
    · exact absurd (u₂ κ p' p'' d hp' hr) id
    · unfold Record.readoutItems at hr'
      obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hr'
      exact ⟨le_refl _, T, hT, (RTree.readout_mem_ritems T κ p').mpr ⟨d', hTc⟩⟩

section Generic

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram) (q : ℕ)

/-- **An occurrence in a list of atoms is an occurrence in one of them**, at its port. -/
theorem mem_atomOccs_split : ∀ (A : List PAtom) (off : ℕ) (kd : ℕ × Bool), kd ∈ atomOccs Cat W q A off →
    ∃ A₁ a A₂ pb, A = A₁ ++ a :: A₂ ∧ a.port = some pb ∧ off + patomsFlen Cat W A₁ ≤ kd.1 ∧
      (kd.1 - (off + patomsFlen Cat W A₁), kd.2) ∈
        portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W pb.1, pb.2)
  | [], _, _, h => by simp [atomOccs] at h
  | a :: A, off, kd, h => by
    rw [atomOccs, List.mem_append] at h
    rcases h with h | h
    · cases hp : a.port with
      | none => rw [hp] at h; simp at h
      | some pb =>
        rw [hp] at h
        obtain ⟨kd', hkd', rfl⟩ := List.mem_map.mp h
        exact ⟨[], a, A, pb, rfl, hp, by simp [patomsFlen_nil], by simpa [patomsFlen_nil] using hkd'⟩
    · obtain ⟨A₁, b, A₂, pb, rfl, hp, hle, hk⟩ := mem_atomOccs_split A _ kd h
      refine ⟨a :: A₁, b, A₂, pb, rfl, hp, ?_, ?_⟩
      · rw [patomsFlen_cons]; omega
      · rw [patomsFlen_cons, ← Nat.add_assoc]; exact hk

/-- **An occurrence in a list of atoms of a stack is an occurrence in one of them.** -/
theorem mem_catomOccs_split : ∀ (S : List CAtom) (off : ℕ) (kd : ℕ × Bool), kd ∈ catomOccs Cat W q S off →
    ∃ S₁ it inv S₂, S = S₁ ++ CAtom.old it inv :: S₂ ∧ off + atomsFlen Cat W S₁ ≤ kd.1 ∧
      (kd.1 - (off + atomsFlen Cat W S₁), kd.2) ∈
        portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W it.node, itemFlag it inv)
  | [], _, _, h => by simp [catomOccs] at h
  | a :: S, off, kd, h => by
    rw [catomOccs, List.mem_append] at h
    rcases h with h | h
    · cases a with
      | old it inv =>
        simp only [CAtom.port] at h
        obtain ⟨kd', hkd', rfl⟩ := List.mem_map.mp h
        exact ⟨[], it, inv, S, rfl, by simp [atomsFlen_nil], by simpa [atomsFlen_nil] using hkd'⟩
      | _ => simp [CAtom.port] at h
    · obtain ⟨S₁, it, inv, S₂, rfl, hle, hk⟩ := mem_catomOccs_split S _ kd h
      refine ⟨a :: S₁, it, inv, S₂, rfl, ?_, ?_⟩
      · rw [atomsFlen_cons]; omega
      · rw [atomsFlen_cons, ← Nat.add_assoc]; exact hk

variable {Cat} (ws : WordProgram)

/-- The leaves of an expression are leaves of it with placed cups, and back. -/
theorem leaves_cupChainR (x : CExpr Pd.R.signature) : ∀ (ss : List PlusCatalogue.CupData) (e : ℕ × CExpr Pd.R.signature),
    (e ∈ leavesFrom x 0 → e ∈ leavesFrom (Cat.cupChainR ws x ss) 0) ∧
      (e ∈ leavesFrom (Cat.cupChainR ws x ss) 0 → e.1 < leafCount x → e ∈ leavesFrom x 0)
  | [], e => ⟨id, fun h _ => h⟩
  | s :: ss, e => by
    obtain ⟨i₁, i₂⟩ := leaves_cupChainR x ss e
    have hle := PlusCatalogue.leafCount_x_le (Cat := Cat) (ws := ws) x ss
    refine ⟨fun h => ?_, fun h hl => ?_⟩
    · rw [PlusCatalogue.cupChainR, mem_leavesFrom_comp0]
      exact .inl ⟨i₁ h, by have := (leavesFrom_bound _ 0 e (i₁ h)).2; omega⟩
    · rw [PlusCatalogue.cupChainR, mem_leavesFrom_comp0] at h
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact i₂ h hl
      · omega

theorem occLetter_chainE (x : CExpr Pd.R.signature) (ss : List PlusCatalogue.CupData) (Q p : ℕ) (z : ℕ × ℕ) :
    OccLetter W x Q p z → OccLetter W (Cat.chainE ws x ss) Q p z := by
  rintro ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩
  rw [PlusCatalogue.chainE_eq_cupChainR]
  exact ⟨hp, e, (leaves_cupChainR ws x ss.reverse e).1 he, bp, hbp, kd, hkd, rfl⟩

theorem occLetter_chainE_old (x : CExpr Pd.R.signature) (ss : List PlusCatalogue.CupData) (Q p : ℕ) (z : ℕ × ℕ)
    (h : OccLetter W (Cat.chainE ws x ss) Q p z) (hz : z.1 < leafCount x) : OccLetter W x Q p z := by
  obtain ⟨hp, e, he, bp, hbp, kd, hkd, rfl⟩ := h
  rw [PlusCatalogue.chainE_eq_cupChainR] at he
  exact ⟨hp, e, (leaves_cupChainR ws x ss.reverse e).2 he hz, bp, hbp, kd, hkd, rfl⟩

theorem occLetter_lt (x : CExpr Pd.R.signature) (Q p : ℕ) (z : ℕ × ℕ) (h : OccLetter W x Q p z) :
    z.1 < leafCount x := by
  obtain ⟨-, e, he, -, -, -, -, rfl⟩ := h
  have := (leavesFrom_bound x 0 e he).2
  simpa using this

/-- **An occurrence in an atom is an occurrence in the list.** -/
theorem mem_atomOccs_of {a : PAtom} {pb : ℕ × Bool} (hpb : a.port = some pb) {kd : ℕ × Bool}
    (hkd : kd ∈ portOccs (Cat.plusProgram W) (Cat.flatAddr W q) (Cat.flatAddr W pb.1, pb.2)) (A₂ : List PAtom) :
    ∀ (A₁ : List PAtom) (off : ℕ), (off + patomsFlen Cat W A₁ + kd.1, kd.2) ∈ atomOccs Cat W q (A₁ ++ a :: A₂) off
  | [], off => by
    simp only [patomsFlen_nil, Nat.add_zero, List.nil_append, atomOccs, hpb, List.mem_append]
    exact .inl (List.mem_map.mpr ⟨kd, hkd, rfl⟩)
  | b :: A₁, off => by
    rw [List.cons_append, atomOccs, List.mem_append]
    refine .inr ?_
    have := mem_atomOccs_of hpb hkd A₂ A₁ (off + b.flen Cat W)
    rw [patomsFlen_cons, ← Nat.add_assoc off]
    exact this

/-- **The cups of a contour are on nodes of the program.** -/
def CupLt (n : ℕ) (T : List (CTok × List PAtom)) : Prop :=
  ∀ tk ∈ T, ∀ a ∈ tk.2, ∀ P S, a.cupOf = some (P, S) → P < n

theorem CupLt.append {n : ℕ} {A B : List (CTok × List PAtom)} (hA : CupLt n A) (hB : CupLt n B) :
    CupLt n (A ++ B) := by
  intro tk h
  rcases List.mem_append.mp h with h | h
  · exact hA tk h
  · exact hB tk h

theorem cupLt_of {n : ℕ} {T : List (CTok × List PAtom)} {Q : List PAtom}
    (hT : ∀ tk ∈ T, ∀ a ∈ tk.2, a ∈ Q ∨ a.cupOf = none) (hQ : ∀ a ∈ Q, ∀ P S, a.cupOf = some (P, S) → P < n) :
    CupLt n T := by
  intro tk htk a ha P S hc
  rcases hT tk htk a ha with h | h
  · exact hQ a h P S hc
  · rw [h] at hc; cases hc

mutual
theorem RTree.ptoks_cupLt (n : ℕ) : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → (t.bare acc s).2.1.length ≤ n →
    (∀ a ∈ L ++ R, ∀ P S', a.cupOf = some (P, S') → P < n) → CupLt n (t.ptoks S L R acc s)
  | .equality .nil, none, _, _, _, _, _, _, _, _ => by intro tk h; simp [RTree.ptoks] at h
  | .equality .nil, some P, s, S, L, R, _, _, _, hLR => by
    refine cupLt_of (Q := L ++ R) ?_ hLR
    intro tk h a ha
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl (List.mem_append_left _ ha)
    · exact .inl (List.mem_append_right _ ha)
  | .equality (.cons t rest), acc, s, S, L, R, hn, hacc, hb, hLR => by
    rw [RTree.ptoks]
    rw [RTree.bare_equality_cons] at hb
    exact RForest.ptoks_cupLt n (.cons t rest) acc s S L R hn hacc hb hLR
  | .crossing key p inv c, acc, s, S, L, R, hn, hacc, hb, hLR => by
    rw [RTree.ptoks]
    rw [RTree.bare_crossing] at hb
    have hlt := pushNode_lt inv hn.1 hacc
    obtain ⟨m₁, hm₁, -⟩ := pushNode_cdExt s.1 acc p inv
    obtain ⟨m₂, hm₂, -⟩ := RTree.bare_cdExt c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hm₁]; simp
    refine RTree.ptoks_cupLt n c _ _ _ _ _ (RTree.nodesBelow_mono hl c hn.2)
      (fun P h => by cases h; exact hlt) hb ?_
    intro a ha P' S' hc
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | (rfl | ha)
    · exact hLR a (List.mem_append_left _ ha) P' S' hc
    · cases hc
    · cases hc
    · exact hLR a (List.mem_append_right _ ha) P' S' hc
  | .readout key k z d, none, s, S, L, R, _, _, _, _ => by
    intro tk h a ha P S' hc
    simp only [RTree.ptoks, List.mem_singleton] at h
    subst h
    simp only [List.mem_singleton] at ha
    subst ha
    cases hc
  | .readout key k z d, some P, s, S, L, R, _, _, _, hLR => by
    intro tk h a ha P' S' hc
    simp only [RTree.ptoks, List.mem_singleton] at h
    subst h
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (ha | rfl) | ha
    · exact hLR a (List.mem_append_left _ ha) P' S' hc
    · cases hc
    · exact hLR a (List.mem_append_right _ ha) P' S' hc
  | .corner c, none, _, _, _, _, _, _, _, _ => by
    intro tk h a ha P S' hc
    simp only [RTree.ptoks, List.mem_singleton] at h
    subst h
    simp only [List.mem_singleton] at ha
    subst ha
    cases hc
  | .corner c, some P, s, S, L, R, _, _, _, hLR => by
    intro tk h a ha P' S' hc
    simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hLR a (List.mem_append_left _ ha) P' S' hc
    · simp only [List.mem_singleton] at ha; subst ha; cases hc
    · exact hLR a (List.mem_append_right _ ha) P' S' hc

theorem RForest.ptoks_cupLt (n : ℕ) : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (S : List CAtom)
    (L R : List PAtom),
    cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) → (cs.bare acc s).2.1.length ≤ n →
    (∀ a ∈ L ++ R, ∀ P S', a.cupOf = some (P, S') → P < n) → CupLt n (cs.ptoks S L R acc s)
  | .nil, _, _, _, _, _, _, _, _, _ => by intro tk h; simp [RForest.ptoks] at h
  | .cons t .nil, acc, s, S, L, R, hn, hacc, hb, hLR => by
    rw [RForest.ptoks]
    rw [RForest.bare_cons] at hb
    simp only [RForest.bare] at hb
    exact RTree.ptoks_cupLt n t acc s S L R hn.1 hacc hb hLR
  | .cons t (.cons t' rest), acc, s, S, L, R, hn, hacc, hb, hLR => by
    rw [RForest.ptoks]
    rw [RForest.bare_cons] at hb
    obtain ⟨m₁, hm₁, -⟩ := RTree.bare_cdExt t acc s
    obtain ⟨m₂, hm₂, -⟩ := RForest.bare_cdExt (.cons t' rest) acc (t.bare acc s).2
    have hl : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    have hbt : (t.bare acc s).2.1.length ≤ n := by
      have : (t.bare acc s).2.1.length ≤ (RForest.bare acc (.cons t' rest) (t.bare acc s).2).2.1.length := by
        rw [hm₂]; simp
      simp only at hb
      omega
    have hPn : ∀ P, acc = some P → P < n := fun P h => by have := hacc P h; omega
    have a := RTree.ptoks_cupLt n t acc s S L (cupHalfA S acc) hn.1 hacc hbt (by
      intro a ha P S' hc
      rcases List.mem_append.mp ha with ha | ha
      · exact hLR a (List.mem_append_left _ ha) P S' hc
      · cases acc with
        | none => simp [cupHalfA] at ha
        | some Q =>
          simp only [cupHalfA, List.mem_singleton] at ha
          subst ha
          simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          exact hPn _ rfl)
    have b := RForest.ptoks_cupLt n (.cons t' rest) acc (t.bare acc s).2 S (cupHalfB S acc) R
      (RForest.nodesBelow_mono hl _ hn.2) (fun P hP => by have := hacc P hP; omega) hb (by
        intro a ha P S' hc
        rcases List.mem_append.mp ha with ha | ha
        · cases acc with
          | none => simp [cupHalfB] at ha
          | some Q =>
            simp only [cupHalfB, List.mem_singleton] at ha
            subst ha
            simp only [PAtom.cupOf, Option.some.injEq, Prod.mk.injEq] at hc
            obtain ⟨rfl, -⟩ := hc
            exact hPn _ rfl
        · exact hLR a (List.mem_append_right _ ha) P S' hc)
    have g : CupLt n [(CTok.gap acc, [PAtom.gapM acc])] := by
      intro tk h a ha P S' hc
      simp only [List.mem_singleton] at h
      subst h
      simp only [List.mem_singleton] at ha
      subst ha
      cases hc
    rw [← List.singleton_append]
    exact a.append (g.append b)
end

end Generic

section Hub

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) {letters : List ℕ} {r : Record} {x ρ : ℕ}
  {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- An atom of a chain is an atom of a tree of the cleared record. -/
theorem chain_atom_tree {T : RTree} (hT : T ∈ ch) {a : CAtom} (ha : a ∈ T.oatoms) :
    ∃ T' ∈ (r.clearVertex x).rtrees, a ∈ T'.oatoms := by
  rw [Record.clearVertex_rtrees hd]
  have hp := clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt
  rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch T).mp hT with h | h
  · refine ⟨RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty), hp.mem_iff.mpr (by simp), ?_⟩
    rw [RTree.oatoms_collapse]
    exact List.mem_flatMap.mpr ⟨T, h, ha⟩
  · exact ⟨T, hp.mem_iff.mpr (by simp [h]), ha⟩

/-- **The items of the chains pass forwards.** -/
theorem chain_sideDual (hS' : StageInv K letters (r.clearVertex x)) {itN : RItem}
    (hit : itN ∈ ch.flatMap RTree.ritems) :
    Record.sideDual (r.clearVertex x) itN.key itN.sideCode = itemFlag itN false := by
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
  rw [RTree.ritems_oatoms] at hiT
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hiT
  cases a with
  | old it inv =>
    simp only [oldItem, Option.some.injEq] at e
    subst e
    obtain ⟨-, hch, -, -⟩ := Record.clearData_parts hs.hub_lt hd
    have hinv := RTree.bare_oatoms_false (r.cvTree x) none r.cvState T (hch ▸ hT) it inv ha
    subst hinv
    obtain ⟨T', hT', ha'⟩ := chain_atom_tree K hs hS hd hT ha
    exact sideDual_of_atom hS'.keysNodup hT' ha'
  | _ => simp [oldItem] at e

/-- **The cups of the cleared tree are on nodes of the program.** -/
theorem hubTok_cup_lt : CupLt ws.length (r.hubTok x) := by
  obtain ⟨-, -, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.ptoks_cupLt ws.length (r.cvTree x) none r.cvState [] [] [] hn (fun _ h => by cases h)
    (by rw [hws]) (by simp)

omit hd in
/-- **An item of the tree of the vertex reads its node by the flag of its side and passage.** -/
theorem hub_sideDual {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ (r.hubTree x).oatoms) :
    Record.sideDual (r.clearGrown x) it.key it.sideCode = itemFlag it inv := by
  have hnd : ((r.clearGrown x).rtrees.flatMap RTree.keys).Nodup := by
    rw [Record.clearGrown_rtrees]; exact hS.keysNodup
  exact sideDual_of_atom hnd (by rw [Record.clearGrown_rtrees]; exact hubTree_mem hs) h

/-- The item of a token of the chains is a crossing or a readout leaf of the cleared record. -/
theorem hub_item_mem {itN : RItem} {Ch : List PAtom} (h : (CTok.item itN, Ch) ∈ r.hubTok x) :
    ((itN.key, itN.node) ∈ Record.crossingItems (r.clearVertex x) ∧ itN.sideCode < 2) ∨
      (∃ d, (itN.key, itN.node, d) ∈ Record.readoutItems (r.clearVertex x) ∧ itN.sideCode = 2) := by
  have hit := (hubTok_item_iff K hs hS hd).mpr ⟨Ch, h⟩
  obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
  obtain ⟨κ, s, P⟩ := itN
  rcases s with _ | _ | _
  · obtain ⟨d', hd'⟩ := (RTree.readout_mem_ritems T κ P).mp hiT
    exact .inr ⟨d', clearVertex_readout_mem hd hs.hub_lt (List.mem_flatMap.mpr ⟨T, hT, hd'⟩), rfl⟩
  · exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt κ P).mpr (.inr hit), by simp [RItem.sideCode, nearSide]⟩
  · have hc := (RTree.far_mem_ritems_iff T κ P).mp hiT
    exact .inl ⟨(clearVertex_crossing_iff hd hs.hub_lt κ P).mpr
      (.inr (List.mem_flatMap.mpr ⟨T, hT, (RTree.near_mem_ritems_iff T κ P).mpr hc⟩)),
      by simp [RItem.sideCode, farSide]⟩

end Hub

end SymPlGH.Paper.Section14Record
