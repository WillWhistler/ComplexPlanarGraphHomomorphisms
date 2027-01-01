module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexJoinBack

/-!
# The joins of the diagram before the clearing go forward to runs of the cleared diagram (Theorem 14.10, Lemma 14.23)

Two places joined on the diagram with the program of the clearing written first go forward (`Record.cvFwd`) to places
on one run of the cleared diagram (`cvJoinFwd`). Inside a content an old join stays a join; a letter of a target and
the letter read at its place go to the letter at the new place of the old letter and the side read there. For the
sides of the tree of the vertex the contour with the atoms is followed down the tree (`RTree.cv_fwd`): below a stack,
the letter `m` of its near sides and the letter `n - 1 - m` of the far sides after it go to one run (at a chain end, by
the new crossing or the bends of the absorbing readout leaf, and the letters of the chains lie on the runs of the
images of their old letters, `cvSeg`); at a crossing this gives the two sides of the crossing; the bends of a readout
leaf stay bends of the readout leaf of its token.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- Two old letters whose images lie on one run of the cleared diagram. -/
def Record.CvLk (r : Record) (x : ℕ) (ws : WordProgram) (a b : RItem × Bool × ℕ) : Prop :=
  Record.WLinked Cat K (r.clearVertex x) (r.cvFwdOld Cat x ws a) (r.cvFwdOld Cat x ws b)

/-- **The letters of a stack pair off on the cleared diagram**: the letter `m` of the near sides `S` and the letter
`n - 1 - m` of the far sides `R` go to one run. -/
def CvStackLk (r : Record) (x : ℕ) (ws : WordProgram) (S : List CAtom) (R : List PAtom) : Prop :=
  ∀ m < atomsFlen Cat ws S, ∀ a b, locateA Cat ws S m = some a →
    backL Cat ws R (atomsFlen Cat ws S - 1 - m) = some b → r.CvLk Cat K x ws a b

/-- **The two sides of every crossing of a list of atoms go to one run.** -/
def CvCrossLk (r : Record) (x : ℕ) (ws : WordProgram) (A : List CAtom) : Prop :=
  ∀ key p inv j, CAtom.old ⟨key, some false, p⟩ inv ∈ A → j < (Cat.flatW (ws.word p)).length →
    r.CvLk Cat K x ws (⟨key, some false, p⟩, inv, j)
      (⟨key, some true, p⟩, inv, (Cat.flatW (ws.word p)).length - 1 - j)

/-- **The bends of every readout leaf of a list go to one run.** -/
def CvReadLk (r : Record) (x : ℕ) (ws : WordProgram) (es : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ key p d, (key, p, d) ∈ es → ∀ ij ∈ Record.readoutPairs Cat (r.clearVertex x) p d 0,
    r.CvLk Cat K x ws (⟨key, none, p⟩, false, ij.1) (⟨key, none, p⟩, false, ij.2)

/-- **The unbent letters of every readout leaf of a list go to ends.** -/
def CvReadEnd (r : Record) (x : ℕ) (ws : WordProgram) (es : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ key p d, (key, p, d) ∈ es → ∀ k < (Cat.flatW (ws.word p)).length,
    (∀ ij ∈ Record.readoutPairs Cat (r.clearVertex x) p d 0, k ≠ ij.1 ∧ k ≠ ij.2) →
    Record.WEnd Cat K (r.clearVertex x) (r.cvFwdOld Cat x ws (⟨key, none, p⟩, false, k))

theorem cvStackLk_zero {r : Record} {x : ℕ} {ws : WordProgram} {S : List CAtom} {R : List PAtom}
    (h : atomsFlen Cat ws S = 0) : CvStackLk Cat K r x ws S R := by
  intro m hm; omega

mutual
theorem RTree.oatoms_far_near : ∀ (t : RTree) {key p : ℕ} {inv : Bool},
    CAtom.old ⟨key, some true, p⟩ inv ∈ t.oatoms → CAtom.old ⟨key, some false, p⟩ inv ∈ t.oatoms
  | .equality cs, _, _, _, h => RForest.oatoms_far_near cs h
  | .crossing key' p' inv' c, key, p, inv, h => by
    simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
      or_false] at h ⊢
    rcases h with h | h | h
    · simp at h
    · exact .inr (.inl (RTree.oatoms_far_near c h))
    · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
      obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
      exact .inl rfl
  | .readout _ _ _ _, _, _, _, h => by simp [RTree.oatoms] at h
  | .corner _, _, _, _, h => by simp [RTree.oatoms] at h

theorem RForest.oatoms_far_near : ∀ (cs : RForest) {key p : ℕ} {inv : Bool},
    CAtom.old ⟨key, some true, p⟩ inv ∈ cs.oatoms → CAtom.old ⟨key, some false, p⟩ inv ∈ cs.oatoms
  | .nil, _, _, _, h => by simp [RForest.oatoms] at h
  | .cons t rest, _, _, _, h => by
    simp only [RForest.oatoms, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (RTree.oatoms_far_near t h)
    · exact .inr (RForest.oatoms_far_near rest h)
end

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit hd in
/-- **An old atom of the tree of the vertex is an atom of the re-rooted tree, renamed back.** -/
theorem hub_atom_cv {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ (r.hubTree x).oatoms) :
    ∃ a ∈ (r.cvTree x).oatoms, a.unren r.freshKey = .old it inv := by
  obtain ⟨hk, -, -, -⟩ := hub_keys_facts hs hS
  unfold Record.cvTree rerootAt
  split_ifs with hcr
  · obtain ⟨A, B, h₁, h₂⟩ := RTree.rerootIn_oatoms_unren r.freshKey (r.graph.cname x) (r.hubTree x)
      (.corner (r.graph.cname (r.hubRoot x))) hcr.2 hk
    have hm : CAtom.old it inv ∈ ((r.hubTree x).rerootIn r.freshKey (r.graph.cname x)
        (.corner (r.graph.cname (r.hubRoot x)))).oatoms.map (CAtom.unren r.freshKey) := by
      rw [h₂]
      rw [h₁] at h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · simp [h]
      · cases h
      · simp [h]
    obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
    exact ⟨a, ha, e⟩
  · exact ⟨_, h, CAtom.unren_lt (hk _ (RTree.oatoms_key_mem _ h)) inv⟩

/-- A side of an item of the other trees goes forward to itself. -/
theorem cvFwdSide_other {κ c k : ℕ} (hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys) :
    r.cvFwdSide Cat x ws κ c k = .side κ c k := by
  unfold Record.cvFwdSide
  rw [dif_neg]
  rintro ⟨d, hd₁, hd₂, -⟩
  obtain ⟨-, -, -, -, hkb⟩ := cvTree_facts hs hS
  have hT := mem_cvTree_of_tok hs hS hd hd₁
  have hkey := hkb _ (RTree.ritems_keys _ _ hT)
  rw [← unren_key_eq, hd₂] at hkey
  exact other_hub_keys K hs hS hκ hkey

omit hS in
theorem other_readout_cv {T : RTree} {e : ℕ × ℕ × ℕ} (hT : T ∈ r.otherTrees x) (he : e ∈ T.readoutsKND) :
    e ∈ Record.readoutItems (r.clearVertex x) := by
  unfold Record.readoutItems
  change _ ∈ List.flatMap _ (r.clearVertex x).rtrees
  rw [Record.clearVertex_rtrees hd]
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).flatMap_right RTree.readoutsKND
  rw [hp.mem_iff, List.flatMap_append]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨T, hT, he⟩)

omit hS hd in
theorem grown_tree_cases {T : RTree} (hT : T ∈ (r.clearGrown x).rtrees) : T = r.hubTree x ∨ T ∈ r.otherTrees x := by
  rw [Record.clearGrown_rtrees] at hT
  have := ((rtrees_perm_hub hs.hub_lt).mem_iff).mp hT
  simpa using this

variable (hCR : ClearCupRead Cat K r x ws)
include hCR

theorem cvTok_link {it : RItem} {Ch : List PAtom} (h : (CTok.item it, Ch) ∈ r.hubTok x) {p : ℕ}
    {a : RItem × Bool × ℕ} (ha : backL Cat ws Ch p = some a) :
    Record.WLinked Cat K (r.clearVertex x) (.side it.key it.sideCode p) (r.cvFwdOld Cat x ws a) := by
  obtain ⟨pre, post, e⟩ := List.append_of_mem h
  exact cvSeg Cat K hs hS hd hCR pre.length pre it Ch post e rfl p (backL_some_lt Cat ws Ch ha) a ha

/-- **At a new crossing of the chains the letters of its stack pair off.** -/
theorem cvCross_stack {κ P : ℕ} {S : List CAtom} {L R : List PAtom}
    (hL : (CTok.item ⟨κ, some false, P⟩, L) ∈ r.hubTok x) (hR : (CTok.item ⟨κ, some true, P⟩, R) ∈ r.hubTok x)
    (hc : StackCtx Cat ws S L R) : CvStackLk Cat K r x ws S R := by
  intro m hm a b ha hb
  obtain ⟨hLf, -, hLb, -⟩ := hc
  have ha' : backL Cat ws L m = some a := by rw [hLb m hm]; exact ha
  have l₁ := cvTok_link Cat K hs hS hd hCR hL ha'
  have l₂ := cvTok_link Cat K hs hS hd hCR hR hb
  have hlen : Record.itemLen Cat (r.clearVertex x) P = atomsFlen Cat ws S := by
    rw [← hubTok_flen Cat K hs hS hd hL, hLf]
  have hcr : (κ, P) ∈ Record.crossingItems (r.clearVertex x) :=
    (clearVertex_crossing_iff hd hs.hub_lt κ P).mpr (.inr ((hubTok_item_iff K hs hS hd).mpr ⟨L, hL⟩))
  have hj : Record.WJoin Cat K (r.clearVertex x) (.side κ 0 m) (.side κ 1 (atomsFlen Cat ws S - 1 - m)) :=
    ⟨rfl, .inl ⟨P, hcr, rfl, rfl, by omega, by rw [hlen]⟩⟩
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ l₁)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hj) l₂)

mutual
/-- **The runs below a stack, forward** (see the head of the file). -/
theorem RTree.cv_fwd : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    Backward s.1 → t.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, ws = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord ws S = WordNode.dualWord (accWord ws acc) → StackCtx Cat ws S L R →
    (∀ tk ∈ t.ptoks S L R acc s, tk ∈ r.hubTok x) → (∀ c ∈ (t.bare acc s).1, c ∈ ch) →
    CvStackLk Cat K r x ws S R ∧ CvCrossLk Cat K r x ws t.oatoms ∧ CvReadLk Cat K r x ws t.readoutsKND ∧
      CvReadEnd Cat K r x ws t.readoutsKND
  | .equality .nil, none, s, S, L, R, _, _, _, _, hLR, _, hc, _, _ => by
    obtain ⟨-, rfl⟩ := hLR rfl
    refine ⟨cvStackLk_zero Cat K (by rw [← hc.2.1, patomsFlen_nil]), ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp [RTree.oatoms, RForest.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
  | .equality .nil, some P, s, S, L, R, _, _, _, _, _, _, hc, hT, _ => by
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    refine ⟨cvCross_stack Cat K hs hS hd hCR hL hR hc, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp [RTree.oatoms, RForest.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
    · intro _ _ _ h; simp [RTree.readoutsKND, RForest.readoutsKND] at h
  | .equality (.cons t rest), acc, s, S, L, R, hB, hn, hacc, hW, hLR, wS, hc, hT, hch => by
    rw [RTree.bare_equality_cons] at hW hch
    rw [RTree.ptoks] at hT
    exact RForest.cv_fwd (.cons t rest) acc s S L R (fun h => by cases h) hB hn hacc hW hLR wS hc hT hch
  | .crossing key p inv c, acc, s, S, L, R, hB, hn, hacc, hW, _, wS, hc, hT, hch => by
    obtain ⟨hpe, hB₁, hlt, hw, -⟩ := pushNode_spec hB acc inv hn.1 hacc
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by obtain ⟨m, hm⟩ := hpe; rw [hm]; simp
    rw [RTree.bare_crossing] at hW hch
    have hcx := RTree.bare_ext c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2) hB₁
      (RTree.nodesBelow_mono hl c hn.2) (fun P hP => by cases hP; exact hlt)
    have hW₁ : ∃ more, ws = (pushNode s.1 acc p inv).2 ++ more := ext_trans hW hcx.2.1
    have hW₀ : ∃ more, ws = s.1 ++ more := ext_trans hW₁ hpe
    have ePn : ws.word (pushNode s.1 acc p inv).1 = crossWord ws p inv ++ accWord ws acc := by
      rw [word_ext hW₁ hlt, hw, accWord_ext hW₀ hacc]
      simp [crossWord, word_ext hW₀ hn.1]
    have wS' : atomsWord ws (S ++ [.old ⟨key, some false, p⟩ inv]) =
        WordNode.dualWord (accWord ws (some (pushNode s.1 acc p inv).1)) := by
      rw [atomsWord_append, wS]
      simp only [accWord, ePn, WordNode.dualWord_append, atomsWord, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, CAtom.word, itemWordS_near]
    rw [RTree.ptoks] at hT
    obtain ⟨h₁, h₂, h₃, h₄⟩ := RTree.cv_fwd c _ _ _ _ _ hB₁ (RTree.nodesBelow_mono hl c hn.2)
      (fun P hP => by cases hP; exact hlt) hW (fun h => by cases h) wS' (hc.cross key p inv) hT hch
    set n := atomsFlen Cat ws S
    set c₀ := (Cat.flatW (ws.word p)).length
    have hc₀ : (CAtom.old ⟨key, some false, p⟩ inv).flen Cat ws = c₀ := flen_old_side Cat ws key p false inv
    have pf₁ : (PAtom.old ⟨key, some true, p⟩ inv).flen Cat ws = c₀ := flen_old_side Cat ws key p true inv
    have hS' : atomsFlen Cat ws (S ++ [.old ⟨key, some false, p⟩ inv]) = n + c₀ := by
      rw [atomsFlen_append, atomsFlen_cons, atomsFlen_nil, hc₀, Nat.add_zero]
    have hloc : ∀ m, locateA Cat ws (S ++ [.old ⟨key, some false, p⟩ inv]) m =
        if m < n then locateA Cat ws S m else
          (if m - n < c₀ then some (⟨key, some false, p⟩, inv, m - n) else none) := by
      intro m
      rw [locateA_append]
      by_cases hm : m < n
      · simp [hm, n]
      · simp only [hm, ↓reduceIte, n, locateA, hc₀]
    have hRb : ∀ k, backL Cat ws ([.old ⟨key, some true, p⟩ inv] ++ R) k =
        if k < c₀ then some (⟨key, some true, p⟩, inv, k) else backL Cat ws R (k - c₀) := by
      intro k
      rw [backL_append, patomsFlen_cons, patomsFlen_nil, pf₁, Nat.add_zero]
      by_cases hk : k < c₀
      · rw [if_pos hk, if_pos hk, backL_single Cat ws _ (by rw [pf₁]; exact hk)]; rfl
      · rw [if_neg hk, if_neg hk]
    refine ⟨?_, ?_, h₃, h₄⟩
    · intro m hm a b ha hb
      refine h₁ m (by rw [hS']; omega) a b (by rw [hloc, if_pos hm]; exact ha) ?_
      rw [hS', hRb, if_neg (by omega), show n + c₀ - 1 - m - c₀ = n - 1 - m by omega]
      exact hb
    · intro key' p' inv' j hmem hj
      simp only [RTree.oatoms, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with h | h | h
      · simp only [CAtom.old.injEq, RItem.mk.injEq] at h
        obtain ⟨⟨rfl, -, rfl⟩, rfl⟩ := h
        refine h₁ (n + j) (by rw [hS']; omega) _ _ ?_ ?_
        · rw [hloc, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
        · rw [hS', hRb, if_pos (by omega), show n + c₀ - 1 - (n + j) = c₀ - 1 - j by omega]
      · exact h₂ key' p' inv' j h hj
      · simp at h
  | .readout key k z d, none, s, S, L, R, _, _, _, _, hLR, _, hc, hT, hch => by
    obtain ⟨-, rfl⟩ := hLR rfl
    have htok : (CTok.item ⟨key, none, z⟩, [] ++ PAtom.old ⟨key, none, z⟩ false :: []) ∈ r.hubTok x :=
      hT _ (by simp [RTree.ptoks])
    have hmem : (key, z, d) ∈ Record.readoutItems (r.clearVertex x) :=
      clearVertex_readout_mem hd hs.hub_lt
        (List.mem_flatMap.mpr ⟨_, hch (.readout key k z d) (by simp [RTree.bare]), by simp [RTree.readoutsKND]⟩)
    refine ⟨cvStackLk_zero Cat K (by rw [← hc.2.1, patomsFlen_nil]), ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp [RTree.oatoms] at h
    · intro key' p' d' he ij hij
      simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst key'
      subst p'
      subst d'
      unfold Record.CvLk Record.cvFwdOld
      rw [cvFwdSide_eq Cat hs hS hd htok, cvFwdSide_eq Cat hs hS hd htok]
      simp only [patomsFlen_nil, Nat.zero_add]
      exact Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨z, d, hmem, rfl, rfl, hij⟩⟩
    · intro key' p' d' he k' hk' hun
      simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst key'
      subst p'
      subst d'
      unfold Record.cvFwdOld
      rw [cvFwdSide_eq Cat hs hS hd htok]
      simp only [patomsFlen_nil, Nat.zero_add]
      exact ⟨z, d, hmem, rfl, by simpa [Record.itemLen, Record.clearVertex_program hd] using hk', hun⟩
  | .readout key k z d, some P, s, S, L, R, hB, hn, hacc, hW, _, wS, hc, hT, hch => by
    have hP := hacc P rfl
    simp only [RTree.bare] at hW hch
    have hprog := Record.clearVertex_program hd
    have hn₁ : nodeAt (r.clearVertex x).program (s.1.length + 2) = .cat (s.1.length + 2 - 1) P := by
      rw [hprog, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have hn₂ : nodeAt (r.clearVertex x).program (s.1.length + 2 - 1) = .cat (s.1.length + 2 - 2) z := by
      rw [hprog, show s.1.length + 2 - 1 = s.1.length + 1 by omega, nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have hn₃ : nodeAt ws s.1.length = .dual P := by
      rw [nodeAt_ext hW (by simp [absorbNodes])]
      simp [nodeAt, absorbNodes, List.getD_eq_getElem?_getD, List.getElem?_append_right]
    set n := (Cat.flatW (ws.word P)).length with hnP
    set m := (Cat.flatW (ws.word z)).length with hmz
    have hSn : atomsFlen Cat ws S = n := by rw [atomsFlen, wS, accWord, flatW_dualWord_length]
    have hLn : patomsFlen Cat ws L = n := hc.1.trans hSn
    have hdual : Record.itemLen Cat (r.clearVertex x) (s.1.length + 2 - 2) = n := by
      simp only [Record.itemLen, hprog, show s.1.length + 2 - 2 = s.1.length by omega, word_dual_of hn₃ hP,
        flatW_dualWord_length, hnP]
    have hPl : Record.itemLen Cat (r.clearVertex x) P = n := by simp [Record.itemLen, hprog, hnP]
    have hzl : Record.itemLen Cat (r.clearVertex x) z = m := by simp [Record.itemLen, hprog, hmz]
    have hro : (PAtom.old ⟨key, none, z⟩ false).flen Cat ws = m := by
      simp [PAtom.flen, PAtom.erase, CAtom.flen, CAtom.word, itemWordS, hmz]
    have htok : (CTok.item ⟨s.2, none, s.1.length + 2⟩, L ++ PAtom.old ⟨key, none, z⟩ false :: R) ∈ r.hubTok x :=
      hT _ (by simp [RTree.ptoks])
    have hmem : (s.2, s.1.length + 2, d + 1) ∈ Record.readoutItems (r.clearVertex x) :=
      clearVertex_readout_mem hd hs.hub_lt
        (List.mem_flatMap.mpr ⟨_, hch _ (List.mem_singleton_self _), by simp [RTree.readoutsKND]⟩)
    have hpairs := readoutPairs_absorb Cat (r.clearVertex x) (d := d) hn₁ hn₂
    have hbk : ∀ k, backL Cat ws (L ++ PAtom.old ⟨key, none, z⟩ false :: R) k =
        if k < n then backL Cat ws L k
        else if k - n < m then some (⟨key, none, z⟩, false, k - n)
        else backL Cat ws R (k - n - m) := by
      intro k
      rw [backL_append, hLn]
      by_cases hk : k < n
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte, backL, hro, PAtom.back]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m₀ hm₀ a b ha hb
      rw [hSn] at hm₀ hb
      have ha' : backL Cat ws L m₀ = some a := by rw [hc.2.2.1 m₀ (by rw [hSn]; exact hm₀)]; exact ha
      have l₁ := cvTok_link Cat K hs hS hd hCR htok (p := m₀) (by rw [hbk, if_pos hm₀]; exact ha')
      have l₂ := cvTok_link Cat K hs hS hd hCR htok (p := n + m + (n - 1 - m₀))
        (by rw [hbk, if_neg (by omega), if_neg (by omega), show n + m + (n - 1 - m₀) - n - m = n - 1 - m₀ by omega]
            exact hb)
      have hj : Record.WJoin Cat K (r.clearVertex x) (.side s.2 2 m₀) (.side s.2 2 (n + m + (n - 1 - m₀))) := by
        refine ⟨rfl, .inr ⟨_, d + 1, hmem, rfl, rfl, ?_⟩⟩
        rw [hpairs]
        refine List.mem_append_left _ (List.mem_map.mpr ⟨m₀, List.mem_range.mpr (by rw [hPl]; exact hm₀), ?_⟩)
        rw [hdual, hzl, hPl, Prod.mk.injEq]
        exact ⟨rfl, by omega⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ l₁)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hj) l₂)
    · intro _ _ _ _ h; simp [RTree.oatoms] at h
    · intro key' p' d' he ij hij
      simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst key'
      subst p'
      subst d'
      unfold Record.CvLk Record.cvFwdOld
      rw [cvFwdSide_eq Cat hs hS hd htok, cvFwdSide_eq Cat hs hS hd htok, hLn]
      refine Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨_, d + 1, hmem, rfl, rfl, ?_⟩⟩
      rw [hpairs, hdual]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨ij, hij, rfl⟩)
    · intro key' p' d' he k' hk' hun
      simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst key'
      subst p'
      subst d'
      have hfl := hubTok_flen Cat K hs hS hd htok
      rw [patomsFlen_append, patomsFlen_cons, hLn, hro, hc.2.1, hSn] at hfl
      unfold Record.cvFwdOld
      rw [cvFwdSide_eq Cat hs hS hd htok, hLn]
      refine ⟨_, d + 1, hmem, rfl, by simp only at hfl ⊢; omega, ?_⟩
      intro ij hij
      rw [hpairs, hdual, hzl, hPl] at hij
      rcases List.mem_append.mp hij with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        simp only [List.mem_range] at hi
        simp only
        omega
      · obtain ⟨ij', hij', rfl⟩ := List.mem_map.mp h
        obtain ⟨h1, h2⟩ := hun ij' hij'
        simp only
        omega
  | .corner c, none, s, S, L, R, _, _, _, _, hLR, _, hc, _, _ => by
    obtain ⟨-, rfl⟩ := hLR rfl
    refine ⟨cvStackLk_zero Cat K (by rw [← hc.2.1, patomsFlen_nil]), ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp [RTree.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h
  | .corner c, some P, s, S, L, R, _, _, _, _, _, _, hc, hT, _ => by
    have hL : (CTok.item ⟨s.2, some false, P⟩, L) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    have hR : (CTok.item ⟨s.2, some true, P⟩, R) ∈ r.hubTok x := hT _ (by simp [RTree.ptoks])
    refine ⟨cvCross_stack Cat K hs hS hd hCR hL hR hc, ?_, ?_, ?_⟩
    · intro _ _ _ _ h; simp [RTree.oatoms] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h
    · intro _ _ _ h; simp [RTree.readoutsKND] at h

theorem RForest.cv_fwd : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    cs ≠ .nil → Backward s.1 → cs.NodesBelow s.1.length → (∀ P, acc = some P → P < s.1.length) →
    (∃ more, ws = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) →
    atomsWord ws S = WordNode.dualWord (accWord ws acc) → StackCtx Cat ws S L R →
    (∀ tk ∈ cs.ptoks S L R acc s, tk ∈ r.hubTok x) → (∀ c ∈ (cs.bare acc s).1, c ∈ ch) →
    CvStackLk Cat K r x ws S R ∧ CvCrossLk Cat K r x ws cs.oatoms ∧ CvReadLk Cat K r x ws cs.readoutsKND ∧
      CvReadEnd Cat K r x ws cs.readoutsKND
  | .nil, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, hT, hch => by
    rw [RForest.bare_cons] at hW hch
    simp only [RForest.bare, List.append_nil] at hW hch
    rw [RForest.ptoks] at hT
    obtain ⟨h₁, h₂, h₃, h₄⟩ := RTree.cv_fwd t acc s S L R hB hn.1 hacc hW hLR wS hc hT hch
    refine ⟨h₁, ?_, ?_, ?_⟩
    · intro key p inv j h; exact h₂ key p inv j (by simpa [RForest.oatoms] using h)
    · intro key p d h; exact h₃ key p d (by simpa [RForest.readoutsKND] using h)
    · intro key p d h; exact h₄ key p d (by simpa [RForest.readoutsKND] using h)
  | .cons t (.cons t' rest), acc, s, S, L, R, _, hB, hn, hacc, hW, hLR, wS, hc, hT, hch => by
    rw [RForest.bare_cons] at hW hch
    obtain ⟨hB₁, hm₁, -⟩ := RTree.bare_ext t acc s hB hn.1 hacc
    have hl₁ : s.1.length ≤ (t.bare acc s).2.1.length := by obtain ⟨m, hm⟩ := hm₁; rw [hm]; simp
    have hrest := RForest.bare_ext (.cons t' rest) acc (t.bare acc s).2 hB₁ (RForest.nodesBelow_mono hl₁ _ hn.2)
      (fun P hP => by have := hacc P hP; omega)
    have hWt : ∃ more, ws = (t.bare acc s).2.1 ++ more := ext_trans hW hrest.2.1
    have hW₀ : ∃ more, ws = s.1 ++ more := ext_trans hWt hm₁
    have hcA : StackCtx Cat ws S L (cupHalfA S acc) := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat ws S = 0 := by rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfA, patomsFlen_nil]
      | some Q => exact hc.halfA (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    have hcB : StackCtx Cat ws S (cupHalfB S acc) R := by
      cases acc with
      | none =>
        have h0 : atomsFlen Cat ws S = 0 := by rw [atomsFlen, wS]; simp [accWord, WordNode.dualWord, PlusCatalogue.flatW]
        obtain ⟨rfl, rfl⟩ := hLR rfl
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h0, cupHalfB, patomsFlen_nil]
      | some Q => exact hc.halfB (by rw [wS, accWord, word_ext hW₀ (hacc Q rfl)])
    rw [RForest.ptoks] at hT
    obtain ⟨-, a₂, a₃, a₄⟩ := RTree.cv_fwd t acc s S L _ hB hn.1 hacc hWt (fun h => ⟨(hLR h).1, by subst h; rfl⟩)
      wS hcA (fun tk h => hT tk (List.mem_append_left _ h)) (fun c h => hch c (List.mem_append_left _ h))
    obtain ⟨b₁, b₂, b₃, b₄⟩ := RForest.cv_fwd (.cons t' rest) acc (t.bare acc s).2 S _ R (fun h => by cases h) hB₁
      (RForest.nodesBelow_mono hl₁ _ hn.2) (fun P hP => by have := hacc P hP; omega) hW
      (fun h => ⟨by subst h; rfl, (hLR h).2⟩) wS hcB
      (fun tk h => hT tk (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      (fun c h => hch c (List.mem_append_right _ h))
    refine ⟨b₁, ?_, ?_, ?_⟩
    · intro key p inv j h hj
      rw [RForest.oatoms, List.mem_append] at h
      rcases h with h | h
      · exact a₂ key p inv j h hj
      · exact b₂ key p inv j h hj
    · intro key p d h
      rw [RForest.readoutsKND, List.mem_append] at h
      rcases h with h | h
      · exact a₃ key p d h
      · exact b₃ key p d h
    · intro key p d h
      rw [RForest.readoutsKND, List.mem_append] at h
      rcases h with h | h
      · exact a₄ key p d h
      · exact b₄ key p d h
end

/-- **The crossings and the readout leaves of the re-rooted tree, forward.** -/
theorem cvTree_fwd : CvCrossLk Cat K r x ws (r.cvTree x).oatoms ∧ CvReadLk Cat K r x ws (r.cvTree x).readoutsKND ∧
    CvReadEnd Cat K r x ws (r.cvTree x).readoutsKND := by
  obtain ⟨-, hch, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  obtain ⟨-, h₂, h₃, h₄⟩ := RTree.cv_fwd Cat K hs hS hd hCR (r.cvTree x) none r.cvState [] [] [] hS.backward hn
    (fun _ h => by cases h) ⟨[], by rw [hws]; simp⟩ (fun _ => ⟨rfl, rfl⟩)
    (by simp [atomsWord, accWord, WordNode.dualWord]) (StackCtx.nil Cat _) (fun tk h => h)
    (fun c h => by rw [hch]; exact h)
  exact ⟨h₂, h₃, h₄⟩

/-- **The two sides of a crossing of the tree of the vertex go forward to one run.** -/
theorem hub_cross_fwd {κ p k : ℕ} (hc : (κ, p) ∈ (r.hubTree x).crossingsKN)
    (hk : k < (Cat.flatW (ws.word p)).length) :
    Record.WLinked Cat K (r.clearVertex x) (r.cvFwdSide Cat x ws κ 0 k)
      (r.cvFwdSide Cat x ws κ 1 ((Cat.flatW (ws.word p)).length - 1 - k)) := by
  have hit := (RTree.near_mem_ritems_iff _ κ p).mpr hc
  rw [RTree.ritems_oatoms] at hit
  obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hit
  cases a₀ with
  | old it₀ inv₀ =>
    simp only [oldItem, Option.some.injEq] at e₀
    subst e₀
    obtain ⟨a, ha, e⟩ := hub_atom_cv K hs hS ha₀
    have hC := (cvTree_fwd Cat K hs hS hd hCR).1
    set c₀ := (Cat.flatW (ws.word p)).length
    cases a with
    | old it' inv' =>
      obtain ⟨k', s', p'⟩ := it'
      by_cases hb : r.freshKey ≤ k'
      · simp only [CAtom.unren, RItem.unren, if_pos hb, CAtom.old.injEq, RItem.mk.injEq] at e
        obtain ⟨⟨hk', hs', rfl⟩, -⟩ := e
        have hs'' : s' = some true := by
          rcases s' with _ | _ | _ <;> simp_all
        subst hs''
        have hnear := RTree.oatoms_far_near _ ha
        have l := hC k' p' inv' (c₀ - 1 - k) hnear (by omega)
        unfold Record.CvLk Record.cvFwdOld at l
        simp only [RItem.unren, if_pos hb, hk'] at l
        rw [show c₀ - 1 - (c₀ - 1 - k) = k by omega] at l
        exact Relation.EqvGen.symm _ _ l
      · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq, RItem.mk.injEq] at e
        obtain ⟨⟨h1, h2, h3⟩, -⟩ := e
        subst k'
        subst s'
        subst p'
        have l := hC κ p inv' k ha hk
        unfold Record.CvLk Record.cvFwdOld at l
        simp only [RItem.unren, if_neg hb] at l
        exact l
    | _ => simp [CAtom.unren] at e
  | _ => simp [oldItem] at e₀

/-- **The bends of a readout leaf of the tree of the vertex go forward to one run.** -/
theorem hub_read_fwd {κ p d : ℕ} (he : (κ, p, d) ∈ (r.hubTree x).readoutsKND) {ij : ℕ × ℕ}
    (hij : ij ∈ Record.readoutPairs Cat (r.clearVertex x) p d 0) :
    Record.WLinked Cat K (r.clearVertex x) (r.cvFwdSide Cat x ws κ 2 ij.1) (r.cvFwdSide Cat x ws κ 2 ij.2) := by
  obtain ⟨hk, -, -, -⟩ := hub_keys_facts hs hS
  have hκ : κ < r.freshKey := hk _ (RTree.ritems_keys _ _ ((RTree.readout_mem_ritems _ κ p).mpr ⟨d, he⟩))
  have hcv : (κ, p, d) ∈ (r.cvTree x).readoutsKND := by
    unfold Record.cvTree rerootAt
    split_ifs with hc
    · have hp := RTree.readoutsKND_rerootIn_perm r.freshKey (r.graph.cname x) (r.hubTree x)
        (.corner (r.graph.cname (r.hubRoot x))) hc.2
      exact hp.symm.subset (by simpa [RTree.readoutsKND] using he)
    · exact he
  have l := (cvTree_fwd Cat K hs hS hd hCR).2.1 κ p d hcv ij hij
  unfold Record.CvLk Record.cvFwdOld at l
  simp only [RItem.unren, if_neg (Nat.not_le.mpr hκ)] at l
  exact l

/-- **An unbent letter of a readout leaf of the tree of the vertex goes forward to an end.** -/
theorem hub_read_end {κ p d k : ℕ} (he : (κ, p, d) ∈ (r.hubTree x).readoutsKND)
    (hk : k < (Cat.flatW (ws.word p)).length)
    (hun : ∀ ij ∈ Record.readoutPairs Cat (r.clearVertex x) p d 0, k ≠ ij.1 ∧ k ≠ ij.2) :
    Record.WEnd Cat K (r.clearVertex x) (r.cvFwdSide Cat x ws κ 2 k) := by
  obtain ⟨hkf, -, -, -⟩ := hub_keys_facts hs hS
  have hκ : κ < r.freshKey := hkf _ (RTree.ritems_keys _ _ ((RTree.readout_mem_ritems _ κ p).mpr ⟨d, he⟩))
  have hcv : (κ, p, d) ∈ (r.cvTree x).readoutsKND := by
    unfold Record.cvTree rerootAt
    split_ifs with hc
    · have hp := RTree.readoutsKND_rerootIn_perm r.freshKey (r.graph.cname x) (r.hubTree x)
        (.corner (r.graph.cname (r.hubRoot x))) hc.2
      exact hp.symm.subset (by simpa [RTree.readoutsKND] using he)
    · exact he
  have l := (cvTree_fwd Cat K hs hS hd hCR).2.2 κ p d hcv k hk hun
  unfold Record.cvFwdOld at l
  simp only [RItem.unren, if_neg (Nat.not_le.mpr hκ)] at l
  exact l

/-- **The joins of the diagram before the clearing go forward to runs of the cleared diagram.** -/
theorem cvJoinFwd (hS' : StageInv K letters (r.clearVertex x))
    (hAlign : ∀ f < r.faces.length, ClearFaceAlign Cat K r x ws f) (a b : WPos)
    (h : Record.WJoin Cat K (r.clearGrown x) a b) :
    Record.WLinked Cat K (r.clearVertex x) (r.cvFwd Cat x ws a) (r.cvFwd Cat x ws b) := by
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  cases a with
  | content f y =>
    cases b with
    | content f' y' =>
      obtain ⟨rfl, hf₀, φ, hj⟩ := h
      have hf : f < r.faces.length := by rwa [clearGrown_faces] at hf₀
      obtain ⟨θ, hE, -⟩ := cvAlign Cat K hd hAlign hf
      simp only [Record.cvFwd, if_neg (Nat.not_le.mpr hf)]
      refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [clearVertex_faces_length]; exact hf, φ, ?_⟩
      rw [Record.clearVertex_program hd, hE, PlusCatalogue.runJoins_chainE]
      exact .inl (by rw [← Record.clearGrown_program_eq hd]; exact hj)
    | side κ c k =>
      obtain ⟨hf₀, j₀, bb, hj, hsl⟩ := h
      have hf : f < r.faces.length := by rwa [clearGrown_faces] at hf₀
      obtain ⟨θ, hE, -, hold, -⟩ := cvAlign Cat K hd hAlign hf
      rw [Record.clearGrown_program_eq hd] at hj
      have hj₀ : j₀ < (runTgt (Cat.plusProgram ws) (r.cvE₀ Cat K x f) 0).length :=
        (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨vb₀, vb, h₀, h₁, htr, hslot⟩ := hold j₀ hj₀
      rw [hj] at h₀
      cases h₀
      rw [hsl] at hslot
      cases ht' : (Record.readingSlots Cat (r.clearVertex x) f)[θ j₀]? with
      | none => rw [ht'] at hslot; cases hslot
      | some t' =>
        rw [ht'] at hslot
        simp only [Option.map_some, Option.some.injEq] at hslot
        have hf' : f < (r.clearVertex x).faces.length := by rw [clearVertex_faces_length]; exact hf
        have hjn : Record.WJoin Cat K (r.clearVertex x) (.content f vb.1) (.side t'.1 t'.2.1 t'.2.2) :=
          ⟨hf', θ j₀, vb.2, by rw [Record.clearVertex_program hd, hE]; simpa using h₁, by simpa using ht'⟩
        have hreg : Record.WRegular Cat K (r.clearVertex x) (.side t'.1 t'.2.1 t'.2.2) := .inr (.inr (.inr ⟨_, hjn⟩))
        have hbf := cvBf_side Cat K hs hS hd hCR hreg
        rw [cvBack_side Cat K hs hS hd hS' hreg, hslot] at hbf
        have hl := cv_trace_linked Cat K hd hAlign hf vb.1
        rw [htr] at hl
        simp only [Sum.elim_inl, id] at hl
        simp only [Record.cvFwd, if_neg (Nat.not_le.mpr hf)]
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hl)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hjn) hbf)
  | side κ c k =>
    cases b with
    | content f' y' => exact absurd h (by simp [Record.WJoin])
    | side κ' c' k' =>
      obtain ⟨rfl, ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩⟩ := h
      · simp only [Record.cvFwd, show ¬ 3 ≤ 0 by omega, show ¬ 3 ≤ 1 by omega, ↓reduceIte]
        unfold Record.crossingItems at hp
        obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hp
        have hl : Record.itemLen Cat (r.clearGrown x) p = (Cat.flatW (ws.word p)).length := by
          simp [Record.itemLen, Record.clearGrown_program_eq hd]
        rcases grown_tree_cases hs hT with rfl | hT
        · rw [hl] at hk ⊢
          exact hub_cross_fwd Cat K hs hS hd hCR hTc hk
        · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, crossingsKN_key hTc⟩
          rw [cvFwdSide_other Cat K hs hS hd hκ, cvFwdSide_other Cat K hs hS hd hκ]
          have hp' : (κ, p) ∈ Record.crossingItems (r.clearVertex x) :=
            (clearVertex_crossing_iff hd hs.hub_lt κ p).mpr (.inl ⟨T, hT, hTc⟩)
          have hl' : Record.itemLen Cat (r.clearVertex x) p = Record.itemLen Cat (r.clearGrown x) p := by
            simp [Record.itemLen, hprog]
          exact Relation.EqvGen.rel _ _ ⟨rfl, .inl ⟨p, hp', rfl, rfl, by rw [hl']; exact hk, by rw [hl']⟩⟩
      · simp only [Record.cvFwd, show ¬ 3 ≤ 2 by omega, ↓reduceIte]
        rw [← readoutPairs_congr Cat hprog] at hpr
        unfold Record.readoutItems at hp
        obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hp
        rcases grown_tree_cases hs hT with rfl | hT
        · exact hub_read_fwd Cat K hs hS hd hCR hTc (ij := (k, k')) hpr
        · have hκ : κ ∈ (r.otherTrees x).flatMap RTree.keys := List.mem_flatMap.mpr ⟨T, hT, readoutsKND_key hTc⟩
          rw [cvFwdSide_other Cat K hs hS hd hκ, cvFwdSide_other Cat K hs hS hd hκ]
          exact Relation.EqvGen.rel _ _ ⟨rfl, .inr ⟨p, d, other_readout_cv hs hd hT hTc, rfl, rfl, hpr⟩⟩

end Hub

end SymPlGH.Paper.Section14Record
