module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNodes

/-!
# What the nodes of the cleared tree reach (Theorem 14.10, Lemma 14.23)

Below the old nodes the node of an item of the cleared tree reaches exactly what the old items of its atoms reach
(`RTree.cv_reach`): the node of a stack reaches the nodes of its crossings and below the old nodes only what they
reach; a new crossing at a chain end has the node of the stack, the readout leaf absorbing the stack its node
`X^∨ Z X`; and the node of a cup at a gap is the node of the stack there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem ProgReach.trans {ws : WordProgram} {a b c : ℕ} (h₁ : ProgReach ws a b) (h₂ : ProgReach ws b c) :
    ProgReach ws a c := by
  induction h₁ with
  | refl => exact h₂
  | catL h _ ih => exact .catL h (ih h₂)
  | catR h _ ih => exact .catR h (ih h₂)
  | dual h _ ih => exact .dual h (ih h₂)

theorem ProgReach.cat_inv {ws : WordProgram} {n a b q : ℕ} (hn : ws.getD n .empty = .cat a b)
    (h : ProgReach ws n q) (hq : q ≠ n) : ProgReach ws a q ∨ ProgReach ws b q := by
  cases h with
  | refl => exact absurd rfl hq
  | catL h₁ h₂ => rw [hn] at h₁; cases h₁; exact .inl h₂
  | catR h₁ h₂ => rw [hn] at h₁; cases h₁; exact .inr h₂
  | dual h₁ _ => rw [hn] at h₁; cases h₁

theorem ProgReach.dual_inv {ws : WordProgram} {n a q : ℕ} (hn : ws.getD n .empty = .dual a)
    (h : ProgReach ws n q) (hq : q ≠ n) : ProgReach ws a q := by
  cases h with
  | refl => exact absurd rfl hq
  | catL h₁ _ => rw [hn] at h₁; cases h₁
  | catR h₁ _ => rw [hn] at h₁; cases h₁
  | dual h₁ h₂ => rw [hn] at h₁; cases h₁; exact h₂

theorem getD_ext_append {ws s more : WordProgram} (h : ∃ m, ws = (s ++ more) ++ m) {i : ℕ} (hi : i < more.length) :
    ws.getD (s.length + i) .empty = more.getD i .empty := by
  obtain ⟨m, rfl⟩ := h
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]

/-- **The node of the stack after one more crossing reaches the crossing and the stack before, and below the old
nodes only what they reach.** -/
theorem pushNode_reach {ws s : WordProgram} {acc : Option ℕ} {p : ℕ} {inv : Bool} {n₀ : ℕ}
    (hW : ∃ more, ws = (pushNode s acc p inv).2 ++ more) (hn₀ : n₀ ≤ s.length) :
    (∀ q < n₀, ProgReach ws (pushNode s acc p inv).1 q ↔
      ProgReach ws p q ∨ ∃ P, acc = some P ∧ ProgReach ws P q) ∧
    ProgReach ws (pushNode s acc p inv).1 p ∧ ∀ P, acc = some P → ProgReach ws (pushNode s acc p inv).1 P := by
  rcases acc with _ | P <;> cases inv
  · refine ⟨fun q _ => ?_, .refl _, fun P h => by cases h⟩
    simp [pushNode]
  · have hn : ws.getD s.length .empty = .dual p := by
      have := getD_ext_append (s := s) (more := [.dual p]) (by simpa [pushNode] using hW) (i := 0) (by simp)
      simpa using this
    refine ⟨fun q hq => ?_, .dual hn (.refl _), fun P h => by cases h⟩
    simp only [pushNode, reduceCtorEq, false_and, exists_false, or_false]
    exact ⟨fun h => h.dual_inv hn (by omega), fun h => .dual hn h⟩
  · have hn : ws.getD s.length .empty = .cat p P := by
      have := getD_ext_append (s := s) (more := [.cat p P]) (by simpa [pushNode] using hW) (i := 0) (by simp)
      simpa using this
    refine ⟨fun q hq => ?_, .catL hn (.refl _), fun P' h => by cases h; exact .catR hn (.refl _)⟩
    simp only [pushNode, Option.some.injEq, exists_eq_left']
    constructor
    · intro h; exact h.cat_inv hn (by omega)
    · rintro (h | h)
      · exact .catL hn h
      · exact .catR hn h
  · have hn₁ : ws.getD s.length .empty = .dual p := by
      have := getD_ext_append (s := s) (more := [.dual p, .cat s.length P]) (by simpa [pushNode] using hW) (i := 0)
        (by simp)
      simpa using this
    have hn₂ : ws.getD (s.length + 1) .empty = .cat s.length P := by
      have := getD_ext_append (s := s) (more := [.dual p, .cat s.length P]) (by simpa [pushNode] using hW) (i := 1)
        (by simp)
      simpa using this
    refine ⟨fun q hq => ?_, .catL hn₂ (.dual hn₁ (.refl _)), fun P' h => by cases h; exact .catR hn₂ (.refl _)⟩
    simp only [pushNode, Option.some.injEq, exists_eq_left']
    constructor
    · intro h
      rcases h.cat_inv hn₂ (by omega) with h | h
      · exact .inl (h.dual_inv hn₁ (by omega))
      · exact .inr h
    · rintro (h | h)
      · exact .catL hn₂ (.dual hn₁ h)
      · exact .catR hn₂ h

theorem pushNode_lt {s : WordProgram} {acc : Option ℕ} {p : ℕ} (inv : Bool) (hp : p < s.length)
    (hacc : ∀ P, acc = some P → P < s.length) : (pushNode s acc p inv).1 < (pushNode s acc p inv).2.length := by
  rcases acc with _ | P <;> cases inv <;> simp [pushNode] <;> omega

/-- **What the items and gaps of a contour reach below the old nodes**: an item its old atoms, and only what old atoms
`G` reach; a gap only what old atoms `G` reach. -/
def CvReach (ws : WordProgram) (n₀ : ℕ) (G : CAtom → Prop) (T : List (CTok × List PAtom)) : Prop :=
  (∀ itN Ch, (CTok.item itN, Ch) ∈ T → ∀ it inv, PAtom.old it inv ∈ Ch → ProgReach ws itN.node it.node) ∧
  (∀ itN Ch, (CTok.item itN, Ch) ∈ T → ∀ q < n₀, ProgReach ws itN.node q →
    ∃ it inv, G (.old it inv) ∧ ProgReach ws it.node q) ∧
  (∀ P Ch, (CTok.gap (some P), Ch) ∈ T → ∀ q < n₀, ProgReach ws P q →
    ∃ it inv, G (.old it inv) ∧ ProgReach ws it.node q)

theorem CvReach.append {ws : WordProgram} {n₀ : ℕ} {G : CAtom → Prop} {A B : List (CTok × List PAtom)}
    (hA : CvReach ws n₀ G A) (hB : CvReach ws n₀ G B) : CvReach ws n₀ G (A ++ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro itN Ch h
    rcases List.mem_append.mp h with h | h
    · exact hA.1 itN Ch h
    · exact hB.1 itN Ch h
  · intro itN Ch h
    rcases List.mem_append.mp h with h | h
    · exact hA.2.1 itN Ch h
    · exact hB.2.1 itN Ch h
  · intro P Ch h
    rcases List.mem_append.mp h with h | h
    · exact hA.2.2 P Ch h
    · exact hB.2.2 P Ch h

theorem CvReach.nil {ws : WordProgram} {n₀ : ℕ} {G : CAtom → Prop} : CvReach ws n₀ G [] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro _ _ h <;> simp at h

theorem CvReach.chainEnd {ws : WordProgram} {n₀ : ℕ} {G : CAtom → Prop} {S : List CAtom} {L R : List PAtom}
    {P κ : ℕ} (mid : List (CTok × List PAtom)) (hmid : CvReach ws n₀ G mid)
    (J2 : ∀ q < n₀, (ProgReach ws P q ↔ ∃ it inv, CAtom.old it inv ∈ S ∧ ProgReach ws it.node q))
    (J3 : ∀ it inv, CAtom.old it inv ∈ S → ProgReach ws P it.node)
    (J6 : ∀ it inv, PAtom.old it inv ∈ L ++ R → ∃ it' inv', CAtom.old it' inv' ∈ S ∧ it'.node = it.node)
    (hG : ∀ b ∈ S, G b) :
    CvReach ws n₀ G ((CTok.item ⟨κ, some false, P⟩, L) :: mid ++ [(CTok.item ⟨κ, some true, P⟩, R)]) := by
  have h₁ : ∀ (itN : RItem) (Ch : List PAtom), itN.node = P → (∀ a ∈ Ch, a ∈ L ++ R) →
      CvReach ws n₀ G [(CTok.item itN, Ch)] := by
    intro itN Ch hN hCh
    refine ⟨?_, ?_, ?_⟩
    · intro itN' Ch' h it inv ha
      simp only [List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨it', inv', h', hn⟩ := J6 it inv (hCh _ ha)
      rw [hN, ← hn]; exact J3 it' inv' h'
    · intro itN' Ch' h q hq hr
      simp only [List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hN] at hr
      obtain ⟨it, inv, h', hr'⟩ := (J2 q hq).mp hr
      exact ⟨it, inv, hG _ h', hr'⟩
    · intro P' Ch' h; simp at h
  have := (h₁ ⟨κ, some false, P⟩ L rfl (fun a ha => List.mem_append_left _ ha)).append
    (hmid.append (h₁ ⟨κ, some true, P⟩ R rfl (fun a ha => List.mem_append_right _ ha)))
  simpa using this

variable {ws : WordProgram} {n₀ : ℕ} (G : CAtom → Prop)

mutual
/-- **What the items of a cleared tree reach** (see the head of the file). -/
theorem RTree.cv_reach : ∀ (t : RTree) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    n₀ ≤ s.1.length → (∀ P, acc = some P → P < s.1.length) → t.NodesBelow s.1.length →
    (∃ more, ws = (t.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) → (acc = none → S = []) →
    (∀ P, acc = some P → ∀ q < n₀, (ProgReach ws P q ↔ ∃ it inv, CAtom.old it inv ∈ S ∧ ProgReach ws it.node q)) →
    (∀ P, acc = some P → ∀ it inv, CAtom.old it inv ∈ S → ProgReach ws P it.node) →
    (∀ it inv, PAtom.old it inv ∈ L ++ R → ∃ it' inv', CAtom.old it' inv' ∈ S ∧ it'.node = it.node) →
    (∀ b ∈ S, G b) → (∀ b ∈ t.oatoms, G b) → CvReach ws n₀ G (t.ptoks S L R acc s)
  | .equality .nil, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simpa [RTree.ptoks] using CvReach.nil (ws := ws) (n₀ := n₀) (G := G)
  | .equality .nil, some P, s, S, L, R, _, _, _, _, _, _, J2, J3, J6, hG, _ => by
    simpa [RTree.ptoks] using CvReach.chainEnd (κ := s.2) [] CvReach.nil (J2 P rfl) (J3 P rfl) J6 hG
  | .equality (.cons t rest), acc, s, S, L, R, hn₀, hacc, hnb, hW, hLR, hS0, J2, J3, J6, hG, hTG => by
    rw [RTree.bare_equality_cons] at hW
    rw [RTree.ptoks]
    exact RForest.cv_reach (.cons t rest) acc s S L R (fun h => by cases h) hn₀ hacc hnb hW hLR hS0 J2 J3 J6 hG hTG
  | .crossing key p inv c, acc, s, S, L, R, hn₀, hacc, hnb, hW, hLR, hS0, J2, J3, J6, hG, hTG => by
    rw [RTree.bare_crossing] at hW
    obtain ⟨m₁, hm₁, -⟩ := pushNode_cdExt s.1 acc p inv
    obtain ⟨m₂, hm₂, -⟩ := RTree.bare_cdExt c (some (pushNode s.1 acc p inv).1) ((pushNode s.1 acc p inv).2, s.2)
    have hWp : ∃ more, ws = (pushNode s.1 acc p inv).2 ++ more := by
      obtain ⟨m, hm⟩ := hW; exact ⟨m₂ ++ m, by rw [hm, hm₂]; simp⟩
    have hl : s.1.length ≤ (pushNode s.1 acc p inv).2.length := by rw [hm₁]; simp
    obtain ⟨R₁, R₂, R₃⟩ := pushNode_reach (n₀ := n₀) hWp hn₀
    rw [RTree.ptoks]
    refine RTree.cv_reach c _ _ _ _ _ (by simp only; omega) (fun P h => by cases h; exact pushNode_lt inv hnb.1 hacc)
      (RTree.nodesBelow_mono hl c hnb.2) hW (fun h => by cases h) (fun h => by cases h) ?_ ?_ ?_ ?_ ?_
    · intro P' hP' q hq
      cases hP'
      rw [R₁ q hq]
      constructor
      · rintro (h | ⟨P, rfl, h⟩)
        · exact ⟨_, _, List.mem_append_right _ (List.mem_singleton_self _), h⟩
        · obtain ⟨it, inv', hm, h'⟩ := (J2 P rfl q hq).mp h
          exact ⟨it, inv', List.mem_append_left _ hm, h'⟩
      · rintro ⟨it, inv', hm, h⟩
        rcases List.mem_append.mp hm with hm | hm
        · cases acc with
          | none => rw [hS0 rfl] at hm; cases hm
          | some P => exact .inr ⟨P, rfl, (J3 P rfl it inv' hm).trans h⟩
        · simp only [List.mem_singleton, CAtom.old.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          exact .inl h
    · intro P' hP' it inv' hm
      cases hP'
      rcases List.mem_append.mp hm with hm | hm
      · cases acc with
        | none => rw [hS0 rfl] at hm; cases hm
        | some P => exact (R₃ P rfl).trans (J3 P rfl it inv' hm)
      · simp only [List.mem_singleton, CAtom.old.injEq] at hm
        obtain ⟨rfl, -⟩ := hm
        exact R₂
    · intro it inv' hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨it', inv'', h, hn⟩ := J6 it inv' (List.mem_append_left _ hm)
          exact ⟨it', inv'', List.mem_append_left _ h, hn⟩
        · rw [List.mem_singleton, PAtom.old.injEq] at hm
          obtain ⟨h1, -⟩ := hm
          subst h1
          exact ⟨_, _, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · rcases List.mem_append.mp hm with hm | hm
        · rw [List.mem_singleton, PAtom.old.injEq] at hm
          obtain ⟨h1, -⟩ := hm
          subst h1
          exact ⟨⟨key, some false, p⟩, inv, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        · obtain ⟨it', inv'', h, hn⟩ := J6 it inv' (List.mem_append_right _ hm)
          exact ⟨it', inv'', List.mem_append_left _ h, hn⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hG b hb
      · simp only [List.mem_singleton] at hb; subst hb
        exact hTG _ (by simp [RTree.oatoms])
    · intro b hb
      exact hTG b (by simp [RTree.oatoms, hb])
  | .readout key k z d, none, s, S, L, R, _, _, _, _, _, _, _, _, _, _, hTG => by
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h it inv ha
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_singleton, PAtom.old.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      exact .refl _
    · intro itN Ch h q _ hr
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨key, none, z⟩, false, hTG _ (by simp [RTree.oatoms]), hr⟩
    · intro P Ch h; simp [RTree.ptoks] at h
  | .readout key k z d, some P, s, S, L, R, hn₀, hacc, hnb, hW, _, _, J2, J3, J6, hG, hTG => by
    have hP := hacc P rfl
    simp only [RTree.bare] at hW
    have hn₁ : ws.getD (s.1.length + 0) .empty = .dual P := by
      rw [getD_ext_append hW (by simp [absorbNodes])]; simp [absorbNodes]
    have hn₂ : ws.getD (s.1.length + 1) .empty = .cat s.1.length z := by
      rw [getD_ext_append hW (by simp [absorbNodes])]; simp [absorbNodes]
    have hn₃ : ws.getD (s.1.length + 2) .empty = .cat (s.1.length + 1) P := by
      rw [getD_ext_append hW (by simp [absorbNodes])]; simp [absorbNodes]
    simp only [Nat.add_zero] at hn₁
    refine ⟨?_, ?_, ?_⟩
    · intro itN Ch h it inv ha
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_append, List.mem_singleton, PAtom.old.injEq] at ha
      rcases ha with (ha | ⟨rfl, -⟩) | ha
      · obtain ⟨it', inv', h', hn⟩ := J6 it inv (List.mem_append_left _ ha)
        rw [← hn]; exact .catR hn₃ (J3 P rfl it' inv' h')
      · exact .catL hn₃ (.catR hn₂ (.refl _))
      · obtain ⟨it', inv', h', hn⟩ := J6 it inv (List.mem_append_right _ ha)
        rw [← hn]; exact .catR hn₃ (J3 P rfl it' inv' h')
    · intro itN Ch h q hq hr
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfromP : ProgReach ws P q → ∃ it inv, G (.old it inv) ∧ ProgReach ws it.node q := by
        intro h'
        obtain ⟨it, inv, hm, h''⟩ := (J2 P rfl q hq).mp h'
        exact ⟨it, inv, hG _ hm, h''⟩
      rcases hr.cat_inv hn₃ (by omega) with h' | h'
      · rcases h'.cat_inv hn₂ (by omega) with h'' | h''
        · exact hfromP (h''.dual_inv hn₁ (by omega))
        · exact ⟨⟨key, none, z⟩, false, hTG _ (by simp [RTree.oatoms]), h''⟩
      · exact hfromP h'
    · intro P' Ch h; simp [RTree.ptoks] at h
  | .corner c, none, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [RTree.ptoks] at h
  | .corner c, some P, s, S, L, R, _, _, _, _, _, _, J2, J3, J6, hG, _ => by
    have hmid : CvReach ws n₀ G [(CTok.corner c, [PAtom.corner c])] := by
      refine ⟨?_, ?_, ?_⟩ <;> intro _ _ h <;> simp at h
    simpa [RTree.ptoks] using CvReach.chainEnd (κ := s.2) _ hmid (J2 P rfl) (J3 P rfl) J6 hG

theorem RForest.cv_reach : ∀ (cs : RForest) (acc : Option ℕ) (s : BState) (S : List CAtom) (L R : List PAtom),
    cs ≠ .nil → n₀ ≤ s.1.length → (∀ P, acc = some P → P < s.1.length) → cs.NodesBelow s.1.length →
    (∃ more, ws = (cs.bare acc s).2.1 ++ more) → (acc = none → L = [] ∧ R = []) → (acc = none → S = []) →
    (∀ P, acc = some P → ∀ q < n₀, (ProgReach ws P q ↔ ∃ it inv, CAtom.old it inv ∈ S ∧ ProgReach ws it.node q)) →
    (∀ P, acc = some P → ∀ it inv, CAtom.old it inv ∈ S → ProgReach ws P it.node) →
    (∀ it inv, PAtom.old it inv ∈ L ++ R → ∃ it' inv', CAtom.old it' inv' ∈ S ∧ it'.node = it.node) →
    (∀ b ∈ S, G b) → (∀ b ∈ cs.oatoms, G b) → CvReach ws n₀ G (cs.ptoks S L R acc s)
  | .nil, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .cons t .nil, acc, s, S, L, R, _, hn₀, hacc, hnb, hW, hLR, hS0, J2, J3, J6, hG, hTG => by
    rw [RForest.bare_cons] at hW
    simp only [RForest.bare, List.append_nil] at hW
    rw [RForest.ptoks]
    exact RTree.cv_reach t acc s S L R hn₀ hacc hnb.1 hW hLR hS0 J2 J3 J6 hG
      (fun b hb => hTG b (by simp [RForest.oatoms, hb]))
  | .cons t (.cons t' rest), acc, s, S, L, R, _, hn₀, hacc, hnb, hW, hLR, hS0, J2, J3, J6, hG, hTG => by
    rw [RForest.bare_cons] at hW
    obtain ⟨m₁, hm₁, -⟩ := RTree.bare_cdExt t acc s
    obtain ⟨m₂, hm₂, -⟩ := RForest.bare_cdExt (.cons t' rest) acc (t.bare acc s).2
    have hWt : ∃ more, ws = (t.bare acc s).2.1 ++ more := by
      obtain ⟨m, hm⟩ := hW; exact ⟨m₂ ++ m, by rw [hm, hm₂]; simp⟩
    have hl : s.1.length ≤ (t.bare acc s).2.1.length := by rw [hm₁]; simp
    have a := RTree.cv_reach t acc s S L (cupHalfA S acc) hn₀ hacc hnb.1 hWt
      (fun h => ⟨(hLR h).1, by subst h; rfl⟩) hS0 J2 J3
      (fun it inv h => by
        rcases List.mem_append.mp h with h | h
        · exact J6 it inv (List.mem_append_left _ h)
        · cases acc <;> simp [cupHalfA] at h)
      hG (fun b hb => hTG b (by simp [RForest.oatoms, hb]))
    have b := RForest.cv_reach (.cons t' rest) acc (t.bare acc s).2 S (cupHalfB S acc) R (fun h => by cases h)
      (by omega) (fun P hP => by have := hacc P hP; omega) (RForest.nodesBelow_mono hl _ hnb.2) hW
      (fun h => ⟨by subst h; rfl, (hLR h).2⟩) hS0 J2 J3
      (fun it inv h => by
        rcases List.mem_append.mp h with h | h
        · cases acc <;> simp [cupHalfB] at h
        · exact J6 it inv (List.mem_append_right _ h))
      hG (fun b hb => hTG b (by rw [RForest.oatoms, List.mem_append]; exact .inr hb))
    have g : CvReach ws n₀ G [(CTok.gap acc, [PAtom.gapM acc])] := by
      refine ⟨?_, ?_, ?_⟩
      · intro _ _ h; simp at h
      · intro _ _ h; simp at h
      · intro P Ch h q hq hr
        simp only [List.mem_singleton, Prod.mk.injEq, CTok.gap.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨it, inv, hm, h'⟩ := (J2 P rfl q hq).mp hr
        exact ⟨it, inv, hG _ hm, h'⟩
    rw [RForest.ptoks, ← List.singleton_append]
    exact a.append (g.append b)
end

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- **What the items and the gaps of the cleared tree reach.** -/
theorem hubTok_reach : CvReach ws r.program.length (· ∈ (r.cvTree x).oatoms) (r.hubTok x) := by
  obtain ⟨-, -, -, hws⟩ := Record.clearData_parts hs.hub_lt hd
  obtain ⟨-, hn, -, -, -⟩ := cvTree_facts hs hS
  exact RTree.cv_reach _ (r.cvTree x) none r.cvState [] [] [] (le_refl _) (fun _ h => by cases h) hn
    ⟨[], by rw [hws]; simp⟩ (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h)
    (by simp) (by simp) (fun b hb => hb)

end Hub

end SymPlGH.Paper.Section14Record
