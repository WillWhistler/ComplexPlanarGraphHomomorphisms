module

public import SymPlGH.Paper.Section14RecordProgramClearBare
public import SymPlGH.Paper.Section14RecordProgramOpsNormRun

/-!
# The machine of the clearing of a tree (proof of Theorem 14.10, `Clearing`; proof of Lemma 14.23)

Along the fold of the clearing (`bareAcc`, `bareAlg`) from a program `ws₀` and a fresh key `k₀`, with the numbers of
the tree at most `M`, after `n` rules: at most `n` stacks are open, their nodes and the numbers of the chains are at
most `normP ws₀ k₀ M n`, every chain has at most six tokens, the program is `ws₀` followed by at most `3 n` nodes of
numbers within the same bound, and the fresh key is at most `k₀ + n` (`bareGood`). So the states fit the budget
`10^24 (bits + 1)^5`, and `bareTreeP` computes the clearing with its gaps on every input (`bareTreeP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured

section Bounds

variable (ws₀ : WordProgram) (k₀ M : ℕ)

/-- **The bound of the state after `n` rules.** -/
def BareQS (n : ℕ) (s : BareS) : Prop :=
  s.1.length ≤ n ∧ (∀ a ∈ s.1, ∀ x ∈ a, x ≤ normP ws₀ k₀ M n) ∧ NormQS ws₀ k₀ M n s.2

/-- **The bound of a value after `n` rules.** -/
def BareQV (n : ℕ) (v : BareV) : Prop :=
  (∀ u ∈ v.1, u.Payload (normP ws₀ k₀ M n) ∧ u.code.length ≤ 6) ∧ ∀ a ∈ v.2, ∀ x ∈ a, x ≤ normP ws₀ k₀ M n

/-- The measure of a value: its chains, its gaps and one. -/
def bareμ (v : BareV) : ℕ := v.1.length + v.2.length + 1

variable {ws₀ k₀ M}

theorem normP_le_succ {n : ℕ} : normP ws₀ k₀ M n ≤ normP ws₀ k₀ M (n + 1) := by unfold normP; omega

theorem bareQS_mono {n : ℕ} {s : BareS} (h : BareQS ws₀ k₀ M n s) : BareQS ws₀ k₀ M (n + 1) s :=
  ⟨by have := h.1; omega, fun a ha x hx => (h.2.1 a ha x hx).trans normP_le_succ, normQS_mono ws₀ k₀ M h.2.2⟩

theorem bareQV_mono {n : ℕ} {v : BareV} (h : BareQV ws₀ k₀ M n v) : BareQV ws₀ k₀ M (n + 1) v :=
  ⟨fun u hu => ⟨(h.1 u hu).1.mono normP_le_succ, (h.1 u hu).2⟩,
    fun a ha x hx => (h.2 a ha x hx).trans normP_le_succ⟩

theorem bareAcc_le {n : ℕ} {s : BareS} (h : BareQS ws₀ k₀ M n s) : ∀ x ∈ bareAcc s, x ≤ normP ws₀ k₀ M n := by
  intro x hx
  unfold bareAcc at hx
  rcases e : s.1 with _ | ⟨a, rest⟩
  · rw [e] at hx; simp at hx
  · rw [e] at hx
    exact h.2.1 a (by rw [e]; exact List.mem_cons_self ..) x hx

theorem mem_joinGaps {a : Option ℕ} {vs : List BareV} {x : Option ℕ} (h : x ∈ joinGaps a vs) :
    x = a ∨ ∃ v ∈ vs, x ∈ v.2 := by
  rcases vs with _ | ⟨v, rest⟩
  · simp [joinGaps] at h
  rw [joinGaps_cons] at h
  rcases List.mem_append.1 h with h | h
  · exact Or.inr ⟨v, List.mem_cons_self .., h⟩
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem joinGaps_length_le (a : Option ℕ) (vs : List BareV) :
    (joinGaps a vs).length ≤ (vs.map fun v => v.2.length + 1).sum := by
  rcases vs with _ | ⟨v, rest⟩
  · simp [joinGaps]
  rw [joinGaps_cons]
  have : (rest.flatMap fun w => a :: w.2).length = (rest.map fun w => w.2.length + 1).sum := by
    induction rest with
    | nil => rfl
    | cons w rest ih => simp [List.flatMap_cons, ih]; omega
  simp only [List.length_append, this, List.map_cons, List.sum_cons]
  omega

theorem pushNode_bound (ws : WordProgram) (a : Option ℕ) (p : ℕ) (inv : Bool) (X : ℕ) (hp : p ≤ X)
    (ha : ∀ x ∈ a, x ≤ X) (hw : ws.length + 1 ≤ X) :
    (pushNode ws a p inv).1 ≤ X ∧ ∃ nodes : WordProgram, (pushNode ws a p inv).2 = ws ++ nodes ∧ nodes.length ≤ 2 ∧
      ∀ w ∈ nodes, NodeOK X w := by
  rcases a with _ | P <;> cases inv
  · exact ⟨hp, [], by simp [pushNode], by simp, by simp⟩
  · refine ⟨by simp [pushNode]; omega, [.dual p], by simp [pushNode], by simp, ?_⟩
    intro w hw'; simp at hw'; subst hw'; simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode]; omega
  · have hP := ha P rfl
    refine ⟨by simp [pushNode]; omega, [.cat p P], by simp [pushNode], by simp, ?_⟩
    intro w hw'; simp at hw'; subst hw'; simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode]; omega
  · have hP := ha P rfl
    refine ⟨by simp [pushNode]; omega, [.dual p, .cat ws.length P], by simp [pushNode], by simp, ?_⟩
    intro w hw'; simp at hw'
    rcases hw' with rfl | rfl <;> simp [NodeOK, SymPlGH.Record.Direct.wordNodeCode] <;> omega

theorem normQS_fields {n : ℕ} {s : BareS} (h : BareQS ws₀ k₀ M n s) :
    ∃ more, s.2.1 = ws₀ ++ more ∧ more.length ≤ 3 * n ∧ (∀ w ∈ more, NodeOK (normP ws₀ k₀ M n) w) ∧
      s.2.2 ≤ k₀ + n := h.2.2

/-- **A leaf keeps the bounds**, with its chain of at most six tokens. -/
theorem bareLeaf_good {n : ℕ} {s : BareS} (hs : BareQS ws₀ k₀ M n s) (t : RTree)
    (ht : t = .equality .nil ∨ (∃ c, c ≤ M ∧ t = .corner c) ∨
      ∃ key k z d, key ≤ M ∧ k ≤ M ∧ z ≤ M ∧ d ≤ M ∧ t = .readout key k z d) :
    BareQV ws₀ k₀ M (n + 1) (bareLeafOut t s).1 ∧ BareQS ws₀ k₀ M (n + 1) (bareLeafOut t s).2 ∧
      bareμ (bareLeafOut t s).1 ≤ 2 := by
  obtain ⟨stk, ws, kf⟩ := s
  obtain ⟨hsl, hsa, more, hws, hml, hmn, hkf⟩ := hs
  dsimp only at hsl hsa hws hml hmn hkf
  have hacc := bareAcc_le (s := (stk, ws, kf)) ⟨hsl, hsa, more, hws, hml, hmn, hkf⟩
  have hP := normP_le_succ (ws₀ := ws₀) (k₀ := k₀) (M := M) (n := n)
  have hP3 := normP_mono ws₀ k₀ M (n := n)
  have hMn : M ≤ normP ws₀ k₀ M n := by unfold normP; omega
  have hk : kf ≤ normP ws₀ k₀ M n := by unfold normP; omega
  have hwl : ws.length ≤ ws₀.length + 3 * n := by rw [hws, List.length_append]; omega
  have hwP : ws.length + 2 ≤ normP ws₀ k₀ M n := by unfold normP; omega
  have hqs : ∀ k', k' ≤ k₀ + (n + 1) → BareQS ws₀ k₀ M (n + 1) (stk, ws, k') := fun k' hk' =>
    ⟨Nat.le_succ_of_le hsl, fun a ha x hx => (hsa a ha x hx).trans hP, more, hws, by omega,
      fun w hw => ⟨((hmn w hw).1).trans hP, ((hmn w hw).2).trans hP⟩, hk'⟩
  rcases ht with rfl | ⟨c, hc, rfl⟩ | ⟨key, k, z, d, h1, h2, h3, h4, rfl⟩
  · rcases e : bareAcc (stk, ws, kf) with _ | Q
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ] <;> try exact hqs kf (by omega)
      · exact ⟨trivial, by simp [RTree.code, RForest.code, RForest.length]⟩
    · have hQ := hacc Q (by rw [e]; rfl)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ] <;> try exact hqs (kf + 1) (by omega)
      · exact ⟨⟨by omega, by omega, trivial⟩, by simp [RTree.code, RForest.code, RForest.length]⟩
  · rcases e : bareAcc (stk, ws, kf) with _ | Q
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ] <;> try exact hqs kf (by omega)
      · exact ⟨show c ≤ _ by omega, by simp [RTree.code]⟩
    · have hQ := hacc Q (by rw [e]; rfl)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ] <;> try exact hqs (kf + 1) (by omega)
      · exact ⟨⟨by omega, by omega, show c ≤ _ by omega⟩, by simp [RTree.code]⟩
  · rcases e : bareAcc (stk, ws, kf) with _ | Q
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ] <;> try exact hqs kf (by omega)
      · exact ⟨⟨by omega, by omega, by omega, by omega⟩, by simp [RTree.code]⟩
    · have hQ := hacc Q (by rw [e]; rfl)
      obtain ⟨hal, hok⟩ := absorbNodes_bound ws Q z false (normP ws₀ k₀ M n) hQ (by omega) (by omega)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [bareLeafOut, e, RTree.bare, bareμ]
      · exact ⟨⟨by omega, by omega, by omega, by omega⟩, by simp [RTree.code]⟩
      · refine ⟨Nat.le_succ_of_le hsl, fun a ha x hx => (hsa a ha x hx).trans hP, more ++ absorbNodes ws Q z false,
          ?_, ?_, ?_, ?_⟩
        · simp [hws]
        · simp only [List.length_append, hal]; omega
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact ⟨((hmn w hw).1).trans hP, ((hmn w hw).2).trans hP⟩
          · exact ⟨((hok w hw).1).trans hP, ((hok w hw).2).trans hP⟩
        · show kf + 1 ≤ _; omega

variable (ws₀ k₀ M)

/-- **The rules of the clearing keep the bounds.** -/
theorem bareGood : bareAlg.DownGood M (BareQV ws₀ k₀ M) (BareQS ws₀ k₀ M) bareμ 2 where
  monoV := fun _ _ h => bareQV_mono h
  monoS := fun _ _ h => bareQS_mono h
  v₀ := fun n => ⟨by simp [bareAlg], by simp [bareAlg]⟩
  eq := by
    intro n vs s hv hs
    show BareQV ws₀ k₀ M (n + 1) (bareEqP.run (vs, s)).1 ∧ BareQS ws₀ k₀ M (n + 1) (bareEqP.run (vs, s)).2
    rw [bareEqP_run]
    split_ifs with h
    · exact ⟨(bareLeaf_good hs _ (Or.inl rfl)).1, (bareLeaf_good hs _ (Or.inl rfl)).2.1⟩
    · refine ⟨⟨fun u hu => ?_, fun a ha x hx => ?_⟩, bareQS_mono hs⟩
      · obtain ⟨v, hv', hu⟩ := List.mem_flatMap.1 hu
        exact ⟨((hv v hv').1 u hu).1.mono normP_le_succ, ((hv v hv').1 u hu).2⟩
      · rcases mem_joinGaps ha with rfl | ⟨v, hv', ha⟩
        · exact (bareAcc_le hs x hx).trans normP_le_succ
        · exact ((hv v hv').2 a ha x hx).trans normP_le_succ
  enter := by
    intro n f s hf1 hf2 hs
    show BareQS ws₀ k₀ M (n + 1) (bareEnterP.run (f, s))
    rw [bareEnterP_run]
    obtain ⟨key, p, inv⟩ := f
    obtain ⟨stk, ws, kf⟩ := s
    have hs' := hs
    obtain ⟨hsl, hsa, more, hws, hml, hmn, hkf⟩ := hs
    dsimp only at hf1 hf2 hsl hsa hws hml hmn hkf ⊢
    have hP := normP_le_succ (ws₀ := ws₀) (k₀ := k₀) (M := M) (n := n)
    have hMn : M ≤ normP ws₀ k₀ M n := by unfold normP; omega
    have hwl : ws.length ≤ ws₀.length + 3 * n := by rw [hws, List.length_append]; omega
    have hwP : ws.length + 1 ≤ normP ws₀ k₀ M n := by unfold normP; omega
    obtain ⟨hidx, nodes, hnodes, hnl, hnok⟩ :=
      pushNode_bound ws (bareAcc (stk, ws, kf)) p inv (normP ws₀ k₀ M n) (by omega) (bareAcc_le hs') hwP
    refine ⟨by simp only [List.length_cons]; omega, fun a ha x hx => ?_, more ++ nodes, ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · simp at hx; subst hx; exact hidx.trans hP
      · exact (hsa a ha x hx).trans hP
    · rw [hnodes, hws, List.append_assoc]
    · simp only [List.length_append]; omega
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact ⟨((hmn w hw).1).trans hP, ((hmn w hw).2).trans hP⟩
      · exact ⟨((hnok w hw).1).trans hP, ((hnok w hw).2).trans hP⟩
    · show kf ≤ _; omega
  cross := by
    intro n f v s _ _ hv hs
    show BareQV ws₀ k₀ M (n + 1) (bareCrossP.run (f, v, s)).1 ∧ BareQS ws₀ k₀ M (n + 1) (bareCrossP.run (f, v, s)).2
    rw [bareCrossP_run]
    refine ⟨bareQV_mono hv, ?_, fun a ha x hx => ?_, normQS_mono ws₀ k₀ M hs.2.2⟩
    · simp only [List.length_tail]; have := hs.1; omega
    · exact (hs.2.1 a (List.mem_of_mem_tail ha) x hx).trans normP_le_succ
  readout := by
    intro n f s h1 h2 h3 h4 hs
    show BareQV ws₀ k₀ M (n + 1) (bareReadoutP.run (f, s)).1 ∧ BareQS ws₀ k₀ M (n + 1) (bareReadoutP.run (f, s)).2
    rw [bareReadoutP_run]
    have := bareLeaf_good hs _ (Or.inr (Or.inr ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩))
    exact ⟨this.1, this.2.1⟩
  corner := by
    intro n x s h1 hs
    show BareQV ws₀ k₀ M (n + 1) (bareCornerP.run (x, s)).1 ∧ BareQS ws₀ k₀ M (n + 1) (bareCornerP.run (x, s)).2
    rw [bareCornerP_run]
    have := bareLeaf_good hs _ (Or.inr (Or.inl ⟨x, h1, rfl⟩))
    exact ⟨this.1, this.2.1⟩
  μv₀ := by simp [bareAlg, bareμ]
  μeq := by
    intro n vs s hv hs
    show bareμ (bareEqP.run (vs, s)).1 ≤ (vs.map bareμ).sum + 2
    rw [bareEqP_run]
    split_ifs with h
    · subst h
      rcases e : bareAcc s with _ | Q <;> simp [bareLeafOut, e, RTree.bare, bareμ]
    · have h1 := joinGaps_length_le (bareAcc s) vs
      have h2 : (vs.flatMap Prod.fst).length = (vs.map fun v => v.1.length).sum := by
        simp [List.length_flatMap]
      have h3 : ∀ l : List BareV, (l.map bareμ).sum =
          (l.map fun v => v.1.length).sum + (l.map fun v => v.2.length + 1).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons v l ih => simp only [List.map_cons, List.sum_cons, ih, bareμ]; omega
      have := h3 vs
      simp only [bareμ]
      omega
  μcross := by
    intro n f v s _ _
    show bareμ (bareCrossP.run (f, v, s)).1 ≤ bareμ v + 2
    rw [bareCrossP_run]; show bareμ v ≤ bareμ v + 2; omega
  μreadout := by
    intro f s
    show bareμ (bareReadoutP.run (f, s)).1 ≤ 2
    rw [bareReadoutP_run]
    rcases e : bareAcc s with _ | Q <;> simp [bareLeafOut, e, RTree.bare, bareμ]
  μcorner := by
    intro x s
    show bareμ (bareCornerP.run (x, s)).1 ≤ 2
    rw [bareCornerP_run]
    rcases e : bareAcc s with _ | Q <;> simp [bareLeafOut, e, RTree.bare, bareμ]

end Bounds

/-! ## Bits of the values and states -/

/-- The bound of the bits of a value or state of the clearing, from the bound `Y` of the bits of its numbers and of
its lengths. -/
def bareB (Y : ℕ) : ℕ :=
  2 * (2 * (Y * (2 * (6 * (Y + 1) + 1) + 1) + 1)) + 1 + 2 * (Y * (Y + 2) + 1) +
    (2 * (2 * (Y * (Y + 2) + 1)) + 1 + normB Y)

section Input

variable (ws₀ : WordProgram) (k₀ M : ℕ)

theorem optNB_size_le {a : Option ℕ} {Y : ℕ} (h : ∀ x ∈ a, Nat.size x ≤ Y) : optNB.size a ≤ Y + 1 := by
  rcases a with _ | x
  · simp [optNB, optionBitEncoding_size_none]
  · rw [optNB, optionBitEncoding_size_some, natBitEncoding_size_eq_natSize]
    have := h x rfl
    omega

theorem optList_size_le {l : List (Option ℕ)} {Y : ℕ} (h : ∀ a ∈ l, ∀ x ∈ a, Nat.size x ≤ Y) (hl : l.length ≤ Y) :
    (listBitEncoding optNB).size l ≤ 2 * (Y * (Y + 2) + 1) := by
  have := listBitEncoding_size_le optNB l (Y + 1) fun a ha => optNB_size_le (h a ha)
  have : l.length * (Y + 1 + 1) ≤ Y * (Y + 2) := Nat.mul_le_mul hl (by omega)
  omega

/-- **A value within the bounds has at most `bareB Y` bits.** -/
theorem bareV_size_le {n Y : ℕ} {v : BareV} (h : BareQV ws₀ k₀ M n v) (hμ : bareμ v ≤ 2 * 2 * n)
    (hP : Nat.size (normP ws₀ k₀ M n + 9) ≤ Y) (hn : 4 * n ≤ Y) : bareVBits.size v ≤ bareB Y := by
  obtain ⟨chains, gaps⟩ := v
  obtain ⟨hc, hg⟩ := h
  simp only [bareμ] at hμ
  have hu : ∀ u ∈ chains, rtreeBits.size u ≤ 2 * (6 * (Y + 1) + 1) := by
    intro u hu
    obtain ⟨hpay, hlen⟩ := hc u hu
    have := lnb_size_le_bits (l := u.code) (Z := Y) fun y hy => by
      have := hpay.tokens y hy
      exact (Nat.size_le_size (show y ≤ normP ws₀ k₀ M n + 9 by omega)).trans hP
    have : u.code.length * (Y + 1) ≤ 6 * (Y + 1) := Nat.mul_le_mul_right _ hlen
    show LNB.size u.code ≤ _
    omega
  have h1 := listBitEncoding_size_le rtreeBits chains _ hu
  have h1' : chains.length * (2 * (6 * (Y + 1) + 1) + 1) ≤ Y * (2 * (6 * (Y + 1) + 1) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 := optList_size_le (l := gaps) (Y := Y) (fun a ha x hx =>
    (Nat.size_le_size (show x ≤ normP ws₀ k₀ M n + 9 by have := hg a ha x hx; omega)).trans hP) (by omega)
  simp only [bareVBits, prodBitEncoding_size, bareB]
  omega

/-- **A state within the bounds has at most `bareB Y` bits.** -/
theorem bareS_size_le {n Y : ℕ} {s : BareS} (h : BareQS ws₀ k₀ M n s)
    (hP : Nat.size (normP ws₀ k₀ M n) ≤ Y) (hws : programBits.size ws₀ ≤ Y) (hn : 3 * n ≤ Y)
    (hk : Nat.size k₀ + Nat.size n + 1 ≤ Y) (hY : 3 ≤ Y) : bareSBits.size s ≤ bareB Y := by
  obtain ⟨stk, st⟩ := s
  obtain ⟨hsl, hsa, hq⟩ := h
  have h1 := optList_size_le (l := stk) (Y := Y) (fun a ha x hx => (Nat.size_le_size (hsa a ha x hx)).trans hP)
    (by dsimp only at hsl; omega)
  have h2 : normSBits.size st ≤ normB Y := normS_size_le ws₀ k₀ M hq hP hws hn hk hY
  have e : bareSBits.size (stk, st) = 2 * (listBitEncoding optNB).size stk + 1 + normSBits.size st :=
    prodBitEncoding_size _ _ _
  rw [e]
  unfold bareB
  omega

end Input

theorem bare_budget_poly (Y : ℕ) (hY : 1 ≤ Y) :
    2 * (2 * (Y * (Y + 1) + 1)) + 1 +
      (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (bareB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
        (2 * (bareB Y + 1) + 1 + bareB Y)) ≤ 10 ^ 12 * Y ^ 5 := by
  have h1 : 1 ≤ Y ^ 5 := Nat.one_le_pow _ _ hY
  have h2 : Y ≤ Y ^ 5 := by simpa using Nat.pow_le_pow_right hY (show 1 ≤ 5 by omega)
  have h3 : Y ^ 2 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  have h4 : Y ^ 3 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  have h5 : Y ^ 4 ≤ Y ^ 5 := Nat.pow_le_pow_right hY (by omega)
  unfold bareB normB
  ring_nf
  omega

/-- The budget of the machine of the clearing. -/
def bareA : ℕ := 10 ^ 24

/-- **The machine of the clearing of a tree**: the chains and gaps, the stacks, the program and the fresh key after
it. -/
def bareTreeP : Program (RTree × BareS) (BareV × BareS) (FoldAlg.foldTreeInBits bareSBits)
    (prodBitEncoding bareVBits bareSBits) :=
  bareAlg.downTreeP ([], [], 0) bareA 5

/-- **The machine computes the clearing with its gaps**, from no open stack, on every tree, program and key. -/
theorem bareTreeP_run (t : RTree) (ws₀ : WordProgram) (k₀ : ℕ) :
    bareTreeP.run (t, ([], ws₀, k₀)) = bareAlg.downTree t ([], ws₀, k₀) := by
  set sz := (FoldAlg.foldTreeInBits bareSBits).size (t, ([], ws₀, k₀)) with hsz
  set M := t.code.foldr max 0 + 1 with hM
  set Y := 100 * (sz + 1) with hY
  have hsz' : sz = 2 * LNB.size t.code + 1 + (2 * (listBitEncoding optNB).size [] + 1 +
      (2 * programBits.size ws₀ + 1 + NB.size k₀)) := by
    simp only [hsz, FoldAlg.foldTreeInBits, bareSBits, prodBitEncoding_size]; rfl
  have hL : t.code.length ≤ LNB.size t.code := length_le_listBitEncodingSize natBitEncoding t.code
  have hk : Nat.size k₀ ≤ sz := by
    have := natBitEncoding_size_eq_natSize k₀
    change NB.size k₀ = _ at this
    omega
  have hm : Nat.size (t.code.foldr max 0) ≤ sz := by
    rcases foldr_max_mem t.code with h | h
    · rw [h]; simp
    · have := elementSize_le_listBitEncodingSize natBitEncoding h
      rw [natBitEncoding_size_eq_natSize] at this
      change Nat.size _ ≤ LNB.size t.code at this
      omega
  have hMs : Nat.size M ≤ sz + 1 := by
    show Nat.size (t.code.foldr max 0 + 1) ≤ sz + 1
    have := natSize_add_le (t.code.foldr max 0) 1
    have : Nat.size 1 = 1 := by decide
    omega
  have hw : ws₀.length ≤ programBits.size ws₀ := length_le_listBitEncodingSize wordNodeBits ws₀
  have hPn : ∀ n ≤ 3 * t.code.length, Nat.size (normP ws₀ k₀ M n + 9 + 10 * n) ≤ Y := by
    intro n hn
    have e : normP ws₀ k₀ M n + 9 + 10 * n = M + k₀ + (ws₀.length + 12 + 13 * n) := by unfold normP; ring
    rw [e]
    have a1 := natSize_add_le (M + k₀) (ws₀.length + 12 + 13 * n)
    have a2 := natSize_add_le M k₀
    have a3 := natSize_le_self_nat (ws₀.length + 12 + 13 * n)
    have : max (Nat.size M) (Nat.size k₀) ≤ sz + 1 := max_le hMs (by omega)
    have : max (Nat.size (M + k₀)) (Nat.size (ws₀.length + 12 + 13 * n)) ≤ 50 * sz + 50 :=
      max_le (by omega) (by omega)
    omega
  have hG := bareGood ws₀ k₀ M
  have hrun := bareAlg.downTreeP_run ([], [], 0) bareA 5 t ([], ws₀, k₀) M (bareB Y) hG
    ⟨by simp, by simp, [], by simp, by simp, by simp, by simp⟩ (by omega)
    (fun y hy => (le_foldr_max_nat hy).trans (by omega))
    (fun n hn v hv hμ => bareV_size_le ws₀ k₀ M hv hμ
      ((Nat.size_le_size (by omega)).trans (hPn n hn)) (by omega))
    (fun n hn s' hs' => bareS_size_le ws₀ k₀ M hs'
      ((Nat.size_le_size (by omega)).trans (hPn n hn)) (by omega) (by omega)
      (by have := natSize_le_self_nat n; omega) (by omega))
    (by
      have hb := bare_budget_poly Y (by omega)
      have hst : FoldAlg.foldStateBound M t.code.length (bareB Y) ≤
          2 * (2 * (Y * (Y + 1) + 1)) + 1 +
            (2 * (2 * (Y * (16 * (Y + 1) + 2 * (Y * (bareB Y + 1) + 1) + 8 + 1) + 1)) + 1 +
              (2 * (bareB Y + 1) + 1 + bareB Y)) := by
        unfold FoldAlg.foldStateBound
        have hl : t.code.length ≤ Y := by omega
        have hs : Nat.size M ≤ Y := by omega
        gcongr
      have e : 10 ^ 12 * Y ^ 5 = 10 ^ 22 * (sz + 1) ^ 5 := by rw [hY]; ring
      have e2 : 10 ^ 22 * (sz + 1) ^ 5 ≤ bareA * (sz + 1) ^ 5 := by
        unfold bareA; exact Nat.mul_le_mul_right _ (by norm_num)
      rw [← hsz]
      omega)
  exact hrun

/-- **The machine computes the clearing of a tree with its gaps**, from no stack. -/
theorem bareTreeP_bare (t : RTree) (ws₀ : WordProgram) (k₀ : ℕ) :
    bareTreeP.run (t, ([], ws₀, k₀)) =
      (((t.bare none (ws₀, k₀)).1, t.bareGaps none (ws₀, k₀)), ([], (t.bare none (ws₀, k₀)).2)) := by
  rw [bareTreeP_run, bareAlg_tree]
  rfl

end SymPlGH.Paper.Section14Record
