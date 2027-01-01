module

public import SymPlGH.Paper.Section14RecordWiringNodesWrites
public import SymPlGH.Paper.Section14RecordMoveShadedCupsHyps

/-!
# The string of a list of items is written for its items (Lemma 14.39 (b))

The nodes that `pushAll` writes for the string of a list of items read, through their children, an interval of the
items, each item read as it is read on its own (`pushAll_writes`): a concatenation reads the items from it to the
end of the list, a dual reads its one item. So when the items are consecutive in a round, every node written for the
string is written for consecutive items (`Record.ItemsConsecutive.infix`).

The reading of each item may itself go through nodes written before (`pushAll_nodesRd`): the string of the strings
of trees reads the contours of the trees one after the other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Consecutive items -/

/-- **An interval of consecutive items is consecutive.** -/
theorem Record.ItemsConsecutive.infix {s : Record} {L L' : List (ℕ × Bool)} (h : s.ItemsConsecutive L)
    (h' : L' <:+: L) : s.ItemsConsecutive L' := by
  obtain ⟨f, hf, h | h⟩ := h
  · exact ⟨f, hf, .inl (h'.trans h)⟩
  · exact ⟨f, hf, .inr ((wlpDualPairs_isInfix h').trans h)⟩

/-- **The dual of consecutive items is consecutive.** -/
theorem Record.ItemsConsecutive.dual {s : Record} {L : List (ℕ × Bool)} (h : s.ItemsConsecutive L) :
    s.ItemsConsecutive (wlpDualPairs L) := by
  obtain ⟨f, hf, h | h⟩ := h
  · exact ⟨f, hf, .inr (by rw [wlpDualPairs_invol]; exact h)⟩
  · exact ⟨f, hf, .inl h⟩

/-- **One item of consecutive items, read either way, is consecutive.** -/
theorem Record.ItemsConsecutive.single {s : Record} {L : List (ℕ × Bool)} (h : s.ItemsConsecutive L)
    {x : ℕ × Bool} (hx : x ∈ L) (c : Bool) : s.ItemsConsecutive [(x.1, c)] := by
  have hi : [x] <:+: L := (List.singleton_infix_iff _ _).2 hx
  have h₁ := h.infix hi
  by_cases hc : c = x.2
  · subst hc; exact h₁
  · have e : [(x.1, c)] = wlpDualPairs [x] := by
      obtain ⟨p, b⟩ := x
      cases c <;> cases b <;> simp_all [wlpDualPairs]
    rw [e]; exact h₁.dual

/-- **An interval of the items of a face, read by a record**, is consecutive. -/
theorem Record.ItemsConsecutive.of_face {s : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ s.faces)
    {its : List RItem} (h : its <:+: Record.faceReading f) : s.ItemsConsecutive (its.map s.wlpItemPair) :=
  ⟨f, hf, .inl (h.map _)⟩

/-! ## The nodes of a string -/

/-- **The readings of the items of a string**, one after the other: the reading of each item, read dual when the
item is read against its node. -/
def pushRdL : List (ℕ × Bool) → List (List (ℕ × Bool)) → List (ℕ × Bool)
  | x :: xs, R :: Rs => (if x.2 then wlpDualPairs R else R) ++ pushRdL xs Rs
  | _, _ => []

theorem pushNodeS_isPrefix (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ws <+: (pushNodeS ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv <;> simp [pushNodeS]

theorem pushAll_nil_fst (ws : WordProgram) {l : List (ℕ × Bool)} (h : (pushAll ws l).1 = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs => simp [pushAll] at h

theorem getD_prefix_at {ws F : WordProgram} {a : WordNode ℕ ℕ} {rest : WordProgram} (h : ws ++ a :: rest <+: F) :
    F.getD ws.length .empty = a := by
  obtain ⟨m, rfl⟩ := h
  simp

/-- **The nodes of the string of a list of items read the items** (Lemma 14.39 (b)): given a reading of each item
by its node, the node of the string reads the readings of the items one after the other (each against its node read
dual), and every node written for the string reads, through its children, an interval of these readings. -/
theorem pushAll_nodesL {F : WordProgram} {N : ℕ} (ws : WordProgram) (hN : N ≤ ws.length) :
    ∀ {l : List (ℕ × Bool)} {Rs : List (List (ℕ × Bool))}, List.Forall₂ (fun x R => WReads F N x.1 R) l Rs →
      (pushAll ws l).2 <+: F →
      (∀ P, (pushAll ws l).1 = some P → WReads F N P (pushRdL l Rs)) ∧
      NodesFrom F N ws.length (pushAll ws l).2.length (fun L => L <:+: pushRdL l Rs)
  | [], [], .nil, _ => ⟨by simp [pushAll], NodesFrom.empty (by simp [pushAll])⟩
  | x :: xs, R :: Rs, .cons hx hrd, hF => by
    have hF₁ : (pushAll ws xs).2 <+: F := (pushNodeS_isPrefix _ _ _ _).trans hF
    obtain ⟨ihR, ihW⟩ := pushAll_nodesL ws hN hrd hF₁
    have hle : N ≤ (pushAll ws xs).2.length := le_trans hN (pushAll_prefix_w ws xs).length_le
    set Rx := if x.2 then wlpDualPairs R else R with hRx
    have hfm : pushRdL (x :: xs) (R :: Rs) = Rx ++ pushRdL xs Rs := rfl
    have hW₁ : NodesFrom F N ws.length (pushAll ws xs).2.length (fun L => L <:+: pushRdL (x :: xs) (R :: Rs)) :=
      ihW.mono fun L hL => hL.trans (by rw [hfm]; exact (List.suffix_append _ _).isInfix)
    rcases hA : (pushAll ws xs).1 with _ | P
    · have hxs := pushAll_nil_fst ws hA
      subst hxs
      cases hrd
      have hfm' : pushRdL [x] [R] = Rx := by rw [hfm]; simp [pushRdL]
      rcases hb : x.2
      · have e : pushAll ws [x] = (some x.1, (pushAll ws []).2) := by
          simp only [pushAll, hb, pushNodeS]
        rw [e]
        refine ⟨fun P hP => ?_, hW₁⟩
        simp only [Option.some.injEq] at hP; subst hP
        rw [hfm', hRx, hb]; simpa using hx
      · have e : pushAll ws [x] = (some (pushAll ws []).2.length, (pushAll ws []).2 ++ [.dual x.1]) := by
          simp only [pushAll, hb, pushNodeS]
        rw [e] at hF ⊢
        have hq : F.getD (pushAll ws []).2.length .empty = .dual x.1 := getD_prefix_at (rest := []) hF
        have hR : WReads F N (pushAll ws []).2.length Rx := by
          rw [hRx, hb]; simpa using WReads.dual hle hq hx
        refine ⟨fun P hP => ?_, hW₁.append fun q hq₁ hq₂ _ => ?_⟩
        · simp only [Option.some.injEq] at hP; subst hP; rw [hfm']; exact hR
        · have : q = (pushAll ws []).2.length := by simp at hq₂ hq₁ ⊢; omega
          subst this
          exact ⟨_, .inr ⟨x.1, R, hq, hx, rfl⟩, by rw [hfm', hRx, hb]; simp⟩
    · rcases hb : x.2
      · have e : pushAll ws (x :: xs) =
            (some (pushAll ws xs).2.length, (pushAll ws xs).2 ++ [.cat x.1 P]) := by
          simp only [pushAll, hA, hb, pushNodeS]
        rw [e] at hF ⊢
        have hq : F.getD (pushAll ws xs).2.length .empty = .cat x.1 P := getD_prefix_at (rest := []) hF
        have hRx' : Rx = R := by rw [hRx, hb]; simp
        refine ⟨fun P' hP => ?_, hW₁.append fun q hq₁ hq₂ _ => ?_⟩
        · simp only [Option.some.injEq] at hP; subst hP; rw [hfm, hRx']
          exact WReads.cat hle hq hx (ihR P hA)
        · have : q = (pushAll ws xs).2.length := by simp at hq₂; omega
          subst this
          exact ⟨_, .inl ⟨x.1, P, R, _, hq, hx, ihR P hA, rfl⟩, by rw [hfm, hRx']⟩
      · have e : pushAll ws (x :: xs) = (some ((pushAll ws xs).2.length + 1),
            (pushAll ws xs).2 ++ [.dual x.1, .cat (pushAll ws xs).2.length P]) := by
          simp only [pushAll, hA, hb, pushNodeS]
        rw [e] at hF ⊢
        have hq₀ : F.getD (pushAll ws xs).2.length .empty = .dual x.1 := getD_prefix_at hF
        have hq₁ : F.getD ((pushAll ws xs).2 ++ [WordNode.dual x.1]).length .empty =
            .cat (pushAll ws xs).2.length P :=
          getD_prefix_at (rest := []) (by simpa using hF)
        have hq₁' : F.getD ((pushAll ws xs).2.length + 1) .empty = .cat (pushAll ws xs).2.length P := by
          simpa using hq₁
        have hRx' : Rx = wlpDualPairs R := by rw [hRx, hb]; simp
        have hD : WReads F N (pushAll ws xs).2.length Rx := by rw [hRx']; exact WReads.dual hle hq₀ hx
        have hR : WReads F N ((pushAll ws xs).2.length + 1) (Rx ++ pushRdL xs Rs) :=
          WReads.cat (by omega) hq₁' hD (ihR P hA)
        refine ⟨fun P' hP => ?_, hW₁.append fun q hq₁ hq₂ _ => ?_⟩
        · simp only [Option.some.injEq] at hP; subst hP; rw [hfm]; exact hR
        · simp at hq₂
          rcases (show q = (pushAll ws xs).2.length ∨ q = (pushAll ws xs).2.length + 1 by omega) with rfl | rfl
          · exact ⟨_, .inr ⟨x.1, R, hq₀, hx, rfl⟩, by
              rw [hfm, ← hRx']; exact (List.prefix_append _ _).isInfix⟩
          · exact ⟨_, .inl ⟨(pushAll ws xs).2.length, P, Rx, _, hq₁', hD, ihR P hA, rfl⟩, by rw [hfm]⟩

/-! ## The strings of the trees of the left side -/

/-- **The strings of the trees of the left side read their contours** (Lemma 14.39 (b)): the node of the string of
each tree of the left side reads its contour (none for an empty contour), and every node written for them reads an
interval of the contour of one tree. -/
theorem leftNodes_nodes {F : WordProgram} {N : ℕ} : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    N ≤ ws.length → (leftNodes ws fs).2 <+: F →
    List.Forall₂ (fun o R => (o = none → R = []) ∧ ∀ P, o = some P → WReads F N P R) (leftNodes ws fs).1
        ((fs.filter fun f => !f.1).map fun f => f.2.contour) ∧
      NodesFrom F N ws.length (leftNodes ws fs).2.length (fun L => ∃ f ∈ fs, f.1 = false ∧ L <:+: f.2.contour)
  | ws, [], _, _ => ⟨by simp [leftNodes], NodesFrom.empty (by simp [leftNodes])⟩
  | ws, f :: fs, hN, hF => by
    by_cases h : f.1
    · have e : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, h]
      rw [e] at hF ⊢
      obtain ⟨h₁, h₂⟩ := leftNodes_nodes ws fs hN hF
      refine ⟨by simpa [List.filter_cons, h] using h₁, h₂.mono fun L ⟨g, hg, hg'⟩ => ⟨g, List.mem_cons_of_mem _ hg, hg'⟩⟩
    · have hf : f.1 = false := by simpa using h
      set ws₁ := (stringNode ws f.2.contour).2 with hws₁
      have e : leftNodes ws (f :: fs) = ((stringNode ws f.2.contour).1 :: (leftNodes ws₁ fs).1,
          (leftNodes ws₁ fs).2) := by simp [leftNodes, h, hws₁]
      rw [e] at hF ⊢
      have hp₁ : ws₁ <+: F := by
        obtain ⟨m, hm⟩ := leftNodes_prefix ws₁ fs
        exact List.IsPrefix.trans (⟨m, hm.symm⟩ : ws₁ <+: (leftNodes ws₁ fs).2) hF
      have hN₁ : N ≤ ws₁.length := le_trans hN (pushAll_prefix_w ws _).length_le
      obtain ⟨h₁, h₂⟩ := leftNodes_nodes ws₁ fs hN₁ hF
      obtain ⟨hR, hW⟩ := pushAll_nodes ws hN f.2.contour
      refine ⟨?_, ?_⟩
      · simp only [List.filter_cons, hf, Bool.not_false, ↓reduceIte, List.map_cons]
        refine List.Forall₂.cons ⟨fun hn => pushAll_nil_fst ws hn, fun P hP => (hR P hP).of_prefix hp₁⟩ h₁
      · refine (hW.of_prefix hp₁ le_rfl).mono (fun L hL => ⟨f, List.mem_cons_self, hf, hL⟩) |>.append ?_
        exact h₂.mono fun L ⟨g, hg, hg'⟩ => ⟨g, List.mem_cons_of_mem _ hg, hg'⟩

/-- **The nodes of a list of strings, read through them**: the present nodes, each read forwards as its string. -/
theorem forall₂_filterMap_reads {F : WordProgram} {N : ℕ} :
    ∀ {os : List (Option ℕ)} {Rs : List (List (ℕ × Bool))},
      List.Forall₂ (fun o R => (o = none → R = []) ∧ ∀ P, o = some P → WReads F N P R) os Rs →
      ∃ Rs', List.Forall₂ (fun x R => WReads F N x.1 R) ((os.filterMap id).map fun p => (p, false)) Rs' ∧
        pushRdL ((os.filterMap id).map fun p => (p, false)) Rs' = Rs.flatten
  | [], [], .nil => ⟨[], .nil, rfl⟩
  | o :: os, R :: Rs, .cons ⟨h₁, h₂⟩ h => by
    obtain ⟨Rs', hF, he⟩ := forall₂_filterMap_reads h
    cases o with
    | none =>
      have e : ((none :: os).filterMap id).map (fun p => (p, false)) = (os.filterMap id).map fun p => (p, false) :=
        rfl
      rw [e]
      refine ⟨Rs', hF, ?_⟩
      rw [he, h₁ rfl]; simp
    | some P =>
      have e : ((some P :: os).filterMap id).map (fun p => (p, false)) =
          (P, false) :: (os.filterMap id).map fun p => (p, false) := rfl
      rw [e]
      refine ⟨R :: Rs', List.Forall₂.cons (h₂ P rfl) hF, ?_⟩
      show (if false = true then wlpDualPairs R else R) ++ _ = _
      rw [he]; simp

end SymPlGH.Paper.Section14Record
