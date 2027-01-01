module

public import SymPlGH.Paper.Section14RecordWiringNodesConsecutive
public import SymPlGH.Paper.Section14RecordMoveM2Word
public import SymPlGH.Paper.Section14RecordNorm
public import SymPlGH.Paper.Section14RecordMoveShadedFacesContent

/-!
# The nodes that the writing operations of the moves read (Lemma 14.39 (b))

`NodesFrom ws N lo hi P`: every concatenation and every dual of `ws` at a place from `lo` to `hi` reads, through its
children (`WUnfolds ws N`), a list with the property `P`.

* A string written for a list of nodes one concatenation per item, a dual first for each item read reversed
  (`pushAll`), reads the list, and each node it writes reads an interval of the list (`pushAll_nodes`).
* So does the string of the pieces of an interval (`writePieces`, `writePieces_nodes`).
* The merging of a crossing by `Y` with a crossing by `p₂` below it writes nodes whose duals read an interval of the
  near sides `Y^∨, p₂` (`mergeNodes_nodes`); the absorption of a crossing by `Y` into a readout leaf `z` writes nodes
  reading an interval of `Y^∨, z, Y` (`absorbNodes_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Every concatenation and every dual of `ws` from `lo` to `hi` reads, through its children, a list with `P`.** -/
def NodesFrom (ws : WordProgram) (N lo hi : ℕ) (P : List (ℕ × Bool) → Prop) : Prop :=
  ∀ q, lo ≤ q → q < hi → IsCatOrDual ws q → ∃ L, WUnfolds ws N q L ∧ P L

namespace NodesFrom

variable {ws ws' : WordProgram} {N lo hi : ℕ} {P P' : List (ℕ × Bool) → Prop}

theorem mono (h : NodesFrom ws N lo hi P) (hP : ∀ L, P L → P' L) : NodesFrom ws N lo hi P' := fun q h₁ h₂ h₃ => by
  obtain ⟨L, hL, hp⟩ := h q h₁ h₂ h₃; exact ⟨L, hL, hP L hp⟩

theorem of_prefix (h : NodesFrom ws N lo hi P) (hp : ws <+: ws') (hhi : hi ≤ ws.length) :
    NodesFrom ws' N lo hi P := fun q h₁ h₂ h₃ => by
  obtain ⟨L, hL, hP⟩ := h q h₁ h₂ (h₃.of_prefix hp (by omega)); exact ⟨L, hL.of_prefix hp, hP⟩

theorem of_le {N' : ℕ} (h : NodesFrom ws N lo hi P) (hN : N' ≤ N) : NodesFrom ws N' lo hi P := fun q h₁ h₂ h₃ => by
  obtain ⟨L, hL, hP⟩ := h q h₁ h₂ h₃; exact ⟨L, hL.of_le hN, hP⟩

theorem append {mid : ℕ} (h₁ : NodesFrom ws N lo mid P) (h₂ : NodesFrom ws N mid hi P) : NodesFrom ws N lo hi P :=
  fun q a b c => if hq : q < mid then h₁ q a hq c else h₂ q (by omega) b c

theorem empty (h : hi ≤ lo) : NodesFrom ws N lo hi P := fun q a b _ => absurd b (by omega)

end NodesFrom

theorem wGetD_append (ws m : WordProgram) (a : WordNode ℕ ℕ) : (ws ++ a :: m).getD ws.length .empty = a := by
  simp [List.getD_eq_getElem?_getD]

theorem wGetD_append_succ (ws m : WordProgram) (a b : WordNode ℕ ℕ) :
    (ws ++ a :: b :: m).getD (ws.length + 1) .empty = b := by
  simp [List.getD_eq_getElem?_getD]

theorem wlpDualPairs_single (p : ℕ) (b : Bool) : wlpDualPairs [(p, b)] = [(p, !b)] := by simp [wlpDualPairs]

theorem wlpDualPairs_invol (l : List (ℕ × Bool)) : wlpDualPairs (wlpDualPairs l) = l := by
  simp [wlpDualPairs, List.map_reverse, Function.comp_def]

theorem wlpDualPairs_isInfix {L l : List (ℕ × Bool)} (h : L <:+: l) : wlpDualPairs L <:+: wlpDualPairs l := by
  unfold wlpDualPairs; exact (List.IsInfix.reverse h).map _

/-- An interval of the dual of a list is the dual of an interval of the list. -/
theorem infix_wlpDualPairs {L l : List (ℕ × Bool)} (h : L <:+: wlpDualPairs l) : wlpDualPairs L <:+: l := by
  have := wlpDualPairs_isInfix h; rwa [wlpDualPairs_invol] at this

/-! ## A string written one concatenation per item -/

theorem pushAll_length_le_w (ws : WordProgram) : ∀ l : List (ℕ × Bool), ws.length ≤ (pushAll ws l).2.length
  | [] => le_rfl
  | x :: xs => by
    have ih := pushAll_length_le_w ws xs
    simp only [pushAll]
    cases (pushAll ws xs).1 <;> cases x.2 <;> simp [pushNodeS] <;> omega

theorem pushAll_prefix_w (ws : WordProgram) : ∀ l : List (ℕ × Bool), ws <+: (pushAll ws l).2
  | [] => List.prefix_refl _
  | x :: xs => by
    have ih := pushAll_prefix_w ws xs
    simp only [pushAll]
    refine ih.trans ?_
    cases (pushAll ws xs).1 <;> cases x.2 <;> simp [pushNodeS]

/-- **The string written for a list of nodes one concatenation per item reads the list**, and every node written
reads an interval of it. -/
theorem pushAll_nodes (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) : ∀ l : List (ℕ × Bool),
    (∀ P, (pushAll ws l).1 = some P → WReads (pushAll ws l).2 N P l) ∧
      NodesFrom (pushAll ws l).2 N ws.length (pushAll ws l).2.length (· <:+: l)
  | [] => ⟨by simp [pushAll], NodesFrom.empty (by simp [pushAll])⟩
  | (p, b) :: xs => by
    obtain ⟨hA, hR⟩ := pushAll_nodes ws hN xs
    have hle := pushAll_length_le_w ws xs
    have hR' : NodesFrom (pushAll ws xs).2 N ws.length (pushAll ws xs).2.length (· <:+: (p, b) :: xs) :=
      hR.mono fun L h => h.trans (List.suffix_cons _ _).isInfix
    simp only [pushAll]
    generalize hws : (pushAll ws xs).2 = ws₁ at hA hR' hle
    rcases hacc : (pushAll ws xs).1 with _ | P'
    · have hxs : xs = [] := pushAll_none_iff ws xs hacc
      subst hxs
      cases b
      · refine ⟨fun P hP => ?_, ?_⟩
        · simp only [pushNodeS, Option.some.injEq] at hP; subst hP; exact .atom p
        · simpa [pushNodeS] using hR'
      · refine ⟨fun P hP => ?_, ?_⟩
        · simp only [pushNodeS, Option.some.injEq] at hP; subst hP
          have := WReads.dual (ws := ws₁ ++ [.dual p]) (N := N) (q := ws₁.length) (by omega)
            (wGetD_append ws₁ [] _) (WReads.atom p)
          rwa [wlpDualPairs_single] at this
        · simp only [pushNodeS]
          refine NodesFrom.append (hR'.of_prefix (List.prefix_append _ _) le_rfl) fun q h₁ h₂ _ => ?_
          have hq : q = ws₁.length := by simp at h₂; omega
          subst hq
          refine ⟨[(p, true)], .inr ⟨p, [(p, false)], wGetD_append ws₁ [] _, .atom p, ?_⟩, List.infix_refl _⟩
          rw [wlpDualPairs_single]; rfl
    · have hP' := hA P' hacc
      cases b
      · refine ⟨fun P hP => ?_, ?_⟩
        · simp only [pushNodeS, Option.some.injEq] at hP; subst hP
          exact .cat (by omega) (wGetD_append ws₁ [] _) (.atom p) (hP'.of_prefix (List.prefix_append _ _))
        · simp only [pushNodeS]
          refine NodesFrom.append (hR'.of_prefix (List.prefix_append _ _) le_rfl) fun q h₁ h₂ _ => ?_
          have hq : q = ws₁.length := by simp at h₂; omega
          subst hq
          exact ⟨_, .inl ⟨p, P', _, _, wGetD_append ws₁ [] _, .atom p,
            hP'.of_prefix (List.prefix_append _ _), rfl⟩, List.infix_refl _⟩
      · have hpre : ws₁ <+: ws₁ ++ [.dual p, .cat ws₁.length P'] := List.prefix_append _ _
        have hd : WReads (ws₁ ++ [.dual p, .cat ws₁.length P']) N ws₁.length [(p, true)] := by
          have := WReads.dual (ws := ws₁ ++ [.dual p, .cat ws₁.length P']) (N := N) (q := ws₁.length) (by omega)
            (wGetD_append ws₁ _ _) (WReads.atom p)
          rwa [wlpDualPairs_single] at this
        refine ⟨fun P hP => ?_, ?_⟩
        · simp only [pushNodeS, Option.some.injEq] at hP; subst hP
          exact .cat (by omega) (wGetD_append_succ ws₁ [] _ _) hd (hP'.of_prefix hpre)
        · simp only [pushNodeS]
          refine NodesFrom.append (hR'.of_prefix hpre le_rfl) fun q h₁ h₂ _ => ?_
          have hq : q = ws₁.length ∨ q = ws₁.length + 1 := by simp at h₂; omega
          rcases hq with rfl | rfl
          · refine ⟨[(p, true)], .inr ⟨p, [(p, false)], wGetD_append ws₁ _ _, .atom p, ?_⟩,
              (List.prefix_cons_inj _ |>.mpr (List.nil_prefix)).isInfix⟩
            rw [wlpDualPairs_single]; rfl
          · exact ⟨_, .inl ⟨ws₁.length, P', _, _, wGetD_append_succ ws₁ [] _ _, (hd.of_prefix
              (List.prefix_refl _)), hP'.of_prefix hpre, rfl⟩, List.infix_refl _⟩

/-! ## The string of the pieces -/

theorem foldl_writePiece_nodes {N lo : ℕ} : ∀ (ps pre : List (ℕ × Bool)) (s : WordProgram × ℕ),
    N ≤ s.1.length → WReads s.1 N s.2 pre → NodesFrom s.1 N lo s.1.length (· <:+: pre) →
      WReads (ps.foldl writePiece s).1 N (ps.foldl writePiece s).2 (pre ++ ps) ∧
        NodesFrom (ps.foldl writePiece s).1 N lo (ps.foldl writePiece s).1.length (· <:+: pre ++ ps)
  | [], pre, s, _, hR, hN => by simpa using ⟨hR, hN⟩
  | (p, b) :: ps, pre, s, hle, hR, hN => by
    rw [List.foldl_cons]
    have key := foldl_writePiece_nodes (N := N) (lo := lo) ps (pre ++ [(p, b)]) (writePiece s (p, b))
    simp only [List.append_assoc, List.singleton_append] at key
    apply key
    · unfold writePiece; split_ifs <;> simp <;> omega
    · cases b
      · simp only [writePiece, Bool.false_eq_true, ↓reduceIte]
        exact .cat hle (wGetD_append s.1 [] _) (hR.of_prefix (List.prefix_append _ _)) (.atom p)
      · simp only [writePiece, ↓reduceIte]
        have hd := WReads.dual (ws := s.1 ++ [.dual p, .cat s.2 s.1.length]) (N := N) (q := s.1.length) hle
          (wGetD_append s.1 _ _) (WReads.atom p)
        rw [wlpDualPairs_single] at hd
        exact .cat (by omega) (wGetD_append_succ s.1 [] _ _) (hR.of_prefix (List.prefix_append _ _)) hd
    · have hN' := hN.mono fun L h => h.trans (List.prefix_append pre [(p, b)]).isInfix
      cases b
      · simp only [writePiece, Bool.false_eq_true, ↓reduceIte]
        refine NodesFrom.append (hN'.of_prefix (List.prefix_append _ _) le_rfl) fun q h₁ h₂ _ => ?_
        have hq : q = s.1.length := by simp at h₂; omega
        subst hq
        exact ⟨_, .inl ⟨s.2, p, _, _, wGetD_append s.1 [] _, hR.of_prefix (List.prefix_append _ _),
          .atom p, rfl⟩, List.infix_refl _⟩
      · simp only [writePiece, ↓reduceIte]
        have hpre : s.1 <+: s.1 ++ [.dual p, .cat s.2 s.1.length] := List.prefix_append _ _
        have hd := WReads.dual (ws := s.1 ++ [.dual p, .cat s.2 s.1.length]) (N := N) (q := s.1.length) hle
          (wGetD_append s.1 _ _) (WReads.atom p)
        rw [wlpDualPairs_single] at hd
        refine NodesFrom.append (hN'.of_prefix hpre le_rfl) fun q h₁ h₂ _ => ?_
        have hq : q = s.1.length ∨ q = s.1.length + 1 := by simp at h₂; omega
        rcases hq with rfl | rfl
        · refine ⟨[(p, true)], .inr ⟨p, [(p, false)], wGetD_append s.1 _ _, .atom p, ?_⟩,
            (List.suffix_append _ _).isInfix⟩
          rw [wlpDualPairs_single]; rfl
        · exact ⟨_, .inl ⟨s.2, s.1.length, _, _, wGetD_append_succ s.1 [] _ _,
            hR.of_prefix hpre, hd, rfl⟩, List.infix_refl _⟩

/-- **The string of the pieces reads the pieces**, and every node written for it reads an interval of them. -/
theorem writePieces_nodes (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) {ps : List (ℕ × Bool)} (hps : ps ≠ []) :
    WReads (writePieces ws ps).1 N (writePieces ws ps).2 ps ∧
      NodesFrom (writePieces ws ps).1 N ws.length (writePieces ws ps).1.length (· <:+: ps) := by
  obtain ⟨⟨p, b⟩, ps, rfl⟩ := List.exists_cons_of_ne_nil hps
  have h := foldl_writePiece_nodes (N := N) (lo := ws.length) ps [(p, b)] (firstPiece ws (p, b))
  simp only [List.singleton_append] at h
  apply h
  · unfold firstPiece; split_ifs <;> simp <;> omega
  · cases b
    · exact .atom p
    · simp only [firstPiece, ↓reduceIte]
      have hd := WReads.dual (ws := ws ++ [.dual p]) (N := N) (q := ws.length) hN (wGetD_append ws [] _)
        (WReads.atom p)
      rwa [wlpDualPairs_single] at hd
  · cases b
    · exact NodesFrom.empty le_rfl
    · simp only [firstPiece, ↓reduceIte]
      intro q h₁ h₂ _
      have hq : q = ws.length := by simp at h₂; omega
      subst hq
      refine ⟨[(p, true)], .inr ⟨p, [(p, false)], wGetD_append ws [] _, .atom p, ?_⟩, List.infix_refl _⟩
      rw [wlpDualPairs_single]; rfl

theorem m2Write_nodes (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) (ps : List (ℕ × Bool)) :
    NodesFrom (m2Write ws ps).1 N ws.length (m2Write ws ps).1.length (· <:+: ps) := by
  unfold m2Write
  split_ifs with h
  · exact NodesFrom.empty le_rfl
  · exact (writePieces_nodes ws hN h).2

/-! ## Merging and absorbing -/

/-- **The nodes of a merging of the crossing by `Y` above the crossing by `p₂`**: each reads, as its dual, an interval
of the near sides `Y^∨, p₂` (the second read as its passage says). -/
theorem mergeNodes_nodes (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) (Y p₂ : ℕ) (inv₂ : Bool) :
    NodesFrom (mergeNodes ws Y false p₂ inv₂).2.2 N ws.length (mergeNodes ws Y false p₂ inv₂).2.2.length
      (fun L => wlpDualPairs L <:+: [(Y, true), (p₂, !inv₂)]) := by
  cases inv₂
  · simp only [mergeNodes, ↓reduceIte]
    intro q h₁ h₂ _
    have hq : q = ws.length := by simp at h₂; omega
    subst hq
    refine ⟨[(p₂, false), (Y, false)], .inl ⟨p₂, Y, _, _, by simp [mergeNode, List.getD_eq_getElem?_getD],
      .atom p₂, .atom Y, rfl⟩, ?_⟩
    simp [wlpDualPairs]
  · simp only [mergeNodes, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    intro q h₁ h₂ _
    have hq : q = ws.length ∨ q = ws.length + 1 := by simp at h₂; omega
    have hd := WReads.dual (ws := ws ++ [.dual p₂, .cat ws.length Y]) (N := N) (q := ws.length) hN
      (wGetD_append ws _ _) (WReads.atom p₂)
    rw [wlpDualPairs_single] at hd
    rcases hq with rfl | rfl
    · refine ⟨[(p₂, true)], .inr ⟨p₂, [(p₂, false)], wGetD_append ws _ _, .atom p₂, ?_⟩, ?_⟩
      · rw [wlpDualPairs_single]; rfl
      · show wlpDualPairs [(p₂, true)] <:+: _
        rw [wlpDualPairs_single]; exact (List.suffix_cons _ _).isInfix
    · refine ⟨[(p₂, true), (Y, false)], .inl ⟨ws.length, Y, _, _, wGetD_append_succ ws [] _ _, hd,
        .atom Y, rfl⟩, ?_⟩
      simp [wlpDualPairs]

/-- **The nodes of an absorption of the crossing by `Y` into the readout leaf `z`**: each reads an interval of
`Y^∨, z, Y`. -/
theorem absorbNodes_nodes (ws : WordProgram) {N : ℕ} (hN : N ≤ ws.length) (Y z : ℕ) :
    NodesFrom (ws ++ absorbNodes ws Y z false) N ws.length (ws ++ absorbNodes ws Y z false).length
      (· <:+: [(Y, true), (z, false), (Y, false)]) := by
  simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte]
  intro q h₁ h₂ _
  have hq : q = ws.length ∨ q = ws.length + 1 ∨ q = ws.length + 2 := by simp at h₂; omega
  have hd := WReads.dual (ws := ws ++ [.dual Y, .cat ws.length z, .cat (ws.length + 1) Y]) (N := N) (q := ws.length)
    hN (wGetD_append ws _ _) (WReads.atom Y)
  rw [wlpDualPairs_single] at hd
  have hc := WReads.cat (ws := ws ++ [.dual Y, .cat ws.length z, .cat (ws.length + 1) Y]) (N := N)
    (q := ws.length + 1) (by omega) (wGetD_append_succ ws _ _ _) hd (WReads.atom z)
  rcases hq with rfl | rfl | rfl
  · refine ⟨[(Y, true)], .inr ⟨Y, [(Y, false)], wGetD_append ws _ _, .atom Y, ?_⟩, ?_⟩
    · rw [wlpDualPairs_single]; rfl
    · exact (List.prefix_cons_inj _ |>.mpr List.nil_prefix).isInfix
  · refine ⟨_, .inl ⟨ws.length, z, _, _, wGetD_append_succ ws _ _ _, hd, .atom z, rfl⟩, ?_⟩
    exact ⟨[], [(Y, false)], by simp⟩
  · refine ⟨_, .inl ⟨ws.length + 1, Y, _, _, by simp [List.getD_eq_getElem?_getD],
      hc, .atom Y, rfl⟩, ?_⟩
    simp

end SymPlGH.Paper.Section14Record
