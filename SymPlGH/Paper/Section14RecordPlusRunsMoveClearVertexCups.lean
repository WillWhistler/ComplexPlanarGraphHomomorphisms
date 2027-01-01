module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexFwd

/-!
# The halves of the cups stand at the gaps (Theorem 14.10, Lemma 14.23, Lemma 14.39)

Below a stack, the contour of the cleared tree with the atoms of its tokens (`RTree.ptoks`) begins with an item that
spells the atoms `L` first and ends with an item that spells the atoms `R` last (`RTree.ptoks_ends`). The second half
of a cup in the atoms of an item starts them and is either the start of `L`, at the first item, or follows a gap and an
item that spells the first half of the same cup last; the first half likewise (`RTree.ptoks_cupAdj`). So in the
contour of the cleared tree of a vertex every half of a cup is at a gap (`hubTok_cupB`, `hubTok_cupA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The atoms before the own atoms of the first item: at most a second half of a cup, at the start. -/
def LGood (L : List PAtom) : Prop :=
  (∀ P S, PAtom.cupA P S ∉ L) ∧ ∀ P S, PAtom.cupB P S ∈ L → ∃ L', L = .cupB P S :: L' ∧ ∀ P' S', PAtom.cupB P' S' ∉ L'

/-- The atoms after the own atoms of the last item: at most a first half of a cup, at the end. -/
def RGood (R : List PAtom) : Prop :=
  (∀ P S, PAtom.cupB P S ∉ R) ∧ ∀ P S, PAtom.cupA P S ∈ R → ∃ R', R = R' ++ [.cupA P S] ∧ ∀ P' S', PAtom.cupA P' S' ∉ R'

/-- **The second halves of the cups in the atoms of the items of a contour stand at its gaps**, or start `L`. -/
def CupBAdj (T : List (CTok × List PAtom)) (L : List PAtom) : Prop :=
  ∀ it Ch P S, (CTok.item it, Ch) ∈ T → PAtom.cupB P S ∈ Ch →
    (∃ B, Ch = .cupB P S :: B ∧ ∀ P' S', PAtom.cupB P' S' ∉ B) ∧
    ((∃ L', L = .cupB P S :: L' ∧ ∃ T', T = (CTok.item it, Ch) :: T') ∨
     ∃ pre post itA A, T = pre ++ (CTok.item itA, A ++ [.cupA P S]) ::
        (CTok.gap (some P), [.gapM (some P)]) :: (CTok.item it, Ch) :: post)

/-- **The first halves of the cups in the atoms of the items of a contour stand at its gaps**, or end `R`. -/
def CupAAdj (T : List (CTok × List PAtom)) (R : List PAtom) : Prop :=
  ∀ it Ch P S, (CTok.item it, Ch) ∈ T → PAtom.cupA P S ∈ Ch →
    (∃ A, Ch = A ++ [.cupA P S] ∧ ∀ P' S', PAtom.cupA P' S' ∉ A) ∧
    ((∃ R', R = R' ++ [.cupA P S] ∧ ∃ T', T = T' ++ [(CTok.item it, Ch)]) ∨
     ∃ pre post itB B, T = pre ++ (CTok.item it, Ch) ::
        (CTok.gap (some P), [.gapM (some P)]) :: (CTok.item itB, .cupB P S :: B) :: post)

/-- The contour below a stack begins with an item spelling `L` first and ends with an item spelling `R` last. -/
def PEnds (T : List (CTok × List PAtom)) (L R : List PAtom) : Prop :=
  (∃ it X T', T = (CTok.item it, L ++ X) :: T') ∧ ∃ it Y T', T = T' ++ [(CTok.item it, Y ++ R)]

mutual
theorem RTree.ptoks_ends : ∀ (S : List CAtom) (L R : List PAtom) (P : ℕ) (t : RTree) (s : BState),
    PEnds (t.ptoks S L R (some P) s) L R
  | _, L, R, P, .equality .nil, s =>
    ⟨⟨⟨s.2, some false, P⟩, [], [(CTok.item ⟨s.2, some true, P⟩, R)], by simp [RTree.ptoks]⟩,
      ⟨⟨s.2, some true, P⟩, [], [(CTok.item ⟨s.2, some false, P⟩, L)], by simp [RTree.ptoks]⟩⟩
  | S, L, R, P, .equality (.cons t rest), s => by
    rw [RTree.ptoks]; exact RForest.ptoks_ends S L R P (.cons t rest) s (fun h => by cases h)
  | S, L, R, P, .crossing key p inv c, s => by
    rw [RTree.ptoks]
    obtain ⟨⟨it, X, T', h₁⟩, ⟨it', Y, T'', h₂⟩⟩ := RTree.ptoks_ends _ _ _ _ c _
    exact ⟨⟨it, _ :: X, T', by rw [h₁, List.append_assoc]; rfl⟩, ⟨it', Y ++ [_], T'', by rw [h₂, List.append_assoc]⟩⟩
  | _, L, R, P, .readout key k z d, s =>
    ⟨⟨⟨s.2, none, s.1.length + 2⟩, [PAtom.old ⟨key, none, z⟩ false] ++ R, [], by simp [RTree.ptoks]⟩,
      ⟨⟨s.2, none, s.1.length + 2⟩, L ++ [PAtom.old ⟨key, none, z⟩ false], [], by simp [RTree.ptoks]⟩⟩
  | _, L, R, P, .corner c, s =>
    ⟨⟨⟨s.2, some false, P⟩, [], [(CTok.corner c, [.corner c]), (CTok.item ⟨s.2, some true, P⟩, R)], by simp [RTree.ptoks]⟩,
      ⟨⟨s.2, some true, P⟩, [], [(CTok.item ⟨s.2, some false, P⟩, L), (CTok.corner c, [.corner c])],
        by simp [RTree.ptoks]⟩⟩

theorem RForest.ptoks_ends : ∀ (S : List CAtom) (L R : List PAtom) (P : ℕ) (cs : RForest) (s : BState),
    cs ≠ .nil → PEnds (cs.ptoks S L R (some P) s) L R
  | _, _, _, _, .nil, _, h => absurd rfl h
  | S, L, R, P, .cons t .nil, s, _ => by rw [RForest.ptoks]; exact RTree.ptoks_ends S L R P t s
  | S, L, R, P, .cons t (.cons t' rest), s, _ => by
    rw [RForest.ptoks]
    obtain ⟨⟨it, X, T', h₁⟩, -⟩ := RTree.ptoks_ends S L (cupHalfA S (some P)) P t s
    obtain ⟨-, ⟨it', Y, T'', h₂⟩⟩ := RForest.ptoks_ends S (cupHalfB S (some P)) R P (.cons t' rest)
      (RTree.bare (some P) t s).2 (fun h => by cases h)
    exact ⟨⟨it, X, T' ++ (CTok.gap (some P), [PAtom.gapM (some P)]) ::
        RForest.ptoks S (cupHalfB S (some P)) R (some P) (.cons t' rest) (RTree.bare (some P) t s).2,
        by rw [h₁]; simp⟩,
      ⟨it', Y, RTree.ptoks S L (cupHalfA S (some P)) (some P) t s ++ (CTok.gap (some P), [PAtom.gapM (some P)]) :: T'',
        by rw [h₂]; simp⟩⟩
end

theorem LGood.cross {L : List PAtom} (h : LGood L) (a : PAtom) (ha : ∀ P S, a ≠ .cupA P S ∧ a ≠ .cupB P S) :
    LGood (L ++ [a]) := by
  refine ⟨fun P S hm => ?_, fun P S hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact h.1 P S hm
    · simp only [List.mem_singleton] at hm; exact (ha P S).1 hm.symm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨L', rfl, hL'⟩ := h.2 P S hm
      refine ⟨L' ++ [a], rfl, fun P' S' hm' => ?_⟩
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact hL' P' S' hm'
      · simp only [List.mem_singleton] at hm'; exact (ha P' S').2 hm'.symm
    · simp only [List.mem_singleton] at hm; exact absurd hm.symm (ha P S).2

theorem RGood.cross {R : List PAtom} (h : RGood R) (a : PAtom) (ha : ∀ P S, a ≠ .cupA P S ∧ a ≠ .cupB P S) :
    RGood ([a] ++ R) := by
  refine ⟨fun P S hm => ?_, fun P S hm => ?_⟩
  · rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_singleton] at hm; exact (ha P S).2 hm.symm
    · exact h.1 P S hm
  · rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_singleton] at hm; exact absurd hm.symm (ha P S).1
    · obtain ⟨R', rfl, hR'⟩ := h.2 P S hm
      refine ⟨a :: R', rfl, fun P' S' hm' => ?_⟩
      rcases List.mem_cons.mp hm' with hm' | hm'
      · exact (ha P' S').1 hm'.symm
      · exact hR' P' S' hm'

theorem cons_eq_append_single {α : Type} {a b : α} {L L' : List α} (h : L ++ [a] = b :: L') (hab : a ≠ b) :
    ∃ L'', L = b :: L'' ∧ L' = L'' ++ [a] := by
  cases L with
  | nil => simp at h; exact absurd h.1 hab
  | cons c L => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨L, by rw [h.1], h.2.symm⟩

theorem append_single_eq_cons {α : Type} {a b : α} {R R' : List α} (h : [a] ++ R = R' ++ [b]) (hab : a ≠ b) :
    ∃ R'', R = R'' ++ [b] ∧ R' = a :: R'' := by
  cases R' with
  | nil => simp at h; exact absurd h.1 hab
  | cons c R' => simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h; exact ⟨R', h.2, by rw [h.1]⟩

mutual
/-- **The halves of the cups stand at the gaps** (see the head of the file). -/
theorem RTree.ptoks_cupAdj : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (t : RTree) (s : BState),
    (acc = none → L = [] ∧ R = []) → LGood L → RGood R →
    CupBAdj (t.ptoks S L R acc s) L ∧ CupAAdj (t.ptoks S L R acc s) R
  | _, _, _, none, .equality .nil, _, _, _, _ => by
    refine ⟨?_, ?_⟩ <;> intro _ _ _ _ h <;> simp [RTree.ptoks] at h
  | _, L, R, some Q, .equality .nil, s, _, hL, hR => by
    refine ⟨fun it Ch P S' htk hc => ?_, fun it Ch P S' htk hc => ?_⟩
    · simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq] at htk
      rcases htk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨L', rfl, hL'⟩ := hL.2 P S' hc
        exact ⟨⟨L', rfl, hL'⟩, .inl ⟨L', rfl, _, rfl⟩⟩
      · exact absurd hc (hR.1 P S')
    · simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq] at htk
      rcases htk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hc (hL.1 P S')
      · obtain ⟨R', rfl, hR'⟩ := hR.2 P S' hc
        exact ⟨⟨R', rfl, hR'⟩, .inl ⟨R', rfl, [(CTok.item ⟨s.2, some false, Q⟩, L)], by simp [RTree.ptoks]⟩⟩
  | S, L, R, acc, .equality (.cons t rest), s, h, hL, hR => by
    rw [RTree.ptoks]; exact RForest.ptoks_cupAdj S L R acc (.cons t rest) s (fun h => by cases h) h hL hR
  | S, L, R, acc, .crossing key p inv c, s, _, hL, hR => by
    rw [RTree.ptoks]
    have hn : ∀ (sd : Bool) P S', PAtom.old ⟨key, some sd, p⟩ inv ≠ .cupA P S' ∧
        PAtom.old ⟨key, some sd, p⟩ inv ≠ .cupB P S' := fun _ _ _ => ⟨by simp, by simp⟩
    obtain ⟨hB, hA⟩ := RTree.ptoks_cupAdj (S ++ [.old ⟨key, some false, p⟩ inv]) (L ++ [.old ⟨key, some false, p⟩ inv])
      ([.old ⟨key, some true, p⟩ inv] ++ R) (some (pushNode s.1 acc p inv).1) c ((pushNode s.1 acc p inv).2, s.2)
      (fun h => by cases h) (hL.cross _ (hn false)) (hR.cross _ (hn true))
    refine ⟨fun it Ch P S' htk hc => ?_, fun it Ch P S' htk hc => ?_⟩
    · obtain ⟨h₁, h₂ | h₂⟩ := hB it Ch P S' htk hc
      · obtain ⟨L', hL', T', hT'⟩ := h₂
        obtain ⟨L'', rfl, -⟩ := cons_eq_append_single hL' (by simp)
        exact ⟨h₁, .inl ⟨L'', rfl, T', hT'⟩⟩
      · exact ⟨h₁, .inr h₂⟩
    · obtain ⟨h₁, h₂ | h₂⟩ := hA it Ch P S' htk hc
      · obtain ⟨R', hR', T', hT'⟩ := h₂
        obtain ⟨R'', rfl, -⟩ := append_single_eq_cons hR' (by simp)
        exact ⟨h₁, .inl ⟨R'', rfl, T', hT'⟩⟩
      · exact ⟨h₁, .inr h₂⟩
  | _, _, _, none, .readout key k z d, _, h, _, _ => by
    obtain ⟨rfl, rfl⟩ := h rfl
    refine ⟨?_, ?_⟩ <;> intro it Ch P S' htk hc <;>
      simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq] at htk <;> obtain ⟨-, rfl⟩ := htk <;> simp at hc
  | _, L, R, some Q, .readout key k z d, s, _, hL, hR => by
    refine ⟨fun it Ch P S' htk hc => ?_, fun it Ch P S' htk hc => ?_⟩
    · simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at htk
      obtain ⟨rfl, rfl⟩ := htk
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨L', rfl, hL'⟩ := hL.2 P S' hc
        refine ⟨⟨L' ++ [PAtom.old ⟨key, none, z⟩ false] ++ R, by simp, fun P' S'' hm => ?_⟩,
          .inl ⟨L', rfl, [], by simp [RTree.ptoks]⟩⟩
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | hm) | hm
        · exact hL' P' S'' hm
        · cases hm
        · exact hR.1 P' S'' hm
      · cases hc
      · exact absurd hc (hR.1 P S')
    · simp only [RTree.ptoks, List.mem_singleton, Prod.mk.injEq, CTok.item.injEq] at htk
      obtain ⟨rfl, rfl⟩ := htk
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | hc) | hc
      · exact absurd hc (hL.1 P S')
      · cases hc
      · obtain ⟨R', rfl, hR'⟩ := hR.2 P S' hc
        refine ⟨⟨L ++ [PAtom.old ⟨key, none, z⟩ false] ++ R', by simp, fun P' S'' hm => ?_⟩,
          .inl ⟨R', rfl, [], by simp [RTree.ptoks]⟩⟩
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | hm) | hm
        · exact hL.1 P' S'' hm
        · cases hm
        · exact hR' P' S'' hm
  | _, _, _, none, .corner c, _, _, _, _ => by
    refine ⟨?_, ?_⟩ <;> intro _ _ _ _ h <;> simp [RTree.ptoks] at h
  | _, L, R, some Q, .corner c, s, _, hL, hR => by
    refine ⟨fun it Ch P S' htk hc => ?_, fun it Ch P S' htk hc => ?_⟩
    · simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq, reduceCtorEq, false_and] at htk
      rcases htk with ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
      · obtain ⟨L', rfl, hL'⟩ := hL.2 P S' hc
        exact ⟨⟨L', rfl, hL'⟩, .inl ⟨L', rfl, _, rfl⟩⟩
      · simp at h
      · exact absurd hc (hR.1 P S')
    · simp only [RTree.ptoks, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq,
        CTok.item.injEq, reduceCtorEq, false_and] at htk
      rcases htk with ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
      · exact absurd hc (hL.1 P S')
      · simp at h
      · obtain ⟨R', rfl, hR'⟩ := hR.2 P S' hc
        exact ⟨⟨R', rfl, hR'⟩, .inl ⟨R', rfl, [(CTok.item ⟨s.2, some false, Q⟩, L), (CTok.corner c, [.corner c])],
          by simp [RTree.ptoks]⟩⟩

theorem RForest.ptoks_cupAdj : ∀ (S : List CAtom) (L R : List PAtom) (acc : Option ℕ) (cs : RForest) (s : BState),
    cs ≠ .nil → (acc = none → L = [] ∧ R = []) → LGood L → RGood R →
    CupBAdj (cs.ptoks S L R acc s) L ∧ CupAAdj (cs.ptoks S L R acc s) R
  | _, _, _, _, .nil, _, h, _, _, _ => absurd rfl h
  | S, L, R, acc, .cons t .nil, s, _, h, hL, hR => by
    rw [RForest.ptoks]; exact RTree.ptoks_cupAdj S L R acc t s h hL hR
  | S, L, R, acc, .cons t (.cons t' rest), s, _, h, hL, hR => by
    rw [RForest.ptoks]
    have hA0 : RGood (cupHalfA S acc) := by
      cases acc with
      | none => exact ⟨by simp [cupHalfA], by simp [cupHalfA]⟩
      | some Q =>
        refine ⟨by simp [cupHalfA], fun P S' hm => ?_⟩
        simp only [cupHalfA, List.mem_singleton, PAtom.cupA.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨[], rfl, by simp⟩
    have hB0 : LGood (cupHalfB S acc) := by
      cases acc with
      | none => exact ⟨by simp [cupHalfB], by simp [cupHalfB]⟩
      | some Q =>
        refine ⟨by simp [cupHalfB], fun P S' hm => ?_⟩
        simp only [cupHalfB, List.mem_singleton, PAtom.cupB.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨[], rfl, by simp⟩
    obtain ⟨tB, tA⟩ := RTree.ptoks_cupAdj S L (cupHalfA S acc) acc t s (fun e => ⟨(h e).1, by subst e; rfl⟩) hL hA0
    obtain ⟨rB, rA⟩ := RForest.ptoks_cupAdj S (cupHalfB S acc) R acc (.cons t' rest) (RTree.bare acc t s).2
      (fun h => by cases h) (fun e => ⟨by subst e; rfl, (h e).2⟩) hB0 hR
    refine ⟨fun it Ch P S' htk hc => ?_, fun it Ch P S' htk hc => ?_⟩
    · rcases List.mem_append.mp htk with htk | htk
      · obtain ⟨h1, ⟨L', hL', T', e⟩ | ⟨pre, post, itA, A, e⟩⟩ := tB it Ch P S' htk hc
        · exact ⟨h1, .inl ⟨L', hL', _, by rw [e]; rfl⟩⟩
        · exact ⟨h1, .inr ⟨pre, post ++ (CTok.gap acc, [PAtom.gapM acc]) :: RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (RTree.bare acc t s).2, itA, A, by rw [e]; simp⟩⟩
      · rcases List.mem_cons.mp htk with h0 | htk
        · simp at h0
        · obtain ⟨h1, ⟨L', hL', T', e⟩ | ⟨pre, post, itA, A, e⟩⟩ := rB it Ch P S' htk hc
          · cases acc with
            | none => simp [cupHalfB] at hL'
            | some Q =>
              simp only [cupHalfB, List.cons.injEq, PAtom.cupB.injEq] at hL'
              obtain ⟨⟨rfl, rfl⟩, -⟩ := hL'
              obtain ⟨-, itl, Y, T'', eT⟩ := RTree.ptoks_ends S L (cupHalfA S (some Q)) Q t s
              exact ⟨h1, .inr ⟨T'', T', itl, Y, by rw [eT, e]; simp [cupHalfA]⟩⟩
          · exact ⟨h1, .inr ⟨RTree.ptoks S L (cupHalfA S acc) acc t s ++ (CTok.gap acc, [PAtom.gapM acc]) :: pre, post, itA, A, by rw [e]; simp⟩⟩
    · rcases List.mem_append.mp htk with htk | htk
      · obtain ⟨h1, ⟨R', hR', T', e⟩ | ⟨pre, post, itB, B, e⟩⟩ := tA it Ch P S' htk hc
        · cases acc with
          | none => simp [cupHalfA] at hR'
          | some Q =>
            simp only [cupHalfA] at hR'
            obtain ⟨rfl, hq⟩ : R' = [] ∧ PAtom.cupA Q S = PAtom.cupA P S' := by
              cases R' with
              | nil => simpa using hR'
              | cons a R'' => simp at hR'
            simp only [PAtom.cupA.injEq] at hq
            obtain ⟨rfl, rfl⟩ := hq
            obtain ⟨⟨itf, X, T'', eT⟩, -⟩ := RForest.ptoks_ends S (cupHalfB S (some Q)) R Q (.cons t' rest)
              (RTree.bare (some Q) t s).2 (fun h => by cases h)
            exact ⟨h1, .inr ⟨T', T'', itf, X, by rw [e, eT]; simp [cupHalfB]⟩⟩
        · exact ⟨h1, .inr ⟨pre, post ++ (CTok.gap acc, [PAtom.gapM acc]) :: RForest.ptoks S (cupHalfB S acc) R acc (.cons t' rest) (RTree.bare acc t s).2, itB, B, by rw [e]; simp⟩⟩
      · rcases List.mem_cons.mp htk with h0 | htk
        · simp at h0
        · obtain ⟨h1, ⟨R', hR', T', e⟩ | ⟨pre, post, itB, B, e⟩⟩ := rA it Ch P S' htk hc
          · exact ⟨h1, .inl ⟨R', hR', RTree.ptoks S L (cupHalfA S acc) acc t s ++ (CTok.gap acc, [PAtom.gapM acc]) :: T', by rw [e]; simp⟩⟩
          · exact ⟨h1, .inr ⟨RTree.ptoks S L (cupHalfA S acc) acc t s ++ (CTok.gap acc, [PAtom.gapM acc]) :: pre, post, itB, B, by rw [e]; simp⟩⟩
end

end SymPlGH.Paper.Section14Record
