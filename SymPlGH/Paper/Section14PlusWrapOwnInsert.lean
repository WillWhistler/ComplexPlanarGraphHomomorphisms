module

public import SymPlGH.Paper.Section14PlusWrapOwnIndex

/-! A band cup follows its occurrence when cups are placed in a front. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type} {K : Kinds W A}

private def FollowsBand (t : List Step × ℕ) (Q : List Step) : Prop :=
  ∀ p, Q = p ++ [Step.compL, Step.tens_r] →
    bandMove t Q = traceApply t p ++ [Step.compL, Step.tens_r]

private theorem FollowsBand.step {s : Step} {t : List Step × ℕ} {Q : List Step}
    (h : FollowsBand t Q) (hs : s = Step.compL → Q ≠ [Step.tens_r]) :
    FollowsBand (s :: t.1, t.2) (s :: Q) := by
  rintro (_ | ⟨s',p⟩) he
  · exact (hs (List.cons.inj he).1 (List.cons.inj he).2).elim
  · obtain ⟨rfl, hQ⟩ := List.cons.inj he
    rw [bandMove_cons, h p hQ]
    rw [show s :: t.1 = [s] ++ t.1 from rfl, show s :: p = [s] ++ p from rfl,
      traceApply_pre]
    rfl

private theorem FollowsBand.other {s u : Step} {t Q : List Step} {c : ℕ} (hs : u ≠ s) :
    FollowsBand (u :: t, c) (s :: Q) := by
  intro p he
  rw [show u :: t = [u] ++ t from rfl, bandMove_not_pre (pre := [u]) _ (by
    intro p' h'
    exact hs (List.cons.inj h').1.symm)]
  rw [traceApply_not_pre (pre := [u]) _ (by
    intro p' h'
    rw [h'] at he
    exact hs (List.cons.inj he).1.symm)]
  exact he

private theorem FollowsBand.atEnds {Q : List Step} {c : ℕ} (hc : c = 0 ∨ c = 1) :
    FollowsBand ([], c) Q := by
  intro p he
  rw [he, bandMove_nil_ne2 (by omega), traceApply_nil]
  rcases hc with rfl | rfl <;> rfl

private theorem BCup.ne_right {d : Disc W A} {Q : List Step} {S : List W} (h : BCup d Q S) :
    Q ≠ [Step.tens_r] := by
  intro he
  subst Q
  cases h with
  | body hb =>
    cases hb with
    | discR h | legR h => cases h

mutual
private theorem BCup.follows : ∀ {d : Disc W A} {Q : List Step} {S : List W},
    BCup d Q S → ∀ n, FollowsBand (d.insTrace K n) Q
  | d, Q, S, h, n => by
    by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
    · rw [insTrace_ends d n h01]
      split
      · exact FollowsBand.atEnds (Or.inl rfl)
      · exact FollowsBand.atEnds (Or.inr rfl)
    have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
    have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0,h⟩)
    match d, Q, h, h1 with
    | .bend Y, _, .bend, _ =>
      intro p h
      have hk := congrArg List.length h
      simp at hk
    | .wrap _ _ _ d, _, .band, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      exact FollowsBand.other (by decide)
    | .local _ none b, _, .body hb, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      exact BCupB.follows hb n
    | .local _ (some _) b, _, .bodyL hb, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      exact (BCupB.follows hb n).step (by simp)
    | .wrap _ Y _ d, _, .wrap hd, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      have h := BCup.follows hd (n - Y.length)
      have h := h.step (s := Step.tens_l) (by simp)
      have h := h.step (s := Step.tens_r) (by simp)
      have h := h.step (s := Step.compR) (by simp)
      exact h.step (by simp)
    | .pairing d L Y R pp, _, .pairing hd, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      split
      · exact (BCup.follows hd n).step (fun _ => hd.ne_right)
      · exact (BCup.follows hd _).step (fun _ => hd.ne_right)
    | .bendFront q d Y, _, .bendFront hd, h1 =>
      simp only [Disc.insTrace, h0, h1, ite_false]
      have h := (BCup.follows hd n).step (s := Step.tens_l) (by simp)
      exact h.step (by simp)

private theorem BCupB.follows : ∀ {b : Body W A} {Q : List Step} {S : List W},
    BCupB b Q S → ∀ n, FollowsBand (b.insTrace K n) Q
  | .disc _ _, _, _, .disc hd, n => by
    rw [Body.insTrace]
    split
    · exact (BCup.follows hd n).step (by simp)
    · exact FollowsBand.other (by decide)
  | .disc _ _, _, _, .discR hr, n => by
    rw [Body.insTrace]
    split
    · exact FollowsBand.other (by decide)
    · exact (BCupB.follows hr _).step (by simp)
  | .leg _ _, _, _, .legR hr, n => by
    rw [Body.insTrace]
    split
    · rintro (_ | ⟨s,p⟩) he
      · cases he
      · obtain ⟨rfl, he⟩ := List.cons.inj he
        rw [bandMove_nil_ne2 (by decide), traceApply_nil, he]
        rfl
    · exact (BCupB.follows hr _).step (by simp)
end

/-- At a band cup its path relative to the wrap stays fixed. At a bend it
either stays fixed, or gains precisely the steps into the new wrap. -/
theorem BCup.insT_insPos {d : Disc W A} {Q p : List Step} {S : List W} (h : BCup d Q S)
    (hp : Q = p ∨ Q = p ++ [Step.compL, Step.tens_r]) (n : ℕ) (X : List W) :
    d.insT K n X Q = d.insPos K n X p ∨
      d.insT K n X Q = d.insPos K n X p ++ [Step.compL, Step.tens_r] := by
  rw [(h.insertCup (K := K) n X).2.1, Disc.insPos_eq_trace]
  rcases hp with rfl | he
  · unfold bandMove
    split
    · rename_i he
      right
      conv => rhs; rw [traceApply, he.1, he.2]
      simp [actPos]
    · exact Or.inl rfl
  · exact Or.inr (h.follows n p he)

variable {P : PlusData} (Cat : PlusCatalogue P) (K₀ : RecordKit) (r : Record)

/-- A row records the starting letter of the occurrence of its bend or wrap. -/
def BandKeyAlong (es : List GeomEntry) (c : CupRow) : Prop :=
  ∃ e ∈ es, (c.1 = e.1 ∨ c.1 = e.1 ++ [Step.compL, Step.tens_r]) ∧
    bandKeyStart Cat K₀ r e.2.2 = (c.2.2.1, bandSt c)

theorem bandKeyAlong_pref {es : List GeomEntry} {cs : List CupRow}
    (h : ∀ c ∈ cs, BandKeyAlong Cat K₀ r es c) (pre : List Step) :
    ∀ c ∈ cupPrefR pre cs, BandKeyAlong Cat K₀ r (prefE pre es) c := by
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨e, he, hpath, heq⟩ := h c₀ hc₀
  refine ⟨(pre ++ e.1, e.2), List.mem_map.mpr ⟨e, he, rfl⟩, ?_, heq⟩
  rcases hpath with hp | hp
  · exact Or.inl (congrArg (pre ++ ·) hp)
  · exact Or.inr (by simp only [hp, List.append_assoc])

theorem bandKeyAlong_append {es fs : List GeomEntry} {cs ds : List CupRow}
    (h : ∀ c ∈ cs, BandKeyAlong Cat K₀ r es c) (h' : ∀ c ∈ ds, BandKeyAlong Cat K₀ r fs c) :
    ∀ c ∈ cs ++ ds, BandKeyAlong Cat K₀ r (es ++ fs) c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨e, he, hq⟩ := h c hc
    exact ⟨e, List.mem_append_left _ he, hq⟩
  · obtain ⟨e, he, hq⟩ := h' c hc
    exact ⟨e, List.mem_append_right _ he, hq⟩

/-- After placing a list of cups the two lists still agree, including when
the insertion turns an old bend into a wrap. -/
theorem bandKeyAlong_insCupsE (L : Kinds Letter A) (d : Disc Letter A) (n : ℕ)
    (Xs : List Word) (kf : ℕ → OccKey) (kf' : ℕ → ℕ × ℕ) (cs : List CupRow) (es : List GeomEntry)
    (hk : ∀ j < Xs.length, bandKeyStart Cat K₀ r (kf j) = kf' j)
    (hcs : ∀ c ∈ cs, ∃ S, BCup d c.1 S)
    (h : ∀ c ∈ cs, BandKeyAlong Cat K₀ r es c) :
    ∀ c ∈ bandInsR L d n Xs kf' cs, BandKeyAlong Cat K₀ r (insCupsE L d n Xs kf es) c := by
  induction Xs generalizing d n kf kf' cs es with
  | nil => simpa only [bandInsR, insCupsE] using h
  | cons X Xs ih =>
    rw [bandInsR, insCupsE]
    refine ih _ _ _ _ _ _ (fun j hj => hk (j+1) (by simp only [List.length_cons]; omega)) ?_ ?_
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨X, BCup.insertCup_new d n X⟩
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨S, hS⟩ := hcs c₀ hc₀
        exact ⟨S, (hS.insertCup n X).1⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨(d.insNew L n X, X, kf 0), List.mem_cons_self, Or.inl rfl, hk 0 (by simp)⟩
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        obtain ⟨S, hS⟩ := hcs c₀ hc₀
        obtain ⟨e, he, hq, heq⟩ := h c₀ hc₀
        exact ⟨(d.insPos L n X e.1, e.2), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩),
          hS.insT_insPos hq n X, heq⟩

end SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Composite
