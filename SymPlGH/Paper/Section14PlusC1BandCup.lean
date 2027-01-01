module

public import SymPlGH.Paper.Section14PlusC1CupLam
public import SymPlGH.Paper.Section14PlusDiscTextGeometryTrace

/-!
# The cups of the bends and of the wraps by one band in the term of a disc (Lemma 14.36)

`BCup d Q S`: the path `Q` of the term of the disc `d` goes through the family to a bend `.bend S`, whose term is the
cup of `S`, or to a wrap `.wrap [] S (.ident S) d'` by one band, whose cup of `S` stands at the steps
`[compL, tens_r]`. A cup placed in the front of `d` keeps every such cup (`BCup.insertCup`): its path moves by
`Disc.insT`, which is the moved position of the trace of the insertion except at the bend whose legs receive the cup,
which becomes a wrap by one band (`bandMove`); the split identities leave it alone (`Disc.insId` is `none`). The new
bend is such a cup (`BCup.insertCup_new`), and every such cup after the insertion is the new bend or a moved one
(`BCup.of_insertCup`). A wrap by one band of the family gives the path of its cup (`BCup.of_family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **The path of a cup of a bend or of a wrap by one band after an insertion with the trace `t`**: the moved position,
except at the bend whose legs receive the cup, whose cup becomes the cup of the wrap. -/
def bandMove (t : List Step × ℕ) (Q : List Step) : List Step :=
  if t.2 = 2 ∧ t.1 = Q then Q ++ [Step.compL, Step.tens_r] else traceApply t Q

theorem bandMove_pre (pre t : List Step) (c : ℕ) (q : List Step) :
    bandMove (pre ++ t, c) (pre ++ q) = pre ++ bandMove (t, c) q := by
  unfold bandMove
  simp only [List.append_cancel_left_eq, List.append_assoc]
  split_ifs
  · rfl
  · exact traceApply_pre pre t c q

theorem bandMove_cons (s : Step) (t : List Step) (c : ℕ) (q : List Step) :
    bandMove (s :: t, c) (s :: q) = s :: bandMove (t, c) q := bandMove_pre [s] t c q

theorem bandMove_not_pre {pre t q : List Step} (c : ℕ) (h : ∀ q', q ≠ pre ++ q') :
    bandMove (pre ++ t, c) q = q := by
  unfold bandMove
  rw [traceApply_not_pre c h, if_neg]
  rintro ⟨-, he⟩
  exact h t he.symm

theorem bandMove_nil_ne2 {c : ℕ} (hc : c ≠ 2) (q : List Step) : bandMove ([], c) q = actPos c q := by
  unfold bandMove
  rw [if_neg (fun h => hc h.1), traceApply_nil]

variable {W A : Type} (K : Kinds W A)

mutual
/-- **The cup of a bend or of a wrap by one band**, of the string `S`, at the path `Q` of the term of a disc. -/
inductive BCup : Disc W A → List Step → List W → Prop
  | bend {Y : List W} : BCup (.bend Y) [] Y
  | band {Y : List W} {d : Disc W A} : BCup (.wrap [] Y (.ident Y) d) [Step.compL, Step.tens_r] Y
  | body {p : List W} {b : Body W A} {P : List Step} {S : List W} : BCupB b P S → BCup (.local p none b) P S
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {S : List W} :
      BCupB b P S → BCup (.local p (some l) b) (Step.compR :: P) S
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {S : List W} :
      BCup d P S → BCup (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) S
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {S : List W} :
      BCup d P S → BCup (.pairing d L Y R pp) (Step.compL :: P) S
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {S : List W} :
      BCup d P S → BCup (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) S

/-- The construction (C1) version of `BCup`. -/
inductive BCupB : Body W A → List Step → List W → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {S : List W} : BCup d P S → BCupB (.disc d r) (Step.tens_l :: P) S
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {S : List W} :
      BCupB r P S → BCupB (.disc d r) (Step.tens_r :: P) S
  | legR {w : List W} {r : Body W A} {P : List Step} {S : List W} :
      BCupB r P S → BCupB (.leg w r) (Step.tens_r :: P) S
end

variable {K}

mutual
/-- **The cup stands at its path.** -/
theorem BCup.sub : ∀ {d : Disc W A} {Q : List Step} {S : List W}, BCup d Q S → (d.term K).sub Q = some (.atom (K.cup S))
  | _, _, _, .bend => by simp [Disc.term, Term.sub]
  | _, _, _, .band => by simp [Disc.term, Term.sub]
  | _, _, _, .body h => by simpa [Disc.term] using BCupB.sub h
  | _, _, _, .bodyL h => by simpa [Disc.term, Term.sub] using BCupB.sub h
  | _, _, _, .wrap h => by simpa [Disc.term, Term.sub] using BCup.sub h
  | _, _, _, .pairing h => by simpa [Disc.term, Term.sub] using BCup.sub h
  | _, _, _, .bendFront h => by simpa [Disc.term, Term.sub] using BCup.sub h

theorem BCupB.sub : ∀ {b : Body W A} {Q : List Step} {S : List W}, BCupB b Q S →
    (b.term K).sub Q = some (.atom (K.cup S))
  | _, _, _, .disc h => by simpa [Body.term, Term.sub] using BCup.sub h
  | _, _, _, .discR h => by simpa [Body.term, Term.sub] using BCupB.sub h
  | _, _, _, .legR h => by simpa [Body.term, Term.sub] using BCupB.sub h
end

theorem insTrace_ends (d : Disc W A) (n : ℕ) (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) :
    Disc.insTrace K d n = if n = 0 then ([], 0) else ([], 1) := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · rw [insTrace_start d h0, if_pos h0]
  · rw [insTrace_end d h0 h1, if_neg h0]

mutual
/-- **A cup placed in the front keeps the cups of the bends and of the wraps by one band**: at the path moved by
`Disc.insT`, which is `bandMove` of the trace; the split identities do not reach them. -/
theorem BCup.insertCup : ∀ {d : Disc W A} {P : List Step} {S : List W}, BCup d P S → ∀ (n : ℕ) (X : List W),
    BCup (d.insertCup K n X) (Disc.insT K d n X P) S ∧ Disc.insT K d n X P = bandMove (Disc.insTrace K d n) P ∧
      Disc.insId K d n X P = none
  | d, P, S, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insT_ends d n X P h01, insertCup_ends d n X h01, insTrace_ends d n h01, Disc.insId_ends d n X P h01]
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]
          exact ⟨.body (.discR (.disc h)), by rw [bandMove_nil_ne2 (by decide)]; rfl, by simp⟩
        · simp only [h0, ite_false]
          exact ⟨.body (.disc h), by rw [bandMove_nil_ne2 (by decide)]; rfl, by simp⟩
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .bend Y, _, .bend, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          exact ⟨.band, by simp [bandMove], by simp⟩
      | .wrap _ Y _ d, _, .band, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          exact ⟨.band, (bandMove_not_pre (pre := wrapStepsT) _ (fun q' h => by simp at h)).symm, by simp⟩
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := BCupB.insertCup hb n X
          exact ⟨.body c1, c2, c3⟩
      | .local p (some l') b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := BCupB.insertCup hb n X
          exact ⟨.bodyL c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := BCup.insertCup hd (n - Y.length) X
          refine ⟨.wrap c1, ?_, by rw [c3]; rfl⟩
          rw [c2]
          exact (bandMove_pre wrapStepsT _ _ _).symm
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false, ite_true]
            obtain ⟨c1, c2, c3⟩ := BCup.insertCup hd n X
            exact ⟨.pairing c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false]
            obtain ⟨c1, c2, c3⟩ := BCup.insertCup hd (n + 2 * Y.length) X
            exact ⟨.pairing c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := BCup.insertCup hd n X
          refine ⟨.bendFront c1, ?_, by rw [c3]; rfl⟩
          rw [c2]
          exact (bandMove_pre [Step.compR, Step.tens_l] _ _ _).symm

/-- The construction (C1) version of `BCup.insertCup`. -/
theorem BCupB.insertCup : ∀ {b : Body W A} {P : List Step} {S : List W}, BCupB b P S → ∀ (n : ℕ) (X : List W),
    BCupB (b.insertCup K n X) (Body.insT K b n X P) S ∧ Body.insT K b n X P = bandMove (Body.insTrace K b n) P ∧
      Body.insId K b n X P = none
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        obtain ⟨c1, c2, c3⟩ := BCup.insertCup hd n X
        exact ⟨.disc c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        exact ⟨.disc hd, (bandMove_not_pre (pre := [Step.tens_r]) _ (fun q' h => by simp at h)).symm, by simp⟩
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        exact ⟨.discR hr, (bandMove_not_pre (pre := [Step.tens_l]) _ (fun q' h => by simp at h)).symm, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := BCupB.insertCup hr _ X
        exact ⟨.discR c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        exact ⟨.legR (.discR (.legR hr)), by rw [bandMove_nil_ne2 (by decide)]; rfl, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := BCupB.insertCup hr (n - w.length) X
        exact ⟨.legR c1, by rw [c2, bandMove_cons], by rw [c3]; rfl⟩
end

mutual
/-- **The new bend** stands at the position of the new bend. -/
theorem BCup.insertCup_new : ∀ (d : Disc W A) (n : ℕ) (X : List W),
    BCup (d.insertCup K n X) (d.insNew K n X) X
  | d, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01]
        by_cases h0 : n = 0
        · rw [insNew_start d n X h0, if_pos h0]; exact .body (.disc .bend)
        · rw [insNew_end d n X h0 (h01.resolve_left h0).2, if_neg h0]; exact .body (.discR (.disc .bend))
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1 with
      | .local p none b, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false]
          exact .body (BCupB.insertCup_new b n X)
      | .local p (some l) b, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false]
          exact .bodyL (BCupB.insertCup_new b n X)
      | .wrap p Y chi d, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false]
          exact .wrap (BCup.insertCup_new d (n - Y.length) X)
      | .bend Y, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false]
          exact .wrap .bend
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false, ite_true]
            exact .pairing (BCup.insertCup_new d n X)
          · simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false]
            exact .pairing (BCup.insertCup_new d _ X)
      | .bendFront q d Y, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false]
          exact .bendFront (BCup.insertCup_new d n X)

/-- The construction (C1) version of `BCup.insertCup_new`. -/
theorem BCupB.insertCup_new : ∀ (b : Body W A) (n : ℕ) (X : List W),
    BCupB (b.insertCup K n X) (Body.insNew K b n X) X
  | .nil, n, X => .disc .bend
  | .disc d r, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insNew, h0, ite_true]
        exact .disc (BCup.insertCup_new d n X)
      · simp only [Body.insertCup, Body.insNew, h0, ite_false]
        exact .discR (BCupB.insertCup_new r _ X)
  | .leg w r, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insNew, h0, ite_true]
        exact .legR (.disc .bend)
      · simp only [Body.insertCup, Body.insNew, h0, ite_false]
        exact .legR (BCupB.insertCup_new r _ X)
end

mutual
/-- **Every cup of a bend or of a wrap by one band after a cup is placed** is the new bend or a moved one. -/
theorem BCup.of_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W) {Q : List Step} {S : List W},
    BCup (d.insertCup K n X) Q S → (Q = d.insNew K n X ∧ S = X) ∨ ∃ P, BCup d P S ∧ Q = Disc.insT K d n X P
  | d, n, X, Q, S, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01] at h
        by_cases h0 : n = 0
        · simp only [h0, ite_true] at h
          rcases h with _ | _ | ⟨hb⟩
          rcases hb with ⟨hd⟩ | ⟨hb⟩
          · cases hd
            exact Or.inl ⟨by rw [insNew_start d n X h0], rfl⟩
          · rcases hb with ⟨hd⟩ | ⟨hb⟩
            · exact Or.inr ⟨_, hd, by rw [Disc.insT_ends d n X _ h01]; simp [h0]⟩
            · cases hb
        · simp only [h0, ite_false] at h
          rcases h with _ | _ | ⟨hb⟩
          rcases hb with ⟨hd⟩ | ⟨hb⟩
          · exact Or.inr ⟨_, hd, by rw [Disc.insT_ends d n X _ h01]; simp [h0]⟩
          · rcases hb with ⟨hd⟩ | ⟨hb⟩
            · cases hd
              exact Or.inl ⟨by rw [insNew_end d n X h0 (h01.resolve_left h0).2], rfl⟩
            · cases hb
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1 with
      | .local p lam b, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          cases lam with
          | none =>
              rcases h with _ | _ | ⟨hb⟩
              rcases BCupB.of_insertCup b n X hb with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
              · exact Or.inl ⟨by simp [Disc.insNew, h0, h1], rfl⟩
              · exact Or.inr ⟨P, .body hP, by simp [Disc.insT, h0, h1]⟩
          | some l' =>
              rcases h with _ | _ | _ | ⟨hb⟩
              rcases BCupB.of_insertCup b n X hb with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
              · exact Or.inl ⟨by simp [Disc.insNew, h0, h1], rfl⟩
              · exact Or.inr ⟨_, .bodyL hP, by simp [Disc.insT, h0, h1]⟩
      | .wrap p Y chi d, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | _ | ⟨hd⟩
          · exact Or.inr ⟨_, .band, by simp [Disc.insT, h0, h1]⟩
          rcases BCup.of_insertCup d (n - Y.length) X hd with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
          · exact Or.inl ⟨by simp [Disc.insNew, h0, h1], rfl⟩
          · exact Or.inr ⟨_, .wrap hP, by simp [Disc.insT, h0, h1]⟩
      | .bend Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | _ | ⟨hd⟩
          · exact Or.inr ⟨_, .bend, by simp [Disc.insT, h0, h1]⟩
          · cases hd
            exact Or.inl ⟨by simp [Disc.insNew, h0, h1], rfl⟩
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, h0, h1, h2, ite_false, ite_true] at h
            rcases h with _ | _ | _ | _ | _ | ⟨hd⟩
            rcases BCup.of_insertCup d n X hd with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
            · exact Or.inl ⟨by simp [Disc.insNew, h0, h1, h2], rfl⟩
            · exact Or.inr ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
          · simp only [Disc.insertCup, h0, h1, h2, ite_false] at h
            rcases h with _ | _ | _ | _ | _ | ⟨hd⟩
            rcases BCup.of_insertCup d (n + 2 * Y.length) X hd with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
            · exact Or.inl ⟨by simp [Disc.insNew, h0, h1, h2], rfl⟩
            · exact Or.inr ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
      | .bendFront q d Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | _ | _ | _ | ⟨hd⟩
          rcases BCup.of_insertCup d n X hd with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
          · exact Or.inl ⟨by simp [Disc.insNew, h0, h1], rfl⟩
          · exact Or.inr ⟨_, .bendFront hP, by simp [Disc.insT, h0, h1]⟩

/-- The construction (C1) version of `BCup.of_insertCup`. -/
theorem BCupB.of_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W) {Q : List Step} {S : List W},
    BCupB (b.insertCup K n X) Q S → (Q = Body.insNew K b n X ∧ S = X) ∨ ∃ P, BCupB b P S ∧ Q = Body.insT K b n X P
  | .nil, n, X, Q, S, h => by
      simp only [Body.insertCup] at h
      rcases h with ⟨hd⟩ | ⟨hb⟩
      · cases hd; exact Or.inl ⟨rfl, rfl⟩
      · cases hb
  | .disc d r, n, X, Q, S, h => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · rcases BCup.of_insertCup d n X hd with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
          · exact Or.inl ⟨by simp [Body.insNew, h0], rfl⟩
          · exact Or.inr ⟨_, .disc hP, by simp [Body.insT, h0]⟩
        · exact Or.inr ⟨_, .discR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · exact Or.inr ⟨_, .disc hd, by simp [Body.insT, h0]⟩
        · rcases BCupB.of_insertCup r _ X hb with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
          · exact Or.inl ⟨by simp [Body.insNew, h0], rfl⟩
          · exact Or.inr ⟨_, .discR hP, by simp [Body.insT, h0]⟩
  | .leg w r, n, X, Q, S, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with _ | _ | ⟨hb⟩
        rcases hb with ⟨hd⟩ | ⟨hb⟩
        · cases hd; exact Or.inl ⟨by simp [Body.insNew, h0], rfl⟩
        · rcases hb with _ | _ | ⟨hb⟩
          exact Or.inr ⟨_, .legR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with _ | _ | ⟨hb⟩
        rcases BCupB.of_insertCup r (n - w.length) X hb with ⟨rfl, rfl⟩ | ⟨P, hP, rfl⟩
        · exact Or.inl ⟨by simp [Body.insNew, h0], rfl⟩
        · exact Or.inr ⟨_, .legR hP, by simp [Body.insT, h0]⟩
end

mutual
/-- **A wrap by one band of the family gives the path of its cup.** -/
theorem BCup.of_family : ∀ (d : Disc W A) {Y : List W} {d' : Disc W A} {p : List Step},
    (Disc.wrap [] Y (.ident Y) d', p) ∈ d.family → BCup d (p ++ [Step.compL, Step.tens_r]) Y
  | .local q none bd, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨h, -⟩ | h
      · cases h
      · exact .body (BCupB.of_family bd h)
  | .local q (some l') bd, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .bodyL (BCupB.of_family bd he)
  | .wrap q Z chi d, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h; exact .band
      · exact .wrap (BCup.of_family d he)
  | .bend Z, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
      exact absurd h.1 (by simp)
  | .pairing d L Z R pp, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .pairing (BCup.of_family d he)
  | .bendFront q d Z, Y, d', p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .bendFront (BCup.of_family d he)

/-- The construction (C1) version of `BCup.of_family`. -/
theorem BCupB.of_family : ∀ (bd : Body W A) {Y : List W} {d' : Disc W A} {p : List Step},
    (Disc.wrap [] Y (.ident Y) d', p) ∈ bd.family → BCupB bd (p ++ [Step.compL, Step.tens_r]) Y
  | .nil, Y, d', p, h => by simp [Body.family] at h
  | .disc d r, Y, d', p, h => by
      simp only [Body.family, List.mem_append, List.mem_map] at h
      rcases h with ⟨⟨e1, e2⟩, he, h⟩ | ⟨⟨e1, e2⟩, he, h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .disc (BCup.of_family d he)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .discR (BCupB.of_family r he)
  | .leg w r, Y, d', p, h => by
      simp only [Body.family, List.mem_map] at h
      obtain ⟨⟨e1, e2⟩, he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .legR (BCupB.of_family r he)
end

end SymPlGH.Paper.Section14Composite
