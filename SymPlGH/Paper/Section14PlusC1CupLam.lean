module

public import SymPlGH.Paper.Section14PlusC1CupRows

/-!
# A path into the local tensor of a construction (C1) of a disc (Lemma 14.36)

`LamIn d P l s`: the path `P` of the term of the disc `d` goes through a disc of the family of the form
`.local _ (some l) _` into its local tensor `l`, and on inside `l` by the steps `s`. A cup placed in the front of `d`
keeps `l` and moves the path (`LamIn.insertCup`); every such path of the disc after the cup is placed is a moved one
(`LamIn.of_insertCup`); on such a path the moved path is the moved position (`LamIn.insT_eq_insPos`). A disc of the
family with a local tensor gives such paths (`LamIn.of_family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type} (K : Kinds W A)

mutual
/-- **A path into the local tensor `l` of a construction (C1) of the family**, then the steps `s` inside `l`. -/
inductive LamIn : Disc W A → List Step → Term W A → List Step → Prop
  | lam {p : List W} {l : Term W A} {b : Body W A} {s : List Step} : LamIn (.local p (some l) b) (Step.compL :: s) l s
  | body {p : List W} {b : Body W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamInB b P l s → LamIn (.local p none b) P l s
  | bodyL {p : List W} {l' : Term W A} {b : Body W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamInB b P l s → LamIn (.local p (some l') b) (Step.compR :: P) l s
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamIn d P l s → LamIn (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) l s
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {l : Term W A} {s : List Step} :
      LamIn d P l s → LamIn (.pairing d L Y R pp) (Step.compL :: P) l s
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {l : Term W A} {s : List Step} :
      LamIn d P l s → LamIn (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) l s

/-- The construction (C1) version of `LamIn`. -/
inductive LamInB : Body W A → List Step → Term W A → List Step → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamIn d P l s → LamInB (.disc d r) (Step.tens_l :: P) l s
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamInB r P l s → LamInB (.disc d r) (Step.tens_r :: P) l s
  | legR {w : List W} {r : Body W A} {P : List Step} {l : Term W A} {s : List Step} :
      LamInB r P l s → LamInB (.leg w r) (Step.tens_r :: P) l s
end

variable {K}

mutual
/-- **The local tensor at its path**: the path ends with the steps `s`, after a path at which the term has `l`. -/
theorem LamIn.split : ∀ {d : Disc W A} {P : List Step} {l : Term W A} {s : List Step}, LamIn d P l s →
    ∃ pre, P = pre ++ Step.compL :: s ∧ (d.term K).sub (pre ++ [Step.compL]) = some l
  | _, _, _, _, .lam => ⟨[], rfl, by simp [Disc.term, Term.sub]⟩
  | _, _, _, _, .body h => by
      obtain ⟨pre, h1, h2⟩ := LamInB.split h
      exact ⟨pre, h1, by simpa [Disc.term] using h2⟩
  | _, _, _, _, .bodyL h => by
      obtain ⟨pre, h1, h2⟩ := LamInB.split h
      exact ⟨Step.compR :: pre, by simp [h1], by simpa [Disc.term, Term.sub] using h2⟩
  | _, _, _, _, .wrap h => by
      obtain ⟨pre, h1, h2⟩ := LamIn.split h
      exact ⟨Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: pre, by simp [h1],
        by simpa [Disc.term, Term.sub] using h2⟩
  | _, _, _, _, .pairing h => by
      obtain ⟨pre, h1, h2⟩ := LamIn.split h
      exact ⟨Step.compL :: pre, by simp [h1], by simpa [Disc.term, Term.sub] using h2⟩
  | _, _, _, _, .bendFront h => by
      obtain ⟨pre, h1, h2⟩ := LamIn.split h
      exact ⟨Step.compR :: Step.tens_l :: pre, by simp [h1], by simpa [Disc.term, Term.sub] using h2⟩

/-- The construction (C1) version of `LamIn.split`. -/
theorem LamInB.split : ∀ {b : Body W A} {P : List Step} {l : Term W A} {s : List Step}, LamInB b P l s →
    ∃ pre, P = pre ++ Step.compL :: s ∧ (b.term K).sub (pre ++ [Step.compL]) = some l
  | _, _, _, _, .disc h => by
      obtain ⟨pre, h1, h2⟩ := LamIn.split h
      exact ⟨Step.tens_l :: pre, by simp [h1], by simpa [Body.term, Term.sub] using h2⟩
  | _, _, _, _, .discR h => by
      obtain ⟨pre, h1, h2⟩ := LamInB.split h
      exact ⟨Step.tens_r :: pre, by simp [h1], by simpa [Body.term, Term.sub] using h2⟩
  | _, _, _, _, .legR h => by
      obtain ⟨pre, h1, h2⟩ := LamInB.split h
      exact ⟨Step.tens_r :: pre, by simp [h1], by simpa [Body.term, Term.sub] using h2⟩
end

mutual
/-- **A path into a local tensor after a cup is placed**: the same local tensor at the moved path, the moved path being
the moved position. -/
theorem LamIn.insertCup : ∀ {d : Disc W A} {P : List Step} {l : Term W A} {s : List Step}, LamIn d P l s →
    ∀ (n : ℕ) (X : List W),
      LamIn (d.insertCup K n X) (Disc.insT K d n X P) l s ∧ Disc.insT K d n X P = Disc.insPos K d n X P
  | d, P, l, s, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insT_ends d n X P h01, insertCup_ends d n X h01]
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]
          exact ⟨.body (.discR (.disc h)), by rw [insPos_start d 0 X P rfl]; rfl⟩
        · have h1 : (Disc.front K d).length ≤ n := (h01.resolve_left h0).2
          simp only [h0, ite_false]
          exact ⟨.body (.disc h), (insPos_end d n X P h0 h1).symm⟩
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .local p (some l) b, _, .lam, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, ite_false]
          exact ⟨.lam, trivial⟩
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, ite_false]
          obtain ⟨c1, c2⟩ := LamInB.insertCup hb n X
          exact ⟨.body c1, c2⟩
      | .local p (some l') b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, ite_false]
          obtain ⟨c1, c2⟩ := LamInB.insertCup hb n X
          exact ⟨.bodyL c1, by rw [c2]⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, ite_false]
          obtain ⟨c1, c2⟩ := LamIn.insertCup hd (n - Y.length) X
          exact ⟨.wrap c1, by rw [c2]⟩
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, h2, ite_false, ite_true]
            obtain ⟨c1, c2⟩ := LamIn.insertCup hd n X
            exact ⟨.pairing c1, by rw [c2]⟩
          · simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, h2, ite_false]
            obtain ⟨c1, c2⟩ := LamIn.insertCup hd (n + 2 * Y.length) X
            exact ⟨.pairing c1, by rw [c2]⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, h0, h1, ite_false]
          obtain ⟨c1, c2⟩ := LamIn.insertCup hd n X
          exact ⟨.bendFront c1, by rw [c2]⟩

/-- The construction (C1) version of `LamIn.insertCup`. -/
theorem LamInB.insertCup : ∀ {b : Body W A} {P : List Step} {l : Term W A} {s : List Step}, LamInB b P l s →
    ∀ (n : ℕ) (X : List W),
      LamInB (b.insertCup K n X) (Body.insT K b n X P) l s ∧ Body.insT K b n X P = Body.insPos K b n X P
  | .disc d r, _, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_true]
        obtain ⟨c1, c2⟩ := LamIn.insertCup hd n X
        exact ⟨.disc c1, by rw [c2]⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_false]
        exact ⟨.disc hd, trivial⟩
  | .disc d r, _, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_true]
        exact ⟨.discR hr, trivial⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_false]
        obtain ⟨c1, c2⟩ := LamInB.insertCup hr _ X
        exact ⟨.discR c1, by rw [c2]⟩
  | .leg w r, _, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_true]
        exact ⟨.legR (.discR (.legR hr)), trivial⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, h0, ite_false]
        obtain ⟨c1, c2⟩ := LamInB.insertCup hr (n - w.length) X
        exact ⟨.legR c1, by rw [c2]⟩
end

mutual
/-- **Every path into a local tensor after a cup is placed is a moved one.** -/
theorem LamIn.of_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W) {P' : List Step} {l : Term W A} {s : List Step},
    LamIn (d.insertCup K n X) P' l s → ∃ P, LamIn d P l s ∧ P' = Disc.insT K d n X P
  | d, n, X, P', l, s, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01] at h
        by_cases h0 : n = 0
        · simp only [h0, ite_true] at h
          rcases h with _ | ⟨hb⟩
          rcases hb with ⟨hd⟩ | ⟨hb⟩
          · cases hd
          · rcases hb with ⟨hd⟩ | ⟨hb⟩
            · exact ⟨_, hd, by rw [Disc.insT_ends d n X _ h01]; simp [h0]⟩
            · cases hb
        · simp only [h0, ite_false] at h
          rcases h with _ | ⟨hb⟩
          rcases hb with ⟨hd⟩ | ⟨hb⟩
          · exact ⟨_, hd, by rw [Disc.insT_ends d n X _ h01]; simp [h0]⟩
          · rcases hb with ⟨hd⟩ | ⟨hb⟩
            · cases hd
            · cases hb
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1 with
      | .local p lam b, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          cases lam with
          | none =>
              rcases h with _ | ⟨hb⟩
              obtain ⟨P, hP, rfl⟩ := LamInB.of_insertCup b n X hb
              exact ⟨P, .body hP, by simp [Disc.insT, h0, h1]⟩
          | some l' =>
              rcases h with _ | _ | ⟨hb⟩
              · exact ⟨_, .lam, by simp [Disc.insT, h0, h1]⟩
              · obtain ⟨P, hP, rfl⟩ := LamInB.of_insertCup b n X hb
                exact ⟨_, .bodyL hP, by simp [Disc.insT, h0, h1]⟩
      | .wrap p Y chi d, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | ⟨hd⟩
          obtain ⟨P, hP, rfl⟩ := LamIn.of_insertCup d (n - Y.length) X hd
          exact ⟨_, .wrap hP, by simp [Disc.insT, h0, h1]⟩
      | .bend Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | ⟨hd⟩
          cases hd
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, h0, h1, h2, ite_false, ite_true] at h
            rcases h with _ | _ | _ | _ | ⟨hd⟩
            obtain ⟨P, hP, rfl⟩ := LamIn.of_insertCup d n X hd
            exact ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
          · simp only [Disc.insertCup, h0, h1, h2, ite_false] at h
            rcases h with _ | _ | _ | _ | ⟨hd⟩
            obtain ⟨P, hP, rfl⟩ := LamIn.of_insertCup d (n + 2 * Y.length) X hd
            exact ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
      | .bendFront q d Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | _ | _ | ⟨hd⟩
          obtain ⟨P, hP, rfl⟩ := LamIn.of_insertCup d n X hd
          exact ⟨_, .bendFront hP, by simp [Disc.insT, h0, h1]⟩

/-- The construction (C1) version of `LamIn.of_insertCup`. -/
theorem LamInB.of_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W) {P' : List Step} {l : Term W A} {s : List Step},
    LamInB (b.insertCup K n X) P' l s → ∃ P, LamInB b P l s ∧ P' = Body.insT K b n X P
  | .nil, n, X, P', l, s, h => by
      simp only [Body.insertCup] at h
      rcases h with ⟨hd⟩ | ⟨hb⟩
      · cases hd
      · cases hb
  | .disc d r, n, X, P', l, s, h => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · obtain ⟨P, hP, rfl⟩ := LamIn.of_insertCup d n X hd
          exact ⟨_, .disc hP, by simp [Body.insT, h0]⟩
        · exact ⟨_, .discR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · exact ⟨_, .disc hd, by simp [Body.insT, h0]⟩
        · obtain ⟨P, hP, rfl⟩ := LamInB.of_insertCup r _ X hb
          exact ⟨_, .discR hP, by simp [Body.insT, h0]⟩
  | .leg w r, n, X, P', l, s, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with _ | _ | ⟨hb⟩
        rcases hb with ⟨hd⟩ | ⟨hb⟩
        · cases hd
        · rcases hb with _ | _ | ⟨hb⟩
          exact ⟨_, .legR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with _ | _ | ⟨hb⟩
        obtain ⟨P, hP, rfl⟩ := LamInB.of_insertCup r (n - w.length) X hb
        exact ⟨_, .legR hP, by simp [Body.insT, h0]⟩
end

mutual
/-- **A disc of the family with a local tensor** gives the paths into its local tensor. -/
theorem LamIn.of_family : ∀ (d : Disc W A) {u : List W} {l : Term W A} {b : Body W A} {p : List Step},
    (Disc.local u (some l) b, p) ∈ d.family → ∀ s, LamIn d (p ++ Step.compL :: s) l s
  | .local q none bd, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨h, -⟩ | h
      · cases h
      · exact .body (LamInB.of_family bd h s)
  | .local q (some l') bd, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h; exact .lam
      · exact .bodyL (LamInB.of_family bd he s)
  | .wrap q Y chi d, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .wrap (LamIn.of_family d he s)
  | .bend Y, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
      exact absurd h.1 (by simp)
  | .pairing d L Y R pp, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .pairing (LamIn.of_family d he s)
  | .bendFront q d Y, u, l, b, p, h, s => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .bendFront (LamIn.of_family d he s)

/-- The construction (C1) version of `LamIn.of_family`. -/
theorem LamInB.of_family : ∀ (bd : Body W A) {u : List W} {l : Term W A} {b : Body W A} {p : List Step},
    (Disc.local u (some l) b, p) ∈ bd.family → ∀ s, LamInB bd (p ++ Step.compL :: s) l s
  | .nil, u, l, b, p, h, s => by simp [Body.family] at h
  | .disc d r, u, l, b, p, h, s => by
      simp only [Body.family, List.mem_append, List.mem_map] at h
      rcases h with ⟨⟨e1, e2⟩, he, h⟩ | ⟨⟨e1, e2⟩, he, h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .disc (LamIn.of_family d he s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .discR (LamInB.of_family r he s)
  | .leg w r, u, l, b, p, h, s => by
      simp only [Body.family, List.mem_map] at h
      obtain ⟨⟨e1, e2⟩, he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .legR (LamInB.of_family r he s)
end

end SymPlGH.Paper.Section14Composite
