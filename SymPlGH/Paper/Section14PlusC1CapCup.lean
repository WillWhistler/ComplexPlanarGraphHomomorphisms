module

public import SymPlGH.Paper.Section14PlusC1BandCup

/-!
# The parts of the pairings in the term of a disc (Lemma 14.36)

`PCap d Q pp`: the path `Q` of the term of the disc `d` goes through the family to a pairing whose part is `pp`, the
part standing at the steps `[compR, tens_r, tens_l]` of the pairing. A cup placed in the front of `d` keeps every such
part (`PCap.insertCup`): its path moves by `Disc.insT`, which is the moved position of the trace of the insertion, and
no identity split by the cup reaches it (`Disc.insId` is `none`). Every such part after the insertion is a moved one
(`PCap.of_insertCup`); a pairing of the family gives the path of its part (`PCap.of_family`), and every such part is
the part of a pairing of the family (`PCap.family`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type} (K : Kinds W A)

/-- The steps from a pairing to its part. -/
abbrev pairPartSteps : List Step := [Step.compR, Step.tens_r, Step.tens_l]

mutual
/-- **The part of a pairing**, `pp`, at the path `Q` of the term of a disc. -/
inductive PCap : Disc W A → List Step → A → Prop
  | pair {d : Disc W A} {L Y R : List W} {pp : A} : PCap (.pairing d L Y R pp) pairPartSteps pp
  | body {p : List W} {b : Body W A} {P : List Step} {pp : A} : PCapB b P pp → PCap (.local p none b) P pp
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {pp : A} :
      PCapB b P pp → PCap (.local p (some l) b) (Step.compR :: P) pp
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {pp : A} :
      PCap d P pp → PCap (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) pp
  | pairing {d : Disc W A} {L Y R : List W} {pp' : A} {P : List Step} {pp : A} :
      PCap d P pp → PCap (.pairing d L Y R pp') (Step.compL :: P) pp
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {pp : A} :
      PCap d P pp → PCap (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) pp

/-- The construction (C1) version of `PCap`. -/
inductive PCapB : Body W A → List Step → A → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {pp : A} : PCap d P pp → PCapB (.disc d r) (Step.tens_l :: P) pp
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {pp : A} :
      PCapB r P pp → PCapB (.disc d r) (Step.tens_r :: P) pp
  | legR {w : List W} {r : Body W A} {P : List Step} {pp : A} :
      PCapB r P pp → PCapB (.leg w r) (Step.tens_r :: P) pp
end

variable {K}

mutual
/-- **The part stands at its path.** -/
theorem PCap.sub : ∀ {d : Disc W A} {Q : List Step} {pp : A}, PCap d Q pp → (d.term K).sub Q = some (.atom pp)
  | _, _, _, .pair => by simp [Disc.term, Term.sub]
  | _, _, _, .body h => by simpa [Disc.term] using PCapB.sub h
  | _, _, _, .bodyL h => by simpa [Disc.term, Term.sub] using PCapB.sub h
  | _, _, _, .wrap h => by simpa [Disc.term, Term.sub] using PCap.sub h
  | _, _, _, .pairing h => by simpa [Disc.term, Term.sub] using PCap.sub h
  | _, _, _, .bendFront h => by simpa [Disc.term, Term.sub] using PCap.sub h

theorem PCapB.sub : ∀ {b : Body W A} {Q : List Step} {pp : A}, PCapB b Q pp →
    (b.term K).sub Q = some (.atom pp)
  | _, _, _, .disc h => by simpa [Body.term, Term.sub] using PCap.sub h
  | _, _, _, .discR h => by simpa [Body.term, Term.sub] using PCapB.sub h
  | _, _, _, .legR h => by simpa [Body.term, Term.sub] using PCapB.sub h
end

mutual
/-- **A cup placed in the front keeps the parts of the pairings**: at the path moved by `Disc.insT`, which is the moved
position of the trace; the split identities do not reach them. -/
theorem PCap.insertCup : ∀ {d : Disc W A} {P : List Step} {pp : A}, PCap d P pp → ∀ (n : ℕ) (X : List W),
    PCap (d.insertCup K n X) (Disc.insT K d n X P) pp ∧ Disc.insT K d n X P = traceApply (Disc.insTrace K d n) P ∧
      Disc.insId K d n X P = none
  | d, P, pp, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insT_ends d n X P h01, insertCup_ends d n X h01, insTrace_ends d n h01, Disc.insId_ends d n X P h01]
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]
          exact ⟨.body (.discR (.disc h)), by rw [traceApply_nil]; rfl, by simp⟩
        · simp only [h0, ite_false]
          exact ⟨.body (.disc h), by rw [traceApply_nil]; rfl, by simp⟩
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .pairing d L Y R pp, _, .pair, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false, ite_true]
            exact ⟨.pair, (traceApply_not_pre (pre := [Step.compL]) _ (fun q' h => by simp at h)).symm, by simp⟩
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false]
            exact ⟨.pair, (traceApply_not_pre (pre := [Step.compL]) _ (fun q' h => by simp at h)).symm, by simp⟩
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := PCapB.insertCup hb n X
          exact ⟨.body c1, c2, c3⟩
      | .local p (some l') b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := PCapB.insertCup hb n X
          exact ⟨.bodyL c1, by rw [c2]; exact (traceApply_pre [Step.compR] _ _ _).symm, by rw [c3]; rfl⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := PCap.insertCup hd (n - Y.length) X
          refine ⟨.wrap c1, ?_, by rw [c3]; rfl⟩
          rw [c2]
          exact (traceApply_pre wrapStepsT _ _ _).symm
      | .pairing d L Y R pp', _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false, ite_true]
            obtain ⟨c1, c2, c3⟩ := PCap.insertCup hd n X
            exact ⟨.pairing c1, by rw [c2]; exact (traceApply_pre [Step.compL] _ _ _).symm, by rw [c3]; rfl⟩
          · simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, h2, ite_false]
            obtain ⟨c1, c2, c3⟩ := PCap.insertCup hd (n + 2 * Y.length) X
            exact ⟨.pairing c1, by rw [c2]; exact (traceApply_pre [Step.compL] _ _ _).symm, by rw [c3]; rfl⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insTrace, Disc.insId, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := PCap.insertCup hd n X
          refine ⟨.bendFront c1, ?_, by rw [c3]; rfl⟩
          rw [c2]
          exact (traceApply_pre [Step.compR, Step.tens_l] _ _ _).symm

/-- The construction (C1) version of `PCap.insertCup`. -/
theorem PCapB.insertCup : ∀ {b : Body W A} {P : List Step} {pp : A}, PCapB b P pp → ∀ (n : ℕ) (X : List W),
    PCapB (b.insertCup K n X) (Body.insT K b n X P) pp ∧ Body.insT K b n X P = traceApply (Body.insTrace K b n) P ∧
      Body.insId K b n X P = none
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        obtain ⟨c1, c2, c3⟩ := PCap.insertCup hd n X
        exact ⟨.disc c1, by rw [c2]; exact (traceApply_pre [Step.tens_l] _ _ _).symm, by rw [c3]; rfl⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        exact ⟨.disc hd, (traceApply_not_pre (pre := [Step.tens_r]) _ (fun q' h => by simp at h)).symm, by simp⟩
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        exact ⟨.discR hr, (traceApply_not_pre (pre := [Step.tens_l]) _ (fun q' h => by simp at h)).symm, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := PCapB.insertCup hr _ X
        exact ⟨.discR c1, by rw [c2]; exact (traceApply_pre [Step.tens_r] _ _ _).symm, by rw [c3]; rfl⟩
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_true]
        exact ⟨.legR (.discR (.legR hr)), by rw [traceApply_nil]; rfl, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insTrace, Body.insId, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := PCapB.insertCup hr (n - w.length) X
        exact ⟨.legR c1, by rw [c2]; exact (traceApply_pre [Step.tens_r] _ _ _).symm, by rw [c3]; rfl⟩
end

mutual
/-- **Every part of a pairing after a cup is placed** is a moved one. -/
theorem PCap.of_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W) {Q : List Step} {pp : A},
    PCap (d.insertCup K n X) Q pp → ∃ P, PCap d P pp ∧ Q = Disc.insT K d n X P
  | d, n, X, Q, pp, h => by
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
              obtain ⟨P, hP, rfl⟩ := PCapB.of_insertCup b n X hb
              exact ⟨P, .body hP, by simp [Disc.insT, h0, h1]⟩
          | some l' =>
              rcases h with _ | _ | ⟨hb⟩
              obtain ⟨P, hP, rfl⟩ := PCapB.of_insertCup b n X hb
              exact ⟨_, .bodyL hP, by simp [Disc.insT, h0, h1]⟩
      | .wrap p Y chi d, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | ⟨hd⟩
          obtain ⟨P, hP, rfl⟩ := PCap.of_insertCup d (n - Y.length) X hd
          exact ⟨_, .wrap hP, by simp [Disc.insT, h0, h1]⟩
      | .bend Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | ⟨hd⟩
          cases hd
      | .pairing d L Y R pp', h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, h0, h1, h2, ite_false, ite_true] at h
            rcases h with _ | _ | _ | _ | ⟨hd⟩
            · exact ⟨_, .pair, by simp [Disc.insT, h0, h1]⟩
            obtain ⟨P, hP, rfl⟩ := PCap.of_insertCup d n X hd
            exact ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
          · simp only [Disc.insertCup, h0, h1, h2, ite_false] at h
            rcases h with _ | _ | _ | _ | ⟨hd⟩
            · exact ⟨_, .pair, by simp [Disc.insT, h0, h1]⟩
            obtain ⟨P, hP, rfl⟩ := PCap.of_insertCup d (n + 2 * Y.length) X hd
            exact ⟨_, .pairing hP, by simp [Disc.insT, h0, h1, h2]⟩
      | .bendFront q d Y, h1 =>
          simp only [Disc.insertCup, h0, h1, ite_false] at h
          rcases h with _ | _ | _ | _ | _ | ⟨hd⟩
          obtain ⟨P, hP, rfl⟩ := PCap.of_insertCup d n X hd
          exact ⟨_, .bendFront hP, by simp [Disc.insT, h0, h1]⟩

/-- The construction (C1) version of `PCap.of_insertCup`. -/
theorem PCapB.of_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W) {Q : List Step} {pp : A},
    PCapB (b.insertCup K n X) Q pp → ∃ P, PCapB b P pp ∧ Q = Body.insT K b n X P
  | .nil, n, X, Q, pp, h => by
      simp only [Body.insertCup] at h
      rcases h with ⟨hd⟩ | ⟨hb⟩
      · cases hd
      · cases hb
  | .disc d r, n, X, Q, pp, h => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · obtain ⟨P, hP, rfl⟩ := PCap.of_insertCup d n X hd
          exact ⟨_, .disc hP, by simp [Body.insT, h0]⟩
        · exact ⟨_, .discR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with ⟨hd⟩ | ⟨hb⟩
        · exact ⟨_, .disc hd, by simp [Body.insT, h0]⟩
        · obtain ⟨P, hP, rfl⟩ := PCapB.of_insertCup r _ X hb
          exact ⟨_, .discR hP, by simp [Body.insT, h0]⟩
  | .leg w r, n, X, Q, pp, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, h0, ite_true] at h
        rcases h with _ | _ | ⟨hb⟩
        rcases hb with ⟨hd⟩ | ⟨hb⟩
        · cases hd
        · rcases hb with _ | _ | ⟨hb⟩
          exact ⟨_, .legR hb, by simp [Body.insT, h0]⟩
      · simp only [Body.insertCup, h0, ite_false] at h
        rcases h with _ | _ | ⟨hb⟩
        obtain ⟨P, hP, rfl⟩ := PCapB.of_insertCup r (n - w.length) X hb
        exact ⟨_, .legR hP, by simp [Body.insT, h0]⟩
end

mutual
/-- **A pairing of the family gives the path of its part.** -/
theorem PCap.of_family : ∀ (d : Disc W A) {d' : Disc W A} {L Y R : List W} {pp : A} {p : List Step},
    (Disc.pairing d' L Y R pp, p) ∈ d.family → PCap d (p ++ pairPartSteps) pp
  | .local q none bd, d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨h, -⟩ | h
      · cases h
      · exact .body (PCapB.of_family bd h)
  | .local q (some l') bd, d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .bodyL (PCapB.of_family bd he)
  | .wrap q Z chi d, d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .wrap (PCap.of_family d he)
  | .bend Z, d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
      exact absurd h.1 (by simp)
  | .pairing d L' Z R' pp', d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, rfl⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h; exact .pair
      · exact .pairing (PCap.of_family d he)
  | .bendFront q d Z, d', L, Y, R, pp, p, h => by
      simp only [Disc.family, List.mem_cons, Prod.mk.injEq, List.mem_map] at h
      rcases h with ⟨h, -⟩ | ⟨⟨e1, e2⟩, he, rfl, rfl⟩
      · cases h
      · exact .bendFront (PCap.of_family d he)

/-- The construction (C1) version of `PCap.of_family`. -/
theorem PCapB.of_family : ∀ (bd : Body W A) {d' : Disc W A} {L Y R : List W} {pp : A} {p : List Step},
    (Disc.pairing d' L Y R pp, p) ∈ bd.family → PCapB bd (p ++ pairPartSteps) pp
  | .nil, d', L, Y, R, pp, p, h => by simp [Body.family] at h
  | .disc d r, d', L, Y, R, pp, p, h => by
      simp only [Body.family, List.mem_append, List.mem_map] at h
      rcases h with ⟨⟨e1, e2⟩, he, h⟩ | ⟨⟨e1, e2⟩, he, h⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .disc (PCap.of_family d he)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .discR (PCapB.of_family r he)
  | .leg w r, d', L, Y, R, pp, p, h => by
      simp only [Body.family, List.mem_map] at h
      obtain ⟨⟨e1, e2⟩, he, h⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact .legR (PCapB.of_family r he)
end

end SymPlGH.Paper.Section14Composite
