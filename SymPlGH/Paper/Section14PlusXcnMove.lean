module

public import SymPlGH.Paper.Section14PlusXcnPack

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {W A : Type} {K : Kinds W A}

mutual
/-- A path to a wrap in the family. -/
inductive XcnWrap : Disc W A → List Step → Prop
  | here {p Y : List W} {chi : Term W A} {d : Disc W A} : XcnWrap (.wrap p Y chi d) []
  | body {p : List W} {b : Body W A} {P : List Step} : XcnWrapB b P → XcnWrap (.local p none b) P
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} :
      XcnWrapB b P → XcnWrap (.local p (some l) b) (Step.compR :: P)
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} :
      XcnWrap d P → XcnWrap (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P)
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} :
      XcnWrap d P → XcnWrap (.pairing d L Y R pp) (Step.compL :: P)
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} :
      XcnWrap d P → XcnWrap (.bendFront p d Y) (Step.compR :: Step.tens_l :: P)

/-- The construction (C1) version of `XcnWrap`. -/
inductive XcnWrapB : Body W A → List Step → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} : XcnWrap d P → XcnWrapB (.disc d r) (Step.tens_l :: P)
  | discR {d : Disc W A} {r : Body W A} {P : List Step} :
      XcnWrapB r P → XcnWrapB (.disc d r) (Step.tens_r :: P)
  | legR {w : List W} {r : Body W A} {P : List Step} :
      XcnWrapB r P → XcnWrapB (.leg w r) (Step.tens_r :: P)
end

mutual
theorem XcnWrap.step : ∀ {d : Disc W A} {P : List Step}, XcnWrap d P → ∀ (n : ℕ) (X : List W),
    XcnWrap (d.insertCup K n X) (d.insPos K n X P) ∧
      Disc.insT K d n X (P ++ [Step.compL,Step.tens_r]) = d.insPos K n X P ++ [Step.compL,Step.tens_r] ∧
      Disc.insId K d n X (P ++ [Step.compL,Step.tens_r]) = none
  | d, P, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insT_ends d n X _ h01, insertCup_ends d n X h01, Disc.insId_ends d n X _ h01]
        rcases h01 with h0 | ⟨h0,h1⟩
        · rw [insPos_start d n X P h0]
          simp only [h0, ite_true, List.cons_append, List.nil_append]
          exact ⟨.body (.discR (.disc h)), by trivial, by simp⟩
        · rw [insPos_end d n X P h0 h1]
          simp only [h0, ite_false]
          exact ⟨.body (.disc h), by trivial, by simp⟩
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .wrap p Y chi d, _, .here, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, h0, h1, ite_false, List.nil_append]
          exact ⟨.here, by trivial, by simp⟩
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := XcnWrapB.step hb n X
          exact ⟨.body c1, c2, c3⟩
      | .local p (some l') b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := XcnWrapB.step hb n X
          exact ⟨.bodyL c1, by rw [c2], by rw [c3]; rfl⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := XcnWrap.step hd (n - Y.length) X
          refine ⟨.wrap c1, ?_, by rw [c3]; rfl⟩
          rw [c2]
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, h2, ite_false, ite_true]
            obtain ⟨c1, c2, c3⟩ := XcnWrap.step hd n X
            exact ⟨.pairing c1, by rw [c2], by rw [c3]; rfl⟩
          · simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, h2, ite_false]
            obtain ⟨c1, c2, c3⟩ := XcnWrap.step hd (n + 2 * Y.length) X
            exact ⟨.pairing c1, by rw [c2], by rw [c3]; rfl⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insT, Disc.insPos, Disc.insId, List.cons_append, List.nil_append, h0, h1, ite_false]
          obtain ⟨c1, c2, c3⟩ := XcnWrap.step hd n X
          refine ⟨.bendFront c1, ?_, by rw [c3]; rfl⟩
          rw [c2]

theorem XcnWrapB.step : ∀ {b : Body W A} {P : List Step}, XcnWrapB b P → ∀ (n : ℕ) (X : List W),
    XcnWrapB (b.insertCup K n X) (b.insPos K n X P) ∧
      Body.insT K b n X (P ++ [Step.compL,Step.tens_r]) = b.insPos K n X P ++ [Step.compL,Step.tens_r] ∧
      Body.insId K b n X (P ++ [Step.compL,Step.tens_r]) = none
  | .disc d r, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_true]
        obtain ⟨c1, c2, c3⟩ := XcnWrap.step hd n X
        exact ⟨.disc c1, by rw [c2], by rw [c3]; rfl⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_false]
        exact ⟨.disc hd, by trivial, by simp⟩
  | .disc d r, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_true]
        exact ⟨.discR hr, by trivial, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := XcnWrapB.step hr _ X
        exact ⟨.discR c1, by rw [c2], by rw [c3]; rfl⟩
  | .leg w r, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_true]
        exact ⟨.legR (.discR (.legR hr)), by trivial, by simp⟩
      · simp only [Body.insertCup, Body.insT, Body.insPos, Body.insId, List.cons_append, h0, ite_false]
        obtain ⟨c1, c2, c3⟩ := XcnWrapB.step hr (n - w.length) X
        exact ⟨.legR c1, by rw [c2], by rw [c3]; rfl⟩
end


end SymPlGH.Paper.Section14Composite
