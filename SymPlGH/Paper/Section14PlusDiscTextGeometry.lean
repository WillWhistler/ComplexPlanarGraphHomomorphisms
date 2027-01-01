module

public import SymPlGH.Paper.Section14CompositeInsertBlocks

/-!
# The strings of the wraps and bends of a disc, and where they go when a cup is placed (Lemma 14.36)

In the proof of Lemma 14.36, Rule 2 reads, for a disc made by a wrap (C2), the bijection `a_o` at the occurrence `o`
at the right end of the string that wraps. A string that wraps is the string of a node of the program; the occurrence
is read off the expansion `D⁺`. We keep, beside the family of discs of a disc, a list of **entries**: a position of
the family, the string of the disc there, and a key. The discs that carry a string are the wraps and the bends
(`Disc.str`): a cup placed between the two legs of a bend makes the bend wrap the new bend, with the same string.

* `Disc.str`: the string of a wrap or of a bend;
* `FamCovered`: every wrap and every bend of a family has an entry at its position with its string;
* `Disc.insPos`, `Disc.insNew`: the position of an old disc, and that of the new bend, after a cup is placed
  (`Disc.insertCup`);
* `Disc.family_insertCup`: **every wrap and bend after a cup is placed is the new bend or an old wrap or bend at the
  moved position, with the same string**;
* `insE`, `insCupsE`: the entries after a cup, after the cups of the blocks of a string (`Disc.insertCups`);
  `famCovered_insertCup`, `famCovered_insertCups`, and the keys of the new entries (`insCupsE_keys`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

/-- **The string of a disc**: that of a wrap (C2), or the string `Y` of a bend with the front `Y Y^∨`. -/
def Disc.str : Disc W A → Option (List W)
  | .wrap _ X _ _ => some X
  | .bend Y => some Y
  | _ => none

/-- **A list of entries covers a family**: every wrap and every bend of the family has an entry at its position with
its string. -/
def FamCovered {κ : Type} (fam : List (Disc W A × List Step)) (es : List (List Step × List W × κ)) : Prop :=
  ∀ e ∈ fam, ∀ S, e.1.str = some S → ∃ k, (e.2, S, k) ∈ es

variable (K : Kinds W A)

mutual
/-- **The position of a disc after a cup is placed** at the position `n` of the front (`Disc.insertCup`). -/
def Disc.insPos : Disc W A → ℕ → List W → List Step → List Step
  | .local p lam b, n, X, q =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ q
      else if (Disc.front K (.local p lam b)).length ≤ n then Step.tens_l :: q
      else match lam, q with
        | none, q => Body.insPos b n X q
        | some _, Step.compR :: q' => Step.compR :: Body.insPos b n X q'
        | some _, q => q
  | .wrap p Y chi d, n, X, q =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ q
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then Step.tens_l :: q
      else match q with
        | Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: q' =>
            [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Disc.insPos d (n - Y.length) X q'
        | q => q
  | .bend Y, n, _, q =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ q
      else if (Disc.front K (.bend (A := A) Y)).length ≤ n then Step.tens_l :: q
      else q
  | .pairing d L Y R pp, n, X, q =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ q
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then Step.tens_l :: q
      else match q with
        | Step.compL :: q' =>
            if n ≤ L.length then Step.compL :: Disc.insPos d n X q'
            else Step.compL :: Disc.insPos d (n + 2 * Y.length) X q'
        | q => q
  | .bendFront p d Y, n, X, q =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ q
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then Step.tens_l :: q
      else match q with
        | Step.compR :: Step.tens_l :: q' => Step.compR :: Step.tens_l :: Disc.insPos d n X q'
        | q => q

/-- The position of a disc of a construction (C1) after a cup is placed in its front (`Body.insertCup`). -/
def Body.insPos : Body W A → ℕ → List W → List Step → List Step
  | .nil, _, _, q => q
  | .disc d r, n, X, q =>
      if n ≤ (Disc.front K d).length then
        match q with
        | Step.tens_l :: q' => Step.tens_l :: Disc.insPos d n X q'
        | q => q
      else
        match q with
        | Step.tens_r :: q' => Step.tens_r :: Body.insPos r (n - (Disc.front K d).length) X q'
        | q => q
  | .leg w r, n, X, q =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then
        match q with
        | Step.tens_r :: q' => Step.tens_r :: Step.tens_r :: Step.tens_r :: q'
        | q => q
      else
        match q with
        | Step.tens_r :: q' => Step.tens_r :: Body.insPos r (n - w.length) X q'
        | q => q
end

mutual
/-- **The position of the new bend** after a cup is placed at the position `n` of the front. -/
def Disc.insNew : Disc W A → ℕ → List W → List Step
  | .local p lam b, n, X =>
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.local p lam b)).length ≤ n then [Step.tens_r, Step.tens_l]
      else match lam with
        | none => Body.insNew b n X
        | some _ => Step.compR :: Body.insNew b n X
  | .wrap p Y chi d, n, X =>
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then [Step.tens_r, Step.tens_l]
      else [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Disc.insNew d (n - Y.length) X
  | .bend Y, n, _ =>
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.bend (A := A) Y)).length ≤ n then [Step.tens_r, Step.tens_l]
      else [Step.compR, Step.compR, Step.tens_r, Step.tens_l]
  | .pairing d L Y R pp, n, X =>
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then [Step.tens_r, Step.tens_l]
      else if n ≤ L.length then Step.compL :: Disc.insNew d n X
      else Step.compL :: Disc.insNew d (n + 2 * Y.length) X
  | .bendFront p d Y, n, X =>
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then [Step.tens_r, Step.tens_l]
      else Step.compR :: Step.tens_l :: Disc.insNew d n X

/-- The position of the new bend after a cup is placed in the front of a construction (C1). -/
def Body.insNew : Body W A → ℕ → List W → List Step
  | .nil, _, _ => [Step.tens_l]
  | .disc d r, n, X =>
      if n ≤ (Disc.front K d).length then Step.tens_l :: Disc.insNew d n X
      else Step.tens_r :: Body.insNew r (n - (Disc.front K d).length) X
  | .leg w r, n, X =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then [Step.tens_r, Step.tens_l]
      else Step.tens_r :: Body.insNew r (n - w.length) X
end

/-- The statement of `Disc.family_insertCup` for a disc. -/
def InsFamD (d : Disc W A) (n : ℕ) (X : List W) : Prop :=
  ∀ e ∈ (d.insertCup K n X).family, ∀ S, e.1.str = some S →
    (e.2 = d.insNew K n X ∧ S = X) ∨ ∃ e' ∈ d.family, e.2 = d.insPos K n X e'.2 ∧ e'.1.str = some S

/-- The statement of `Disc.family_insertCup` for a construction (C1). -/
def InsFamB (b : Body W A) (n : ℕ) (X : List W) : Prop :=
  ∀ e ∈ (b.insertCup K n X).family, ∀ S, e.1.str = some S →
    (e.2 = b.insNew K n X ∧ S = X) ∨ ∃ e' ∈ b.family, e.2 = b.insPos K n X e'.2 ∧ e'.1.str = some S

variable {K}

theorem insNew_local (p : List W) (lam : Option (Term W A)) (b : Body W A) (n : ℕ) (X : List W) :
    Disc.insNew K (.local p lam b) n X =
      if n = 0 then [Step.tens_l]
      else if (Disc.front K (.local p lam b)).length ≤ n then [Step.tens_r, Step.tens_l]
      else match lam with
        | none => Body.insNew K b n X
        | some _ => Step.compR :: Body.insNew K b n X := by
  cases lam <;> rfl

theorem insPos_local_none (p : List W) (b : Body W A) (n : ℕ) (X : List W) (q : List Step)
    (h0 : ¬ n = 0) (h1 : ¬ (Disc.front K (.local p none b)).length ≤ n) :
    Disc.insPos K (.local p none b) n X q = Body.insPos K b n X q := by
  show (if n = 0 then _ else if _ then _ else _) = _
  rw [if_neg h0, if_neg h1]

theorem insPos_local_some (p : List W) (l : Term W A) (b : Body W A) (n : ℕ) (X : List W) (q : List Step)
    (h0 : ¬ n = 0) (h1 : ¬ (Disc.front K (.local p (some l) b)).length ≤ n) :
    Disc.insPos K (.local p (some l) b) n X (Step.compR :: q) = Step.compR :: Body.insPos K b n X q := by
  show (if n = 0 then _ else if _ then _ else _) = _
  rw [if_neg h0, if_neg h1]

theorem insPos_start (d : Disc W A) (n : ℕ) (X : List W) (q : List Step) (h0 : n = 0) :
    Disc.insPos K d n X q = [Step.tens_r, Step.tens_l] ++ q := by
  cases d with
  | «local» p lam b => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | wrap p Y chi d => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bend Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | pairing d L Y R pp => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bendFront p d Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]

theorem insNew_start (d : Disc W A) (n : ℕ) (X : List W) (h0 : n = 0) :
    Disc.insNew K d n X = [Step.tens_l] := by
  cases d with
  | «local» p lam b => rw [insNew_local, if_pos h0]
  | wrap p Y chi d => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bend Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | pairing d L Y R pp => show (if n = 0 then _ else _) = _; rw [if_pos h0]
  | bendFront p d Y => show (if n = 0 then _ else _) = _; rw [if_pos h0]

theorem insPos_end (d : Disc W A) (n : ℕ) (X : List W) (q : List Step) (h0 : ¬ n = 0)
    (h1 : (Disc.front K d).length ≤ n) : Disc.insPos K d n X q = Step.tens_l :: q := by
  cases d with
  | «local» p lam b => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | wrap p Y chi d => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bend Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | pairing d L Y R pp => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bendFront p d Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]

theorem insNew_end (d : Disc W A) (n : ℕ) (X : List W) (h0 : ¬ n = 0)
    (h1 : (Disc.front K d).length ≤ n) : Disc.insNew K d n X = [Step.tens_r, Step.tens_l] := by
  cases d with
  | «local» p lam b => rw [insNew_local, if_neg h0, if_pos h1]
  | wrap p Y chi d => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bend Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | pairing d L Y R pp => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]
  | bendFront p d Y => show (if n = 0 then _ else if _ then _ else _) = _; rw [if_neg h0, if_pos h1]

theorem family_start (d : Disc W A) (p X : List W) :
    (Disc.local p none (.disc (.bend X) (.disc d .nil))).family =
      (Disc.local p none (.disc (.bend X) (.disc d .nil)), []) :: (Disc.bend X, [Step.tens_l]) ::
        d.family.map fun e => (e.1, Step.tens_r :: Step.tens_l :: e.2) := by
  simp [Disc.family, Body.family, Function.comp_def]

theorem family_end (d : Disc W A) (p X : List W) :
    (Disc.local p none (.disc d (.disc (.bend X) .nil))).family =
      (Disc.local p none (.disc d (.disc (.bend X) .nil)), []) ::
        (d.family.map fun e => (e.1, Step.tens_l :: e.2)) ++ [(Disc.bend X, [Step.tens_r, Step.tens_l])] := by
  simp [Disc.family, Body.family]

/-- At the start of the front: the new bend first, then the old disc. -/
theorem insFam_start {d : Disc W A} {p : List W} {X : List W} {e : Disc W A × List Step}
    (he : e ∈ (Disc.local p none (.disc (.bend X) (.disc d .nil))).family) {S : List W} (hS : e.1.str = some S) :
    (e.2 = [Step.tens_l] ∧ S = X) ∨ ∃ e' ∈ d.family, e.2 = [Step.tens_r, Step.tens_l] ++ e'.2 ∧ e'.1.str = some S := by
  rw [family_start] at he
  simp only [List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨e', he', rfl⟩
  · simp [Disc.str] at hS
  · simp only [Disc.str, Option.some.injEq] at hS
    exact Or.inl ⟨rfl, hS.symm⟩
  · exact Or.inr ⟨e', he', rfl, hS⟩

/-- At the end of the front: the old disc first, then the new bend. -/
theorem insFam_end {d : Disc W A} {p : List W} {X : List W} {e : Disc W A × List Step}
    (he : e ∈ (Disc.local p none (.disc d (.disc (.bend X) .nil))).family) {S : List W} (hS : e.1.str = some S) :
    (e.2 = [Step.tens_r, Step.tens_l] ∧ S = X) ∨ ∃ e' ∈ d.family, e.2 = Step.tens_l :: e'.2 ∧ e'.1.str = some S := by
  rw [family_end] at he
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at he
  rcases he with (rfl | ⟨e', he', rfl⟩) | rfl
  · simp [Disc.str] at hS
  · exact Or.inr ⟨e', he', rfl, hS⟩
  · simp only [Disc.str, Option.some.injEq] at hS
    exact Or.inl ⟨rfl, hS.symm⟩

/-- The two ends of the front, for any disc. -/
theorem insFam_ends {d : Disc W A} {n : ℕ} {X : List W} {e : Disc W A × List Step} {S : List W}
    (hS : e.1.str = some S) (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n))
    (he : e ∈ (if n = 0 then Disc.local d.port none (.disc (.bend X) (.disc d .nil))
      else Disc.local d.port none (.disc d (.disc (.bend X) .nil))).family) :
    (e.2 = d.insNew K n X ∧ S = X) ∨ ∃ e' ∈ d.family, e.2 = d.insPos K n X e'.2 ∧ e'.1.str = some S := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · rw [if_pos h0] at he
    rcases insFam_start he hS with h | ⟨e', he', h1, h2⟩
    · exact Or.inl ⟨by rw [h.1, insNew_start d n X h0], h.2⟩
    · exact Or.inr ⟨e', he', by rw [h1, insPos_start d n X _ h0], h2⟩
  · rw [if_neg h0] at he
    rcases insFam_end he hS with h | ⟨e', he', h3, h4⟩
    · exact Or.inl ⟨by rw [h.1, insNew_end d n X h0 h1], h.2⟩
    · exact Or.inr ⟨e', he', by rw [h3, insPos_end d n X _ h0 h1], h4⟩

/-- The insertion at an end of the front joins the disc and the new bend. -/
theorem insertCup_ends (d : Disc W A) (n : ℕ) (X : List W)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) :
    d.insertCup K n X = if n = 0 then Disc.local d.port none (.disc (.bend X) (.disc d .nil))
      else Disc.local d.port none (.disc d (.disc (.bend X) .nil)) := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · cases d <;> simp [Disc.insertCup, h0, Disc.port]
  · cases d <;> simp only [Disc.insertCup, if_neg h0, if_pos h1, Disc.port]

mutual
/-- **Every wrap and every bend after a cup is placed** is the new bend, with the string of the cup, or an old wrap or
bend at its moved position, with its string. -/
theorem Disc.family_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W), InsFamD K d n X
  | d, n, X => by
      intro e he S hS
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01] at he
        exact insFam_ends hS h01 he
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1, he with
      | .local p none b, h1, he =>
          simp only [Disc.insertCup, h0, h1, if_false, Disc.family, List.mem_cons] at he
          rcases he with rfl | he
          · simp [Disc.str] at hS
          rcases Body.family_insertCup b n X e he S hS with h | ⟨e', he', h3, h4⟩
          · exact Or.inl ⟨by rw [h.1, insNew_local, if_neg h0, if_neg h1], h.2⟩
          · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', by rw [h3, insPos_local_none p b n X _ h0 h1], h4⟩
      | .local p (some l) b, h1, he =>
          simp only [Disc.insertCup, h0, h1, if_false, Disc.family, List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e₀, he₀, rfl⟩
          · simp [Disc.str] at hS
          rcases Body.family_insertCup b n X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
          · exact Or.inl ⟨by rw [insNew_local, if_neg h0, if_neg h1, ← h.1], h.2⟩
          · refine Or.inr ⟨(e'.1, Step.compR :: e'.2),
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
            show Step.compR :: e₀.2 = _
            rw [insPos_local_some p l b n X _ h0 h1, h3]
      | .wrap p Y chi d, h1, he =>
          simp only [Disc.insertCup, h0, h1, if_false, Disc.family, List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e₀, he₀, rfl⟩
          · refine Or.inr ⟨(.wrap p Y chi d, []), List.mem_cons_self, ?_, hS⟩
            show [] = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1]
          rcases Disc.family_insertCup d (n - Y.length) X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
          · refine Or.inl ⟨?_, h.2⟩
            show _ = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1, ← h.1]
          · refine Or.inr ⟨(e'.1, [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e'.2),
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
            show [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ e₀.2 =
              (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1, h3]
            rfl
      | .bend Y, h1, he =>
          simp only [Disc.insertCup, h0, h1, if_false, Disc.family, List.mem_cons, List.mem_map,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | ⟨e₀, rfl, rfl⟩
          · refine Or.inr ⟨(.bend Y, []), List.mem_singleton_self _, ?_, hS⟩
            show [] = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1]
          · simp only [Disc.str, Option.some.injEq] at hS
            refine Or.inl ⟨?_, hS.symm⟩
            show _ = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1]
            rfl
      | .pairing d L Y R pp, h1, he =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, h0, h1, h2, if_false, if_true, Disc.family, List.mem_cons,
              List.mem_map] at he
            rcases he with rfl | ⟨e₀, he₀, rfl⟩
            · simp [Disc.str] at hS
            rcases Disc.family_insertCup d n X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
            · refine Or.inl ⟨?_, h.2⟩
              show _ = (if n = 0 then _ else if _ then _ else if _ then _ else _)
              rw [if_neg h0, if_neg h1, if_pos h2, ← h.1]
            · refine Or.inr ⟨(e'.1, Step.compL :: e'.2),
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
              show Step.compL :: e₀.2 = (if n = 0 then _ else if _ then _ else _)
              rw [if_neg h0, if_neg h1]
              simp only [if_pos h2, h3]
          · simp only [Disc.insertCup, h0, h1, h2, if_false, Disc.family, List.mem_cons, List.mem_map] at he
            rcases he with rfl | ⟨e₀, he₀, rfl⟩
            · simp [Disc.str] at hS
            rcases Disc.family_insertCup d (n + 2 * Y.length) X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
            · refine Or.inl ⟨?_, h.2⟩
              show _ = (if n = 0 then _ else if _ then _ else if _ then _ else _)
              rw [if_neg h0, if_neg h1, if_neg h2, ← h.1]
            · refine Or.inr ⟨(e'.1, Step.compL :: e'.2),
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
              show Step.compL :: e₀.2 = (if n = 0 then _ else if _ then _ else _)
              rw [if_neg h0, if_neg h1]
              simp only [if_neg h2, h3]
      | .bendFront p d Y, h1, he =>
          simp only [Disc.insertCup, h0, h1, if_false, Disc.family, List.mem_cons, List.mem_map] at he
          rcases he with rfl | ⟨e₀, he₀, rfl⟩
          · simp [Disc.str] at hS
          rcases Disc.family_insertCup d n X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
          · refine Or.inl ⟨?_, h.2⟩
            show _ = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1, ← h.1]
          · refine Or.inr ⟨(e'.1, Step.compR :: Step.tens_l :: e'.2),
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
            show Step.compR :: Step.tens_l :: e₀.2 = (if n = 0 then _ else if _ then _ else _)
            rw [if_neg h0, if_neg h1, h3]

/-- The construction (C1) version of `Disc.family_insertCup`. -/
theorem Body.family_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), InsFamB K b n X
  | .nil, n, X => by
      intro e he S hS
      simp only [Body.insertCup, Body.family, Disc.family, List.map_cons, List.map_nil, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      simp only [Disc.str, Option.some.injEq] at hS
      exact Or.inl ⟨rfl, hS.symm⟩
  | .disc d r, n, X => by
      intro e he S hS
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, h0, if_true, Body.family, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · rcases Disc.family_insertCup d n X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
          · refine Or.inl ⟨?_, h.2⟩
            show _ = (if _ then _ else _)
            rw [if_pos h0, ← h.1]
          · refine Or.inr ⟨(e'.1, Step.tens_l :: e'.2),
              List.mem_append_left _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
            show Step.tens_l :: e₀.2 = (if _ then _ else _)
            rw [if_pos h0, h3]
        · refine Or.inr ⟨(e₀.1, Step.tens_r :: e₀.2),
            List.mem_append_right _ (List.mem_map.mpr ⟨e₀, he₀, rfl⟩), ?_, hS⟩
          show Step.tens_r :: e₀.2 = (if _ then _ else _)
          rw [if_pos h0]
      · simp only [Body.insertCup, h0, if_false, Body.family, List.mem_append, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
        · refine Or.inr ⟨(e₀.1, Step.tens_l :: e₀.2),
            List.mem_append_left _ (List.mem_map.mpr ⟨e₀, he₀, rfl⟩), ?_, hS⟩
          show Step.tens_l :: e₀.2 = (if _ then _ else _)
          rw [if_neg h0]
        · rcases Body.family_insertCup r (n - (Disc.front K d).length) X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
          · refine Or.inl ⟨?_, h.2⟩
            show _ = (if _ then _ else _)
            rw [if_neg h0, ← h.1]
          · refine Or.inr ⟨(e'.1, Step.tens_r :: e'.2),
              List.mem_append_right _ (List.mem_map.mpr ⟨e', he', rfl⟩), ?_, h4⟩
            show Step.tens_r :: e₀.2 = (if _ then _ else _)
            rw [if_neg h0, h3]
  | .leg w r, n, X => by
      intro e he S hS
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · have hf : (Body.insertCup K (.leg w r) n X).family =
            (Disc.bend X, [Step.tens_r, Step.tens_l]) ::
              r.family.map fun e => (e.1, Step.tens_r :: Step.tens_r :: Step.tens_r :: e.2) := by
          simp [Body.insertCup, h0, Body.family, Disc.family, Function.comp_def]
        rw [hf] at he
        simp only [List.mem_cons, List.mem_map] at he
        rcases he with rfl | ⟨e₀, he₀, rfl⟩
        · simp only [Disc.str, Option.some.injEq] at hS
          refine Or.inl ⟨?_, hS.symm⟩
          show _ = (if _ then _ else _)
          rw [if_pos h0]
        · refine Or.inr ⟨(e₀.1, Step.tens_r :: e₀.2), List.mem_map.mpr ⟨e₀, he₀, rfl⟩, ?_, hS⟩
          show _ = (if _ then _ else _)
          rw [if_pos h0]
      · simp only [Body.insertCup, h0, if_false, Body.family, List.mem_map] at he
        obtain ⟨e₀, he₀, rfl⟩ := he
        rcases Body.family_insertCup r (n - w.length) X e₀ he₀ S hS with h | ⟨e', he', h3, h4⟩
        · refine Or.inl ⟨?_, h.2⟩
          show _ = (if _ then _ else _)
          rw [if_neg h0, ← h.1]
        · refine Or.inr ⟨(e'.1, Step.tens_r :: e'.2), List.mem_map.mpr ⟨e', he', rfl⟩, ?_, h4⟩
          show Step.tens_r :: e₀.2 = (if _ then _ else _)
          rw [if_neg h0, h3]
end

/-! ## The entries after a cup, and after the cups of the blocks of a string -/

section Entries

variable {κ : Type}

variable (K) in
/-- **The entries after a cup of `X` is placed** at the position `n`: the new bend with the key `k`, and the old
entries at their moved positions. -/
def insE (d : Disc W A) (n : ℕ) (X : List W) (k : κ) (es : List (List Step × List W × κ)) :
    List (List Step × List W × κ) :=
  (d.insNew K n X, X, k) :: es.map fun x => (d.insPos K n X x.1, x.2)

/-- **After a cup is placed the entries still cover the family.** -/
theorem famCovered_insertCup {d : Disc W A} {n : ℕ} {X : List W} {k : κ} {es : List (List Step × List W × κ)}
    (h : FamCovered d.family es) : FamCovered (d.insertCup K n X).family (insE K d n X k es) := by
  intro e he S hS
  rcases Disc.family_insertCup d n X e he S hS with ⟨h1, h2⟩ | ⟨e', he', h1, h2⟩
  · exact ⟨k, by rw [h1, h2]; exact List.mem_cons_self⟩
  · obtain ⟨k', hk'⟩ := h e' he' S h2
    exact ⟨k', List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hk', by rw [h1]⟩)⟩

variable (K) in
/-- **The entries after the cups of the blocks `Xs` are placed** at the position `n` (`Disc.insertCups`), the block
number `j` with the key `kf j`. -/
def insCupsE : Disc W A → ℕ → List (List W) → (ℕ → κ) → List (List Step × List W × κ) →
    List (List Step × List W × κ)
  | _, _, [], _, es => es
  | d, n, X :: Xs, kf, es => insCupsE (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1)) (insE K d n X (kf 0) es)

/-- **After the cups of the blocks are placed the entries still cover the family.** -/
theorem famCovered_insertCups : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → κ)
    (es : List (List Step × List W × κ)), FamCovered d.family es →
      FamCovered (d.insertCups K n Xs).family (insCupsE K d n Xs kf es)
  | _, _, [], _, _, h => h
  | _, _, _ :: Xs, _, _, h => famCovered_insertCups _ _ Xs _ _ (famCovered_insertCup h)

/-- **The strings and keys of the entries after the cups**: those of the old entries, and the block number `j` with
the key `kf j`. -/
theorem insCupsE_keys : ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → κ)
    (es : List (List Step × List W × κ)), ∀ x ∈ insCupsE K d n Xs kf es,
      (∃ y ∈ es, x.2 = y.2) ∨ ∃ j, ∃ hj : j < Xs.length, x.2 = (Xs[j], kf j)
  | _, _, [], _, _, x, hx => Or.inl ⟨x, hx, rfl⟩
  | d, n, X :: Xs, kf, es, x, hx => by
      rcases insCupsE_keys _ _ Xs _ _ x hx with ⟨y, hy, hxy⟩ | ⟨j, hj, hx'⟩
      · simp only [insE, List.mem_cons, List.mem_map] at hy
        rcases hy with rfl | ⟨z, hz, rfl⟩
        · exact Or.inr ⟨0, by simp, by rw [hxy]; rfl⟩
        · exact Or.inl ⟨z, hz, hxy⟩
      · exact Or.inr ⟨j + 1, by simp; omega, by rw [hx']; rfl⟩

end Entries

end SymPlGH.Paper.Section14Composite
