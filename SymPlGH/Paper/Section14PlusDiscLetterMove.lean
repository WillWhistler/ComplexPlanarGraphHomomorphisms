module

public import SymPlGH.Paper.Section14PlusDiscTextGeometry

/-!
# The parts of the term of a disc after a cup is placed (Section 14.10, Lemma 14.47)

The map of letters of Lemma 14.47 reads a part of the term of a disc at a path. When a cup is placed in the front of the
disc (`Disc.insertCup`) the parts move:

* `Disc.insT`: the path of a part of the term after the cup is placed. A map of the kinds keeps its place up to the
  steps into the new constructions (`Disc.insT_atom`); in particular the cup of a bend that the new cup enters between
  its two legs becomes the cup of a wrap (C2), at the steps `[compL, tens_r]`.
* `Disc.insNew`: the new cup is the part at the position of the new bend (`Disc.insNew_sub`).
* `IdAt`: the identities on the legs of `Λ` in the front of a construction (C1) and the identities inside a local
  tensor in its port. A cup placed between two wires of a string of legs splits its identity in two
  (`Disc.insId`, `IdAt.insertCup`); every other such identity keeps its place up to `Disc.insT`.
* `KeptAt`: the parts inside a local tensor in its port and the components of a wrap or a bent front other than
  the disc inside; every cup keeps them, up to `Disc.insT` (`KeptAt.insertCup`).
* `FamDiscAt`, `Disc.insCut`: a disc of the family at a path; when the cup goes between two letters of its front it
  stays at its path with the cup placed at the cut, and otherwise it moves whole (`FamDiscAt.insertCup`).
* `insEL`, `insCupsEL`: the entries of parts after a cup, and after the cups of the blocks of a string, the kind of a
  split identity and of a whole disc with a cut being split by given rules (`SplitOK`); `insCupsEL_placed`: the entries
  keep reading the parts they name (`EntPlaced`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

/-! ## The moved paths -/

mutual
/-- **The path of a part of the term of a disc after a cup is placed** at the position `n` of the front
(`Disc.insertCup`). -/
def Disc.insT : Disc W A → ℕ → List W → List Step → List Step
  | .local p lam b, n, X, P =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ P
      else if (Disc.front K (.local p lam b)).length ≤ n then Step.tens_l :: P
      else match lam, P with
        | none, P => Body.insT b n X P
        | some _, Step.compR :: P' => Step.compR :: Body.insT b n X P'
        | some _, P => P
  | .wrap p Y chi d, n, X, P =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ P
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then Step.tens_l :: P
      else match P with
        | Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P' =>
            [Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ Disc.insT d (n - Y.length) X P'
        | P => P
  | .bend Y, n, _, P =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ P
      else if (Disc.front K (.bend (A := A) Y)).length ≤ n then Step.tens_l :: P
      else [Step.compL, Step.tens_r] ++ P
  | .pairing d L Y R pp, n, X, P =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ P
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then Step.tens_l :: P
      else match P with
        | Step.compL :: P' =>
            if n ≤ L.length then Step.compL :: Disc.insT d n X P'
            else Step.compL :: Disc.insT d (n + 2 * Y.length) X P'
        | P => P
  | .bendFront p d Y, n, X, P =>
      if n = 0 then [Step.tens_r, Step.tens_l] ++ P
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then Step.tens_l :: P
      else match P with
        | Step.compR :: Step.tens_l :: P' => Step.compR :: Step.tens_l :: Disc.insT d n X P'
        | P => P

/-- The path of a part of the term of a construction (C1) after a cup is placed in its front (`Body.insertCup`). -/
def Body.insT : Body W A → ℕ → List W → List Step → List Step
  | .nil, _, _, P => P
  | .disc d r, n, X, P =>
      if n ≤ (Disc.front K d).length then
        match P with
        | Step.tens_l :: P' => Step.tens_l :: Disc.insT d n X P'
        | P => P
      else
        match P with
        | Step.tens_r :: P' => Step.tens_r :: Body.insT r (n - (Disc.front K d).length) X P'
        | P => P
  | .leg w r, n, X, P =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then
        match P with
        | Step.tens_r :: P' => Step.tens_r :: Step.tens_r :: Step.tens_r :: P'
        | P => P
      else
        match P with
        | Step.tens_r :: P' => Step.tens_r :: Body.insT r (n - w.length) X P'
        | P => P
end

/-- The paths of the two halves of a split identity, under a prefix. -/
def preSplit (pre : List Step) (s : List Step × List Step × ℕ) : List Step × List Step × ℕ :=
  (pre ++ s.1, pre ++ s.2.1, s.2.2)

mutual
/-- **The identity split by a cup**: when the path `P` of the term of a disc names the identity of a string of legs of
`Λ` and the cup is placed between two of its wires, the paths of the two halves and the number of wires of the first
half. -/
def Disc.insId : Disc W A → ℕ → List W → List Step → Option (List Step × List Step × ℕ)
  | .local p lam b, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.local p lam b)).length ≤ n then none
      else match lam, P with
        | none, P => Body.insId b n X P
        | some _, Step.compR :: P' => (Body.insId b n X P').map (preSplit [Step.compR])
        | some _, _ => none
  | .wrap p Y chi d, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then none
      else match P with
        | Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P' =>
            (Disc.insId d (n - Y.length) X P').map (preSplit [Step.compR, Step.compR, Step.tens_r, Step.tens_l])
        | _ => none
  | .bend _, _, _, _ => none
  | .pairing d L Y R pp, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then none
      else match P with
        | Step.compL :: P' =>
            if n ≤ L.length then (Disc.insId d n X P').map (preSplit [Step.compL])
            else (Disc.insId d (n + 2 * Y.length) X P').map (preSplit [Step.compL])
        | _ => none
  | .bendFront p d Y, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then none
      else match P with
        | Step.compR :: Step.tens_l :: P' => (Disc.insId d n X P').map (preSplit [Step.compR, Step.tens_l])
        | _ => none

/-- The identity split by a cup placed in the front of a construction (C1). -/
def Body.insId : Body W A → ℕ → List W → List Step → Option (List Step × List Step × ℕ)
  | .nil, _, _, _ => none
  | .disc d r, n, X, P =>
      if n ≤ (Disc.front K d).length then
        match P with
        | Step.tens_l :: P' => (Disc.insId d n X P').map (preSplit [Step.tens_l])
        | _ => none
      else
        match P with
        | Step.tens_r :: P' => (Body.insId r (n - (Disc.front K d).length) X P').map (preSplit [Step.tens_r])
        | _ => none
  | .leg w r, n, X, P =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then
        match P with
        | [Step.tens_l] => some ([Step.tens_l], [Step.tens_r, Step.tens_r, Step.tens_l], n)
        | _ => none
      else
        match P with
        | Step.tens_r :: P' => (Body.insId r (n - w.length) X P').map (preSplit [Step.tens_r])
        | _ => none
end

/-! ## The identities on legs and in the local tensors -/

mutual
/-- **An identity of the legs of `Λ` or inside a local tensor in its port** at a path of the term of a disc. -/
inductive IdAt : Disc W A → List Step → List W → Prop
  | body {p : List W} {b : Body W A} {P : List Step} {w : List W} : IdAtB b P w → IdAt (.local p none b) P w
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {w : List W} :
      IdAtB b P w → IdAt (.local p (some l) b) (Step.compR :: P) w
  | lam {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {w : List W} :
      l.sub P = some (.ident w) → IdAt (.local p (some l) b) (Step.compL :: P) w
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {w : List W} :
      IdAt d P w → IdAt (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) w
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {w : List W} :
      IdAt d P w → IdAt (.pairing d L Y R pp) (Step.compL :: P) w
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {w : List W} :
      IdAt d P w → IdAt (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) w

/-- An identity of the legs of `Λ` or inside a local tensor in its port at a path of the term of a construction
(C1). -/
inductive IdAtB : Body W A → List Step → List W → Prop
  | leg {w : List W} {r : Body W A} : IdAtB (.leg w r) [Step.tens_l] w
  | legR {w : List W} {r : Body W A} {P : List Step} {w' : List W} :
      IdAtB r P w' → IdAtB (.leg w r) (Step.tens_r :: P) w'
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {w : List W} :
      IdAt d P w → IdAtB (.disc d r) (Step.tens_l :: P) w
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {w : List W} :
      IdAtB r P w → IdAtB (.disc d r) (Step.tens_r :: P) w
end

variable {K}

mutual
/-- The identity at its path. -/
theorem IdAt.sub : ∀ {d : Disc W A} {P : List Step} {w : List W}, IdAt d P w → (d.term K).sub P = some (.ident w)
  | _, _, _, .body h => by simpa [Disc.term] using IdAtB.sub h
  | _, _, _, .bodyL h => by simpa [Disc.term, Term.sub] using IdAtB.sub h
  | _, _, _, .lam h => by simpa [Disc.term, Term.sub] using h
  | _, _, _, .wrap h => by simpa [Disc.term, Term.sub] using IdAt.sub h
  | _, _, _, .pairing h => by simpa [Disc.term, Term.sub] using IdAt.sub h
  | _, _, _, .bendFront h => by simpa [Disc.term, Term.sub] using IdAt.sub h

theorem IdAtB.sub : ∀ {b : Body W A} {P : List Step} {w : List W}, IdAtB b P w → (b.term K).sub P = some (.ident w)
  | _, _, _, .leg => by simp [Body.term, Term.sub]
  | _, _, _, .legR h => by simpa [Body.term, Term.sub] using IdAtB.sub h
  | _, _, _, .disc h => by simpa [Body.term, Term.sub] using IdAt.sub h
  | _, _, _, .discR h => by simpa [Body.term, Term.sub] using IdAtB.sub h
end

/-! ## The ends of the front -/

theorem Disc.insT_ends (d : Disc W A) (n : ℕ) (X : List W) (P : List Step)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) :
    Disc.insT K d n X P = if n = 0 then [Step.tens_r, Step.tens_l] ++ P else Step.tens_l :: P := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · cases d <;> simp [Disc.insT, h0]
  · cases d <;> simp only [Disc.insT, h0, h1, ite_false, ite_true]

theorem Disc.insId_ends (d : Disc W A) (n : ℕ) (X : List W) (P : List Step)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) : Disc.insId K d n X P = none := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · cases d <;> simp [Disc.insId, h0]
  · cases d <;> simp only [Disc.insId, h0, h1, ite_false, ite_true]

/-- At an end of the front the disc stands whole beside the new bend: every part keeps its term at the moved path. -/
theorem Disc.insT_ends_sub (d : Disc W A) (n : ℕ) (X : List W) (P : List Step)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) :
    ((d.insertCup K n X).term K).sub (Disc.insT K d n X P) = (d.term K).sub P := by
  rw [insertCup_ends d n X h01, Disc.insT_ends d n X P h01]
  by_cases h0 : n = 0 <;> simp [h0, Disc.term, Body.term, Term.sub]

theorem ident_sub_ne_atom (w : List W) (a : A) : ∀ Q : List Step, (Term.ident w : Term W A).sub Q ≠ some (.atom a)
  | [] => by simp [Term.sub]
  | s :: _ => by cases s <;> simp [Term.sub]

/-! ## The maps of the kinds keep their places -/

mutual
/-- **A map of the kinds keeps its place** after a cup is placed, up to `Disc.insT`. -/
theorem Disc.insT_atom : ∀ (d : Disc W A) (n : ℕ) (X : List W) (P : List Step) (a : A),
    (d.term K).sub P = some (.atom a) → ((d.insertCup K n X).term K).sub (Disc.insT K d n X P) = some (.atom a)
  | d, n, X, P, a, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insT_ends_sub d n X P h01]; exact h
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1, h with
      | .local p none b, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          exact Body.insT_atom b n X P a h
      | .local p (some l) b, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P'⟩
          · simp [Term.sub] at h
          cases s
          · simpa [Term.sub] using h
          · simp only [Term.sub] at h ⊢; exact Body.insT_atom b n X P' a h
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .wrap p Y chi d, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simpa [Term.sub] using h
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simpa [Term.sub] using h
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · simpa [Term.sub] using h
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simp only [Term.sub, List.cons_append, List.nil_append] at h ⊢
                  exact Disc.insT_atom d (n - Y.length) X P a h
                · simpa [Term.sub] using h
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .bend Y, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp only [Term.sub, Option.some.injEq] at h
            simp [Term.sub, h]
          · cases s <;> simp [Term.sub] at h
      | .pairing d L Y R pp, h1, h =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, ite_true, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h ⊢; exact Disc.insT_atom d n X P a h
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom L a P)
              · simpa [Term.sub] using h
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h ⊢; exact Disc.insT_atom d (n + 2 * Y.length) X P a h
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · simpa [Term.sub] using h
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simpa [Term.sub] using h
                · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom R a P)
            · simp [Term.sub] at h
            · simp [Term.sub] at h
      | .bendFront q d Y, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simpa [Term.sub] using h
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp [Term.sub] at h
            · simp [Term.sub] at h
            · simp only [Term.sub] at h ⊢; exact Disc.insT_atom d n X P a h
            · simpa [Term.sub] using h
          · simp [Term.sub] at h
          · simp [Term.sub] at h

/-- The construction (C1) version of `Disc.insT_atom`. -/
theorem Body.insT_atom : ∀ (b : Body W A) (n : ℕ) (X : List W) (P : List Step) (a : A),
    (b.term K).sub P = some (.atom a) → ((b.insertCup K n X).term K).sub (Body.insT K b n X P) = some (.atom a)
  | .nil, n, X, P, a, h => by
      simp only [Body.term] at h
      exact absurd h (ident_sub_ne_atom [] a P)
  | .disc d r, n, X, P, a, h => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, h0, ite_true, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · simp only [Term.sub] at h ⊢; exact Disc.insT_atom d n X P a h
        · simpa [Term.sub] using h
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · simpa [Term.sub] using h
        · simp only [Term.sub] at h ⊢; exact Body.insT_atom r (n - (Disc.front K d).length) X P a h
  | .leg w r, n, X, P, a, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, h0, ite_true, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simpa [Term.sub] using h
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simp only [Term.sub] at h ⊢; exact Body.insT_atom r (n - w.length) X P a h
end

/-! ## The new cup -/

mutual
/-- **The new cup is the part at the position of the new bend.** -/
theorem Disc.insNew_sub : ∀ (d : Disc W A) (n : ℕ) (X : List W),
    ((d.insertCup K n X).term K).sub (d.insNew K n X) = some (.atom (K.cup X))
  | d, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01]
        rcases h01 with h0 | ⟨h0, h1⟩
        · rw [insNew_start d n X h0]; simp [h0, Disc.term, Body.term, Term.sub]
        · rw [insNew_end d n X h0 h1]; simp [h0, Disc.term, Body.term, Term.sub]
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1 with
      | .local p none b, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term]
          exact Body.insNew_sub b n X
      | .local p (some l) b, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, Term.sub]
          exact Body.insNew_sub b n X
      | .wrap p Y chi d, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, List.cons_append, List.nil_append,
            Term.sub]
          exact Disc.insNew_sub d (n - Y.length) X
      | .bend Y, h1 =>
          simp [Disc.insertCup, Disc.insNew, h0, h1, Disc.term, Term.sub]
      | .pairing d L Y R pp, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false, ite_true, Disc.term, Term.sub]
            exact Disc.insNew_sub d n X
          · simp only [Disc.insertCup, Disc.insNew, h0, h1, h2, ite_false, Disc.term, Term.sub]
            exact Disc.insNew_sub d (n + 2 * Y.length) X
      | .bendFront q d Y, h1 =>
          simp only [Disc.insertCup, Disc.insNew, h0, h1, ite_false, Disc.term, Term.sub]
          exact Disc.insNew_sub d n X

/-- The construction (C1) version of `Disc.insNew_sub`. -/
theorem Body.insNew_sub : ∀ (b : Body W A) (n : ℕ) (X : List W),
    ((b.insertCup K n X).term K).sub (b.insNew K n X) = some (.atom (K.cup X))
  | .nil, n, X => by simp [Body.insertCup, Body.insNew, Body.term, Disc.term, Term.sub]
  | .disc d r, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insNew, h0, ite_true, Body.term, Term.sub]
        exact Disc.insNew_sub d n X
      · simp only [Body.insertCup, Body.insNew, h0, ite_false, Body.term, Term.sub]
        exact Body.insNew_sub r (n - (Disc.front K d).length) X
  | .leg w r, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp [Body.insertCup, Body.insNew, h0, Body.term, Disc.term, Term.sub]
      · simp only [Body.insertCup, Body.insNew, h0, ite_false, Body.term, Term.sub]
        exact Body.insNew_sub r (n - w.length) X
end

/-! ## The identities split by a cup -/

mutual
/-- **Only an identity is split**: where `Disc.insId` names two halves, the part at the path is an identity. -/
theorem Disc.insId_sub : ∀ (d : Disc W A) (n : ℕ) (X : List W) (P : List Step) (s : List Step × List Step × ℕ),
    Disc.insId K d n X P = some s → ∃ w, (d.term K).sub P = some (.ident w)
  | d, n, X, P, s, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insId_ends d n X P h01] at h; cases h
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1, h with
      | .local p none b, h1, h =>
          simp only [Disc.insId, h0, h1, ite_false] at h
          simpa [Disc.term] using Body.insId_sub b n X P s h
      | .local p (some l) b, h1, h =>
          simp only [Disc.insId, h0, h1, ite_false] at h
          rcases P with _ | ⟨st, P⟩
          · cases h
          cases st
          · cases h
          · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
            simpa [Disc.term, Term.sub] using Body.insId_sub b n X P s' hs'
          · cases h
          · cases h
      | .wrap p Y chi d, h1, h =>
          simp only [Disc.insId, h0, h1, ite_false] at h
          split at h
          · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
            simpa [Disc.term, Term.sub] using Disc.insId_sub d (n - Y.length) X _ s' hs'
          · cases h
      | .bend Y, h1, h => simp [Disc.insId] at h
      | .pairing d L Y R pp, h1, h =>
          simp only [Disc.insId, h0, h1, ite_false] at h
          split at h
          · split_ifs at h
            · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
              simpa [Disc.term, Term.sub] using Disc.insId_sub d n X _ s' hs'
            · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
              simpa [Disc.term, Term.sub] using Disc.insId_sub d (n + 2 * Y.length) X _ s' hs'
          · cases h
      | .bendFront q d Y, h1, h =>
          simp only [Disc.insId, h0, h1, ite_false] at h
          split at h
          · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
            simpa [Disc.term, Term.sub] using Disc.insId_sub d n X _ s' hs'
          · cases h

/-- The construction (C1) version of `Disc.insId_sub`. -/
theorem Body.insId_sub : ∀ (b : Body W A) (n : ℕ) (X : List W) (P : List Step) (s : List Step × List Step × ℕ),
    Body.insId K b n X P = some s → ∃ w, (b.term K).sub P = some (.ident w)
  | .nil, _, _, _, _, h => by simp [Body.insId] at h
  | .disc d r, n, X, P, s, h => by
      unfold Body.insId at h
      split_ifs at h with h0
      · split at h
        · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
          simpa [Body.term, Term.sub] using Disc.insId_sub d n X _ s' hs'
        · cases h
      · split at h
        · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
          simpa [Body.term, Term.sub] using Body.insId_sub r _ X _ s' hs'
        · cases h
  | .leg w r, n, X, P, s, h => by
      unfold Body.insId at h
      split_ifs at h with h0
      · split at h
        · exact ⟨w, by simp [Body.term, Term.sub]⟩
        · cases h
      · split at h
        · obtain ⟨s', hs', -⟩ := Option.map_eq_some_iff.mp h
          simpa [Body.term, Term.sub] using Body.insId_sub r _ X _ s' hs'
        · cases h
end

/-- **The identity after a cup**: split in two halves at the paths `Disc.insId` names, the first of `k` wires, or kept
at the path `Disc.insT`. -/
def IdMoved (d' : Disc W A) (s : Option (List Step × List Step × ℕ)) (P' : List Step) (w : List W) : Prop :=
  (∃ Pl Pr k, s = some (Pl, Pr, k) ∧ k ≤ w.length ∧ IdAt d' Pl (w.take k) ∧ IdAt d' Pr (w.drop k)) ∨
    (s = none ∧ IdAt d' P' w)

/-- The construction (C1) version of `IdMoved`. -/
def IdMovedB (b' : Body W A) (s : Option (List Step × List Step × ℕ)) (P' : List Step) (w : List W) : Prop :=
  (∃ Pl Pr k, s = some (Pl, Pr, k) ∧ k ≤ w.length ∧ IdAtB b' Pl (w.take k) ∧ IdAtB b' Pr (w.drop k)) ∨
    (s = none ∧ IdAtB b' P' w)

theorem idMoved_map {d' d'' : Disc W A} {s : Option (List Step × List Step × ℕ)} {P' : List Step} {w : List W}
    (pre : List Step) (f : ∀ {Q v}, IdAt d' Q v → IdAt d'' (pre ++ Q) v) (h : IdMoved d' s P' w) :
    IdMoved d'' (s.map (preSplit pre)) (pre ++ P') w := by
  rcases h with ⟨Pl, Pr, k, rfl, hk, hl, hr⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨_, _, k, rfl, hk, f hl, f hr⟩
  · exact Or.inr ⟨rfl, f h⟩

theorem idMovedB_map {b' : Body W A} {d'' : Disc W A} {s : Option (List Step × List Step × ℕ)} {P' : List Step}
    {w : List W} (pre : List Step) (f : ∀ {Q v}, IdAtB b' Q v → IdAt d'' (pre ++ Q) v) (h : IdMovedB b' s P' w) :
    IdMoved d'' (s.map (preSplit pre)) (pre ++ P') w := by
  rcases h with ⟨Pl, Pr, k, rfl, hk, hl, hr⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨_, _, k, rfl, hk, f hl, f hr⟩
  · exact Or.inr ⟨rfl, f h⟩

theorem idMovedB_mapB {b' b'' : Body W A} {s : Option (List Step × List Step × ℕ)} {P' : List Step}
    {w : List W} (pre : List Step) (f : ∀ {Q v}, IdAtB b' Q v → IdAtB b'' (pre ++ Q) v) (h : IdMovedB b' s P' w) :
    IdMovedB b'' (s.map (preSplit pre)) (pre ++ P') w := by
  rcases h with ⟨Pl, Pr, k, rfl, hk, hl, hr⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨_, _, k, rfl, hk, f hl, f hr⟩
  · exact Or.inr ⟨rfl, f h⟩

theorem idMovedB_mapD {d' : Disc W A} {b'' : Body W A} {s : Option (List Step × List Step × ℕ)} {P' : List Step}
    {w : List W} (pre : List Step) (f : ∀ {Q v}, IdAt d' Q v → IdAtB b'' (pre ++ Q) v) (h : IdMoved d' s P' w) :
    IdMovedB b'' (s.map (preSplit pre)) (pre ++ P') w := by
  rcases h with ⟨Pl, Pr, k, rfl, hk, hl, hr⟩ | ⟨rfl, h⟩
  · exact Or.inl ⟨_, _, k, rfl, hk, f hl, f hr⟩
  · exact Or.inr ⟨rfl, f h⟩

mutual
/-- **An identity of the legs of `Λ` or in a local tensor after a cup is placed**: split at a cup placed between two of
its wires, kept up to `Disc.insT` otherwise. -/
theorem IdAt.insertCup : ∀ {d : Disc W A} {P : List Step} {w : List W}, IdAt d P w → ∀ (n : ℕ) (X : List W),
    IdMoved (d.insertCup K n X) (Disc.insId K d n X P) (Disc.insT K d n X P) w
  | d, P, w, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insId_ends d n X P h01, Disc.insT_ends d n X P h01, insertCup_ends d n X h01]
        refine Or.inr ⟨rfl, ?_⟩
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]; exact .body (.discR (.disc h))
        · simp only [h0, ite_false]; exact .body (.disc h)
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, ite_false]
          rcases IdAtB.insertCup hb n X with ⟨Pl, Pr, k, hs, hk, hl, hr⟩ | ⟨hs, h'⟩
          · exact Or.inl ⟨Pl, Pr, k, hs, hk, .body hl, .body hr⟩
          · exact Or.inr ⟨hs, .body h'⟩
      | .local p (some l) b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact idMovedB_map [Step.compR] (fun h => .bodyL h) (IdAtB.insertCup hb n X)
      | .local p (some l) b, _, .lam hl, h1 =>
          simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact Or.inr ⟨rfl, .lam hl⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact idMoved_map [Step.compR, Step.compR, Step.tens_r, Step.tens_l] (fun h => .wrap h)
            (IdAt.insertCup hd (n - Y.length) X)
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, h2, ite_false, ite_true]
            exact idMoved_map [Step.compL] (fun h => .pairing h) (IdAt.insertCup hd n X)
          · simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, h2, ite_false]
            exact idMoved_map [Step.compL] (fun h => .pairing h) (IdAt.insertCup hd (n + 2 * Y.length) X)
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact idMoved_map [Step.compR, Step.tens_l] (fun h => .bendFront h) (IdAt.insertCup hd n X)

/-- The construction (C1) version of `IdAt.insertCup`. -/
theorem IdAtB.insertCup : ∀ {b : Body W A} {P : List Step} {w : List W}, IdAtB b P w → ∀ (n : ℕ) (X : List W),
    IdMovedB (b.insertCup K n X) (Body.insId K b n X P) (Body.insT K b n X P) w
  | .leg w r, _, _, .leg, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_true]
        exact Or.inl ⟨_, _, n, rfl, by omega, .leg, .legR (.discR .leg)⟩
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_false]
        exact Or.inr ⟨rfl, .leg⟩
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_true]
        exact Or.inr ⟨rfl, .legR (.discR (.legR hr))⟩
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_false]
        exact idMovedB_mapB [Step.tens_r] (fun h => .legR h) (IdAtB.insertCup hr (n - w.length) X)
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_true]
        exact idMovedB_mapD [Step.tens_l] (fun h => .disc h) (IdAt.insertCup hd n X)
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_false]
        exact Or.inr ⟨rfl, .disc hd⟩
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_true]
        exact Or.inr ⟨rfl, .discR hr⟩
      · simp only [Body.insertCup, Body.insId, Body.insT, h0, ite_false]
        exact idMovedB_mapB [Step.tens_r] (fun h => .discR h) (IdAtB.insertCup hr _ X)
end

/-! ## The discs whose front receives the cup -/

variable (K) in
mutual
/-- **The cut of the front of a disc of the family** at the path `P` of the term: the position of its front at which the
cup goes, when the cup goes between two letters of its front (not at an end), so that the disc there receives it. -/
def Disc.insCut : Disc W A → ℕ → List W → List Step → Option ℕ
  | .local p lam b, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.local p lam b)).length ≤ n then none
      else match lam, P with
        | _, [] => some n
        | none, P => Body.insCut b n X P
        | some _, Step.compR :: P' => Body.insCut b n X P'
        | some _, _ => none
  | .wrap p Y chi d, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.wrap p Y chi d)).length ≤ n then none
      else match P with
        | [] => some n
        | Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P' => Disc.insCut d (n - Y.length) X P'
        | _ => none
  | .bend Y, n, _, P =>
      if n = 0 then none
      else if (Disc.front K (.bend (A := A) Y)).length ≤ n then none
      else match P with
        | [] => some n
        | _ => none
  | .pairing d L Y R pp, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.pairing d L Y R pp)).length ≤ n then none
      else match P with
        | [] => some n
        | Step.compL :: P' =>
            if n ≤ L.length then Disc.insCut d n X P' else Disc.insCut d (n + 2 * Y.length) X P'
        | _ => none
  | .bendFront p d Y, n, X, P =>
      if n = 0 then none
      else if (Disc.front K (.bendFront p d Y)).length ≤ n then none
      else match P with
        | [] => some n
        | Step.compR :: Step.tens_l :: P' => Disc.insCut d n X P'
        | _ => none

/-- The cut of the front of a disc of a construction (C1) at a path of its term. -/
def Body.insCut : Body W A → ℕ → List W → List Step → Option ℕ
  | .nil, _, _, _ => none
  | .disc d r, n, X, P =>
      if n ≤ (Disc.front K d).length then
        match P with
        | Step.tens_l :: P' => Disc.insCut d n X P'
        | _ => none
      else
        match P with
        | Step.tens_r :: P' => Body.insCut r (n - (Disc.front K d).length) X P'
        | _ => none
  | .leg w r, n, X, P =>
      if n < w.length ∨ (n = w.length ∧ r.headLeg) then none
      else
        match P with
        | Step.tens_r :: P' => Body.insCut r (n - w.length) X P'
        | _ => none
end

mutual
/-- **A disc of the family at a path of the term** of a disc. -/
inductive FamDiscAt : Disc W A → List Step → Disc W A → Prop
  | self {d : Disc W A} : FamDiscAt d [] d
  | body {p : List W} {b : Body W A} {P : List Step} {d' : Disc W A} : FamDiscAtB b P d' → FamDiscAt (.local p none b) P d'
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {d' : Disc W A} :
      FamDiscAtB b P d' → FamDiscAt (.local p (some l) b) (Step.compR :: P) d'
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {d' : Disc W A} :
      FamDiscAt d P d' → FamDiscAt (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) d'
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {d' : Disc W A} :
      FamDiscAt d P d' → FamDiscAt (.pairing d L Y R pp) (Step.compL :: P) d'
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {d' : Disc W A} :
      FamDiscAt d P d' → FamDiscAt (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) d'

/-- A disc of the family at a path of the term of a construction (C1). -/
inductive FamDiscAtB : Body W A → List Step → Disc W A → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {d' : Disc W A} :
      FamDiscAt d P d' → FamDiscAtB (.disc d r) (Step.tens_l :: P) d'
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {d' : Disc W A} :
      FamDiscAtB r P d' → FamDiscAtB (.disc d r) (Step.tens_r :: P) d'
  | legR {w : List W} {r : Body W A} {P : List Step} {d' : Disc W A} :
      FamDiscAtB r P d' → FamDiscAtB (.leg w r) (Step.tens_r :: P) d'
end

mutual
/-- The term of a disc of the family at its path. -/
theorem FamDiscAt.sub : ∀ {d : Disc W A} {P : List Step} {d' : Disc W A}, FamDiscAt d P d' →
    (d.term K).sub P = some (d'.term K)
  | _, _, _, .self => by simp [Term.sub]
  | _, _, _, .body h => by simpa [Disc.term] using FamDiscAtB.sub h
  | _, _, _, .bodyL h => by simpa [Disc.term, Term.sub] using FamDiscAtB.sub h
  | _, _, _, .wrap h => by simpa [Disc.term, Term.sub] using FamDiscAt.sub h
  | _, _, _, .pairing h => by simpa [Disc.term, Term.sub] using FamDiscAt.sub h
  | _, _, _, .bendFront h => by simpa [Disc.term, Term.sub] using FamDiscAt.sub h

theorem FamDiscAtB.sub : ∀ {b : Body W A} {P : List Step} {d' : Disc W A}, FamDiscAtB b P d' →
    (b.term K).sub P = some (d'.term K)
  | _, _, _, .disc h => by simpa [Body.term, Term.sub] using FamDiscAt.sub h
  | _, _, _, .discR h => by simpa [Body.term, Term.sub] using FamDiscAtB.sub h
  | _, _, _, .legR h => by simpa [Body.term, Term.sub] using FamDiscAtB.sub h
end

theorem Disc.insCut_ends (d : Disc W A) (n : ℕ) (X : List W) (P : List Step)
    (h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)) : Disc.insCut K d n X P = none := by
  rcases h01 with h0 | ⟨h0, h1⟩
  · cases d <;> simp [Disc.insCut, h0]
  · cases d <;> simp only [Disc.insCut, h0, h1, ite_false, ite_true]

variable (K) in
/-- **A disc of the family after a cup is placed**: where the cup goes between two letters of its front, at the same
path, with the cup placed at the cut; otherwise the same disc at the moved path. -/
def DiscMoved (d₁ : Disc W A) (c : Option ℕ) (P P' : List Step) (d' : Disc W A) (X : List W) : Prop :=
  (∃ k, c = some k ∧ FamDiscAt d₁ P (d'.insertCup K k X)) ∨ (c = none ∧ FamDiscAt d₁ P' d')

variable (K) in
/-- The construction (C1) version of `DiscMoved`. -/
def DiscMovedB (b₁ : Body W A) (c : Option ℕ) (P P' : List Step) (d' : Disc W A) (X : List W) : Prop :=
  (∃ k, c = some k ∧ FamDiscAtB b₁ P (d'.insertCup K k X)) ∨ (c = none ∧ FamDiscAtB b₁ P' d')

mutual
/-- **The discs of the family after a cup is placed.** -/
theorem FamDiscAt.insertCup : ∀ {d : Disc W A} {P : List Step} {d' : Disc W A}, FamDiscAt d P d' → ∀ (n : ℕ) (X : List W),
    DiscMoved K (d.insertCup K n X) (Disc.insCut K d n X P) P (Disc.insT K d n X P) d' X
  | d, P, d', h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insCut_ends d n X P h01, Disc.insT_ends d n X P h01, insertCup_ends d n X h01]
        refine Or.inr ⟨rfl, ?_⟩
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]; exact .body (.discR (.disc h))
        · simp only [h0, ite_false]; exact .body (.disc h)
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | d, [], .self, h1 =>
          refine Or.inl ⟨n, ?_, .self⟩
          cases d <;> simp [Disc.insCut, h0, h1]
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, ite_false]
          rcases FamDiscAtB.insertCup hb n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
          · refine Or.inl ⟨k, ?_, .body h'⟩
            cases P with
            | nil => cases hb
            | cons _ _ => exact hk
          · refine Or.inr ⟨?_, .body h'⟩
            cases P with
            | nil => cases hb
            | cons _ _ => exact hk
      | .local p (some l) b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, ite_false]
          rcases FamDiscAtB.insertCup hb n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
          · exact Or.inl ⟨k, hk, .bodyL h'⟩
          · exact Or.inr ⟨hk, .bodyL h'⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, ite_false]
          rcases FamDiscAt.insertCup hd (n - Y.length) X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
          · exact Or.inl ⟨k, hk, .wrap h'⟩
          · exact Or.inr ⟨hk, .wrap h'⟩
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, h2, ite_false, ite_true]
            rcases FamDiscAt.insertCup hd n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
            · exact Or.inl ⟨k, hk, .pairing h'⟩
            · exact Or.inr ⟨hk, .pairing h'⟩
          · simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, h2, ite_false]
            rcases FamDiscAt.insertCup hd (n + 2 * Y.length) X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
            · exact Or.inl ⟨k, hk, .pairing h'⟩
            · exact Or.inr ⟨hk, .pairing h'⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insT, h0, h1, ite_false]
          rcases FamDiscAt.insertCup hd n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
          · exact Or.inl ⟨k, hk, .bendFront h'⟩
          · exact Or.inr ⟨hk, .bendFront h'⟩

/-- The construction (C1) version of `FamDiscAt.insertCup`. -/
theorem FamDiscAtB.insertCup : ∀ {b : Body W A} {P : List Step} {d' : Disc W A}, FamDiscAtB b P d' →
    ∀ (n : ℕ) (X : List W), DiscMovedB K (b.insertCup K n X) (Body.insCut K b n X P) P (Body.insT K b n X P) d' X
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_true]
        rcases FamDiscAt.insertCup hd n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
        · exact Or.inl ⟨k, hk, .disc h'⟩
        · exact Or.inr ⟨hk, .disc h'⟩
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_false]
        exact Or.inr ⟨rfl, .disc hd⟩
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_true]
        exact Or.inr ⟨rfl, .discR hr⟩
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_false]
        rcases FamDiscAtB.insertCup hr _ X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
        · exact Or.inl ⟨k, hk, .discR h'⟩
        · exact Or.inr ⟨hk, .discR h'⟩
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_true]
        exact Or.inr ⟨rfl, .legR (.discR (.legR hr))⟩
      · simp only [Body.insertCup, Body.insCut, Body.insT, h0, ite_false]
        rcases FamDiscAtB.insertCup hr (n - w.length) X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
        · exact Or.inl ⟨k, hk, .legR h'⟩
        · exact Or.inr ⟨hk, .legR h'⟩
end

/-! ## The parts that every cup keeps -/

variable (K) in
mutual
/-- **A part that every cup keeps**, at a path of the term of a disc: a part inside the local tensor in its port of a
disc of the family, or a component of a wrap (C2) or of a bent front other than the disc inside. -/
inductive KeptAt : Disc W A → List Step → Term W A → Prop
  | lam {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {u : Term W A} :
      l.sub P = some u → KeptAt (.local p (some l) b) (Step.compL :: P) u
  | wrapP {p Y : List W} {chi : Term W A} {d : Disc W A} :
      KeptAt (.wrap p Y chi d) [Step.compL, Step.tens_l] (.ident p)
  | wrapChi {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {u : Term W A} :
      chi.sub P = some u → KeptAt (.wrap p Y chi d) (Step.compR :: Step.compL :: Step.tens_l :: P) u
  | wrapD {p Y : List W} {chi : Term W A} {d : Disc W A} :
      KeptAt (.wrap p Y chi d) [Step.compR, Step.compL, Step.tens_r] (.ident (dualStr K Y))
  | wrapL {p Y : List W} {chi : Term W A} {d : Disc W A} :
      KeptAt (.wrap p Y chi d) [Step.compR, Step.compR, Step.tens_l] (.ident Y)
  | wrapR {p Y : List W} {chi : Term W A} {d : Disc W A} :
      KeptAt (.wrap p Y chi d) [Step.compR, Step.compR, Step.tens_r, Step.tens_r] (.ident (dualStr K Y))
  | bendFrontP {p : List W} {d : Disc W A} {Y : List W} :
      KeptAt (.bendFront p d Y) [Step.compL, Step.tens_l] (.ident p)
  | bendFrontD {p : List W} {d : Disc W A} {Y : List W} :
      KeptAt (.bendFront p d Y) [Step.compR, Step.tens_r] (.ident (dualStr K Y))
  | body {p : List W} {b : Body W A} {P : List Step} {u : Term W A} : KeptAtB b P u → KeptAt (.local p none b) P u
  | bodyL {p : List W} {l : Term W A} {b : Body W A} {P : List Step} {u : Term W A} :
      KeptAtB b P u → KeptAt (.local p (some l) b) (Step.compR :: P) u
  | wrap {p Y : List W} {chi : Term W A} {d : Disc W A} {P : List Step} {u : Term W A} :
      KeptAt d P u → KeptAt (.wrap p Y chi d) (Step.compR :: Step.compR :: Step.tens_r :: Step.tens_l :: P) u
  | pairing {d : Disc W A} {L Y R : List W} {pp : A} {P : List Step} {u : Term W A} :
      KeptAt d P u → KeptAt (.pairing d L Y R pp) (Step.compL :: P) u
  | bendFront {p : List W} {d : Disc W A} {Y : List W} {P : List Step} {u : Term W A} :
      KeptAt d P u → KeptAt (.bendFront p d Y) (Step.compR :: Step.tens_l :: P) u

/-- A part inside the local tensor in its port of a disc of a construction (C1). -/
inductive KeptAtB : Body W A → List Step → Term W A → Prop
  | disc {d : Disc W A} {r : Body W A} {P : List Step} {u : Term W A} :
      KeptAt d P u → KeptAtB (.disc d r) (Step.tens_l :: P) u
  | discR {d : Disc W A} {r : Body W A} {P : List Step} {u : Term W A} :
      KeptAtB r P u → KeptAtB (.disc d r) (Step.tens_r :: P) u
  | legR {w : List W} {r : Body W A} {P : List Step} {u : Term W A} :
      KeptAtB r P u → KeptAtB (.leg w r) (Step.tens_r :: P) u
end

mutual
/-- The part inside a local tensor at its path. -/
theorem KeptAt.sub : ∀ {d : Disc W A} {P : List Step} {u : Term W A}, KeptAt K d P u → (d.term K).sub P = some u
  | _, _, _, .lam h => by simpa [Disc.term, Term.sub] using h
  | _, _, _, .wrapP => by simp [Disc.term, Term.sub]
  | _, _, _, .wrapChi h => by simpa [Disc.term, Term.sub] using h
  | _, _, _, .wrapD => by simp [Disc.term, Term.sub]
  | _, _, _, .wrapL => by simp [Disc.term, Term.sub]
  | _, _, _, .wrapR => by simp [Disc.term, Term.sub]
  | _, _, _, .bendFrontP => by simp [Disc.term, Term.sub]
  | _, _, _, .bendFrontD => by simp [Disc.term, Term.sub]
  | _, _, _, .body h => by simpa [Disc.term] using KeptAtB.sub h
  | _, _, _, .bodyL h => by simpa [Disc.term, Term.sub] using KeptAtB.sub h
  | _, _, _, .wrap h => by simpa [Disc.term, Term.sub] using KeptAt.sub h
  | _, _, _, .pairing h => by simpa [Disc.term, Term.sub] using KeptAt.sub h
  | _, _, _, .bendFront h => by simpa [Disc.term, Term.sub] using KeptAt.sub h

theorem KeptAtB.sub : ∀ {b : Body W A} {P : List Step} {u : Term W A}, KeptAtB K b P u → (b.term K).sub P = some u
  | _, _, _, .disc h => by simpa [Body.term, Term.sub] using KeptAt.sub h
  | _, _, _, .discR h => by simpa [Body.term, Term.sub] using KeptAtB.sub h
  | _, _, _, .legR h => by simpa [Body.term, Term.sub] using KeptAtB.sub h
end

mutual
/-- **A part inside a local tensor in its port after a cup is placed**: no cut, no split, the same part at the moved
path. -/
theorem KeptAt.insertCup : ∀ {d : Disc W A} {P : List Step} {u : Term W A}, KeptAt K d P u → ∀ (n : ℕ) (X : List W),
    Disc.insCut K d n X P = none ∧ Disc.insId K d n X P = none ∧ KeptAt K (d.insertCup K n X) (Disc.insT K d n X P) u
  | d, P, u, h, n, X => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [Disc.insCut_ends d n X P h01, Disc.insId_ends d n X P h01, Disc.insT_ends d n X P h01,
          insertCup_ends d n X h01]
        refine ⟨rfl, rfl, ?_⟩
        by_cases h0 : n = 0
        · simp only [h0, ite_true, List.cons_append, List.nil_append]; exact .body (.discR (.disc h))
        · simp only [h0, ite_false]; exact .body (.disc h)
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, P, h, h1 with
      | .local p (some l) b, _, .lam hl, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .lam hl⟩
      | .wrap p Y chi d, _, .wrapP, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .wrapP⟩
      | .wrap p Y chi d, _, .wrapChi hc, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .wrapChi hc⟩
      | .wrap p Y chi d, _, .wrapD, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .wrapD⟩
      | .wrap p Y chi d, _, .wrapL, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .wrapL⟩
      | .wrap p Y chi d, _, .wrapR, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .wrapR⟩
      | .bendFront q d Y, _, .bendFrontP, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .bendFrontP⟩
      | .bendFront q d Y, _, .bendFrontD, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          exact ⟨by simp, by simp, .bendFrontD⟩
      | .local p none b, P, .body hb, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          obtain ⟨c1, c2, h'⟩ := KeptAtB.insertCup hb n X
          refine ⟨?_, c2, .body h'⟩
          cases P with
          | nil => cases hb
          | cons _ _ => exact c1
      | .local p (some l) b, _, .bodyL hb, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          obtain ⟨c1, c2, h'⟩ := KeptAtB.insertCup hb n X
          exact ⟨c1, by simp [c2], .bodyL h'⟩
      | .wrap p Y chi d, _, .wrap hd, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup hd (n - Y.length) X
          exact ⟨c1, by simp [c2], .wrap h'⟩
      | .pairing d L Y R pp, _, .pairing hd, h1 =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, h2, ite_false, ite_true]
            obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup hd n X
            exact ⟨c1, by simp [c2], .pairing h'⟩
          · simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, h2, ite_false]
            obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup hd (n + 2 * Y.length) X
            exact ⟨c1, by simp [c2], .pairing h'⟩
      | .bendFront q d Y, _, .bendFront hd, h1 =>
          simp only [Disc.insertCup, Disc.insCut, Disc.insId, Disc.insT, h0, h1, ite_false]
          obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup hd n X
          exact ⟨c1, by simp [c2], .bendFront h'⟩

/-- The construction (C1) version of `KeptAt.insertCup`. -/
theorem KeptAtB.insertCup : ∀ {b : Body W A} {P : List Step} {u : Term W A}, KeptAtB K b P u → ∀ (n : ℕ) (X : List W),
    Body.insCut K b n X P = none ∧ Body.insId K b n X P = none ∧ KeptAtB K (b.insertCup K n X) (Body.insT K b n X P) u
  | .disc d r, _, _, .disc hd, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_true]
        obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup hd n X
        exact ⟨c1, by simp [c2], .disc h'⟩
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_false]
        exact ⟨by simp, by simp, .disc hd⟩
  | .disc d r, _, _, .discR hr, n, X => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_true]
        exact ⟨by simp, by simp, .discR hr⟩
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_false]
        obtain ⟨c1, c2, h'⟩ := KeptAtB.insertCup hr _ X
        exact ⟨c1, by simp [c2], .discR h'⟩
  | .leg w r, _, _, .legR hr, n, X => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_true]
        exact ⟨by simp, by simp, .legR (.discR (.legR hr))⟩
      · simp only [Body.insertCup, Body.insCut, Body.insId, Body.insT, h0, ite_false]
        obtain ⟨c1, c2, h'⟩ := KeptAtB.insertCup hr (n - w.length) X
        exact ⟨c1, by simp [c2], .legR h'⟩
end

/-! ## The entries of parts after a cup -/

section Entries

variable {π : Type}

variable (K) in
/-- **An entry of a part after a cup of `X` is placed** at the position `n`. An entry names the part at the path
`e.1 ++ q` of the term (with `q = e.2.2.1`), with its leaf `e.2.2.2.1` and kind `e.2.2.2.2`.
* A part read as a whole disc (`isDisc`) whose front receives the cup between two of its letters at the cut `k`
  (`Disc.insCut`) stays at its path, its kind split by `cutAt k |X|` into the kinds of the letters before and after the
  cut; otherwise it goes to the moved path (`Disc.insT`).
* Another part goes to the moved path; an identity split by the cup goes to its two halves (`Disc.insId`), the kind
  split by `splitAt k` at the number `k` of the wires of the first half. -/
def insEnt (isDisc : π → Bool) (splitAt : ℕ → π → Option (π × π)) (cutAt : ℕ → ℕ → π → Option (π × π))
    (d : Disc W A) (n : ℕ) (X : List W)
    (e : List Step × List W × (List Step × ℕ × π)) : List (List Step × List W × (List Step × ℕ × π)) :=
  let P := e.1 ++ e.2.2.1
  let moved := [(Disc.insT K d n X P, e.2.1, ([], e.2.2.2))]
  if isDisc e.2.2.2.2 then
    match (Disc.insCut K d n X P).bind fun k => cutAt k X.length e.2.2.2.2 with
    | some pr => [(P, e.2.1, ([], e.2.2.2.1, pr.1)), (P, e.2.1, ([], e.2.2.2.1, pr.2))]
    | none => moved
  else
    match Disc.insId K d n X P with
    | some s =>
        match splitAt s.2.2 e.2.2.2.2 with
        | some pr => [(s.1, e.2.1, ([], e.2.2.2.1, pr.1)), (s.2.1, e.2.1, ([], e.2.2.2.1, pr.2))]
        | none => moved
    | none => moved

variable (K) in
/-- **The entries after a cup of `X` is placed** at the position `n`: the new cup, at the position of the new bend with
the leaf and kind `k`, and the old entries moved (`insEnt`). -/
def insEL (isDisc : π → Bool) (splitAt : ℕ → π → Option (π × π)) (cutAt : ℕ → ℕ → π → Option (π × π))
    (d : Disc W A) (n : ℕ) (X : List W) (k : List Step × ℕ × π)
    (es : List (List Step × List W × (List Step × ℕ × π))) : List (List Step × List W × (List Step × ℕ × π)) :=
  (d.insNew K n X, X, k) :: es.flatMap (insEnt K isDisc splitAt cutAt d n X)

variable (K) in
/-- **The entries after the cups of the blocks `Xs` are placed** at the position `n` (`Disc.insertCups`), the cup of
the block number `j` with the leaf and kind `kf j`. -/
def insCupsEL (isDisc : π → Bool) (splitAt : ℕ → π → Option (π × π)) (cutAt : ℕ → ℕ → π → Option (π × π)) :
    Disc W A → ℕ → List (List W) → (ℕ → List Step × ℕ × π) →
    List (List Step × List W × (List Step × ℕ × π)) → List (List Step × List W × (List Step × ℕ × π))
  | _, _, [], _, es => es
  | d, n, X :: Xs, kf, es =>
      insCupsEL isDisc splitAt cutAt (d.insertCup K n X) (n + X.length) Xs (fun j => kf (j + 1))
        (insEL K isDisc splitAt cutAt d n X (kf 0) es)

variable (K) in
/-- **An entry reads its part** in the term of a disc: the part at its path has the kind of the entry (`ok`, given the
leaf); it lies inside a local tensor in its port, or else a part read as a whole disc (`isDisc`) is the term of a disc of
the family there, and any other part is a map of the kinds, or an identity of the legs of `Λ` or in a local tensor in
its port. -/
def EntPlaced (isDisc : π → Bool) (ok : ℕ → π → Term W A → Prop) (d : Disc W A)
    (e : List Step × List W × (List Step × ℕ × π)) : Prop :=
  ∃ u, (d.term K).sub (e.1 ++ e.2.2.1) = some u ∧ ok e.2.2.2.1 e.2.2.2.2 u ∧
    ((if isDisc e.2.2.2.2 then ∃ d', u = d'.term K ∧ FamDiscAt d (e.1 ++ e.2.2.1) d'
      else (∃ a, u = .atom a) ∨ ∃ w, u = .ident w ∧ IdAt d (e.1 ++ e.2.2.1) w) ∨ KeptAt K d (e.1 ++ e.2.2.1) u)

variable {isDisc : π → Bool} {ok : ℕ → π → Term W A → Prop} {splitAt : ℕ → π → Option (π × π)}
  {cutAt : ℕ → ℕ → π → Option (π × π)}

/-- The hypotheses on the splitting of the kinds: the kind of an identity is split into kinds of identities of its
halves, the kind of a whole disc into kinds of the whole disc with the cup placed at the cut. -/
structure SplitOK (K : Kinds W A) (isDisc : π → Bool) (ok : ℕ → π → Term W A → Prop) (splitAt : ℕ → π → Option (π × π))
    (cutAt : ℕ → ℕ → π → Option (π × π)) : Prop where
  ident : ∀ oT p w k, isDisc p = false → ok oT p (.ident w) → k ≤ w.length →
    ∃ pl pr, splitAt k p = some (pl, pr) ∧ isDisc pl = false ∧ isDisc pr = false ∧
      ok oT pl (.ident (w.take k)) ∧ ok oT pr (.ident (w.drop k))
  disc : ∀ oT p (d' : Disc W A) k (X : List W), isDisc p = true → ok oT p (d'.term K) →
    ∃ pl pr, cutAt k X.length p = some (pl, pr) ∧ isDisc pl = true ∧ isDisc pr = true ∧
      ok oT pl ((d'.insertCup K k X).term K) ∧ ok oT pr ((d'.insertCup K k X).term K)

theorem entPlaced_disc {d : Disc W A} {P : List Step} {w : List W} {oT : ℕ} {p : π} {d' : Disc W A}
    (hp : isDisc p = true) (h : FamDiscAt d P d') (hok : ok oT p (d'.term K)) :
    EntPlaced K isDisc ok d (P, w, ([], oT, p)) :=
  ⟨_, by simpa using FamDiscAt.sub (K := K) h, hok,
    Or.inl (by simp only [hp, ite_true]; exact ⟨_, rfl, by simpa using h⟩)⟩

theorem entPlaced_ident {d : Disc W A} {P : List Step} {w' w : List W} {oT : ℕ} {p : π}
    (hp : isDisc p = false) (h : IdAt d P w) (hok : ok oT p (.ident w)) :
    EntPlaced K isDisc ok d (P, w', ([], oT, p)) :=
  ⟨_, by simpa using IdAt.sub (K := K) h, hok, Or.inl (by
    simp only [hp, Bool.false_eq_true, ite_false]; exact Or.inr ⟨_, rfl, by simpa using h⟩)⟩

theorem entPlaced_kept {d : Disc W A} {P : List Step} {w : List W} {oT : ℕ} {p : π} {u : Term W A}
    (h : KeptAt K d P u) (hok : ok oT p u) : EntPlaced K isDisc ok d (P, w, ([], oT, p)) :=
  ⟨_, by simpa using KeptAt.sub (K := K) h, hok, Or.inr (by simpa using h)⟩

/-- **The entries keep reading their parts after a cup is placed.** -/
theorem insEnt_placed (hs : SplitOK K isDisc ok splitAt cutAt)
    {d : Disc W A} {n : ℕ} {X : List W} {e : List Step × List W × (List Step × ℕ × π)}
    (he : EntPlaced K isDisc ok d e) :
    ∀ e' ∈ insEnt K isDisc splitAt cutAt d n X e, EntPlaced K isDisc ok (d.insertCup K n X) e' := by
  obtain ⟨u, hu, hok, hcl | hlam⟩ := he
  swap
  · obtain ⟨c1, c2, h'⟩ := KeptAt.insertCup (K := K) hlam n X
    intro e' he'
    by_cases hD : isDisc e.2.2.2.2 = true
    · simp only [insEnt, hD, ite_true, c1, Option.bind_none, List.mem_singleton] at he'
      subst he'; exact entPlaced_kept h' hok
    · simp only [insEnt, hD, Bool.false_eq_true, ite_false, c2, List.mem_singleton] at he'
      subst he'; exact entPlaced_kept h' hok
  by_cases hD : isDisc e.2.2.2.2 = true
  · simp only [hD, ite_true] at hcl
    obtain ⟨d', rfl, hda⟩ := hcl
    rcases FamDiscAt.insertCup (K := K) hda n X with ⟨k, hk, h'⟩ | ⟨hk, h'⟩
    · obtain ⟨pl, pr, hcut, hpl, hpr, hl, hr⟩ := hs.disc _ _ d' k X hD hok
      intro e' he'
      simp only [insEnt, hD, ite_true, hk, Option.bind_some, hcut, List.mem_cons, List.not_mem_nil,
        or_false] at he'
      rcases he' with rfl | rfl
      · exact entPlaced_disc hpl h' hl
      · exact entPlaced_disc hpr h' hr
    · intro e' he'
      simp only [insEnt, hD, ite_true, hk, Option.bind_none, List.mem_singleton] at he'
      subst he'
      exact entPlaced_disc hD h' hok
  · have hD' : isDisc e.2.2.2.2 = false := by simpa using hD
    simp only [hD', ite_false, Bool.false_eq_true] at hcl
    rcases hcl with ⟨a, rfl⟩ | ⟨w, rfl, hid⟩
    · have hn : Disc.insId K d n X (e.1 ++ e.2.2.1) = none := by
        rcases hsd : Disc.insId K d n X (e.1 ++ e.2.2.1) with _ | s
        · rfl
        · obtain ⟨w, hw⟩ := Disc.insId_sub d n X _ s hsd
          rw [hu] at hw; cases hw
      intro e' he'
      simp only [insEnt, hD', hn, Bool.false_eq_true, ite_false, List.mem_singleton] at he'
      subst he'
      refine ⟨_, by simpa using Disc.insT_atom d n X _ a hu, hok, Or.inl ?_⟩
      simp only [hD', Bool.false_eq_true, ite_false]
      exact Or.inl ⟨a, rfl⟩
    · rcases IdAt.insertCup (K := K) hid n X with ⟨Pl, Pr, k, hsd, hk, hl, hr⟩ | ⟨hsd, h'⟩
      · obtain ⟨pl, pr, hsp, hpl, hpr, hokl, hokr⟩ := hs.ident _ _ w k hD' hok hk
        intro e' he'
        simp only [insEnt, hD', hsd, hsp, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
          or_false] at he'
        rcases he' with rfl | rfl
        · exact entPlaced_ident hpl hl hokl
        · exact entPlaced_ident hpr hr hokr
      · intro e' he'
        simp only [insEnt, hD', hsd, Bool.false_eq_true, ite_false, List.mem_singleton] at he'
        subst he'
        exact entPlaced_ident hD' h' hok

/-- **The entries keep reading their parts after a cup is placed**, the new cup included. -/
theorem insEL_placed (hs : SplitOK K isDisc ok splitAt cutAt)
    {d : Disc W A} {n : ℕ} {X : List W} {k : List Step × ℕ × π}
    {es : List (List Step × List W × (List Step × ℕ × π))} (hk0 : k.1 = []) (hkD : isDisc k.2.2 = false)
    (hk : ok k.2.1 k.2.2 (.atom (K.cup X))) (hes : ∀ e ∈ es, EntPlaced K isDisc ok d e) :
    ∀ e ∈ insEL K isDisc splitAt cutAt d n X k es, EntPlaced K isDisc ok (d.insertCup K n X) e := by
  intro e he
  simp only [insEL, List.mem_cons, List.mem_flatMap] at he
  rcases he with rfl | ⟨e₀, he₀, he⟩
  · refine ⟨_, ?_, hk, ?_⟩
    · simp only [hk0, List.append_nil]
      exact Disc.insNew_sub d n X
    · refine Or.inl ?_
      simp only [hkD, Bool.false_eq_true, ite_false]; exact Or.inl ⟨_, rfl⟩
  · exact insEnt_placed hs (hes e₀ he₀) e he

/-- **The entries keep reading their parts after the cups of the blocks are placed**, the cup of the block number `j`
being read with the leaf and kind `kf j`. -/
theorem insCupsEL_placed (hs : SplitOK K isDisc ok splitAt cutAt) :
    ∀ (d : Disc W A) (n : ℕ) (Xs : List (List W)) (kf : ℕ → List Step × ℕ × π)
      (es : List (List Step × List W × (List Step × ℕ × π))),
      (∀ j (hj : j < Xs.length), (kf j).1 = [] ∧ isDisc (kf j).2.2 = false ∧
        ok (kf j).2.1 (kf j).2.2 (.atom (K.cup Xs[j]))) →
      (∀ e ∈ es, EntPlaced K isDisc ok d e) →
        ∀ e ∈ insCupsEL K isDisc splitAt cutAt d n Xs kf es, EntPlaced K isDisc ok (d.insertCups K n Xs) e
  | _, _, [], _, _, _, hes => hes
  | d, n, X :: Xs, kf, es, hkf, hes => by
      simp only [insCupsEL, Disc.insertCups]
      refine insCupsEL_placed hs _ _ Xs _ _ (fun j hj => hkf (j + 1) (by simp; omega)) ?_
      obtain ⟨h0, h1, h2⟩ := hkf 0 (by simp)
      exact insEL_placed hs h0 h1 (by simpa using h2) hes

end Entries

end SymPlGH.Paper.Section14Composite

