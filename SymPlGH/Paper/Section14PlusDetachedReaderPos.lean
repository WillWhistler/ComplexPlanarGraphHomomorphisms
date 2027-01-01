module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The first variable of a part of the term of a disc, and the cups placed later (Section 14.10, Lemma 14.47)

Weigh each part of a composite by a number (for the written-out term: the number of variables of the part). The weight
of a composite is the sum over its parts (`Term.wsum`), and the weight before the part at a path the sum over the parts
before it (`Term.wpre`); for the written-out term this is the first variable of the part (`posAt_flatten_sub`).

When every cup weighs nothing, a cup placed in the front of a disc keeps the weight of the disc
(`Disc.wsum_insertCup`) and the weight before every map of the kinds, at its moved path (`Disc.wpre_insT_atom`). So an
entry of a part at a map of the kinds that no cup splits keeps its map of the kinds and the weight before it
through the cups placed later (`DiscInsE.atom_entry`, `BodyInsE.atom_entry`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Weights

variable {W A : Type} (wt : A → ℕ)

/-- **The weight of a composite**: the sum of the weights of its parts. -/
def Term.wsum : Term W A → ℕ
  | .atom a => wt a
  | .ident _ => 0
  | .comp f g => Term.wsum f + Term.wsum g
  | .tensor f g => Term.wsum f + Term.wsum g

/-- **The weight before the part at a path**: the sum of the weights of the parts before it. -/
def Term.wpre : Term W A → List Step → ℕ
  | _, [] => 0
  | .comp f _, Step.compL :: p => Term.wpre f p
  | .comp f g, Step.compR :: p => Term.wsum wt f + Term.wpre g p
  | .tensor f _, Step.tens_l :: p => Term.wpre f p
  | .tensor f g, Step.tens_r :: p => Term.wsum wt f + Term.wpre g p
  | _, _ :: _ => 0

variable {wt}

theorem Term.wpre_append : ∀ (t : Term W A) (P Q : List Step) (u : Term W A), t.sub P = some u →
    Term.wpre wt t (P ++ Q) = Term.wpre wt t P + Term.wpre wt u Q
  | t, [], Q, u, h => by simp [Term.sub] at h; subst h; simp [Term.wpre]
  | .comp f g, Step.compL :: P, Q, u, h => by
      simp only [Term.sub] at h; simp only [List.cons_append, Term.wpre]; exact Term.wpre_append f P Q u h
  | .comp f g, Step.compR :: P, Q, u, h => by
      simp only [Term.sub] at h; simp only [List.cons_append, Term.wpre]
      rw [Term.wpre_append g P Q u h]; omega
  | .tensor f g, Step.tens_l :: P, Q, u, h => by
      simp only [Term.sub] at h; simp only [List.cons_append, Term.wpre]; exact Term.wpre_append f P Q u h
  | .tensor f g, Step.tens_r :: P, Q, u, h => by
      simp only [Term.sub] at h; simp only [List.cons_append, Term.wpre]
      rw [Term.wpre_append g P Q u h]; omega
  | .comp _ _, Step.tens_l :: _, _, _, h | .comp _ _, Step.tens_r :: _, _, _, h
  | .tensor _ _, Step.compL :: _, _, _, h | .tensor _ _, Step.compR :: _, _, _, h
  | .atom _, _ :: _, _, _, h | .ident _, _ :: _, _, _, h => by simp [Term.sub] at h

theorem Term.wpre_ident (w : List W) : ∀ P : List Step, Term.wpre wt (Term.ident w : Term W A) P = 0
  | [] => rfl
  | s :: _ => by cases s <;> rfl

variable (K : Kinds W A) (hcup : ∀ X, wt (K.cup X) = 0)
include hcup

mutual
/-- **A cup placed in the front of a disc keeps its weight**, when cups weigh nothing. -/
theorem Disc.wsum_insertCup : ∀ (d : Disc W A) (n : ℕ) (X : List W),
    Term.wsum wt ((d.insertCup K n X).term K) = Term.wsum wt (d.term K)
  | .local p lam b, n, X => by
      rw [Disc.insertCup]
      split_ifs
      · cases lam <;> simp [Disc.term, Body.term, Term.wsum, hcup]
      · cases lam <;> simp [Disc.term, Body.term, Term.wsum, hcup]
      · cases lam <;> simp [Disc.term, Term.wsum, Body.wsum_insertCup b n X]
  | .wrap p Y chi d, n, X => by
      rw [Disc.insertCup]
      split_ifs
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Term.wsum, Disc.wsum_insertCup d (n - Y.length) X]
  | .bend Y, n, X => by
      rw [Disc.insertCup]
      split_ifs <;> simp [Disc.term, Body.term, Term.wsum, hcup]
  | .pairing d L Y R pp, n, X => by
      rw [Disc.insertCup]
      split_ifs
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Term.wsum, Disc.wsum_insertCup d n X]
      · simp [Disc.term, Term.wsum, Disc.wsum_insertCup d (n + 2 * Y.length) X]
  | .bendFront q d Y, n, X => by
      rw [Disc.insertCup]
      split_ifs
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Disc.term, Term.wsum, Disc.wsum_insertCup d n X]

/-- The construction (C1) version of `Disc.wsum_insertCup`. -/
theorem Body.wsum_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W),
    Term.wsum wt ((b.insertCup K n X).term K) = Term.wsum wt (b.term K)
  | .nil, n, X => by simp [Body.insertCup, Disc.term, Body.term, Term.wsum, hcup]
  | .disc d r, n, X => by
      rw [Body.insertCup]
      split_ifs
      · simp [Body.term, Term.wsum, Disc.wsum_insertCup d n X]
      · simp [Body.term, Term.wsum, Body.wsum_insertCup r (n - (Disc.front K d).length) X]
  | .leg w r, n, X => by
      rw [Body.insertCup]
      split_ifs
      · simp [Disc.term, Body.term, Term.wsum, hcup]
      · simp [Body.term, Term.wsum, Body.wsum_insertCup r (n - w.length) X]
end

mutual
/-- **A cup placed in the front of a disc keeps the weight before every map of the kinds**, at its moved path, when
cups weigh nothing. -/
theorem Disc.wpre_insT_atom : ∀ (d : Disc W A) (n : ℕ) (X : List W) (P : List Step) (a : A),
    (d.term K).sub P = some (.atom a) →
      Term.wpre wt ((d.insertCup K n X).term K) (Disc.insT K d n X P) = Term.wpre wt (d.term K) P
  | d, n, X, P, a, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01, Disc.insT_ends d n X P h01]
        by_cases h0 : n = 0
        · simp [h0, Disc.term, Body.term, Term.wpre, Term.wsum, hcup]
        · simp [h0, Disc.term, Body.term, Term.wpre]
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1, h with
      | .local p none b, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          exact Body.wpre_insT_atom b n X P a h
      | .local p (some l) b, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P'⟩
          · simp [Term.sub] at h
          cases s
          · simp [Term.wpre]
          · simp only [Term.sub] at h
            simp only [Term.wpre, Body.wpre_insT_atom b n X P' a h]
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .wrap p Y chi d, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simp [Term.wpre]
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp [Term.wpre]
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · simp [Term.wpre]
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simp only [Term.sub] at h
                  simp only [List.cons_append, List.nil_append, Term.wpre,
                    Disc.wpre_insT_atom d (n - Y.length) X P a h]
                · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d (n - Y.length) X]
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .bend Y, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.wpre, Term.wsum]
          · cases s <;> simp [Term.sub] at h
      | .pairing d L Y R pp, h1, h =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, ite_true, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h
              simp only [Term.wpre, Disc.wpre_insT_atom d n X P a h]
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom L a P)
              · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d n X]
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h
              simp only [Term.wpre, Disc.wpre_insT_atom d (n + 2 * Y.length) X P a h]
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d (n + 2 * Y.length) X]
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d (n + 2 * Y.length) X]
                · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom R a P)
            · simp [Term.sub] at h
            · simp [Term.sub] at h
      | .bendFront q d Y, h1, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simp [Term.wpre]
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp [Term.sub] at h
            · simp [Term.sub] at h
            · simp only [Term.sub] at h
              simp only [Term.wpre, Disc.wpre_insT_atom d n X P a h]
            · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d n X]
          · simp [Term.sub] at h
          · simp [Term.sub] at h

/-- The construction (C1) version of `Disc.wpre_insT_atom`. -/
theorem Body.wpre_insT_atom : ∀ (b : Body W A) (n : ℕ) (X : List W) (P : List Step) (a : A),
    (b.term K).sub P = some (.atom a) →
      Term.wpre wt ((b.insertCup K n X).term K) (Body.insT K b n X P) = Term.wpre wt (b.term K) P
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
        · simp only [Term.sub] at h
          simp only [Term.wpre, Disc.wpre_insT_atom d n X P a h]
        · simp [Term.wpre, Term.wsum, Disc.wsum_insertCup K hcup d n X]
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · simp [Term.wpre]
        · simp only [Term.sub] at h
          simp only [Term.wpre, Body.wpre_insT_atom r (n - (Disc.front K d).length) X P a h]
  | .leg w r, n, X, P, a, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, h0, ite_true, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simp [Term.wpre, Term.wsum, Disc.term, hcup]
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simp only [Term.sub] at h
          simp only [Term.wpre, Body.wpre_insT_atom r (n - w.length) X P a h]
end

end Weights

section Entries

variable {W A : Type} {wt : A → ℕ} {K : Kinds W A} {π : Type} {isDisc : π → Bool}
  {splitAt : ℕ → π → Option (π × π)} {cutAt : ℕ → ℕ → π → Option (π × π)}

local notation "𝓔" => List (List Step × List W × (List Step × ℕ × π))

/-- **An entry at a map of the kinds through the cups placed later**: an entry of a part that is not a whole disc,
naming a map of the kinds, is moved to an entry naming the same map of the kinds with the same weight before it, with
the same string, leaf and kind. -/
theorem DiscInsE.atom_entry (hcup : ∀ X, wt (K.cup X) = 0) {d F : Disc W A} {E E' : 𝓔} {σ : ℕ → ℕ}
    (h : DiscInsE K isDisc splitAt cutAt d E F E' σ) :
    ∀ e ∈ E, isDisc e.2.2.2.2 = false → ∀ a, (d.term K).sub (e.1 ++ e.2.2.1) = some (.atom a) →
      ∃ e' ∈ E', (F.term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
        Term.wpre wt (F.term K) (e'.1 ++ e'.2.2.1) = Term.wpre wt (d.term K) (e.1 ++ e.2.2.1) ∧
        e'.2.1 = e.2.1 ∧ e'.2.2.2 = e.2.2.2 := by
  induction h with
  | refl => exact fun e he _ a ha => ⟨e, he, ha, rfl, rfl, rfl⟩
  | @cup F E0 E' σ n X k hprev hpl hn hX ih =>
      intro e he hd a ha
      obtain ⟨e', he', ha', hw', h1, h2⟩ := ih e he hd a ha
      have hd' : isDisc e'.2.2.2.2 = false := by rw [h2]; exact hd
      have hnone : Disc.insId K F n X (e'.1 ++ e'.2.2.1) = none := by
        cases hi : Disc.insId K F n X (e'.1 ++ e'.2.2.1) with
        | none => rfl
        | some s =>
            obtain ⟨w, hw⟩ := Disc.insId_sub F n X _ s hi
            rw [ha'] at hw; cases hw
      refine ⟨(Disc.insT K F n X (e'.1 ++ e'.2.2.1), e'.2.1, ([], e'.2.2.2)), ?_, ?_, ?_, h1, h2⟩
      · simp only [insEL, List.mem_cons, List.mem_flatMap]
        refine Or.inr ⟨e', he', ?_⟩
        simp only [insEnt, hd', Bool.false_eq_true, ite_false, hnone]
        exact List.mem_singleton_self _
      · simpa using Disc.insT_atom F n X _ a ha'
      · simp only [List.append_nil]
        rw [Disc.wpre_insT_atom K hcup F n X _ a ha', hw']

/-- The construction (C1) version of `DiscInsE.atom_entry`. -/
theorem BodyInsE.atom_entry (hcup : ∀ X, wt (K.cup X) = 0) {b B : Body W A} {E E' : 𝓔} {σ : ℕ → ℕ}
    (h : BodyInsE K isDisc splitAt cutAt b E B E' σ) :
    ∀ e ∈ E, isDisc e.2.2.2.2 = false → ∀ a, (b.term K).sub (e.1 ++ e.2.2.1) = some (.atom a) →
      ∃ e' ∈ E', (B.term K).sub (e'.1 ++ e'.2.2.1) = some (.atom a) ∧
        Term.wpre wt (B.term K) (e'.1 ++ e'.2.2.1) = Term.wpre wt (b.term K) (e.1 ++ e.2.2.1) ∧
        e'.2.1 = e.2.1 ∧ e'.2.2.2 = e.2.2.2 := by
  induction h with
  | refl => exact fun e he _ a ha => ⟨e, he, ha, rfl, rfl, rfl⟩
  | @cup B E0 E' σ n X k hprev hpl hn hX ih =>
      intro e he hd a ha
      obtain ⟨e', he', ha', hw', h1, h2⟩ := ih e he hd a ha
      have hd' : isDisc e'.2.2.2.2 = false := by rw [h2]; exact hd
      have hnone : Body.insId K B n X (e'.1 ++ e'.2.2.1) = none := by
        cases hi : Body.insId K B n X (e'.1 ++ e'.2.2.1) with
        | none => rfl
        | some s =>
            obtain ⟨w, hw⟩ := Body.insId_sub B n X _ s hi
            rw [ha'] at hw; cases hw
      refine ⟨(Body.insT K B n X (e'.1 ++ e'.2.2.1), e'.2.1, ([], e'.2.2.2)), ?_, ?_, ?_, h1, h2⟩
      · simp only [bodyInsEL, List.mem_cons, List.mem_flatMap]
        refine Or.inr ⟨e', he', ?_⟩
        simp only [bodyInsEnt, hd', Bool.false_eq_true, ite_false, hnone]
        exact List.mem_singleton_self _
      · simpa using Body.insT_atom B n X _ a ha'
      · simp only [List.append_nil]
        rw [Body.wpre_insT_atom K hcup B n X _ a ha', hw']

end Entries

section Flatten

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The number of variables of a part written out. -/
def pieceVars (a : Piece P) : ℕ := nVars a.expr

theorem nVars_eq_varCount {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, nVars c = plusVarCount c
  | .occ _ | .read _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => rfl
  | .select ls => by simp [nVars, CExpr.varKinds, plusVarCount]
  | .comp f g => by
      simp only [nVars, CExpr.varKinds, List.length_append, plusVarCount] at *
      rw [← nVars_eq_varCount f, ← nVars_eq_varCount g]
  | .tensor f g => by
      simp only [nVars, CExpr.varKinds, List.length_append, plusVarCount] at *
      rw [← nVars_eq_varCount f, ← nVars_eq_varCount g]

/-- **The number of variables of a composite written out** is its weight by the numbers of variables of its parts. -/
theorem nVars_flatten : ∀ t : Term Letter (Piece P), nVars (flatten Cat ws t) = Term.wsum (pieceVars (P := P)) t
  | .atom a => rfl
  | .ident w => by
      simp only [flatten, Term.wsum]
      rw [nVars_eq_varCount, plusVarCount_idPorts]
  | .comp f g => by
      simp only [flatten, Term.wsum, nVars, CExpr.varKinds, List.length_append] at *
      rw [← nVars_flatten f, ← nVars_flatten g]
  | .tensor f g => by
      simp only [flatten, Term.wsum, nVars, CExpr.varKinds, List.length_append] at *
      rw [← nVars_flatten f, ← nVars_flatten g]

theorem pieceVars_cup (X : Word) : pieceVars ((plusKinds Cat ws).cup X) = 0 := by
  show nVars (Cat.cupPorts ws (leafPorts Cat ws X)) = 0
  rw [nVars_eq_varCount, plusVarCount_cupPorts]

/-- **The part at a path of a composite, written out, stands at the first leaf `compressedBase` and the first variable
of the weight before it.** -/
theorem posAt_flatten_sub' {c : CExpr P.R.signature} :
    ∀ (Q : List Step) (t u : Term Letter (Piece P)) (o i vb : ℕ), PosAt c (flatten Cat ws t) o i vb →
      t.sub Q = some u →
      ∃ i', PosAt c (flatten Cat ws u) (compressedBase (flatten Cat ws t) Q o) i'
        (vb + Term.wpre (pieceVars (P := P)) t Q)
  | [], t, u, o, i, vb, h, hs => by
      simp only [Term.sub, Option.some.injEq] at hs; subst hs
      exact ⟨i, by simpa [compressedBase, Term.wpre] using h⟩
  | Step.compL :: Q, .comp f g, u, o, i, vb, h, hs => by
      simp only [Term.sub] at hs
      simpa [compressedBase, Term.wpre, flatten] using posAt_flatten_sub' Q f u o _ vb (PosAt.compL h) hs
  | Step.compR :: Q, .comp f g, u, o, i, vb, h, hs => by
      simp only [Term.sub] at hs
      obtain ⟨i', h'⟩ := posAt_flatten_sub' Q g u _ _ _ (PosAt.compR h) hs
      refine ⟨i', ?_⟩
      simp only [compressedBase, Term.wpre, flatten]
      rw [← nVars_flatten, ← Nat.add_assoc]; exact h'
  | Step.tens_l :: Q, .tensor f g, u, o, i, vb, h, hs => by
      simp only [Term.sub] at hs
      simpa [compressedBase, Term.wpre, flatten] using posAt_flatten_sub' Q f u o _ vb (PosAt.tens_l h) hs
  | Step.tens_r :: Q, .tensor f g, u, o, i, vb, h, hs => by
      simp only [Term.sub] at hs
      obtain ⟨i', h'⟩ := posAt_flatten_sub' Q g u _ _ _ (PosAt.tens_r h) hs
      refine ⟨i', ?_⟩
      simp only [compressedBase, Term.wpre, flatten]
      rw [← nVars_flatten, ← Nat.add_assoc]; exact h'
  | Step.compL :: _, .tensor _ _, _, _, _, _, _, hs | Step.compR :: _, .tensor _ _, _, _, _, _, _, hs
  | Step.tens_l :: _, .comp _ _, _, _, _, _, _, hs | Step.tens_r :: _, .comp _ _, _, _, _, _, _, hs
  | _ :: _, .atom _, _, _, _, _, _, hs | _ :: _, .ident _, _, _, _, _, _, hs => by simp [Term.sub] at hs

theorem posAt_flatten_sub {t u : Term Letter (Piece P)} {Q : List Step} (hs : t.sub Q = some u) :
    ∃ i', PosAt (flatten Cat ws t) (flatten Cat ws u) (compressedBase (flatten Cat ws t) Q 0) i'
      (Term.wpre (pieceVars (P := P)) t Q) := by
  simpa using posAt_flatten_sub' Cat ws Q t u 0 0 0 .refl hs

end Flatten

end SymPlGH.Paper.Section14Composite
