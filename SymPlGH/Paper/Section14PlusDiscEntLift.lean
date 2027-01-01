module

public import SymPlGH.Paper.Section14PlusDiscLetterMove
public import SymPlGH.Paper.Section14PlusDiscLetterPlace

/-!
# The right lifts of the parts of a disc after cups are placed (Section 14.10, Lemma 14.47)

The right lift of a part of a composite at a path, given the right lift of the composite (`tLift`), changes only at a
step into the first arm of a tensor product, by the output permutation of the second arm. When a cup is placed in the
front of a disc (`Disc.insertCup`), a map of the kinds keeps its right lift at its moved path (`Disc.insT_tLift`), as
soon as a cup and the empty identity have output permutation `1`, the output permutations of a tensor product compose,
and a placed cup changes neither the output permutation of a construction (C1) nor that of the identity of a string.

For a written-out expression the right lift of a part at a path is read by `cLift`; a part at a path sits there with
that right lift (`PosAtL.along`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section TermLift

variable {W A : Type} (K : Kinds W A) {H : Type} [Group H] (out : Term W A → H)

/-- **The right lift of the part of a composite at a path**, the composite read at the right lift `l`. -/
def tLift : Term W A → List Step → H → H
  | .comp f _, Step.compL :: p, l => tLift f p l
  | .comp _ g, Step.compR :: p, l => tLift g p l
  | .tensor f g, Step.tens_l :: p, l => tLift f p (permLift (out g) l)
  | .tensor _ g, Step.tens_r :: p, l => tLift g p l
  | _, _, l => l

variable {K out}
variable {okA : A → Prop} {okW : List W → Prop}
variable (hid : out (.ident []) = 1) (hcup : ∀ X, out (.atom (K.cup X)) = 1)
  (hmul : ∀ f g, out (.tensor f g) = out g * out f)
  (hins : ∀ (b : Body W A) n X, okW X → (∀ a ∈ (b.term K).parts, okA a) →
    out ((b.insertCup K n X).term K) = out (b.term K))
  (hidIns : ∀ (L : List W) n X, okW X → out (.ident (L.take n ++ (X ++ dualStr K X) ++ L.drop n)) = out (.ident L))

theorem tLift_nil (t : Term W A) (l : H) : tLift out t [] l = l := by cases t <;> rfl

include hid hcup hmul hins hidIns

mutual
/-- **A map of the kinds keeps its right lift** after a cup is placed, at its moved path. -/
theorem Disc.insT_tLift : ∀ (d : Disc W A) (n : ℕ) (X : List W) (P : List Step) (a : A) (l : H),
    okW X → (∀ b ∈ (d.term K).parts, okA b) → (d.term K).sub P = some (.atom a) →
      tLift out ((d.insertCup K n X).term K) (Disc.insT K d n X P) l = tLift out (d.term K) P l
  | d, n, X, P, a, l, hX, hok, h => by
      by_cases h01 : n = 0 ∨ (¬ n = 0 ∧ (Disc.front K d).length ≤ n)
      · rw [insertCup_ends d n X h01, Disc.insT_ends d n X P h01]
        by_cases h0 : n = 0
        · simp [h0, Disc.term, Body.term, tLift, hid, permLift]
        · simp [h0, Disc.term, Body.term, tLift, hid, hcup, hmul, permLift]
      have h0 : ¬ n = 0 := fun h => h01 (Or.inl h)
      have h1 : ¬ (Disc.front K d).length ≤ n := fun h => h01 (Or.inr ⟨h0, h⟩)
      match d, h1, hok, h with
      | .local p none b, h1, hok, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          exact Body.insT_tLift b n X P a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
      | .local p (some lm) b, h1, hok, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P'⟩
          · simp [Term.sub] at h
          cases s
          · simp [tLift]
          · simp only [Term.sub] at h; simp only [tLift]; exact Body.insT_tLift b n X P' a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .wrap p Y chi d, h1, hok, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simp [tLift]
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp [tLift]
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom Y a P)
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simp only [Term.sub, List.cons_append, List.nil_append] at h ⊢
                  simp only [tLift]
                  exact Disc.insT_tLift d (n - Y.length) X P a _ hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
                · simp [tLift]
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp [Term.sub] at h
          · simp [Term.sub] at h
      | .bend Y, h1, hok, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [tLift, tLift_nil]
          · cases s <;> simp [Term.sub] at h
      | .pairing d L Y R pp, h1, hok, h =>
          by_cases h2 : n ≤ L.length
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, ite_true, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h; simp only [tLift]; exact Disc.insT_tLift d n X P a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom L a P)
              · simp [tLift]
            · simp [Term.sub] at h
            · simp [Term.sub] at h
          · simp only [Disc.insertCup, Disc.insT, h0, h1, h2, ite_false, Disc.term] at h ⊢
            rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp only [Term.sub] at h; simp only [tLift]; exact Disc.insT_tLift d (n + 2 * Y.length) X P a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
            · rcases P with _ | ⟨s, P⟩
              · simp [Term.sub] at h
              cases s
              · simp [Term.sub] at h
              · simp [Term.sub] at h
              · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom L a P)
              · rcases P with _ | ⟨s, P⟩
                · simp [Term.sub] at h
                cases s
                · simp [Term.sub] at h
                · simp [Term.sub] at h
                · simp only [tLift]; rw [hidIns _ _ _ hX]
                · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom R a P)
            · simp [Term.sub] at h
            · simp [Term.sub] at h
      | .bendFront q d Y, h1, hok, h =>
          simp only [Disc.insertCup, Disc.insT, h0, h1, ite_false, Disc.term] at h ⊢
          rcases P with _ | ⟨s, P⟩
          · simp [Term.sub] at h
          cases s
          · simp [tLift]
          · rcases P with _ | ⟨s, P⟩
            · simp [Term.sub] at h
            cases s
            · simp [Term.sub] at h
            · simp [Term.sub] at h
            · simp only [Term.sub] at h; simp only [tLift]; exact Disc.insT_tLift d n X P a _ hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
            · simp [tLift]
          · simp [Term.sub] at h
          · simp [Term.sub] at h

/-- The construction (C1) version of `Disc.insT_tLift`. -/
theorem Body.insT_tLift : ∀ (b : Body W A) (n : ℕ) (X : List W) (P : List Step) (a : A) (l : H),
    okW X → (∀ c ∈ (b.term K).parts, okA c) → (b.term K).sub P = some (.atom a) →
      tLift out ((b.insertCup K n X).term K) (Body.insT K b n X P) l = tLift out (b.term K) P l
  | .nil, n, X, P, a, l, hX, hok, h => by
      simp only [Body.term] at h
      exact absurd h (ident_sub_ne_atom [] a P)
  | .disc d r, n, X, P, a, l, hX, hok, h => by
      by_cases h0 : n ≤ (Disc.front K d).length
      · simp only [Body.insertCup, Body.insT, h0, ite_true, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · simp only [Term.sub] at h; simp only [tLift]; exact Disc.insT_tLift d n X P a _ hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
        · simp [tLift]
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · simp only [tLift]; rw [hins _ _ _ hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc]))]
        · simp only [Term.sub] at h; simp only [tLift]
          exact Body.insT_tLift r (n - (Disc.front K d).length) X P a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
  | .leg w r, n, X, P, a, l, hX, hok, h => by
      by_cases h0 : n < w.length ∨ (n = w.length ∧ r.headLeg)
      · simp only [Body.insertCup, Body.insT, h0, ite_true, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simp [tLift]
      · simp only [Body.insertCup, Body.insT, h0, ite_false, Body.term] at h ⊢
        rcases P with _ | ⟨s, P⟩
        · simp [Term.sub] at h
        cases s
        · simp [Term.sub] at h
        · simp [Term.sub] at h
        · exact absurd h (by simpa [Term.sub] using ident_sub_ne_atom w a P)
        · simp only [Term.sub] at h; simp only [tLift]; exact Body.insT_tLift r (n - w.length) X P a l hX (fun c hc => hok c (by simp [Disc.term, Body.term, Term.parts, hc])) h
end

end TermLift

end SymPlGH.Paper.Section14Composite
