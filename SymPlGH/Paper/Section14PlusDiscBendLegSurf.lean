module

public import SymPlGH.Paper.Section14PlusDiscNodeChildBend

/-!
# The identities of the legs of a construction after the cups placed later (Section 14.10, Lemma 14.47)

An identity of a string of legs of `Λ` standing in a construction (C1) (not inside one of its discs) carries each of its
letters to a letter of the front and a letter of the source of the construction (`IdSurfB`). A cup placed in the front
splits the identity in two when it falls between two of its wires (`Body.insId`), the letter going to the half that holds
it; otherwise the identity moves to `Body.insT`. The letter of the front moves by `insShift`, the letter of the source
stays, the ports of the cups being empty (`IdSurfB.insert`). An entry of identities of ports follows the same way, its
window being split by `splitAtL` (`BodyInsE.idents`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Record

variable {W A : Type} (K : Kinds W A)

/-- **A letter of an identity of legs of a construction (C1)**: the identity at the path `P` of the term of the
construction stands on a string of legs of the construction itself; its letter `j` is the letter `k` of the front and
the letter `kS` of the source of the construction. -/
inductive IdSurfB : Body W A → List Step → ℕ → ℕ → ℕ → Prop
  | leg {w : List W} (r : Body W A) {j : ℕ} : j < w.length → IdSurfB (.leg w r) [Step.tens_l] j j j
  | legR (w : List W) {r : Body W A} {P : List Step} {j k kS : ℕ} :
      IdSurfB r P j k kS → IdSurfB (.leg w r) (Step.tens_r :: P) j (w.length + k) (w.length + kS)
  | discR (d : Disc W A) {r : Body W A} {P : List Step} {j k kS : ℕ} :
      IdSurfB r P j k kS → IdSurfB (.disc d r) (Step.tens_r :: P) j ((d.front K).length + k) (d.port.length + kS)

variable {K}

theorem IdSurfB.congr {b : Body W A} {P : List Step} {j k kS k' kS' : ℕ} (h : IdSurfB K b P j k kS) (hk : k = k')
    (hkS : kS = kS') : IdSurfB K b P j k' kS' := hk ▸ hkS ▸ h

private theorem insShift_add_left (n m a k : ℕ) (h : a ≤ n) :
    insShift n m (a + k) = a + insShift (n - a) m k := by
  unfold insShift; split_ifs <;> omega

private theorem insShift_of_le (n m k : ℕ) (h : n ≤ k) : insShift n m k = k + m := by
  unfold insShift; split_ifs <;> omega

private theorem insShift_of_lt (n m k : ℕ) (h : k < n) : insShift n m k = k := by
  unfold insShift; split_ifs; omega

private theorem len_front_bend (X : List W) : ((Disc.bend (A := A) X).front K).length = 2 * X.length := by
  simp [Disc.front, len_dualStr]; omega

/-- **A letter of an identity of legs after a cup is placed**: the identity split at the cup (the letter in the half
that holds it) or moved whole; the letter of the front moved by `insShift`, the letter of the source kept. -/
theorem IdSurfB.insert {b : Body W A} {P : List Step} {j k kS : ℕ} (h : IdSurfB K b P j k kS) :
    ∀ (n : ℕ) (X : List W), b.Placeable K n → n ≤ (b.front K).length →
    match Body.insId K b n X P with
    | some s => (j < s.2.2 ∧ IdSurfB K (b.insertCup K n X) s.1 j (insShift n (2 * X.length) k) kS) ∨
        (s.2.2 ≤ j ∧ IdSurfB K (b.insertCup K n X) s.2.1 (j - s.2.2) (insShift n (2 * X.length) k) kS)
    | none => IdSurfB K (b.insertCup K n X) (Body.insT K b n X P) j (insShift n (2 * X.length) k) kS := by
  induction h with
  | @leg w r j hj =>
    intro n X _ _
    by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
    · simp only [Body.insId, Body.insertCup, hc, ite_true]
      by_cases hjn : j < n
      · refine Or.inl ⟨hjn, ?_⟩
        rw [insShift_of_lt _ _ _ hjn]
        exact .leg _ (by simp; omega)
      · have hnw : n ≤ w.length := by omega
        refine Or.inr ⟨by omega, ?_⟩
        refine (IdSurfB.legR (w.take n) (IdSurfB.discR (.bend X) (IdSurfB.leg r (w := w.drop n) (j := j - n)
          (by simp; omega)))).congr ?_ ?_
        · rw [insShift_of_le _ _ _ (by omega), len_front_bend]; simp; omega
        · simp [Disc.port]; omega
    · have hnw : w.length ≤ n := by omega
      simp only [Body.insId, Body.insT, Body.insertCup, hc, ite_false]
      rw [insShift_of_lt _ _ _ (by omega)]
      exact .leg _ hj
  | @legR w r P j k kS h ih =>
    intro n X hp hn
    by_cases hc : n < w.length ∨ (n = w.length ∧ r.headLeg)
    · have hnw : n ≤ w.length := by omega
      simp only [Body.insId, Body.insT, Body.insertCup, hc, ite_true]
      refine (IdSurfB.legR (w.take n) (IdSurfB.discR (.bend X) (IdSurfB.legR (w.drop n) h))).congr ?_ ?_
      · rw [insShift_of_le _ _ _ (by omega), len_front_bend]; simp; omega
      · simp [Disc.port]; omega
    · have hnw : w.length ≤ n := by omega
      have hpr : r.Placeable K (n - w.length) := by
        simp only [Body.Placeable] at hp
        rcases hp with h1 | h1 | h1
        · exact absurd (Or.inl h1) hc
        · exact absurd (Or.inr h1) hc
        · exact h1.2
      have hnr : n - w.length ≤ (r.front K).length := by simp [Body.front] at hn; omega
      have ih' := ih (n - w.length) X hpr hnr
      simp only [Body.insId, Body.insT, Body.insertCup, hc, ite_false]
      rw [insShift_add_left _ _ _ _ hnw]
      rcases hs : Body.insId K r (n - w.length) X P with _ | ⟨Pl, Pr, m⟩
      · rw [hs] at ih'
        simp only [Option.map_none]
        exact .legR w ih'
      · rw [hs] at ih'
        simp only [Option.map_some, preSplit]
        rcases ih' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, .legR w h2⟩
        · exact Or.inr ⟨h1, .legR w h2⟩
  | @discR d r P j k kS h ih =>
    intro n X hp hn
    by_cases hc : n ≤ (d.front K).length
    · have hpd : d.Placeable K n := by
        simp only [Body.Placeable] at hp
        rcases hp with h1 | h1
        · exact h1.2
        · omega
      simp only [Body.insId, Body.insT, Body.insertCup, hc, ite_true]
      refine (IdSurfB.discR (d.insertCup K n X) h).congr ?_ ?_
      · rw [len_front_insertCup d n X hpd hc, insShift_of_le _ _ _ (by omega)]; omega
      · rw [Disc.port_insertCup]
    · have hpr : r.Placeable K (n - (d.front K).length) := by
        simp only [Body.Placeable] at hp
        rcases hp with h1 | h1
        · omega
        · exact h1.2
      have hnr : n - (d.front K).length ≤ (r.front K).length := by simp [Body.front] at hn; omega
      have ih' := ih (n - (d.front K).length) X hpr hnr
      simp only [Body.insId, Body.insT, Body.insertCup, hc, ite_false]
      rw [insShift_add_left _ _ _ _ (by omega)]
      rcases hs : Body.insId K r (n - (d.front K).length) X P with _ | ⟨Pl, Pr, m⟩
      · rw [hs] at ih'
        simp only [Option.map_none]
        exact .discR d ih'
      · rw [hs] at ih'
        simp only [Option.map_some, preSplit]
        rcases ih' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, .discR d h2⟩
        · exact Or.inr ⟨h1, .discR d h2⟩

/-- **An entry of identities of ports of a string of legs after the cups placed later**: for a letter with the letter
number `g` in the window of the entry, an entry moved with the cups (its window split by `splitAtL`) holds `g` in its
window and names an identity of legs whose letter `g - lo'` is the letter `σ k` of the front, the letter of the source
kept. -/
theorem BodyInsE.idents {b : Body W A} {E : List (List Step × List W × (List Step × ℕ × LetterPart))} {w : List W} {p q : List Step} {o : ℕ} {ls : List ℕ}
    {lo g k kS : ℕ} {hi : Option ℕ} :
    ∀ {B : Body W A} {E' : List (List Step × List W × (List Step × ℕ × LetterPart))} {σ : ℕ → ℕ}, BodyInsE K isDiscL splitAtL cutAtL b E B E' σ →
      (p, w, q, o, LetterPart.idents ls lo hi) ∈ E → winOK lo hi g = true → IdSurfB K b (p ++ q) (g - lo) k kS →
      ∃ p' q' lo' hi', (p', w, q', o, LetterPart.idents ls lo' hi') ∈ E' ∧ winOK lo' hi' g = true ∧
        IdSurfB K B (p' ++ q') (g - lo') (σ k) kS
  | _, _, _, .refl _ _, he, hw, hs => ⟨p, q, lo, hi, he, hw, hs⟩
  | _, _, _, .cup (B := B) (E' := E1) (σ := σ) n X k0 hprev hp hn _, he, hw, hs => by
    obtain ⟨p1, q1, lo1, hi1, hm, hw1, hs1⟩ := BodyInsE.idents hprev he hw hs
    have ht := hs1.insert n X hp hn
    have hmem : ∀ e ∈ bodyInsEnt K isDiscL splitAtL cutAtL B n X (p1, w, q1, o, LetterPart.idents ls lo1 hi1),
        e ∈ bodyInsEL K isDiscL splitAtL cutAtL B n X k0 E1 :=
      fun _ he' => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, hm, he'⟩)
    have hlo : lo1 ≤ g := by simp [winOK] at hw1; exact hw1.1
    rcases hsd : Body.insId K B n X (p1 ++ q1) with _ | ⟨Pl, Pr, m⟩
    · rw [hsd] at ht
      refine ⟨Body.insT K B n X (p1 ++ q1), [], lo1, hi1, hmem _ ?_, hw1, ?_⟩
      · simp [bodyInsEnt, isDiscL, hsd]
      · simpa using ht
    · rw [hsd] at ht
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · replace h1 : g - lo1 < m := h1
        refine ⟨Pl, [], lo1, some ((hi1.map fun h => min h (lo1 + m)).getD (lo1 + m)), hmem _ ?_, ?_, ?_⟩
        · simp [bodyInsEnt, isDiscL, hsd, splitAtL]
        · cases hi1 <;> simp [winOK] at hw1 ⊢ <;> omega
        · simpa using h2
      · replace h1 : m ≤ g - lo1 := h1
        refine ⟨Pr, [], lo1 + m, hi1, hmem _ ?_, ?_, ?_⟩
        · simp [bodyInsEnt, isDiscL, hsd, splitAtL]
        · cases hi1 <;> simp [winOK] at hw1 ⊢ <;> omega
        · simpa [show g - (lo1 + m) = g - lo1 - m by omega] using h2

end SymPlGH.Paper.Section14Composite
