module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDetachedSimCrossLeft

/-! # Reading the port letters on either side of one colour crossing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {q : ℕ × Bool} {s c : Bool} {l : H} {o : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐧" => (𝐩 q).length

private theorem entCrossWords (hq : q.1 < Cat.n1 ws) (s c : Bool) :
    𝐩 (Cat.catAddr ws q.1 q.2 s c true, false) = 𝐩 q ++ [Cat.colourLetter s c] ∧
    𝐩 (Cat.catAddr ws q.1 q.2 s c false, false) = Cat.colourLetter s c :: 𝐩 q := by
  constructor
  · change (𝐖).word _ = _
    rw [Cat.word_catAddr ws q.1 hq, ite_eq_left rfl, word_portNode hq]
  · change (𝐖).word _ = _
    rw [Cat.word_catAddr ws q.1 hq, ite_eq_right (by decide), word_portNode hq]

theorem entOut_crossTab (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hq : q.1 < Cat.n1 ws) (s c : Bool) :
    𝐨 (Cat.crossProgram ws s c q) = wordPerm T.σ (𝐯 (𝐩 q)) := by
  rw [PlusCatalogue.crossProgram, outPC, outLettersC, (entCrossWords hq s c).2,
    List.map_cons, wordPerm_cons, hσc, mul_one]

theorem entCrossTab (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1)
    (hq : q.1 < Cat.n1 ws)
    (le : LeafEntry T 𝐢 𝐨 P.X 𝐖 l (Cat.crossProgram ws s c q) o x a) :
    x.1 = o ∧ ∀ j : ℕ,
      (if x.2 < 𝐧 then some x.2 else if 𝐧+2 ≤ x.2 ∧ x.2 < 2*𝐧+2 then some (x.2-(𝐧+2)) else none) = some j →
      (T.word (𝐯 (𝐩 q)) (leftLift T.σ (𝐯 (𝐩 q)) l))[j]? = some a := by
  obtain ⟨ha,hb⟩ := entCrossWords hq s c
  obtain ⟨e,he,k,hk⟩ := le
  simp only [PlusCatalogue.crossProgram, leafInfo, List.mem_singleton] at he
  subst e
  rcases hk with ⟨hx,hu⟩ | ⟨hx,hu⟩
  · simp only [runSrc, ha, List.length_append, List.length_singleton] at hx
    obtain ⟨hk,rfl⟩ := lettersAt_place hx
    refine ⟨rfl, ?_⟩
    intro j hj
    simp only at hj
    have hlt : k < 𝐧 := by
      by_contra hn
      rw [ite_eq_right hn, ite_eq_right (by omega)] at hj
      cases hj
    rw [ite_eq_left hlt, Option.some.injEq] at hj
    subst j
    simp only [inPC, inLettersC, ha, List.map_append, List.map_cons, List.map_nil,
      wordPerm_append, wordPerm_cons, wordPerm_nil, hσc, one_mul, permLift_wordPerm,
      LiftedLetters.word_append] at hu
    rw [List.getElem?_append_left (by rw [T.length_word, List.length_map]; exact hlt)] at hu
    exact hu
  · simp only [runTgt, ha, hb, List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hx
    obtain ⟨hk,rfl⟩ := rangeAt_place hx
    refine ⟨rfl, ?_⟩
    intro j hj
    simp only at hj
    rw [ite_eq_right (by omega)] at hj
    cases k with
    | zero =>
      rw [ite_eq_right (by omega)] at hj
      cases hj
    | succ k =>
      rw [ite_eq_left (by omega), Option.some.injEq] at hj
      have heq : k = j := by omega
      rw [← heq]
      simp only [outPC, outLettersC, hb, List.map_cons, wordPerm_cons, hσc, mul_one,
        permLift_wordPerm, LiftedLetters.word, one_mul, List.getElem?_cons_succ] at hu
      exact hu


end SymPlGH.Paper.Section14Record
