module

public import SymPlGH.Paper.Section14PlusStringSel

/-!
# The letters of the selected word of a node (proof of Lemma 14.36)

The untyped word of a node of the program (`plusNodeWord`): a leaf its letter, a concatenation the words of its parts, a
dual the reversed word of the duals. Its permutation is the permutation of the node (`nodePerm_eq_wordPerm`), and the
letters of the selected word of the node standing at the lift `l` are the typed word of its untyped word read from its
left lift (`selOf_letters`), when the dual of a letter has the inverse permutation and, at the lift after the letter,
the dual typed letter (`hσd`, `hlod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} (D : RibbonDiagram) (letterOf : ℕ → Fin n) (dualL : Fin n → Fin n)
  (hσd : ∀ a, T.σ (dualL a) = (T.σ a)⁻¹) (hlod : ∀ l a, T.lo (T.σ a * l) (dualL a) = R.dual (T.lo l a))

/-- **The untyped word of a node of the program.** -/
def plusNodeWord : ℕ → List (Fin n)
  | Y => match D.progNode Y with
    | .leaf => [letterOf Y]
    | .cat Y₁ Y₂ => if h : Y₁ < Y ∧ Y₂ < Y then plusNodeWord Y₁ ++ plusNodeWord Y₂
        else if _h' : Y₁ < Y ∧ Y₂ = Y then plusNodeWord Y₁ else []
    | .dual Y₁ => if h : Y₁ < Y then (plusNodeWord Y₁).reverse.map dualL else []
    | .empty => []
termination_by Y => Y
decreasing_by all_goals omega

theorem plusNodeWord_eq (Y : ℕ) : plusNodeWord D letterOf dualL Y = match D.progNode Y with
    | .leaf => [letterOf Y]
    | .cat Y₁ Y₂ => if h : Y₁ < Y ∧ Y₂ < Y then plusNodeWord D letterOf dualL Y₁ ++ plusNodeWord D letterOf dualL Y₂
        else if _h' : Y₁ < Y ∧ Y₂ = Y then plusNodeWord D letterOf dualL Y₁ else []
    | .dual Y₁ => if h : Y₁ < Y then (plusNodeWord D letterOf dualL Y₁).reverse.map dualL else []
    | .empty => [] := by
  rw [plusNodeWord]

include hσd in
/-- The reversed word of the duals has the inverse permutation. -/
theorem wordPerm_reverse_dual : ∀ W : List (Fin n), wordPerm T.σ (W.reverse.map dualL) = (wordPerm T.σ W)⁻¹
  | [] => by simp
  | a :: W => by
      rw [List.reverse_cons, List.map_append, wordPerm_append, wordPerm_reverse_dual W]
      simp [hσd]

include hσd in
/-- **The permutation of a node is the permutation of its untyped word.** -/
theorem nodePerm_eq_wordPerm : ∀ Y, nodePerm (T := T) D letterOf Y = wordPerm T.σ (plusNodeWord D letterOf dualL Y) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  rw [nodePerm_eq, plusNodeWord_eq]
  cases hY : D.progNode Y with
  | leaf => simp
  | empty => rfl
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, wordPerm_append, ih Y₁ hl.1, ih Y₂ hl.2]
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          simp only [hl, hd1, lt_irrefl, and_false, and_self, ↓reduceDIte, ih Y₁ hd1]
        · simp [hl, hd]
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte, ih Y₁ hl, wordPerm_reverse_dual dualL hσd]
      · simp [hl]

include hσd hlod in
/-- **The typed word of the reversed word of the duals** read from the right lift of the word is the reversed word of
the duals of the typed word. -/
theorem word_reverse_dual : ∀ (W : List (Fin n)) (m : H),
    T.word (W.reverse.map dualL) (wordPerm T.σ W * m) = (T.word W m).reverse.map R.dual
  | [], m => by simp [LiftedLetters.word]
  | a :: W, m => by
      have ih := word_reverse_dual W (T.σ a * m)
      rw [List.reverse_cons, List.map_append, T.word_append, wordPerm_reverse_dual dualL hσd]
      have e1 : wordPerm T.σ (a :: W) * m = wordPerm T.σ W * (T.σ a * m) := by simp [mul_assoc]
      have e2 : (wordPerm T.σ W)⁻¹ * (wordPerm T.σ (a :: W) * m) = T.σ a * m := by rw [e1, inv_mul_cancel_left]
      rw [e1, ih, ← e1, e2]
      simp only [List.map_cons, List.map_nil, LiftedLetters.word, hlod, List.reverse_cons, List.map_append]

variable {D letterOf dualL}

variable {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {M : MoritaLines R laws} {Z G Nm : Type*} [Group G] [SMul G Nm]
  (lv : Z → ℕ → G) (nu : ℕ → Z → Nm) (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)

include hσd hlod in
/-- **The letters of the selected word of a node are the typed word of its untyped word**, read from its left lift. -/
theorem selOf_letters : ∀ (Y : ℕ) (a : G) (z : Z) (l : H),
    (stringSelOf D lv nu letterOf slotOf hrc Y a z l).map Sigma.fst =
      T.word (plusNodeWord D letterOf dualL Y) (leftLift T.σ (plusNodeWord D letterOf dualL Y) l) := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro a z l
  rw [selOf_eq, plusNodeWord_eq]
  cases hY : D.progNode Y with
  | leaf => simp [LiftedLetters.word, leftLift]
  | empty => simp [LiftedLetters.word]
  | cat Y₁ Y₂ =>
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, List.map_append]
        rw [ih Y₁ hl.1, ih Y₂ hl.2, leftLift_append, T.word_append, wordPerm_mul_leftLift,
          nodePerm_eq_wordPerm D letterOf dualL hσd Y₂]
        rfl
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · obtain ⟨hd1, hd2⟩ := hd; subst Y₂
          simp only [hl, hd1, lt_irrefl, and_false, and_self, ↓reduceDIte]
          exact ih Y₁ hd1 _ z l
        · simp [hl, hd, LiftedLetters.word]
  | dual Y₁ =>
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte]
        unfold dualSel
        rw [List.map_map]
        have hcomp : (Sigma.fst ∘ dualLetterSel hrc) = fun s : (Σ x : Fin R.letters, Fin (R.readerCount x)) =>
            R.dual s.1 := rfl
        rw [hcomp, show (fun s : (Σ x : Fin R.letters, Fin (R.readerCount x)) => R.dual s.1) = R.dual ∘ Sigma.fst
          from rfl, ← List.map_map, List.map_reverse, ih Y₁ hl, nodePerm_eq_wordPerm D letterOf dualL hσd Y₁]
        have hleft : leftLift T.σ (plusNodeWord D letterOf dualL Y₁) (wordPerm T.σ (plusNodeWord D letterOf dualL Y₁) * l) = l := by
          simp [leftLift]
        rw [hleft]
        have hrl : leftLift T.σ ((plusNodeWord D letterOf dualL Y₁).reverse.map dualL) l =
            wordPerm T.σ (plusNodeWord D letterOf dualL Y₁) * l := by
          unfold leftLift
          rw [wordPerm_reverse_dual dualL hσd, inv_inv]
        rw [hrl, word_reverse_dual dualL hσd hlod]
      · simp [hl, LiftedLetters.word]

end SymPlGH.Paper.Section14Record
