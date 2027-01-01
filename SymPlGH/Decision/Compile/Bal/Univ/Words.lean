module

public import SymPlGH.Decision.Compile.Bal.Univ.Family

/-!
# The words of the values of expressions in a model and in ordinary readings

See Lemma 43.1. For a shape with the two symmetric letters `D, D̄`, an expression is well
typed in a model exactly when it is well typed in the ordinary readings, between the same words
read in `D, D̄` (`ov_words`): the symmetric words of the shape and the words in `D, D̄` correspond
injectively (`wB_wS`, `wordB_injective`). The typed generator list of the shape is a list of
standard generators between their words (`gsOK_ugens`), and the ordinary values are flat matrices of
the sizes of their words (`ov_boxed`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile Univ

variable {s : Shape}

/-- With two symmetric letters the sign of a letter is whether its index is zero. -/
theorem lb_fin (hn : s.nsym = 2) (a : s.Sym) : lb a.val = some (decide (a.val = 0)) := by
  obtain ⟨v, hv⟩ := a
  have : v < 2 := hn ▸ hv
  interval_cases v <;> rfl

/-- The words in letter numbers and the symmetric words agree in `D, D̄`. -/
theorem wB_wS (hn : s.nsym = 2) : ∀ W : Word ℕ, wB W = Model.wordB (s.wS W)
  | .empty => rfl
  | .letter c => by
    simp only [wB, Shape.wS, wdec, Model.wordB]
    unfold Shape.decS
    by_cases hc : c < s.nsym
    · rw [dite_of hc]
      simp only [Option.elim, wN, wdec]
    · rw [dite_of_not hc]
      have : 2 ≤ c := by omega
      obtain ⟨d, rfl⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
      rfl
  | .tensor U V => by
    simp only [wB, Shape.wS, wdec, Model.wordB, wN] at *
    rw [show wdec lb U = wB U from rfl, show wdec lb V = wB V from rfl, wB_wS hn U, wB_wS hn V]
    rfl

/-- With two symmetric letters, the Boolean word of a letter `a` is the letter `a = 0`. -/
theorem wordB_letter (hn : s.nsym = 2) (a : s.Sym) :
    Model.wordB (.letter a : Word s.Sym) = .letter (decide (a.val = 0)) := by
  simp only [Model.wordB, wB, wN, wdec, lb_fin hn a, Option.elim]

/-- With two symmetric letters, the Boolean word map is injective. -/
theorem wordB_injective (hn : s.nsym = 2) : Function.Injective (Model.wordB (s := s)) := by
  intro U
  induction U with
  | empty => intro V h; cases V <;> first | rfl | (simp [Model.wordB, wB, wN, wdec, lb_fin hn] at h)
  | letter a =>
    intro V h
    cases V with
    | empty => simp [Model.wordB, wB, wN, wdec, lb_fin hn] at h
    | letter b =>
      rw [wordB_letter hn, wordB_letter hn] at h
      simp only [Word.letter.injEq, decide_eq_decide] at h
      have ha : a.val < 2 := hn ▸ a.isLt
      have hb : b.val < 2 := hn ▸ b.isLt
      exact congrArg _ (Fin.ext (by omega))
    | tensor _ _ => simp [Model.wordB, wB, wN, wdec, lb_fin hn] at h
  | tensor U₁ U₂ ih₁ ih₂ =>
    intro V h
    cases V with
    | empty => simp [Model.wordB, wB, wN, wdec] at h
    | letter b => simp [Model.wordB, wB, wN, wdec, lb_fin hn] at h
    | tensor V₁ V₂ =>
      simp only [Model.wordB, wB, wN, wdec, Word.tensor.injEq] at h
      exact congrArg₂ _ (ih₁ h.1) (ih₂ h.2)

/-- There is one universal generator for each symmetric generator. -/
theorem ugens_length (s : Shape) : s.ugens.length = s.allSym.length := by
  simp [Shape.ugens]

/-- The `k`-th universal generator has the words of the `k`-th symmetric generator and its kind. -/
theorem ugens_getD (s : Shape) {k : ℕ} (hk : k < s.allSym.length) :
    s.ugens.getD k ([], [], 0) = ((s.gen k).1, (s.gen k).2.1, s.ukind k) := by
  rw [List.getD_eq_getElem _ _ (by rw [ugens_length]; exact hk)]
  simp [Shape.ugens, Shape.gen]

/-- With two symmetric letters, the source of the `k`-th universal generator is the Boolean word of
    its canonical source. -/
theorem gsrc_ugens (hn : s.nsym = 2) {k : ℕ} (hk : k < s.allSym.length) :
    gsrc s.ugens k = Model.wordB (s.canonS (s.gen k).1) := by
  rw [gsrc, ugens_getD s hk]; exact wB_wS hn _

/-- With two symmetric letters, the target of the `k`-th universal generator is the Boolean word of
    its canonical target. -/
theorem gtgt_ugens (hn : s.nsym = 2) {k : ℕ} (hk : k < s.allSym.length) :
    gtgt s.ugens k = Model.wordB (s.canonS (s.gen k).2.1) := by
  rw [gtgt, ugens_getD s hk]; exact wB_wS hn _

namespace Model

variable {A : ℕ → FM} (M : Model s A)

/-- **An expression is well typed in the model exactly when it is in the ordinary readings, between
the same words.** -/
theorem ov_words (hn : s.nsym = 2) (n : ℕ) (V : ℕ → FM) : ∀ u : UTm,
    (ov n s.ugens V u).map (fun r => (r.1, r.2.1)) = (M.tv u).map (fun r => (wordB r.1, wordB r.2.1))
  | .id W => by simp [ovG, tv, wB_wS hn]
  | .comp f g => by
    have hf := ov_words hn n V f
    have hg := ov_words hn n V g
    dsimp only [ov] at hf hg ⊢
    simp only [ovG, tv]
    revert hf hg
    generalize ovG star n s.ugens V f = o1
    generalize ovG star n s.ugens V g = o2
    generalize M.tv f = m1
    generalize M.tv g = m2
    intro hf hg
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', φ⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rcases o2 with _ | _ <;> rcases m2 with _ | _ <;> rfl
    · obtain ⟨rfl, rfl⟩ := hf
      rcases o2 with _ | ⟨U₂, W₂, G⟩ <;> rcases m2 with _ | ⟨U'', W, ψ⟩ <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨rfl, rfl⟩ := hg
        by_cases h : V' = U''
        · subst h; simp
        · have h' : ¬ wordB V' = wordB U'' := fun e => h (wordB_injective hn e)
          simp [h, h']
  | .tensor f g => by
    have hf := ov_words hn n V f
    have hg := ov_words hn n V g
    dsimp only [ov] at hf hg ⊢
    simp only [ovG, tv]
    revert hf hg
    generalize ovG star n s.ugens V f = o1
    generalize ovG star n s.ugens V g = o2
    generalize M.tv f = m1
    generalize M.tv g = m2
    intro hf hg
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', φ⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rcases o2 with _ | _ <;> rcases m2 with _ | _ <;> rfl
    · obtain ⟨rfl, rfl⟩ := hf
      rcases o2 with _ | ⟨U₂, W₂, G⟩ <;> rcases m2 with _ | ⟨U'', W, ψ⟩ <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hg
      · rfl
      · obtain ⟨rfl, rfl⟩ := hg
        rfl
  | .adj f => by
    have hf := ov_words hn n V f
    dsimp only [ov] at hf ⊢
    simp only [ovG, tv]
    revert hf
    generalize ovG star n s.ugens V f = o1
    generalize M.tv f = m1
    intro hf
    rcases o1 with _ | ⟨U₁, V₁, F⟩ <;> rcases m1 with _ | ⟨U, V', φ⟩ <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hf
    · rfl
    · obtain ⟨rfl, rfl⟩ := hf; rfl
  | .assoc U V W => by simp [ovG, tv, wB_wS hn]; exact ⟨rfl, rfl⟩
  | .assocI U V W => by simp [ovG, tv, wB_wS hn]; exact ⟨rfl, rfl⟩
  | .lu U => by simp [ovG, tv, wB_wS hn]; rfl
  | .luI U => by simp [ovG, tv, wB_wS hn]; rfl
  | .ru U => by simp [ovG, tv, wB_wS hn]; rfl
  | .ruI U => by simp [ovG, tv, wB_wS hn]; rfl
  | .gen k => by
    simp only [ovG, tv, ugens_length]
    by_cases hk : k < s.allSym.length
    · rw [ite_of hk, ite_of hk]
      simp [gsrc_ugens hn hk, gtgt_ugens hn hk, base]
    · rw [ite_of_not hk, ite_of_not hk]; rfl

end Model

end SymPlGH.Decision.Compile.Bal
