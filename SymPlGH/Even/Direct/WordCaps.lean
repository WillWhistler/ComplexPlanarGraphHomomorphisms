module

public import SymPlGH.Even.Direct.WordProjections

/-!
# The cap of a word of letters and its genuine dual is placed

Section 14 (: caps of
letters). The genuine dual of a word reverses it and dualizes every letter: its physical word is the
reversed physical word, its current word the reversed negated current word, and its coordinates are
the conjugate coordinates on the reversed colouring. The cap of a word with its dual is the range
projection of the word bent twice (`bendInput`, then `dualTranspose`), so it is placed; it reads as
the pairing of the coordinates of the two ends.

* `wordFine_dualWord`, `wordCurrent_dualWord`, `wordEmbed_dualWord`: the dual word.
* `sumOver_dualWord`: the assignments of the dual word are the reversed assignments.
* `exists_placedWordCap`: the placed cap of a word with its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  {ι : P.field.K →+* K'} {fine : ℕ → List Bool} {embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K'}
  {current : ℕ → List R.PortCurrent} {dim : ℕ → ℕ} {W₀ : Word}

local notation "Colour" => Fin q ⊕ Fin q

/-- Dualizing a word twice gives it back. -/
theorem dualWord_dualWord (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

/-- The dual word of a cons is the dual word of the tail followed by the flipped head. -/
theorem dualWord_cons (a : Letter) (W : Word) :
    WordNode.dualWord (a :: W) = WordNode.dualWord W ++ [(a.1, !a.2)] := by
  simp [WordNode.dualWord]

/-- The fine part of a flipped letter is the reversed fine part. -/
theorem orFine_flip (fine : ℕ → List Bool) (a : Letter) : orFine fine (a.1, !a.2) = (orFine fine a).reverse := by
  unfold orFine
  cases a.2 <;> simp

/-- The fine part of a dual word is the reversed fine part. -/
theorem wordFine_dualWord (W : Word) : wordFine fine (WordNode.dualWord W) = (wordFine fine W).reverse := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      rw [dualWord_cons]
      simp only [wordFine, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.reverse_append] at ih ⊢
      rw [ih, orFine_flip]

omit [Field K'] [StarRing K'] in
/-- The current of a flipped letter is the reversed negated current. -/
theorem orCurrent_flip (a : Letter) :
    orCurrent R current (a.1, !a.2) = ((orCurrent R current a).map Neg.neg).reverse := by
  unfold orCurrent
  cases a.2 <;> simp [List.map_reverse, Function.comp_def]

omit [Field K'] [StarRing K'] in
/-- The current of a dual word is the reversed negated current. -/
theorem wordCurrent_dualWord (W : Word) :
    wordCurrent R current (WordNode.dualWord W) = ((wordCurrent R current W).map Neg.neg).reverse := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      rw [dualWord_cons]
      simp only [wordCurrent, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.reverse_append] at ih ⊢
      rw [ih, orCurrent_flip]

/-- The embedding of a flipped letter is the adjoint of the embedding with reversed colours. -/
theorem orEmbed_flip (a : Letter) (u : ℕ) (L : List Colour) :
    orEmbed embed (a.1, !a.2) u L = star (orEmbed embed a u L.reverse) := by
  unfold orEmbed
  cases a.2 <;> simp

/-- **The coordinates of the dual word** (Theorem 14.1): `E^{W^v}_{x^rev}(L) = conj(E^W_x(L^rev))`. -/
theorem wordEmbed_dualWord : ∀ (W : Word) (x : List ℕ) (L : List Colour), x.length = W.length →
    L.length = (wordFine fine W).length →
      wordEmbed fine embed (WordNode.dualWord W) x.reverse L = star (wordEmbed fine embed W x L.reverse)
  | [], [], L, _, hL => by
      have : L = [] := List.eq_nil_of_length_eq_zero (by simpa [wordFine] using hL)
      subst this
      simp [WordNode.dualWord, wordEmbed]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | a :: W, u :: x, L, h, hL => by
      have hx : x.length = W.length := by simpa using h
      have hLlen : L.length = (orFine fine a).length + (wordFine fine W).length := by
        rw [hL]; simp [wordFine]
      obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ : ∃ L₁ L₂ : List Colour, L = L₁ ++ L₂ ∧
          L₁.length = (wordFine fine W).length ∧ L₂.length = (orFine fine a).length :=
        ⟨L.take (wordFine fine W).length, L.drop (wordFine fine W).length, (List.take_append_drop _ _).symm,
          by simp; omega, by simp; omega⟩
      have m₂ : L₂.length = (orFine fine (a.1, !a.2)).length := by rw [orFine_flip, List.length_reverse, h₂]
      rw [dualWord_cons, List.reverse_cons,
        wordEmbed_append_length _ _ _ _ _ _ (by simp [WordNode.dualWord, hx]) (by rw [wordFine_dualWord]; simp [h₁]),
        wordEmbed_dualWord W x L₁ hx h₁, List.reverse_append]
      simp only [wordEmbed]
      rw [List.take_of_length_le (le_of_eq m₂), List.drop_of_length_le (le_of_eq m₂),
        List.take_left' (by rw [List.length_reverse]; exact h₂), List.drop_left' (by rw [List.length_reverse]; exact h₂), orEmbed_flip]
      simp only [wordEmbed, mul_one, star_mul']
      ring

/-- The assignments of the dual word are the reversed assignments of the word. -/
theorem sumOver_dualWord {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ (W : Word) (f : List ℕ → M), sumOver dim (WordNode.dualWord W) f = sumOver dim W (fun x => f x.reverse)
  | [], f => rfl
  | a :: W, f => by
      rw [dualWord_cons, sumOver_append_word, sumOver_dualWord dim W]
      simp only [sumOver, List.reverse_cons]
      rw [sumOver_finsetSum]

omit [Field K'] [StarRing K'] in
/-- The current word has the length of the fine word. -/
theorem length_wordCurrent_of (currentLength : ∀ a ∈ W₀, (current a.1).length = (fine a.1).length) :
    (wordCurrent R current W₀).length = (wordFine fine W₀).length := by
  induction W₀ with
  | nil => rfl
  | cons a W ih =>
      simp only [wordCurrent, wordFine, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih fun b hb => currentLength b (List.mem_cons_of_mem a hb)]
      congr 1
      have := currentLength a List.mem_cons_self
      unfold orCurrent orFine
      split <;> simp [this]

/-- **The cap of a word with its genuine dual is placed** (Section 14): the range
projection of `V` bent twice, on the physical word of `V` followed by that of its dual, reads as a
nonzero multiple of the pairing `Σ_x conj(E^V_x(t)) conj(E^{V^v}_{x^rev}(t'))` of the two ends. -/
theorem exists_placedWordCap {letters : List ℕ}
    (empty : ∃ G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → R.PortCurrent) (Fin.elim0 : Fin 0 → R.PortCurrent), G.table Fin.elim0 Fin.elim0 ≠ 0)
    (currentLength : ∀ n ∈ letters, (current n).length = (fine n).length)
    (projection : ∀ n ∈ letters, LetterProjection ι fine embed current dim n)
    (V : Word) (old : ∀ a ∈ V, a.1 ∈ letters) :
    ∃ κ : K', κ ≠ 0 ∧ ∃ Cap : MarkedRectangularOperator R
        (Fin.append (wordFine fine V).get (wordFine fine (WordNode.dualWord V)).get) (Fin.elim0 : Fin 0 → Bool)
        (Fin.append (currentAt R (wordCurrent R current V)) (currentAt R (wordCurrent R current (WordNode.dualWord V))))
        (Fin.elim0 : Fin 0 → R.PortCurrent),
      ∀ tX tX', ι (Cap.table Fin.elim0 (Fin.append tX tX')) = κ * sumOver dim V (fun x =>
        star (wordEmbed fine embed V x (List.ofFn tX)) *
          star (wordEmbed fine embed (WordNode.dualWord V) x.reverse (List.ofFn tX'))) := by
  obtain ⟨c, hc, G, hG⟩ := (placedWordProjector empty currentLength projection V old).exact
  have hCV : (wordCurrent R current V).length = (wordFine fine V).length :=
    length_wordCurrent_of fun a ha => currentLength a.1 (old a ha)
  set n := (wordFine fine V).length with hn
  let cup := G.bendInput
  let cap := cup.dualTranspose
  have m : (wordFine fine V).length + (wordFine fine (WordNode.dualWord V)).length = n + n := by
    rw [wordFine_dualWord, List.length_reverse]
  have hw : (Fin.append (wordFine fine V).get ((wordFine fine V).get ∘ Fin.rev) ∘ Fin.rev) ∘ Fin.cast m =
      Fin.append (wordFine fine V).get (wordFine fine (WordNode.dualWord V)).get := by
    apply List.ofFn_injective
    rw [ofFn_comp_cast, ofFn_comp_rev, List.ofFn_fin_append, ofFn_comp_rev, List.ofFn_get, List.ofFn_fin_append,
      List.ofFn_get, List.ofFn_get, wordFine_dualWord]
    simp
  have hz : ((Fin.elim0 : Fin 0 → Bool) ∘ Fin.rev) ∘ Fin.cast rfl = Fin.elim0 := funext fun k => k.elim0
  have hp : (fun i => -(Fin.append (currentAt R (wordCurrent R current V))
      (fun i => -currentAt R (wordCurrent R current V) i.rev)) i.rev) ∘ Fin.cast m =
      Fin.append (currentAt R (wordCurrent R current V)) (currentAt R (wordCurrent R current (WordNode.dualWord V))) := by
    apply List.ofFn_injective
    have e₁ : (fun i : Fin (n + n) => -(Fin.append (currentAt R (wordCurrent R current V))
        (fun i => -currentAt R (wordCurrent R current V) i.rev)) i.rev) =
        (Neg.neg ∘ Fin.append (currentAt R (wordCurrent R current V))
          ((Neg.neg ∘ fun i : Fin n => currentAt R (wordCurrent R current V) i) ∘ Fin.rev)) ∘ Fin.rev := rfl
    have hD : (wordCurrent R current (WordNode.dualWord V)).length = (wordFine fine (WordNode.dualWord V)).length := by
      rw [wordCurrent_dualWord, wordFine_dualWord]; simp [hCV]; exact hn
    rw [ofFn_comp_cast, e₁, ofFn_comp_rev, ← List.map_ofFn, List.ofFn_fin_append, ofFn_comp_rev, ← List.map_ofFn,
      ofFn_currentAt_eq _ hCV, List.ofFn_fin_append, ofFn_currentAt_eq _ hCV, ofFn_currentAt_eq _ hD,
      wordCurrent_dualWord]
    simp [List.map_reverse, Function.comp_def]
  have hq : ((fun i => -(Fin.elim0 : Fin 0 → R.PortCurrent) i.rev) ∘ Fin.cast rfl) = Fin.elim0 :=
    funext fun k => k.elim0
  refine ⟨c, hc, recastOperator cap m rfl hw hz hp hq, fun tX tX' => ?_⟩
  rw [recastOperator_table]
  set T := Fin.append tX tX' ∘ Fin.cast m.symm with hT
  obtain ⟨⟨y, w⟩, hyw⟩ := (Fin.appendEquiv n n).surjective (T ∘ Fin.rev)
  change Fin.append y w = T ∘ Fin.rev at hyw
  have hTr : T = (T ∘ Fin.rev) ∘ Fin.rev := funext fun k => by simp
  have hx0 : (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q) ∘ Fin.cast rfl = (Fin.elim0 ∘ Fin.rev) := funext fun k => k.elim0
  rw [hx0, hTr, show cap.table (Fin.elim0 ∘ Fin.rev) ((T ∘ Fin.rev) ∘ Fin.rev) = cup.table (T ∘ Fin.rev) Fin.elim0 from
    cup.table_dualTranspose Fin.elim0 (T ∘ Fin.rev)]
  have hww : w = (w ∘ Fin.rev) ∘ Fin.rev := funext fun k => by simp
  rw [← hyw, hww, show cup.table (Fin.append y ((w ∘ Fin.rev) ∘ Fin.rev)) Fin.elim0 = G.table y (w ∘ Fin.rev) from
    G.table_bendInput (w ∘ Fin.rev) y, hG]
  have lists : List.ofFn y ++ (List.ofFn (w ∘ Fin.rev)).reverse = (List.ofFn tX').reverse ++ (List.ofFn tX).reverse := by
    rw [ofFn_comp_rev, List.reverse_reverse, ← List.ofFn_fin_append, hyw, ofFn_comp_rev, hT, ofFn_comp_cast,
      List.ofFn_fin_append, List.reverse_append]
  have hlen : (List.ofFn y).length = (List.ofFn tX').reverse.length := by
    simp only [List.length_ofFn, List.length_reverse]
    rw [wordFine_dualWord, List.length_reverse]
  obtain ⟨hy, hwr⟩ := List.append_inj lists hlen
  have hw' : List.ofFn (w ∘ Fin.rev) = List.ofFn tX := by
    simpa using congrArg List.reverse hwr
  rw [hy, hw']
  congr 1
  unfold wordProjector
  refine sumOver_congr dim V fun x vx => ?_
  rw [wordEmbed_dualWord V x (List.ofFn tX') vx.length_eq.symm (by
    simp only [List.length_ofFn]; rw [wordFine_dualWord, List.length_reverse]), star_star]
  ring

end SymPlGH.Record.Direct
