module

public import SymPlGH.Decision.Even.Open.EndMarked
public import SymPlGH.Decision.Even.Open.PlaneGen

/-!
# The adjoint reading of the end terms

Theorems 42.1 and 42.2: the interval calculation reads the adjoint of the row of a
tree, so the pieces carry the conjugate passage blocks and decoder entries (`viewKit`); the contour words do not
change
(`view_word`), the tensor of every tree read with the conjugate kit is the conjugate of its tensor (`view_tree`), and
the
conjugate of the value of an end term is its value with the conjugate tree tensors and the conjugate region maps
(`viewEnd_oneTree`, `viewEnd_twoTrees`).

An end term with a tree that is not good has value zero (`value_oneTree_eq_zero`, `value_twoTrees_eq_zero`): a strip
through a letter off the table puts a letter of dimension zero into the contour word, so the sum over the assignments
of the word is empty, and a decoder off the shore `L` has zero entries (`StrandTree.bad_or`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset

/-! ### The conjugate kit -/

section View

variable (K : StrandKit)

/-- **The conjugate kit**: the conjugate passage blocks and decoder entries, the colours, dimensions and decoder words
unchanged. -/
def viewKit : StrandKit :=
  { K with pass := fun a j i u v => star (K.pass a j i u v)
           decEntry := fun d p u => star (K.decEntry d p u) }

/-- The word blocks of the adjoint kit are the conjugates of the word blocks. -/
theorem view_block (W : Word) (j i : ℕ) (u v : List ℕ) :
    wordBlock K.q (viewKit K).pass W j i u v = star (wordBlock K.q K.pass W j i u v) := by
  induction W generalizing i u v with
  | nil => cases u <;> cases v <;> simp [wordBlock, apply_ite star]
  | cons a W ih =>
    cases u <;> cases v <;> simp only [wordBlock, star_zero, star_sum, star_mul', ih]
    rfl

mutual
/-- The viewed kit gives every strand tree the same word. -/
theorem view_word : ∀ t : StrandTree, t.word (viewKit K) = t.word K
  | .copy f => view_words f
  | .strip W t => by simp only [StrandTree.word, view_word t]
  | .decoder _ | .mark => rfl

/-- The adjoint kit gives the same words. -/
theorem view_words : ∀ f : StrandForest, f.word (viewKit K) = f.word K
  | .nil => rfl
  | .cons t f => by simp only [StrandForest.word, view_word t, view_words f]
end

mutual
/-- The viewed kit gives every strand tree the same `B` word. -/
theorem view_word_b : ∀ t : StrandTree, t.wordB (viewKit K) = t.wordB K
  | .copy f => view_words_b f
  | .strip W t => by simp only [StrandTree.wordB, view_word, view_word_b t]
  | .decoder _ | .mark => rfl

/-- The adjoint kit gives the same second words. -/
theorem view_words_b : ∀ f : StrandForest, f.wordB (viewKit K) = f.wordB K
  | .nil => rfl
  | .cons t f => by simp only [StrandForest.wordB, view_word, view_word_b t, view_words_b f]
end

mutual
/-- The viewed kit gives every strand tree the same `A` word. -/
theorem view_word_a : ∀ t : StrandTree, t.wordA (viewKit K) = t.wordA K
  | .copy f => view_words_a f
  | .strip W t => by simp only [StrandTree.wordA, view_word_a t]
  | .decoder _ | .mark => rfl

/-- The adjoint kit gives the same first words. -/
theorem view_words_a : ∀ f : StrandForest, f.wordA (viewKit K) = f.wordA K
  | .nil => rfl
  | .cons t f => by simp only [StrandForest.wordA, view_words, view_word_a t, view_words_a f]
end

mutual
/-- **The tensor of a tree read with the conjugate kit is the conjugate of its tensor.** -/
theorem view_tree : ∀ (t : StrandTree) p m y, t.val (viewKit K) p m y = star (t.val K p m y)
  | .copy f, p, m, y => view_forest f p m y
  | .strip W t, p, m, y => by
    simp only [StrandTree.val, view_word, star_sum, star_mul', view_tree t]
    exact Finset.sum_congr rfl fun _ _ => congrArg (fun z => z * _) (view_block K _ _ _ _ _)
  | .decoder _, _, _, _ => rfl
  | .mark, p, m, y => by simp [StrandTree.val, apply_ite star]

/-- The value of a forest in the adjoint kit is the conjugate of its value. -/
theorem view_forest : ∀ (f : StrandForest) p m y, f.val (viewKit K) p m y = star (f.val K p m y)
  | .nil, _, _, _ => by simp [StrandForest.val]
  | .cons t f, p, m, y => by
    simp only [StrandForest.val, view_word, view_tree t, view_forest f, star_mul']
end

/-- **The conjugate value of a one-tree end term.** -/
theorem viewEnd_oneTree {S : PlaneMaps K.dim ℂ} (t : StrandTree) (b a : List ℕ → ℂ) (hm : t.marks = 1)
    (hb : S.mem (t.wordB K) b) (ha : S.mem (t.wordA K) a) (i j : ℕ) :
    star ((EndTerm.oneTree t b a hm hb ha : EndTerm K S).value K i j) =
      sumOver K.dim (t.wordB K) fun y => sumOver K.dim (t.wordA K) fun z =>
        star (b y) * t.val (viewKit K) i j (y ++ z) * star (a z) := by
  simp only [EndTerm.value, star_sumOver, star_mul', view_tree]

/-- **The conjugate value of a two-tree end term.** -/
theorem viewEnd_twoTrees {S : PlaneMaps K.dim ℂ} (t u : StrandTree) (g : List ℕ → ℂ) (swap : Bool)
    (h₁ : t.marks = 0) (h₂ : u.marks = 0)
    (hg : S.mem (if swap then u.word K ++ t.word K else t.word K ++ u.word K) g) (i j : ℕ) :
    star ((EndTerm.twoTrees t u g swap h₁ h₂ hg : EndTerm K S).value K i j) =
      sumOver K.dim (t.word K) fun y => sumOver K.dim (u.word K) fun z =>
        t.val (viewKit K) i 0 y * star (if swap then g (z ++ y) else g (y ++ z)) * u.val (viewKit K) j 0 z := by
  simp only [EndTerm.value, star_sumOver, star_mul', view_tree]

end View

/-! ### Trees that are not good -/

/-- The sum of zero over all assignments is zero. -/
theorem sumOver_const_zero (dim : ℕ → ℕ) : ∀ w : Word, sumOver dim w (fun _ => (0 : ℂ)) = 0 :=
  sumOver_zero_gen dim

/-- A sum over the assignments of a word with a letter of dimension zero is empty. -/
theorem sumOver_eq_zero {dim : ℕ → ℕ} : ∀ {w : Word} (F : List ℕ → ℂ), (∃ x ∈ w, dim x.1 = 0) →
    sumOver dim w F = 0
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: w, F, ⟨x, hx, hd⟩ => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    · exact Finset.sum_eq_zero fun i _ => sumOver_eq_zero _ ⟨x, hx, hd⟩

/-- A sum of zeros over the indices of a word is zero. -/
theorem sumOver_eq_zero_of_forall {dim : ℕ → ℕ} {w : Word} {F : List ℕ → ℂ} (hF : ∀ l, F l = 0) :
    sumOver dim w F = 0 := by
  rw [show F = fun _ => 0 from funext hF]
  exact sumOver_const_zero dim w

section Bad

variable (K : StrandKit) (R : Cert.EvenRoles) (hdim : ∀ x, ¬ x < R.letters.length → K.dim x = 0)
  (hdec : ∀ d, d ∉ decsOf R false → ∀ p u, K.decEntry d p u = 0)

include hdim hdec in
mutual
/-- **A tree that is not good** has a letter of dimension zero in its contour word, or the tensor zero. -/
theorem StrandTree.bad_or : ∀ t : StrandTree, ¬ t.Good R false →
    (∃ x ∈ t.word K, K.dim x.1 = 0) ∨ ∀ p m o, t.val K p m o = 0
  | .copy cs, hg => StrandForest.bad_or cs hg
  | .strip W c, hg => by
    by_cases hW : ∀ x ∈ W, x.1 < R.letters.length
    · have hc : ¬ c.Good R false := fun hc => hg ⟨hW, hc⟩
      rcases StrandTree.bad_or c hc with ⟨x, hx, hd⟩ | hz
      · exact .inl ⟨x, List.mem_append_right _ (List.mem_append_left _ hx), hd⟩
      · refine .inr fun p m o => ?_
        show ∑ i : Fin K.q, _ * c.val K i.val m _ = 0
        exact Finset.sum_eq_zero fun i _ => by rw [hz]; exact mul_zero _
    · obtain ⟨x, hx, hlt⟩ : ∃ x ∈ W, ¬ x.1 < R.letters.length := by
        by_contra hc
        exact hW fun x hx => by
          by_contra hx'
          exact hc ⟨x, hx, hx'⟩
      exact .inl ⟨x, List.mem_append_right _ (List.mem_append_right _ hx), hdim _ hlt⟩
  | .decoder d, hg => .inr fun p _ o => hdec d hg p o
  | .mark, hg => absurd trivial hg

/-- A forest that is not good has a letter of dimension zero in its contour word, or the tensor zero. -/
theorem StrandForest.bad_or : ∀ f : StrandForest, ¬ f.Good R false →
    (∃ x ∈ f.word K, K.dim x.1 = 0) ∨ ∀ p m o, f.val K p m o = 0
  | .nil, hg => absurd trivial hg
  | .cons t f, hg => by
    by_cases ht : t.Good R false
    · have hf : ¬ f.Good R false := fun hf => hg ⟨ht, hf⟩
      rcases StrandForest.bad_or f hf with ⟨x, hx, hd⟩ | hz
      · exact .inl ⟨x, List.mem_append_right _ hx, hd⟩
      · refine .inr fun p m o => ?_
        show t.val K p m _ * f.val K p m _ = 0
        rw [hz]
        exact mul_zero _
    · rcases StrandTree.bad_or t ht with ⟨x, hx, hd⟩ | hz
      · exact .inl ⟨x, List.mem_append_left _ hx, hd⟩
      · refine .inr fun p m o => ?_
        show t.val K p m _ * f.val K p m _ = 0
        rw [hz]
        exact zero_mul _
end

include hdim hdec in
/-- **A one-tree end term whose tree is not good has value zero.** -/
theorem value_oneTree_eq_zero {S : PlaneMaps K.dim ℂ} (t : StrandTree) (b a : List ℕ → ℂ) (hm : t.marks = 1)
    (hb : S.mem (t.wordB K) b) (ha : S.mem (t.wordA K) a) (ht : ¬ t.Good R false) (i j : ℕ) :
    (EndTerm.oneTree t b a hm hb ha : EndTerm K S).value K i j = 0 := by
  show sumOver K.dim (t.wordB K) (fun y => sumOver K.dim (t.wordA K) fun z => b y * t.val K i j (y ++ z) * a z) = 0
  rcases StrandTree.bad_or K R hdim hdec t ht with ⟨x, hx, hd⟩ | hz
  · rw [StrandTree.word_eq_append K t] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact sumOver_eq_zero _ ⟨x, hx, hd⟩
    · exact sumOver_eq_zero_of_forall fun y => sumOver_eq_zero _ ⟨x, hx, hd⟩
  · exact sumOver_eq_zero_of_forall fun y => sumOver_eq_zero_of_forall fun z => by rw [hz]; ring

include hdim hdec in
/-- **A two-tree end term with a tree that is not good has value zero.** -/
theorem value_twoTrees_eq_zero {S : PlaneMaps K.dim ℂ} (t u : StrandTree) (g : List ℕ → ℂ) (swap : Bool)
    (h₁ : t.marks = 0) (h₂ : u.marks = 0)
    (hg : S.mem (if swap then u.word K ++ t.word K else t.word K ++ u.word K) g)
    (hbad : ¬ (t.Good R false ∧ u.Good R false)) (i j : ℕ) :
    (EndTerm.twoTrees t u g swap h₁ h₂ hg : EndTerm K S).value K i j = 0 := by
  show sumOver K.dim (t.word K) (fun y => sumOver K.dim (u.word K) fun z =>
    t.val K i 0 y * (if swap then g (z ++ y) else g (y ++ z)) * u.val K j 0 z) = 0
  by_cases ht : t.Good R false
  · have hu : ¬ u.Good R false := fun hu => hbad ⟨ht, hu⟩
    rcases StrandTree.bad_or K R hdim hdec u hu with ⟨x, hx, hd⟩ | hz
    · exact sumOver_eq_zero_of_forall fun y => sumOver_eq_zero _ ⟨x, hx, hd⟩
    · exact sumOver_eq_zero_of_forall fun y => sumOver_eq_zero_of_forall fun z => by rw [hz]; ring
  · rcases StrandTree.bad_or K R hdim hdec t ht with ⟨x, hx, hd⟩ | hz
    · exact sumOver_eq_zero _ ⟨x, hx, hd⟩
    · exact sumOver_eq_zero_of_forall fun y => sumOver_eq_zero_of_forall fun z => by rw [hz]; ring

end Bad

end SymPlGH.Decision.Even.Open
