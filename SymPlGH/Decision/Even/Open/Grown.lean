module

public import SymPlGH.Decision.Even.Open.EndTerm
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.PassageAlgebra
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# Grown decoders keep the own square

Lemma 14.7: decoder equations are closed under COPY product; for the own equation apply
`Σ_a k_j h^Z_{ai} ⊗ l_j h^W_{ja}`, first using `l` and then `k`. They are also closed under a stem visit:
curry the visited decoder to a map on `X^∨ Z X`, whose row `j` on `(λ,z,x)` is `Σ_l λ h^X_{jl} x k_l(z)`. The
mate blocks satisfy `(h^{X^∨}_{ai})^t = h^X_{ia}` by the cup equation, so the new row evaluated on the `ji`
block is `Σ_{a,b,l} λ h^X_{ia} h^X_{jl} h^X_{jb} x k_l h^Z_{ba}(z)`; row orthogonality forces `l = b`, the
decoder forces `b = a`, and column orthogonality forces `i = j`, giving exactly the own equation.

A **grown decoder** is a tree of one strand without marks (`StrandTree` with `marks = 0`), built from
the decoders of the strand by COPY products and strips through whole words. Its tensor at the colour
of its root leg is a map from its contour word to the strand. The own square of a map `T` on a word `w`
(`OwnSquare`) is the identity `Σ_{y'} T(j, y') h^w_{j i}(y', y) = [i = j] T(i, y)` of Theorem 42.1,
test 3, with the passage of the strand along the whole word. `StrandTree.ownSquare`: if the decoders
have their own squares and the blocks of the strand are magic arrays with the mate law, every grown
decoder has the own square for its contour word.

* `sumOver_dualWord`: the sum over the assignments of a dual word is the sum over the reversed
  assignments of the word.
* `StrandTree.val_strip`, `StrandForest.val_cons`: the tensors of a strip and of a COPY product at a
  split assignment.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Sums over words -/

/-- A sum over assignments commutes with a finite sum. -/
theorem sumOver_fin_sum {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) {n : ℕ} :
    ∀ (W : Word) (F : Fin n → List ℕ → M),
      sumOver dim W (fun l => ∑ i : Fin n, F i l) = ∑ i : Fin n, sumOver dim W (F i)
  | [], F => rfl
  | a :: W, F => by
      simp only [sumOver]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => sumOver_fin_sum dim W _

/-- The sum of zero over all assignments is zero. -/
@[simp] theorem sumOver_zero' {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) :
    ∀ (W : Word), sumOver dim W (fun _ => (0 : M)) = 0
  | [] => rfl
  | a :: W => by simp only [sumOver, sumOver_zero' dim W, Finset.sum_const_zero]

/-- A sum over the assignments of the dual word is the sum over the reversed assignments of the
    word. -/
alias sumOver_dualWord := SymPlGH.Record.Direct.sumOver_dualWord

/-- A valid assignment of a dual word reversed is a valid assignment of the word. -/
theorem valid_reverse_of_dual {dim : ℕ → ℕ} {W : Word} {o : List ℕ} (h : Valid dim (WordNode.dualWord W) o) :
    Valid dim W o.reverse := by
  have := valid_reverse h
  rwa [dualWord_dualWord] at this

/-! ### The own square -/

/-- **The own square** of a decoder-like map `T` on the word `w` for the passage blocks `h` of its
strand (Theorem 42.1, test 3: `k_j h^Z_{j i} = [j = i] k_i`), the strand passing the whole word. -/
def OwnSquare (n : ℕ) (dim : ℕ → ℕ) (h : Blocks ℂ) (w : Word) (T : ℕ → List ℕ → ℂ) : Prop :=
  ∀ i j, i < n → j < n → ∀ y, Valid dim w y →
    sumOver dim w (fun y' => T j y' * wordBlock n h w j i y' y) = if i = j then T i y else 0

variable (K : StrandKit)

mutual
/-- A tree uses only old words of the listed letters and the listed decoders. -/
def StrandTree.Uses (letters decs : List ℕ) : StrandTree → Prop
  | .copy cs => cs.Uses letters decs
  | .strip W c => MagicBlocks.OnWord letters W ∧ c.Uses letters decs
  | .decoder d => d ∈ decs
  | .mark => True

/-- A forest uses only old words of the listed letters and the listed decoders. -/
def StrandForest.Uses (letters decs : List ℕ) : StrandForest → Prop
  | .nil => True
  | .cons t rest => t.Uses letters decs ∧ rest.Uses letters decs
end

/-- The word of a forest with a first tree is the word of the tree followed by the word of the
    rest. -/
theorem StrandForest.word_cons (t : StrandTree) (rest : StrandForest) :
    (StrandForest.cons t rest).word K = t.word K ++ rest.word K := by
  simp only [StrandForest.word]

/-- A constant factor on the right moves out of a sum over assignments. -/
theorem sumOver_mul_right' (dim : ℕ → ℕ) (w : Word) (c : ℂ) (f : List ℕ → ℂ) :
    sumOver dim w (fun l => f l * c) = sumOver dim w f * c :=
  SymPlGH.Record.Direct.sumOver_mul_right w f c

/-- The empty word has the own square of the constant `1` (the empty COPY product). -/
theorem ownSquare_nil (n : ℕ) (dim : ℕ → ℕ) (h : Blocks ℂ) : OwnSquare n dim h [] (fun _ _ => 1) := by
  intro i j _ _ y hy
  cases hy
  simp only [sumOver, wordBlock, one_mul]
  by_cases e : i = j
  · simp [e]
  · simp [e, Ne.symm e]

/-- **Own squares are closed under COPY product** (Lemma 14.7: the own equation of the product uses
`l` and then `k`). -/
theorem ownSquare_append {n : ℕ} {dim : ℕ → ℕ} {h : Blocks ℂ} {u v : Word} {T U : ℕ → List ℕ → ℂ}
    (hT : OwnSquare n dim h u T) (hU : OwnSquare n dim h v U) :
    OwnSquare n dim h (u ++ v) (fun p y => T p (y.take u.length) * U p (y.drop u.length)) := by
  intro i j hi hj y hy
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hy
  have l₁ : y₁.length = u.length := h₁.length
  have l₂ : y₂.length = v.length := h₂.length
  rw [sumOver_append_words]
  have step : ∀ y'₁, Valid dim u y'₁ → sumOver dim v (fun y'₂ =>
      T j ((y'₁ ++ y'₂).take u.length) * U j ((y'₁ ++ y'₂).drop u.length) *
        wordBlock n h (u ++ v) j i (y'₁ ++ y'₂) (y₁ ++ y₂)) =
      ∑ k : Fin n, (T j y'₁ * wordBlock n h u k.val i y'₁ y₁) *
        sumOver dim v (fun y'₂ => U j y'₂ * wordBlock n h v j k.val y'₂ y₂) := by
    intro y'₁ v'₁
    have l'₁ : y'₁.length = u.length := v'₁.length
    rw [Finset.sum_congr rfl fun (k : Fin n) _ => (sumOver_mul_left dim v
      (T j y'₁ * wordBlock n h u k.val i y'₁ y₁) (fun y'₂ => U j y'₂ * wordBlock n h v j k.val y'₂ y₂)).symm,
      ← sumOver_fin_sum]
    refine sumOver_congr dim v fun y'₂ _ => ?_
    rw [← l'₁, List.take_left' rfl, List.drop_left' rfl,
      wordBlock_append n h v j y'₂ y₂ u i y'₁ y₁ hi l'₁ l₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sumOver_congr dim u step, sumOver_fin_sum]
  have inner : ∀ k : Fin n, sumOver dim u (fun y'₁ => (T j y'₁ * wordBlock n h u k.val i y'₁ y₁) *
      sumOver dim v (fun y'₂ => U j y'₂ * wordBlock n h v j k.val y'₂ y₂)) =
      sumOver dim u (fun y'₁ => T j y'₁ * wordBlock n h u k.val i y'₁ y₁) *
        (if k.val = j then U k.val y₂ else 0) := by
    intro k
    rw [sumOver_mul_right', hU k.val j k.isLt hj y₂ h₂]
  simp only [inner]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => by
    have : k.val ≠ j := fun e => hk (Fin.ext e)
    simp [this]) (by simp)]
  simp only [ite_true]
  rw [hT i j hi hj y₁ h₁, ← l₁, List.take_left' rfl, List.drop_left' rfl]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

/-- **Own squares are closed under a strip** (Lemma 14.7, the curried replay on `X^∨ Z X`): if `T`
has the own square on `w`, the strip through the word `W` of the letters `letters` gives a map with
the own square on `W^∨ w W`. -/
theorem ownSquare_strip {n : ℕ} {dim : ℕ → ℕ} {h : Blocks ℂ} {letters : List ℕ}
    (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    {W w : Word} (hW : MagicBlocks.OnWord letters W) {T : ℕ → List ℕ → ℂ} (hT : OwnSquare n dim h w T) :
    OwnSquare n dim h (WordNode.dualWord W ++ (w ++ W)) (fun p y =>
      ∑ l : Fin n, wordBlock n h W p l.val (y.take W.length).reverse (y.drop (W.length + w.length)) *
        T l.val ((y.drop W.length).take w.length)) := by
  intro i j hi hj y hy
  obtain ⟨y₁, r, rfl, h₁, hr⟩ := valid_append_iff.mp hy
  obtain ⟨y₂, y₃, rfl, h₂, h₃⟩ := valid_append_iff.mp hr
  have lW : (WordNode.dualWord W).length = W.length := by simp [WordNode.dualWord]
  have l₁ : y₁.length = W.length := h₁.length.trans lW
  have l₂ : y₂.length = w.length := h₂.length
  have l₃ : y₃.length = W.length := h₃.length
  have hmate : ∀ x ∈ W, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a := fun x hx => mate x (hW x hx)
  -- the value at a split assignment
  have split : ∀ (p : ℕ) (a b c : List ℕ), a.length = W.length → b.length = w.length →
      (a ++ (b ++ c)).take W.length = a ∧ ((a ++ (b ++ c)).drop W.length).take w.length = b ∧
        (a ++ (b ++ c)).drop (W.length + w.length) = c := by
    intro p a b c la lb
    refine ⟨by rw [← la]; exact List.take_left' rfl, ?_, ?_⟩
    · rw [← la, List.drop_left' rfl, ← lb]; exact List.take_left' rfl
    · rw [← List.drop_drop, ← la, List.drop_left' rfl, ← lb]; exact List.drop_left' rfl
  obtain ⟨s₁, s₂, s₃⟩ := split j y₁ y₂ y₃ l₁ l₂
  -- expand the passage of the whole word
  have expand : ∀ y'₁ y'₂ y'₃ : List ℕ, y'₁.length = W.length → y'₂.length = w.length →
      y'₃.length = W.length →
      wordBlock n h (WordNode.dualWord W ++ (w ++ W)) j i (y'₁ ++ (y'₂ ++ y'₃)) (y₁ ++ (y₂ ++ y₃)) =
        ∑ k₁ : Fin n, ∑ k₂ : Fin n, wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
          (wordBlock n h w k₂.val k₁.val y'₂ y₂ * wordBlock n h W j k₂.val y'₃ y₃) := by
    intro y'₁ y'₂ y'₃ m₁ m₂ m₃
    rw [wordBlock_append n h (w ++ W) j (y'₂ ++ y'₃) (y₂ ++ y₃) (WordNode.dualWord W) i y'₁ y₁ hi
      (m₁.trans lW.symm) (l₁.trans lW.symm)]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [wordBlock_append n h W j y'₃ y₃ w k₁.val y'₂ y₂ k₁.isLt m₂ l₂, Finset.mul_sum]
    have dual := wordBlock_dualWord n h W hmate k₁.val i y'₁.reverse y₁.reverse k₁.isLt hi
      (by simp [m₁]) (by simp [l₁])
    rw [List.reverse_reverse, List.reverse_reverse] at dual
    rw [dual]
  -- the integrand at split assignments, as a triple sum
  have integrand : ∀ y'₁, Valid dim (WordNode.dualWord W) y'₁ → ∀ y'₂, Valid dim w y'₂ → ∀ y'₃, Valid dim W y'₃ →
      (∑ l : Fin n, wordBlock n h W j l.val ((y'₁ ++ (y'₂ ++ y'₃)).take W.length).reverse
          ((y'₁ ++ (y'₂ ++ y'₃)).drop (W.length + w.length)) *
          T l.val (((y'₁ ++ (y'₂ ++ y'₃)).drop W.length).take w.length)) *
        wordBlock n h (WordNode.dualWord W ++ (w ++ W)) j i (y'₁ ++ (y'₂ ++ y'₃)) (y₁ ++ (y₂ ++ y₃)) =
      ∑ l : Fin n, ∑ k₁ : Fin n, ∑ k₂ : Fin n, wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        (T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂) *
          (wordBlock n h W j l.val y'₁.reverse y'₃ * wordBlock n h W j k₂.val y'₃ y₃) := by
    intro y'₁ v₁ y'₂ v₂ y'₃ v₃
    have m₁ : y'₁.length = W.length := v₁.length.trans lW
    obtain ⟨t₁, t₂, t₃⟩ := split j y'₁ y'₂ y'₃ m₁ v₂.length
    rw [t₁, t₂, t₃, expand y'₁ y'₂ y'₃ m₁ v₂.length v₃.length, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ => by ring
  rw [sumOver_append_words]
  rw [sumOver_congr dim _ fun y'₁ v₁ => (sumOver_append_words dim w W _).trans
    (sumOver_congr dim w fun y'₂ v₂ => sumOver_congr dim W fun y'₃ v₃ => integrand y'₁ v₁ y'₂ v₂ y'₃ v₃)]
  simp only [sumOver_fin_sum]
  -- the sum over the last part: row orthogonality
  have stepC : ∀ (l k₁ k₂ : Fin n) (y'₁ : List ℕ), Valid dim (WordNode.dualWord W) y'₁ →
      sumOver dim w (fun y'₂ => sumOver dim W (fun y'₃ => wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        (T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂) *
          (wordBlock n h W j l.val y'₁.reverse y'₃ * wordBlock n h W j k₂.val y'₃ y₃))) =
      (wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        sumOver dim w (fun y'₂ => T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂)) *
        (if l = k₂ then wordBlock n h W j l.val y'₁.reverse y₃ else 0) := by
    intro l k₁ k₂ y'₁ v₁
    have row := M.wordBlock_rowOrthogonal W hW j l.val k₂.val l.isLt k₂.isLt y'₁.reverse y₃
      (valid_reverse_of_dual v₁) h₃
    have inner : sumOver dim W (fun y'₃ => wordBlock n h W j l.val y'₁.reverse y'₃ *
        wordBlock n h W j k₂.val y'₃ y₃) = if l = k₂ then wordBlock n h W j l.val y'₁.reverse y₃ else 0 := by
      have e' : (sumOver dim W fun y'₃ => wordBlock n h W j l.val y'₁.reverse y'₃ *
          wordBlock n h W j k₂.val y'₃ y₃) = if l.val = k₂.val then wordBlock n h W j l.val y'₁.reverse y₃ else 0 :=
        row
      rw [e']
      by_cases e : l = k₂
      · simp [e]
      · have : ¬ l.val = k₂.val := fun h' => e (Fin.ext h')
        simp [e, this]
    calc (sumOver dim w fun y'₂ => sumOver dim W fun y'₃ =>
          wordBlock n h W i k₁.val y₁.reverse y'₁.reverse * (T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂) *
            (wordBlock n h W j l.val y'₁.reverse y'₃ * wordBlock n h W j k₂.val y'₃ y₃))
        = sumOver dim w (fun y'₂ => (wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
            (if l = k₂ then wordBlock n h W j l.val y'₁.reverse y₃ else 0)) *
            (T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂)) := by
          refine sumOver_congr dim w fun y'₂ _ => ?_
          rw [sumOver_mul_left, inner]
          ring
      _ = _ := by rw [sumOver_mul_left]; ring
  have stepCC : ∀ l k₁ k₂ : Fin n, (sumOver dim (WordNode.dualWord W) fun y'₁ => sumOver dim w fun y'₂ =>
      sumOver dim W fun y'₃ => wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        (T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂) *
          (wordBlock n h W j l.val y'₁.reverse y'₃ * wordBlock n h W j k₂.val y'₃ y₃)) =
      sumOver dim (WordNode.dualWord W) fun y'₁ => (wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        sumOver dim w (fun y'₂ => T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂)) *
        (if l = k₂ then wordBlock n h W j l.val y'₁.reverse y₃ else 0) :=
    fun l k₁ k₂ => sumOver_congr dim _ fun y'₁ v₁ => stepC l k₁ k₂ y'₁ v₁
  simp only [stepCC]
  rw [s₁, s₂, s₃]
  -- the sum over `k₂`: only `k₂ = l`
  have collapse₂ : ∀ l k₁ : Fin n, (∑ k₂ : Fin n, sumOver dim (WordNode.dualWord W) fun y'₁ =>
      (wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        sumOver dim w (fun y'₂ => T l.val y'₂ * wordBlock n h w k₂.val k₁.val y'₂ y₂)) *
        (if l = k₂ then wordBlock n h W j l.val y'₁.reverse y₃ else 0)) =
      sumOver dim (WordNode.dualWord W) fun y'₁ => (wordBlock n h W i k₁.val y₁.reverse y'₁.reverse *
        sumOver dim w (fun y'₂ => T l.val y'₂ * wordBlock n h w l.val k₁.val y'₂ y₂)) *
        wordBlock n h W j l.val y'₁.reverse y₃ := by
    intro l k₁
    rw [Finset.sum_eq_single l (fun k₂ _ hk => by
      have : ¬ l = k₂ := fun e => hk e.symm
      simp [this]) (by simp)]
    simp
  simp only [collapse₂]
  -- the sum over `y'₂`: the own square of the child
  have own : ∀ l k₁ : Fin n, sumOver dim w (fun y'₂ => T l.val y'₂ * wordBlock n h w l.val k₁.val y'₂ y₂) =
      if k₁ = l then T k₁.val y₂ else 0 := by
    intro l k₁
    rw [hT k₁.val l.val k₁.isLt l.isLt y₂ h₂]
    by_cases e : k₁ = l
    · simp [e]
    · have : ¬ k₁.val = l.val := fun h' => e (Fin.ext h')
      simp [e, this]
  simp only [own, mul_ite, mul_zero, ite_mul, zero_mul]
  -- the sum over `k₁`: only `k₁ = l`
  have collapse₁ : ∀ l : Fin n, (∑ k₁ : Fin n, sumOver dim (WordNode.dualWord W) fun y'₁ =>
      if k₁ = l then wordBlock n h W i k₁.val y₁.reverse y'₁.reverse * T k₁.val y₂ *
        wordBlock n h W j l.val y'₁.reverse y₃ else 0) =
      T l.val y₂ * sumOver dim W (fun z => wordBlock n h W i l.val y₁.reverse z * wordBlock n h W j l.val z y₃) := by
    intro l
    rw [Finset.sum_eq_single l (fun k₁ _ hk => by simp [hk]) (by simp)]
    simp only [ite_true]
    rw [sumOver_dualWord, ← sumOver_mul_left]
    refine sumOver_congr dim W fun z _ => ?_
    rw [List.reverse_reverse]
    ring
  simp only [collapse₁]
  -- the sum over the dual part: column orthogonality
  have col : ∀ l : Fin n, sumOver dim W (fun z => wordBlock n h W i l.val y₁.reverse z *
      wordBlock n h W j l.val z y₃) = if i = j then wordBlock n h W i l.val y₁.reverse y₃ else 0 :=
    fun l => M.wordBlock_orthogonal W hW l.val i j l.isLt y₁.reverse y₃ (valid_reverse_of_dual h₁) h₃
  simp only [col]
  by_cases e : i = j
  · subst e
    simp only [ite_true]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · simp [e]

variable {letters decs : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass)
  (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, K.pass (x.1, !x.2) j i a b = K.pass x i j b a)
  (dec : ∀ d ∈ decs, OwnSquare K.q K.dim K.pass (K.decWord d) (K.decEntry d))

include M mate dec in
mutual
/-- **Every grown decoder has the own square** (Lemma 14.7: decoder equations are closed under COPY
product and under a stem visit). -/
theorem StrandTree.ownSquare : ∀ (t : StrandTree), t.marks = 0 → t.Uses letters decs →
    OwnSquare K.q K.dim K.pass (t.word K) (fun p y => t.val K p 0 y)
  | .copy cs, hm, hu => by
      have hw : (StrandTree.copy cs).word K = cs.word K := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.copy cs).val K p 0 y) = (fun p y => cs.val K p 0 y) := by
        funext p y; simp only [StrandTree.val]
      have hm' : cs.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : cs.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      rw [hw, hv]
      exact StrandForest.ownSquare cs hm' hu'
  | .strip W c, hm, hu => by
      have hw : (StrandTree.strip W c).word K = WordNode.dualWord W ++ (c.word K ++ W) := by
        simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.strip W c).val K p 0 y) = (fun p y =>
          ∑ l : Fin K.q, wordBlock K.q K.pass W p l.val (y.take W.length).reverse
            (y.drop (W.length + (c.word K).length)) * c.val K l.val 0 ((y.drop W.length).take (c.word K).length)) := by
        funext p y; simp only [StrandTree.val]
      have hm' : c.marks = 0 := by simpa only [StrandTree.marks] using hm
      have hu' : MagicBlocks.OnWord letters W ∧ c.Uses letters decs := by simpa only [StrandTree.Uses] using hu
      rw [hw, hv]
      exact ownSquare_strip (T := fun p y => c.val K p 0 y) (w := c.word K) M mate hu'.1
        (StrandTree.ownSquare c hm' hu'.2)
  | .decoder d, _, hu => by
      have hw : (StrandTree.decoder d).word K = K.decWord d := by simp only [StrandTree.word]
      have hv : (fun p y => (StrandTree.decoder d).val K p 0 y) = K.decEntry d := by
        funext p y; simp only [StrandTree.val]
      have hu' : d ∈ decs := by simpa only [StrandTree.Uses] using hu
      rw [hw, hv]
      exact dec d hu'
  | .mark, hm, _ => absurd hm (by simp [StrandTree.marks])

/-- Every forest of grown decoders has the own square of its COPY product. -/
theorem StrandForest.ownSquare : ∀ (cs : StrandForest), cs.marks = 0 → cs.Uses letters decs →
    OwnSquare K.q K.dim K.pass (cs.word K) (fun p y => cs.val K p 0 y)
  | .nil, _, _ => ownSquare_nil K.q K.dim K.pass
  | .cons t rest, hm, hu => by
      have ht : t.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hr : rest.marks = 0 := by simp only [StrandForest.marks] at hm; omega
      have hu' : t.Uses letters decs ∧ rest.Uses letters decs := by simpa only [StrandForest.Uses] using hu
      have hw : (StrandForest.cons t rest).word K = t.word K ++ rest.word K := by simp only [StrandForest.word]
      have hv : (fun p y => (StrandForest.cons t rest).val K p 0 y) = (fun p y =>
          t.val K p 0 (y.take (t.word K).length) * rest.val K p 0 (y.drop (t.word K).length)) := by
        funext p y; simp only [StrandForest.val]
      rw [hw, hv]
      exact ownSquare_append (StrandTree.ownSquare t ht hu'.1) (StrandForest.ownSquare rest hr hu'.2)
end

end SymPlGH.Decision.Even.Open
