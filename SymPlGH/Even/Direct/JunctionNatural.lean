module

public import SymPlGH.Even.Direct.JunctionTyped

/-!
# The genuine cup is natural for every passage

Theorem 14.1 and Lemma 14.23 (owner normal form). For a magic array of blocks
whose dual letters carry the mates, the genuine cup of a word `V` is natural:
`Σ_y h^{V V^v}_{j i}(y', y) cup(y) = [j = i] cup(y')`. So a grouping junction, written as the owner
`cup_w (ω ⊗ ω)` with both vacuum factors the empty type, is in the owner normal form.

* `MagicBlocks.cup_natural`, `junctionRecipe`, `ReplayTable.junctionRecipe_normalForm`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- Summing over the assignments of a concatenation is a double sum. -/
theorem sumOver_append_words {M : Type} [AddCommMonoid M] (dim : ℕ → ℕ) (U V : Word) (g : List ℕ → M) :
    sumOver dim (U ++ V) g = sumOver dim U (fun x => sumOver dim V (fun x' => g (x ++ x'))) := by
  induction U generalizing g with
  | nil => rfl
  | cons a U ih =>
      simp only [List.cons_append,sumOver]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Summing against the Kronecker delta at the reversed assignment picks out the value there. -/
theorem sumOver_reverse_delta {K : Type} [CommRing K] (dim : ℕ → ℕ) (W : Word) (u : List ℕ) (v : Valid dim W u)
    (F : List ℕ → K) :
    sumOver dim (WordNode.dualWord W) (fun y => (if y = u.reverse then (1 : K) else 0) * F y) = F u.reverse := by
  have := MagicBlocks.sumOver_delta dim (WordNode.dualWord W) u.reverse (valid_dualWord_reverse v) F
  rw [← this]
  refine sumOver_congr dim _ fun y _ => ?_
  by_cases e : y = u.reverse
  · simp [e]
  · simp [e,Ne.symm e]

namespace MagicBlocks

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
  (M : MagicBlocks dim letters n h)

include M in
/-- **The genuine cup is natural for a passage whose dual letters carry the mates** (Theorem 14.1). -/
theorem cup_natural (V : Word) (old : OnWord letters V)
    (mate : ∀ x ∈ V, ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) (i j : ℕ) (hi : i < n) (hj : j < n)
    (y' : List ℕ) (v' : Valid dim (V ++ WordNode.dualWord V) y') :
    sumOver dim (V ++ WordNode.dualWord V) (fun y => wordBlock n h (V ++ WordNode.dualWord V) j i y' y *
      (if y.drop V.length = (y.take V.length).reverse then (1 : K) else 0)) =
      (if j = i then 1 else 0) * (if y'.drop V.length = (y'.take V.length).reverse then (1 : K) else 0) := by
  set a := y'.take V.length with ha
  set b := y'.drop V.length with hb
  have va : Valid dim V a := Valid.take_append v'
  have vb : Valid dim (WordNode.dualWord V) b := Valid.drop_append v'
  have split : y' = a ++ b := (List.take_append_drop _ _).symm
  have la : a.length = V.length := (List.Forall₂.length_eq va).symm
  have lb : b.length = V.length := by
    have := (List.Forall₂.length_eq vb).symm
    simpa [WordNode.dualWord] using this
  rw [sumOver_append_words]
  have inner : ∀ u, Valid dim V u → sumOver dim (WordNode.dualWord V) (fun v =>
      wordBlock n h (V ++ WordNode.dualWord V) j i y' (u ++ v) *
        (if (u ++ v).drop V.length = ((u ++ v).take V.length).reverse then (1 : K) else 0)) =
      ∑ k : Fin n, wordBlock n h V k.val i a u * wordBlock n h V k.val j u b.reverse := by
    intro u vu
    have lu : u.length = V.length := (List.Forall₂.length_eq vu).symm
    have step : sumOver dim (WordNode.dualWord V) (fun v =>
        wordBlock n h (V ++ WordNode.dualWord V) j i y' (u ++ v) *
          (if (u ++ v).drop V.length = ((u ++ v).take V.length).reverse then (1 : K) else 0)) =
        sumOver dim (WordNode.dualWord V) (fun v => (if v = u.reverse then (1 : K) else 0) *
          wordBlock n h (V ++ WordNode.dualWord V) j i y' (u ++ v)) := by
      refine sumOver_congr dim _ fun v _ => ?_
      have dr : (u ++ v).drop V.length = v := by rw [← lu]; simp
      have tk : (u ++ v).take V.length = u := by rw [← lu]; simp
      rw [dr,tk,mul_comm]
    first | rw [step,sumOver_reverse_delta dim V u vu (fun v => wordBlock n h (V ++ WordNode.dualWord V) j i y' (u ++ v))] | (rw [step]; dsimp only; rw [sumOver_reverse_delta dim V u vu (fun v => wordBlock n h (V ++ WordNode.dualWord V) j i y' (u ++ v))])
    · rw [split,wordBlock_append n h (WordNode.dualWord V) j b u.reverse V i a u hi la lu]
      refine Finset.sum_congr rfl fun k _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      have := wordBlock_dualWord n h V mate j k.val b.reverse u hj k.isLt (by simp [lb]) lu
      rw [List.reverse_reverse] at this
      exact this
  rw [sumOver_congr dim V (g := fun u => ∑ k : Fin n, wordBlock n h V k.val i a u * wordBlock n h V k.val j u b.reverse)
    fun u vu => inner u vu]
  rw [sumOver_finset_sum]
  have vbr : Valid dim V b.reverse := by
    have := valid_dualWord_reverse vb
    simpa [WordNode.dualWord,List.map_reverse,Function.comp_def] using this
  rw [Finset.sum_congr rfl fun k _ => M.wordBlock_rowOrthogonal V old k.val i j hi hj a b.reverse va vbr]
  by_cases ij : i = j
  · subst ij
    simp only [↓reduceIte]
    rw [M.wordBlock_column V old i hi a b.reverse va vbr]
    by_cases e : a = b.reverse
    · have : b = a.reverse := by rw [e,List.reverse_reverse]
      simp [e]
    · have : ¬ b = a.reverse := fun h' => e (by rw [h',List.reverse_reverse])
      simp [e,this]
  · simp [ij,Ne.symm ij]

end MagicBlocks

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The mates of the dual letters for every passage of the table (Lemmas 14.7 and 14.24). -/
def AllMatesOn (W : Word) : Prop :=
  ∀ x ∈ W, (∀ s j i a b, T.pass s (x.1,!x.2) j i a b = T.pass s x i j b a) ∧
    ∀ c ≤ T.codes, ∀ j i a b, T.codePass c (x.1,!x.2) j i a b = T.codePass c x i j b a

/-- **The mates hold on every word of old letters** (the fields `mate` and `codeMate` of the table,
Theorem 14.1). -/
theorem allMatesOn (W : Word) (old : ∀ a ∈ W, a.1 ∈ T.oldLetters) : T.AllMatesOn W :=
  fun x hx => ⟨fun s j i a b => T.mate s x (old x hx) j i a b,
    fun c hc j i a b => T.codeMate c hc x (old x hx) j i a b⟩

/-- **A grouping junction is natural for every passage** (Lemmas 14.23 and 14.34): the genuine cup of the word,
for the strands and the codes. -/
theorem junctionRecipe_natural (ws : WordProgram) (w : ℕ) (old : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) :
    ∀ n h, T.Passage n h → IsNaturalMap T.alphabet.dim n h ((Expr.cup w).src ws) ((Expr.cup w).tgt ws)
      ((Expr.cup w).eval T.alphabet ws) := by
  have mates : T.AllMatesOn (ws.word w) := T.allMatesOn (ws.word w) old
  intro n h pass i j hi hj y' x vy vx
  have xnil : x = [] := by cases vx; rfl
  subst xnil
  set V := ws.word w with hV
  have oldV : ∀ a ∈ V ++ WordNode.dualWord V, a.1 ∈ T.oldLetters := by
    intro a ha
    rcases List.mem_append.mp ha with h' | h'
    · exact old a h'
    · simp only [WordNode.dualWord,List.mem_map,List.mem_reverse] at h'
      obtain ⟨b,hb,rfl⟩ := h'
      exact old b hb
  simp only [Expr.src,Expr.tgt,Expr.eval,sumOver,mul_one,true_and]
  rw [T.sumOver_old_dim_gen _ oldV]
  have vy' : Valid T.old.dim (V ++ WordNode.dualWord V) y' := T.valid_old_dim oldV vy
  rcases pass with ⟨s,rfl,rfl⟩ | ⟨c,hc,rfl,rfl⟩
  · have := (T.magic s).cup_natural V (fun a ha => old a ha) (fun x hx => (mates x hx).1 s) i j hi hj y' vy'
    rw [this,wordBlock]
    by_cases e : j = i
    · simp [e,mul_comm,hV]
    · simp [e]
  · have := (T.codeMagic c hc).cup_natural V (fun a ha => old a ha) (fun x hx => (mates x hx).2 c hc) i j hi hj y' vy'
    rw [this,wordBlock]
    by_cases e : j = i
    · simp [e,mul_comm,hV]
    · simp [e]

/-- **A grouping junction is in the owner normal form** (Section 14): both vacuum factors empty, the
genuine cup natural for both strands. -/
theorem junctionRecipe_normalForm (ws : WordProgram) (e₀ w : ℕ) (empty : ws.word e₀ = [])
    (old : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters) :
    T.OwnerNormalForm ws (junctionRecipe e₀ w) :=
  ⟨.identity e₀,.identity e₀,.cup w,rfl,Or.inl ⟨e₀,rfl,empty⟩,Or.inl ⟨e₀,rfl,empty⟩,
    fun s => T.junctionRecipe_natural ws w old T.q (T.pass s) (Or.inl ⟨s,rfl,rfl⟩)⟩

end ReplayTable

end SymPlGH.Record.Direct
