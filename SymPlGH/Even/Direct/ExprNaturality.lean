module

public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.BentMaps
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.AssignmentLaws

/-!
# Naturality of composite recipes

Lemma 14.23 (Section 14): a recipe built from
natural maps by composition and juxtaposition, with identities and genuine caps, is natural for every passage
whose dual letters carry the mates. A state natural on its word is a natural map from the empty word.

* `isNaturalMap_identity`, `isNaturalMap_comp`, `isNaturalMap_tensor`, `isNaturalMap_ofState`.
* `MagicBlocks.cap_natural`: the genuine cap is natural.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Generic

variable {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K}

/-- **The identity is natural** (Theorem 14.1). -/
theorem isNaturalMap_identity (W : Word) :
    IsNaturalMap dim n h W W (fun o i => if o = i then (1 : K) else 0) := by
  intro i j _ _ y' x vy vx
  rw [sumOver_delta_right dim W x vx (fun y => wordBlock n h W j i y' y)]
  rw [show (fun x' => (if y' = x' then (1 : K) else 0) * wordBlock n h W j i x' x) =
    fun x' => (if y' = x' then (1 : K) else 0) * (fun m => wordBlock n h W j i m x) x' from rfl,
    MagicBlocks.sumOver_delta dim W y' vy]

/-- **A composite of natural maps is natural** (Theorem 14.1). -/
theorem isNaturalMap_comp {X Y Z : Word} {f g : List ℕ → List ℕ → K} (nf : IsNaturalMap dim n h X Y f)
    (ng : IsNaturalMap dim n h Y Z g) :
    IsNaturalMap dim n h X Z (fun o i => sumOver dim Y (fun m => g o m * f m i)) := by
  intro i j hi hj z' x vz vx
  have left : sumOver dim Z (fun z => wordBlock n h Z j i z' z * sumOver dim Y (fun m => g z m * f m x)) =
      sumOver dim Y (fun m => sumOver dim Z (fun z => wordBlock n h Z j i z' z * g z m) * f m x) := by
    calc _ = sumOver dim Z (fun z => sumOver dim Y (fun m => wordBlock n h Z j i z' z * g z m * f m x)) :=
          sumOver_congr dim Z fun z _ => by
            rw [← sumOver_mul_left]; exact sumOver_congr dim Y fun _ _ => by ring
      _ = sumOver dim Y (fun m => sumOver dim Z (fun z => wordBlock n h Z j i z' z * g z m * f m x)) :=
          sumOver_comm (dim := dim) Z Y _
      _ = _ := sumOver_congr dim Y fun m _ => by
            rw [mul_comm, ← sumOver_mul_left]; exact sumOver_congr dim Z fun _ _ => by ring
  have mid : sumOver dim Y (fun m => sumOver dim Z (fun z => wordBlock n h Z j i z' z * g z m) * f m x) =
      sumOver dim Y (fun m => sumOver dim Y (fun m' => g z' m' * wordBlock n h Y j i m' m) * f m x) :=
    sumOver_congr dim Y fun m vm => by rw [ng i j hi hj z' m vz vm]
  have right : sumOver dim Y (fun m => sumOver dim Y (fun m' => g z' m' * wordBlock n h Y j i m' m) * f m x) =
      sumOver dim Y (fun m' => g z' m' * sumOver dim Y (fun m => wordBlock n h Y j i m' m * f m x)) := by
    calc _ = sumOver dim Y (fun m => sumOver dim Y (fun m' => g z' m' * wordBlock n h Y j i m' m * f m x)) :=
          sumOver_congr dim Y fun m _ => by
            rw [mul_comm, ← sumOver_mul_left]; exact sumOver_congr dim Y fun _ _ => by ring
      _ = sumOver dim Y (fun m' => sumOver dim Y (fun m => g z' m' * wordBlock n h Y j i m' m * f m x)) :=
          sumOver_comm (dim := dim) Y Y _
      _ = _ := sumOver_congr dim Y fun m' _ => by
            rw [← sumOver_mul_left]; exact sumOver_congr dim Y fun _ _ => by ring
  have nat2 : sumOver dim Y (fun m' => g z' m' * sumOver dim Y (fun m => wordBlock n h Y j i m' m * f m x)) =
      sumOver dim Y (fun m' => g z' m' * sumOver dim X (fun x' => f m' x' * wordBlock n h X j i x' x)) :=
    sumOver_congr dim Y fun m' vm' => by rw [nf i j hi hj m' x vm' vx]
  have last : sumOver dim Y (fun m' => g z' m' * sumOver dim X (fun x' => f m' x' * wordBlock n h X j i x' x)) =
      sumOver dim X (fun x' => sumOver dim Y (fun m => g z' m * f m x') * wordBlock n h X j i x' x) := by
    calc _ = sumOver dim Y (fun m' => sumOver dim X (fun x' => g z' m' * f m' x' * wordBlock n h X j i x' x)) :=
          sumOver_congr dim Y fun m' _ => by
            rw [← sumOver_mul_left]; exact sumOver_congr dim X fun _ _ => by ring
      _ = sumOver dim X (fun x' => sumOver dim Y (fun m' => g z' m' * f m' x' * wordBlock n h X j i x' x)) :=
          sumOver_comm (dim := dim) Y X _
      _ = _ := sumOver_congr dim X fun x' _ => by
            rw [mul_comm, ← sumOver_mul_left]; exact sumOver_congr dim Y fun _ _ => by ring
  rw [left, mid, right, nat2, last]

/-- A valid assignment has the length of the word. -/
theorem wordValid_length {W : Word} {l : List ℕ} (v : Valid dim W l) : l.length = W.length :=
  (List.Forall₂.length_eq v).symm

/-- Summing over the assignments of a word commutes with right multiplication by a constant. -/
theorem sumOver_mul_right_word (w : Word) (f : List ℕ → K) (c : K) :
    sumOver dim w (fun l => f l * c) = sumOver dim w f * c :=
  sumOver_mul_right w f c

/-- **Juxtaposed natural maps are natural** (Theorem 14.1): the strand crosses the first map, then the second. -/
theorem isNaturalMap_tensor {X₁ X₂ Y₁ Y₂ : Word} {f g : List ℕ → List ℕ → K} (nf : IsNaturalMap dim n h X₁ Y₁ f)
    (ng : IsNaturalMap dim n h X₂ Y₂ g) :
    IsNaturalMap dim n h (X₁ ++ X₂) (Y₁ ++ Y₂)
      (fun o i => f (o.take Y₁.length) (i.take X₁.length) * g (o.drop Y₁.length) (i.drop X₁.length)) := by
  intro i j hi hj y' x vy vx
  have vy1 := Valid.take_append vy
  have vy2 := Valid.drop_append vy
  have vx1 := Valid.take_append vx
  have vx2 := Valid.drop_append vx
  set y1 := y'.take Y₁.length
  set y2 := y'.drop Y₁.length
  set x1 := x.take X₁.length
  set x2 := x.drop X₁.length
  have ey : y' = y1 ++ y2 := (List.take_append_drop _ _).symm
  have ex : x = x1 ++ x2 := (List.take_append_drop _ _).symm
  have split_y : ∀ u v : List ℕ, u.length = Y₁.length → (u ++ v).take Y₁.length = u ∧ (u ++ v).drop Y₁.length = v :=
    fun u v hu => ⟨by rw [← hu]; simp, by rw [← hu]; simp⟩
  have split_x : ∀ u v : List ℕ, u.length = X₁.length → (u ++ v).take X₁.length = u ∧ (u ++ v).drop X₁.length = v :=
    fun u v hu => ⟨by rw [← hu]; simp, by rw [← hu]; simp⟩
  rw [sumOver_append_word, sumOver_append_word]
  have lhs : sumOver dim Y₁ (fun u => sumOver dim Y₂ (fun v => wordBlock n h (Y₁ ++ Y₂) j i y' (u ++ v) *
      (f ((u ++ v).take Y₁.length) x1 * g ((u ++ v).drop Y₁.length) x2))) =
      ∑ k : Fin n, sumOver dim Y₁ (fun u => wordBlock n h Y₁ k.val i y1 u * f u x1) *
        sumOver dim Y₂ (fun v => wordBlock n h Y₂ j k.val y2 v * g v x2) := by
    calc _ = sumOver dim Y₁ (fun u => sumOver dim Y₂ (fun v => ∑ k : Fin n,
          (wordBlock n h Y₁ k.val i y1 u * f u x1) * (wordBlock n h Y₂ j k.val y2 v * g v x2))) := by
          refine sumOver_congr dim Y₁ fun u vu => sumOver_congr dim Y₂ fun v vv => ?_
          rw [(split_y u v (wordValid_length vu)).1, (split_y u v (wordValid_length vu)).2, ey,
            wordBlock_append n h Y₂ j y2 v Y₁ i y1 u hi (wordValid_length vy1) (wordValid_length vu), Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, sumOver dim Y₁ (fun u => sumOver dim Y₂ (fun v =>
          (wordBlock n h Y₁ k.val i y1 u * f u x1) * (wordBlock n h Y₂ j k.val y2 v * g v x2))) := by
          rw [← sumOver_finset_sum]
          exact sumOver_congr dim Y₁ fun u _ => by rw [← sumOver_finset_sum]
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [← sumOver_mul_right_word Y₁]
          exact sumOver_congr dim Y₁ fun u _ => by rw [← sumOver_mul_left]
  have rhs : sumOver dim X₁ (fun u => sumOver dim X₂ (fun v => f y1 ((u ++ v).take X₁.length) *
      g y2 ((u ++ v).drop X₁.length) * wordBlock n h (X₁ ++ X₂) j i (u ++ v) x)) =
      ∑ k : Fin n, sumOver dim X₁ (fun u => f y1 u * wordBlock n h X₁ k.val i u x1) *
        sumOver dim X₂ (fun v => g y2 v * wordBlock n h X₂ j k.val v x2) := by
    calc _ = sumOver dim X₁ (fun u => sumOver dim X₂ (fun v => ∑ k : Fin n,
          (f y1 u * wordBlock n h X₁ k.val i u x1) * (g y2 v * wordBlock n h X₂ j k.val v x2))) := by
          refine sumOver_congr dim X₁ fun u vu => sumOver_congr dim X₂ fun v vv => ?_
          rw [(split_x u v (wordValid_length vu)).1, (split_x u v (wordValid_length vu)).2, ex,
            wordBlock_append n h X₂ j v x2 X₁ i u x1 hi (wordValid_length vu) (wordValid_length vx1), Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, sumOver dim X₁ (fun u => sumOver dim X₂ (fun v =>
          (f y1 u * wordBlock n h X₁ k.val i u x1) * (g y2 v * wordBlock n h X₂ j k.val v x2))) := by
          rw [← sumOver_finset_sum]
          exact sumOver_congr dim X₁ fun u _ => by rw [← sumOver_finset_sum]
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [← sumOver_mul_right_word X₁]
          exact sumOver_congr dim X₁ fun u _ => by rw [← sumOver_mul_left]
  have l2 : sumOver dim Y₁ (fun u => sumOver dim Y₂ (fun v => wordBlock n h (Y₁ ++ Y₂) j i y' (u ++ v) *
      (f ((u ++ v).take Y₁.length) (x.take X₁.length) * g ((u ++ v).drop Y₁.length) (x.drop X₁.length)))) =
      sumOver dim Y₁ (fun u => sumOver dim Y₂ (fun v => wordBlock n h (Y₁ ++ Y₂) j i y' (u ++ v) *
      (f ((u ++ v).take Y₁.length) x1 * g ((u ++ v).drop Y₁.length) x2))) := rfl
  rw [l2, lhs]
  have r2 : sumOver dim X₁ (fun u => sumOver dim X₂ (fun v => f (y'.take Y₁.length) ((u ++ v).take X₁.length) *
      g (y'.drop Y₁.length) ((u ++ v).drop X₁.length) * wordBlock n h (X₁ ++ X₂) j i (u ++ v) x)) =
      sumOver dim X₁ (fun u => sumOver dim X₂ (fun v => f y1 ((u ++ v).take X₁.length) *
      g y2 ((u ++ v).drop X₁.length) * wordBlock n h (X₁ ++ X₂) j i (u ++ v) x)) := rfl
  rw [r2, rhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nf i k.val hi k.isLt y1 x1 vy1 vx1, ng k.val j k.isLt hj y2 x2 vy2 vx2]

/-- **A natural state is a natural map from the empty word** (Theorem 14.1). -/
theorem isNaturalMap_ofState {Y : Word} {f : List ℕ → List ℕ → K}
    (nat : IsNaturalState dim n h Y (fun y => f y [])) : IsNaturalMap dim n h [] Y f := by
  intro i j hi hj y' x vy vx
  cases vx
  rw [nat i j hi hj y' vy]
  simp only [sumOver, wordBlock]
  by_cases e : j = i <;> simp [e]

end Generic


/-- The cup predicate of a word of length `L` is invariant under reversing an index list of length `2L`. -/
theorem cupPredicate_reverse (L : ℕ) (y : List ℕ) (hy : y.length = L + L) :
    (y.reverse.drop L = (y.reverse.take L).reverse) ↔ (y.drop L = (y.take L).reverse) := by
  have h1 : y.reverse.take L = (y.drop L).reverse := by
    rw [List.take_reverse, show y.length - L = L by omega]
  have h2 : y.reverse.drop L = (y.take L).reverse := by
    rw [List.drop_reverse, show y.length - L = L by omega]
  rw [h1, h2, List.reverse_reverse]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

namespace MagicBlocks

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}
  (M : MagicBlocks dim letters n h)

include M in
/-- **The genuine cap is natural** (Theorem 14.1) for a passage whose dual letters carry the mates: the cap of `W`
on `dualWord W ++ W`, read as a map to the empty word. -/
theorem cap_natural (W : Word) (old : OnWord letters (WordNode.dualWord W))
    (mate : ∀ x ∈ WordNode.dualWord W ++ W, ∀ j i a b, h (x.1,!x.2) j i a b = h x i j b a) :
    IsNaturalMap dim n h (WordNode.dualWord W ++ W) []
      (fun o i => if o = [] ∧ i.drop W.length = (i.take W.length).reverse then (1 : K) else 0) := by
  intro i j hi hj y' x vy vx
  cases vy
  set V := WordNode.dualWord W
  have hV : V ++ WordNode.dualWord V = WordNode.dualWord W ++ W := by rw [dualWord_dualWord]
  have lenV : V.length = W.length := by simp [V, WordNode.dualWord]
  have selfDual : WordNode.dualWord (WordNode.dualWord W ++ W) = WordNode.dualWord W ++ W := by
    simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
  have lx : x.length = (WordNode.dualWord W ++ W).length := (List.Forall₂.length_eq vx).symm
  have lx' : x.length = W.length + W.length := by rw [lx]; simp [WordNode.dualWord]
  -- the cup naturality at the reversed index, colours exchanged
  have cup := M.cup_natural V old (fun y hy => mate y (List.mem_append_left _ hy)) j i hj hi x.reverse (by
    rw [hV, ← selfDual]; exact valid_dualWord_reverse vx)
  rw [hV, lenV] at cup
  simp only [sumOver, wordBlock, true_and]
  -- the right side: reindex by reversal and use the mates of the self-dual word
  rw [← selfDual, sumOver_dualWord, selfDual]
  have term : ∀ x', Valid dim (WordNode.dualWord W ++ W) x' →
      (if x'.reverse.drop W.length = (x'.reverse.take W.length).reverse then (1 : K) else 0) *
        wordBlock n h (WordNode.dualWord W ++ W) j i x'.reverse x =
      wordBlock n h (WordNode.dualWord W ++ W) i j x.reverse x' *
        (if x'.drop W.length = (x'.take W.length).reverse then (1 : K) else 0) := by
    intro x' vx'
    have lx'' : x'.length = W.length + W.length := by
      rw [(List.Forall₂.length_eq vx').symm]; simp [WordNode.dualWord]
    simp only [cupPredicate_reverse W.length x' lx'']
    have db := wordBlock_dualWord n h (WordNode.dualWord W ++ W) mate j i x' x.reverse hj hi
      (by rw [(List.Forall₂.length_eq vx').symm]) (by rw [List.length_reverse, lx])
    rw [selfDual, List.reverse_reverse] at db
    rw [db, mul_comm]
  rw [sumOver_congr dim _ term, cup]
  have lr : x.reverse.length = W.length + W.length := by simp [lx']
  simp only [cupPredicate_reverse W.length x lx']
  by_cases e : j = i
  · subst e; simp
  · simp [e, Ne.symm e]

end MagicBlocks

end SymPlGH.Record.Direct
