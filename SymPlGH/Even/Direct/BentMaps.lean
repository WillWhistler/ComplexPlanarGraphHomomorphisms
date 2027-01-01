module

public import SymPlGH.Even.Direct.StringVectors
public import SymPlGH.Even.Direct.StemBundle
public import SymPlGH.Even.Direct.WordCaps
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.Network
public import SymPlGH.Even.Direct.Regions

/-!
# A natural map bent along its output is a natural state

See Theorem 14.1. A coupon is a state on its port word: the
inputs `U` in order, then the outputs `V` in reverse order, flagged, so a map `f : U → V` is the state
`s(u ++ v.reverse) = star (f v u)` on `U ++ dualWord V` (the convention of the strips). If the blocks of
the passage form a magic array on the letters and the blocks of a dual letter are the mates, a map natural
for the passage gives a natural state (`isNaturalState_bend`): the passage of the dual word is the mate
(`wordBlock_dualWord`), the blocks of one row are orthogonal and every column resolves the identity.

* `valid_take_of_append`, `valid_drop_of_append`, `star_sumOver`, `sumOver_delta_right`.
* `bendState`, `bendState_append`, `isNaturalState_bend`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

section Lists

/-- The prefix of a valid assignment of `U ++ V` is a valid assignment of `U`. -/
theorem valid_take_of_append {dim : ℕ → ℕ} {U V : Word} {y : List ℕ} (v : Valid dim (U ++ V) y) :
    Valid dim U (y.take U.length) := by
  unfold Valid at *
  simpa using List.forall₂_take U.length v

/-- The suffix of a valid assignment of `U ++ V` is a valid assignment of `V`. -/
theorem valid_drop_of_append {dim : ℕ → ℕ} {U V : Word} {y : List ℕ} (v : Valid dim (U ++ V) y) :
    Valid dim V (y.drop U.length) := by
  unfold Valid at *
  simpa using List.forall₂_drop U.length v

/-- Reversing a valid assignment of the dual word gives a valid assignment of `V`. -/
theorem valid_reverse_of_dualWord {dim : ℕ → ℕ} {V : Word} {w : List ℕ} (v : Valid dim (WordNode.dualWord V) w) :
    Valid dim V w.reverse := by
  have := valid_dualWord_reverse v
  rwa [dualWord_dualWord] at this

variable {K : Type} [CommRing K]

/-- Conjugation commutes with summing over the assignments of a word. -/
theorem star_sumOver [StarRing K] (dim : ℕ → ℕ) (W : Word) (g : List ℕ → K) :
    star (sumOver dim W g) = sumOver dim W (fun l => star (g l)) := by
  induction W generalizing g with
  | nil => rfl
  | cons a W ih =>
      simp only [sumOver, star_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

/-- Summing against a Kronecker delta picks out the value at `y'`. -/
theorem sumOver_delta_right (dim : ℕ → ℕ) (W : Word) (y' : List ℕ) (valid : Valid dim W y') (f : List ℕ → K) :
    sumOver dim W (fun m => f m * (if m = y' then 1 else 0)) = f y' := by
  rw [← MagicBlocks.sumOver_delta dim W y' valid f]
  refine sumOver_congr dim W fun m _ => ?_
  by_cases e : m = y'
  · subst e; simp
  · simp [e, Ne.symm e]

end Lists

section Bend

variable {K : Type} [Field K] [StarRing K]

/-- **The state of a map bent along its output** (Theorem 14.1): on `U ++ dualWord V`, the entry at
`u ++ v.reverse` is `star (f v u)`. -/
def bendState (U : Word) (f : List ℕ → List ℕ → K) (idx : List ℕ) : K :=
  star (f (idx.drop U.length).reverse (idx.take U.length))

/-- The bent state at a split assignment is the conjugate of the map on the reversed output and the
input. -/
theorem bendState_append (U : Word) (f : List ℕ → List ℕ → K) (u w : List ℕ) (hu : u.length = U.length) :
    bendState U f (u ++ w) = star (f w.reverse u) := by
  simp [bendState, ← hu]

variable {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- **A natural map bent along its output is a natural state** (Theorem 14.1): for a magic array of
blocks on the letters, with the mates on the dual letters, a map `f : U → V` natural for the passage gives
the natural state `bendState U f` on `U ++ dualWord V`. -/
theorem isNaturalState_bend (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (U V : Word) (hU : MagicBlocks.OnWord letters U) (hV : MagicBlocks.OnWord letters V)
    (f : List ℕ → List ℕ → K) (nat : IsNaturalMap dim n h U V f) :
    IsNaturalState dim n h (U ++ WordNode.dualWord V) (bendState U f) := by
  intro i j hi hj y' vy'
  obtain ⟨u', v', rfl, vu', vv'⟩ : ∃ u' v', y' = u' ++ v'.reverse ∧ Valid dim U u' ∧ Valid dim V v' :=
    ⟨y'.take U.length, (y'.drop U.length).reverse, by simp, valid_take_of_append vy',
      valid_reverse_of_dualWord (valid_drop_of_append vy')⟩
  have lu' := valid_length vu'
  have lv' := valid_length vv'
  have mateV : ∀ x ∈ V, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a := fun x hx => mate x (hV x hx)
  -- the sum as a sum over `U` and `V`
  have expand : sumOver dim (U ++ WordNode.dualWord V) (fun y => wordBlock n h (U ++ WordNode.dualWord V) j i (u' ++ v'.reverse) y *
        bendState U f y) =
      sumOver dim U (fun u => sumOver dim V (fun v =>
        (∑ k : Fin n, wordBlock n h U k.val i u' u * wordBlock n h V k.val j v v') * star (f v u))) := by
    rw [sumOver_append_words]
    refine sumOver_congr dim U fun u vu => ?_
    rw [sumOver_dualWord]
    refine sumOver_congr dim V fun v vv => ?_
    have lu := valid_length vu
    have lv := valid_length vv
    rw [wordBlock_append n h _ j _ _ U i _ _ hi lu' lu, bendState_append U f u _ lu, List.reverse_reverse]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [wordBlock_dualWord n h V mateV j k.val v' v hj k.isLt lv' lv]
  have atY : bendState U f (u' ++ v'.reverse) = star (f v' u') := by
    rw [bendState_append U f u' _ lu', List.reverse_reverse]
  rw [expand, atY]
  apply star_injective
  rw [star_sumOver]
  -- after conjugation
  have conj : ∀ u, Valid dim U u → star (sumOver dim V (fun v =>
        (∑ k : Fin n, wordBlock n h U k.val i u' u * wordBlock n h V k.val j v v') * star (f v u))) =
      ∑ k : Fin n, wordBlock n h U k.val i u u' *
        sumOver dim U (fun x => f v' x * wordBlock n h U k.val j x u) := by
    intro u vu
    rw [star_sumOver]
    calc
      _ = sumOver dim V (fun v => ∑ k : Fin n, wordBlock n h U k.val i u u' *
            (wordBlock n h V k.val j v' v * f v u)) := by
        refine sumOver_congr dim V fun v _ => ?_
        simp only [star_mul', star_sum, star_star, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [wordBlock_star M U hU, wordBlock_star M V hV]
        ring
      _ = ∑ k : Fin n, wordBlock n h U k.val i u u' *
            sumOver dim V (fun v => wordBlock n h V k.val j v' v * f v u) := by
        rw [sumOver_finset_sum]
        exact Finset.sum_congr rfl fun k _ => sumOver_mul_left dim V _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [nat j k.val hj k.isLt v' u vv' vu]
  rw [sumOver_congr dim U conj, sumOver_finset_sum]
  have inner : ∀ k : Fin n, sumOver dim U (fun u => wordBlock n h U k.val i u u' *
        sumOver dim U (fun x => f v' x * wordBlock n h U k.val j x u)) =
      sumOver dim U (fun x => f v' x * (if j = i then wordBlock n h U k.val j x u' else 0)) := by
    intro k
    calc
      _ = sumOver dim U (fun u => sumOver dim U (fun x => f v' x *
            (wordBlock n h U k.val j x u * wordBlock n h U k.val i u u'))) := by
        refine sumOver_congr dim U fun u _ => ?_
        rw [← sumOver_mul_left]
        exact sumOver_congr dim U fun x _ => by ring
      _ = sumOver dim U (fun x => f v' x *
            sumOver dim U (fun u => wordBlock n h U k.val j x u * wordBlock n h U k.val i u u')) := by
        rw [sumOver_comm]
        exact sumOver_congr dim U fun x _ => by rw [sumOver_mul_left]
      _ = _ := by
        refine sumOver_congr dim U fun x vx => ?_
        rw [M.wordBlock_rowOrthogonal U hU k.val j i hj hi x u' vx vu']
  simp only [inner]
  by_cases e : j = i
  · subst e
    simp only [ite_true]
    rw [← sumOver_finset_sum]
    calc
      _ = sumOver dim U (fun x => f v' x * (if x = u' then 1 else 0)) := by
        refine sumOver_congr dim U fun x vx => ?_
        rw [← Finset.mul_sum, M.wordBlock_column U hU j hj x u' vx vu']
      _ = _ := by rw [sumOver_delta_right dim U u' vu', star_star]
  · simp only [e, ite_false, mul_zero, star_zero]
    have z : sumOver dim U (fun _ => (0 : K)) = 0 := by
      simpa using sumOver_mul_left dim U (0 : K) (fun _ => 0)
    exact Finset.sum_eq_zero fun k _ => z

end Bend

end SymPlGH.Record.Direct
