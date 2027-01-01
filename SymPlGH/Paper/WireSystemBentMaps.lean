module

public import SymPlGH.Even.Direct.BentMaps
public import SymPlGH.Even.Direct.Compile.CompileRotate
public import SymPlGH.Even.Direct.HostPassage
public import SymPlGH.Even.Direct.Degree.DegreeTwo
public import SymPlGH.Even.Direct.ExprNaturality

/-!
# Bending an input of a natural map to an output

For a magic array of passage blocks whose dual letters carry the mates, a map `f : U V → Y` that commutes with the
passages stays natural when the input string `V` is bent around to the end of the output, as its dual
(`isNaturalMap_bendLast`: a map `U → Y V^∨`), and when the input string `U` is bent around to the front of the output
(`isNaturalMap_bendFirst`: a map `V → U^∨ Y`). These are the emitted vectors of a base-vector form: the vacuum of one
side is removed and its leg is closed by the cup of its wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {letters : List ℕ} {n : ℕ} {h : Blocks K}

/-- The four-fold sum of a product, reordered: the sum over `k` and `x` moved inside the sums over `a`, `b`, `m`. -/
theorem sum_reorder_bend (U V V' : Word) (F : Fin n → List ℕ → List ℕ → List ℕ → Fin n → K) :
    ∑ k : Fin n, sumOver dim V' (fun x => sumOver dim U (fun a => sumOver dim V (fun b =>
        ∑ m : Fin n, F k x a b m))) =
      sumOver dim U (fun a => sumOver dim V (fun b => ∑ m : Fin n, ∑ k : Fin n,
        sumOver dim V' (fun x => F k x a b m))) := by
  calc _ = ∑ k : Fin n, sumOver dim U (fun a => sumOver dim V (fun b => sumOver dim V' (fun x =>
          ∑ m : Fin n, F k x a b m))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sumOver_comm dim V' U]
        refine sumOver_congr dim U fun a _ => ?_
        rw [sumOver_comm dim V' V]
    _ = ∑ k : Fin n, sumOver dim U (fun a => sumOver dim V (fun b => ∑ m : Fin n,
          sumOver dim V' (fun x => F k x a b m))) := by
        refine Finset.sum_congr rfl fun k _ => sumOver_congr dim U fun a _ => sumOver_congr dim V fun b _ => ?_
        rw [sumOver_finset_sum dim]
    _ = sumOver dim U (fun a => sumOver dim V (fun b => ∑ k : Fin n, ∑ m : Fin n,
          sumOver dim V' (fun x => F k x a b m))) := by
        rw [← sumOver_finset_sum dim]
        refine sumOver_congr dim U fun a _ => ?_
        rw [← sumOver_finset_sum dim]
    _ = _ := by
        refine sumOver_congr dim U fun a _ => sumOver_congr dim V fun b _ => ?_
        rw [Finset.sum_comm]

/-- **An input string bent to the end of the output** (an emitted vector of a base-vector form): if `f : U V → Y`
is natural for a magic array of passage blocks with the mates on the dual letters, then the map `U → Y V^∨` reading
`f(y; u v)` at the output `y v^r` is natural. -/
theorem isNaturalMap_bendLast (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (U V Y : Word) (hV : MagicBlocks.OnWord letters V) (f : List ℕ → List ℕ → K)
    (nat : IsNaturalMap dim n h (U ++ V) Y f) :
    IsNaturalMap dim n h U (Y ++ WordNode.dualWord V)
      (fun l u => f (l.take Y.length) (u ++ (l.drop Y.length).reverse)) := by
  intro i j hi hj l' u vl' vu
  obtain ⟨y', w', rfl, vy', vw'⟩ := valid_append_iff.mp vl'
  have vv' : Valid dim V w'.reverse := valid_reverse_of_dualWord vw'
  have ly' := valid_length vy'
  have lu := valid_length vu
  have mateV : ∀ x ∈ V, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a := fun x hx => mate x (hV x hx)
  have eR : sumOver dim U (fun x' => f ((y' ++ w').take Y.length) (x' ++ ((y' ++ w').drop Y.length).reverse) *
      wordBlock n h U j i x' u) = sumOver dim U (fun a => f y' (a ++ w'.reverse) * wordBlock n h U j i a u) := by
    rw [List.take_left' ly', List.drop_left' ly']
  rw [eR]
  -- the passage of `Y V^∨` as the passage of `Y` followed by the mate of that of `V`
  have step1 : sumOver dim (Y ++ WordNode.dualWord V) (fun l => wordBlock n h (Y ++ WordNode.dualWord V) j i
      (y' ++ w') l * f (l.take Y.length) (u ++ (l.drop Y.length).reverse)) =
      ∑ k : Fin n, sumOver dim V (fun x => wordBlock n h V k.val j x w'.reverse *
        sumOver dim Y (fun y => wordBlock n h Y k.val i y' y * f y (u ++ x))) := by
    rw [sumOver_append_words]
    calc _ = sumOver dim Y (fun y => sumOver dim V (fun x => ∑ k : Fin n,
          wordBlock n h V k.val j x w'.reverse * (wordBlock n h Y k.val i y' y * f y (u ++ x)))) := by
          refine sumOver_congr dim Y fun y vy => ?_
          rw [sumOver_dualWord]
          refine sumOver_congr dim V fun x vx => ?_
          have ly := valid_length vy
          have lx := valid_length vx
          rw [wordBlock_append n h _ j w' x.reverse Y i y' y hi ly' ly, List.take_left' ly, List.drop_left' ly,
            List.reverse_reverse, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          have e := wordBlock_dualWord n h V mateV j k.val w'.reverse x hj k.isLt
            (valid_length vv') lx
          rw [List.reverse_reverse] at e
          rw [e]
          ring
      _ = sumOver dim V (fun x => ∑ k : Fin n, sumOver dim Y (fun y =>
          wordBlock n h V k.val j x w'.reverse * (wordBlock n h Y k.val i y' y * f y (u ++ x)))) := by
          rw [sumOver_comm dim Y V]
          refine sumOver_congr dim V fun x _ => ?_
          rw [sumOver_finset_sum dim]
      _ = _ := by
          rw [← sumOver_finset_sum dim]
          refine sumOver_congr dim V fun x _ => Finset.sum_congr rfl fun k _ => ?_
          rw [sumOver_mul_left dim]
  rw [step1]
  -- naturality of `f`, then the passage of `U V` as that of `U` followed by that of `V`
  have step2 : ∀ k : Fin n, ∀ x, Valid dim V x →
      sumOver dim Y (fun y => wordBlock n h Y k.val i y' y * f y (u ++ x)) =
        sumOver dim U (fun a => sumOver dim V (fun b => ∑ m : Fin n,
          f y' (a ++ b) * (wordBlock n h U m.val i a u * wordBlock n h V k.val m.val b x))) := by
    intro k x vx
    rw [nat i k.val hi k.isLt y' (u ++ x) vy' (List.rel_append vu vx), sumOver_append_words]
    refine sumOver_congr dim U fun a va => sumOver_congr dim V fun b _ => ?_
    rw [wordBlock_append n h V k.val b x U i a u hi (valid_length va) lu, Finset.mul_sum]
  have step3 : ∑ k : Fin n, sumOver dim V (fun x => wordBlock n h V k.val j x w'.reverse *
        sumOver dim Y (fun y => wordBlock n h Y k.val i y' y * f y (u ++ x))) =
      ∑ k : Fin n, sumOver dim V (fun x => sumOver dim U (fun a => sumOver dim V (fun b => ∑ m : Fin n,
        f y' (a ++ b) * wordBlock n h U m.val i a u *
          (wordBlock n h V k.val m.val b x * wordBlock n h V k.val j x w'.reverse)))) := by
    refine Finset.sum_congr rfl fun k _ => sumOver_congr dim V fun x vx => ?_
    rw [step2 k x vx, ← sumOver_mul_left dim]
    refine sumOver_congr dim U fun a _ => ?_
    rw [← sumOver_mul_left dim]
    refine sumOver_congr dim V fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [step3, sum_reorder_bend]
  -- the rows of the passage of `V` are orthogonal and resolve the identity
  refine sumOver_congr dim U fun a va => ?_
  have inner : ∀ b, Valid dim V b → ∀ m : Fin n, ∑ k : Fin n, sumOver dim V (fun x =>
      f y' (a ++ b) * wordBlock n h U m.val i a u *
        (wordBlock n h V k.val m.val b x * wordBlock n h V k.val j x w'.reverse)) =
      if m.val = j then f y' (a ++ b) * wordBlock n h U m.val i a u * (if b = w'.reverse then 1 else 0)
      else 0 := by
    intro b vb m
    have ek : ∀ k : Fin n, sumOver dim V (fun x => f y' (a ++ b) * wordBlock n h U m.val i a u *
        (wordBlock n h V k.val m.val b x * wordBlock n h V k.val j x w'.reverse)) =
        f y' (a ++ b) * wordBlock n h U m.val i a u *
          (if m.val = j then wordBlock n h V k.val m.val b w'.reverse else 0) := by
      intro k
      rw [sumOver_mul_left dim, M.wordBlock_rowOrthogonal V hV k.val m.val j m.isLt hj b w'.reverse vb vv']
    simp only [ek]
    by_cases e : m.val = j
    · simp only [e, ite_true]
      rw [← Finset.mul_sum]
      congr 1
      have hc := M.wordBlock_column V hV j hj b w'.reverse vb vv'
      exact hc
    · simp [e]
  rw [sumOver_congr dim V fun b vb => by
    rw [Finset.sum_congr rfl fun m _ => inner b vb m]]
  have single : ∀ b, (∑ m : Fin n, if m.val = j then f y' (a ++ b) * wordBlock n h U m.val i a u *
      (if b = w'.reverse then (1 : K) else 0) else 0) =
      f y' (a ++ b) * wordBlock n h U j i a u * (if b = w'.reverse then 1 else 0) := by
    intro b
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun m _ hm => by
      have e : m.val ≠ j := fun e => hm (Fin.ext e)
      simp [e]) (by simp)]
    simp
  simp only [single]
  exact sumOver_delta_right dim V w'.reverse vv' (fun b => f y' (a ++ b) * wordBlock n h U j i a u)

/-- The four-fold sum of a product, reordered: the sums over `u` and `m` moved inside the sums over `a`, `b`, `p`. -/
theorem sum_reorder_bendFirst (U V U' : Word) (F : List ℕ → Fin n → List ℕ → List ℕ → Fin n → K) :
    sumOver dim U' (fun u => ∑ m : Fin n, sumOver dim U (fun a => sumOver dim V (fun b =>
        ∑ p : Fin n, F u m a b p))) =
      sumOver dim U (fun a => sumOver dim V (fun b => ∑ p : Fin n, ∑ m : Fin n,
        sumOver dim U' (fun u => F u m a b p))) := by
  calc _ = sumOver dim U' (fun u => sumOver dim U (fun a => sumOver dim V (fun b => ∑ m : Fin n,
          ∑ p : Fin n, F u m a b p))) := by
        refine sumOver_congr dim U' fun u _ => ?_
        rw [← sumOver_finset_sum dim]
        refine sumOver_congr dim U fun a _ => ?_
        rw [← sumOver_finset_sum dim]
    _ = sumOver dim U (fun a => sumOver dim V (fun b => sumOver dim U' (fun u => ∑ m : Fin n,
          ∑ p : Fin n, F u m a b p))) := by
        rw [sumOver_comm dim U' U]
        refine sumOver_congr dim U fun a _ => ?_
        rw [sumOver_comm dim U' V]
    _ = _ := by
        refine sumOver_congr dim U fun a _ => sumOver_congr dim V fun b _ => ?_
        rw [sumOver_finset_sum dim, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← sumOver_finset_sum dim]

/-- **An input string bent to the front of the output** (an emitted vector of a base-vector form, with the sides
exchanged): if `f : U V → Y` is natural for a magic array of passage blocks with the mates on the dual letters, then
the map `V → U^∨ Y` reading `f(y; u v)` at the output `u^r y` is natural. -/
theorem isNaturalMap_bendFirst (M : MagicBlocks dim letters n h)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a)
    (U V Y : Word) (hU : MagicBlocks.OnWord letters U) (f : List ℕ → List ℕ → K)
    (nat : IsNaturalMap dim n h (U ++ V) Y f) :
    IsNaturalMap dim n h V (WordNode.dualWord U ++ Y)
      (fun l v => f (l.drop U.length) ((l.take U.length).reverse ++ v)) := by
  intro i j hi hj l' v vl' vv
  obtain ⟨w', y', rfl, vw', vy'⟩ := valid_append_iff.mp vl'
  have vu' : Valid dim U w'.reverse := valid_reverse_of_dualWord vw'
  have lw' : w'.length = U.length := by rw [← List.length_reverse]; exact valid_length vu'
  have lv := valid_length vv
  have mateU : ∀ x ∈ U, ∀ j i a b, h (x.1, !x.2) j i a b = h x i j b a := fun x hx => mate x (hU x hx)
  have eR : sumOver dim V (fun x' => f ((w' ++ y').drop U.length) (((w' ++ y').take U.length).reverse ++ x') *
      wordBlock n h V j i x' v) = sumOver dim V (fun b => f y' (w'.reverse ++ b) * wordBlock n h V j i b v) := by
    rw [List.take_left' lw', List.drop_left' lw']
  rw [eR]
  have step1 : sumOver dim (WordNode.dualWord U ++ Y) (fun l => wordBlock n h (WordNode.dualWord U ++ Y) j i
      (w' ++ y') l * f (l.drop U.length) ((l.take U.length).reverse ++ v)) =
      sumOver dim U (fun u => ∑ m : Fin n, wordBlock n h U i m.val u w'.reverse *
        sumOver dim Y (fun y => wordBlock n h Y j m.val y' y * f y (u ++ v))) := by
    rw [sumOver_append_words, sumOver_dualWord]
    refine sumOver_congr dim U fun u vu => ?_
    have lu := valid_length vu
    have lur : u.reverse.length = (WordNode.dualWord U).length := by
      simp [WordNode.dualWord, lu]
    have lw'' : w'.length = (WordNode.dualWord U).length := by rw [lw']; simp [WordNode.dualWord]
    calc _ = sumOver dim Y (fun y => ∑ m : Fin n, wordBlock n h U i m.val u w'.reverse *
          (wordBlock n h Y j m.val y' y * f y (u ++ v))) := by
          refine sumOver_congr dim Y fun y vy => ?_
          rw [wordBlock_append n h Y j y' y (WordNode.dualWord U) i w' u.reverse hi lw'' lur,
            List.take_left' (by rw [lur]; simp [WordNode.dualWord]),
            List.drop_left' (by rw [lur]; simp [WordNode.dualWord]), List.reverse_reverse, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          have e := wordBlock_dualWord n h U mateU m.val i w'.reverse u m.isLt hi (valid_length vu') lu
          rw [List.reverse_reverse] at e
          rw [e]
          ring
      _ = _ := by
          rw [sumOver_finset_sum dim]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sumOver_mul_left dim]
  rw [step1]
  have step2 : sumOver dim U (fun u => ∑ m : Fin n, wordBlock n h U i m.val u w'.reverse *
        sumOver dim Y (fun y => wordBlock n h Y j m.val y' y * f y (u ++ v))) =
      sumOver dim U (fun u => ∑ m : Fin n, sumOver dim U (fun a => sumOver dim V (fun b => ∑ p : Fin n,
        f y' (a ++ b) * wordBlock n h V j p.val b v *
          (wordBlock n h U p.val m.val a u * wordBlock n h U i m.val u w'.reverse)))) := by
    refine sumOver_congr dim U fun u vu => Finset.sum_congr rfl fun m _ => ?_
    rw [nat m.val j m.isLt hj y' (u ++ v) vy' (List.rel_append vu vv), sumOver_append_words,
      ← sumOver_mul_left dim]
    refine sumOver_congr dim U fun a va => ?_
    rw [← sumOver_mul_left dim]
    refine sumOver_congr dim V fun b _ => ?_
    rw [wordBlock_append n h V j b v U m.val a u m.isLt (valid_length va) (valid_length vu), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [step2, sum_reorder_bendFirst]
  have inner : ∀ a, Valid dim U a → ∀ b (p : Fin n), ∑ m : Fin n, sumOver dim U (fun u =>
      f y' (a ++ b) * wordBlock n h V j p.val b v *
        (wordBlock n h U p.val m.val a u * wordBlock n h U i m.val u w'.reverse)) =
      if p.val = i then f y' (a ++ b) * wordBlock n h V j p.val b v * (if a = w'.reverse then 1 else 0)
      else 0 := by
    intro a va b p
    have em : ∀ m : Fin n, sumOver dim U (fun u => f y' (a ++ b) * wordBlock n h V j p.val b v *
        (wordBlock n h U p.val m.val a u * wordBlock n h U i m.val u w'.reverse)) =
        f y' (a ++ b) * wordBlock n h V j p.val b v *
          (if p.val = i then wordBlock n h U p.val m.val a w'.reverse else 0) := by
      intro m
      rw [sumOver_mul_left dim, M.wordBlock_orthogonal U hU m.val p.val i m.isLt a w'.reverse va vu']
    simp only [em]
    by_cases e : p.val = i
    · simp only [e, ite_true]
      rw [← Finset.mul_sum]
      congr 1
      exact wordBlock_rowSum M U hU i hi a w'.reverse va vu'
    · simp [e]
  have single : ∀ a, Valid dim U a → ∀ b, (∑ p : Fin n, ∑ m : Fin n, sumOver dim U (fun u =>
      f y' (a ++ b) * wordBlock n h V j p.val b v *
        (wordBlock n h U p.val m.val a u * wordBlock n h U i m.val u w'.reverse))) =
      (if a = w'.reverse then 1 else 0) * (f y' (a ++ b) * wordBlock n h V j i b v) := by
    intro a va b
    simp only [inner a va b]
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun p _ hp => by
      have e : p.val ≠ i := fun e => hp (Fin.ext e)
      simp [e]) (by simp)]
    simp only [ite_true]
    ring
  rw [sumOver_congr dim U fun a va => sumOver_congr dim V fun b _ => single a va b]
  rw [sumOver_congr dim U fun a _ => (sumOver_mul_left dim V _ _).trans (mul_comm _ _)]
  exact sumOver_delta_right dim U w'.reverse vu'
    (fun a => sumOver dim V (fun b => f y' (a ++ b) * wordBlock n h V j i b v))

end SymPlGH.Paper.WireSystemRoute
