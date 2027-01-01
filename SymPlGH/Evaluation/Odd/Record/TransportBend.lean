module

public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenPortNest
public import SymPlGH.Even.Direct.StripBend

/-!
# The unbending of the bent transport

Lemma 14.37 (a transport with its current arguments read at two bounded ends, Lemma 14.24, is of this form: the
inner disk is the identity of `M` read at its end position, `W^v` is bent out, and the incoming `N` leg is restricted
at its own position; bending or unbending multiplies by the nonzero scalar of the cup or cap of `U` on its line pair),
Lemmas 13.25 and 14.36.

The letters passed by a current are read relative to the current on their right (`lo M x`). Bending the transport of
the current `N` through `Y` puts the genuine dual word of `Y` on the left of the new current: its letters from the last
to the first, each the dual of the letter read at the current after it (`foldDual`). Unbending a map into
`Yᵛ N' Y` (`unbend`) puts the identity of `Y` beside it and closes the cap of `Y` against `Yᵛ` (`unbendCap`), nested
from the caps `capG M y` of the letters at their currents, the last letter of `Y` innermost (`foldCapR`).

* `foldWordR`, `foldDualR`: the letters of a word given from its right end and their duals, each at its current;
  `reverse_foldWordR`: read back, the word before the current (`foldWord`);
* `mapRep_unbendCap`: the cap of `Y` against `Yᵛ` is the identity pairing;
* `mapRep_unbend`, `value_unbend`: a map read at the reverse of the indices of `Yᵛ` unbends to the map it bends (the
  snake identity of the genuine cups and caps, on index lists), so a map with the bent values of the transport unbends
  to the value of the transport;
* `forced_unbendCap`, `forced_unbend`: forced when the caps of the letters are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-! ## The words read from the right end -/

section Words

variable {n : ℕ} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ)

/-- **The letters of a word given from its right end**, each read at the current on its right. -/
def foldWordR (W : Word) (N : ℕ) : List (Fin n) := PortNest.lettersAt tr (fun y M => lo M y) W N

/-- **The genuine duals of the letters of a word given from its right end**, each read at the current after its
letter. -/
def foldDualR (W : Word) (N : ℕ) : List (Fin n) := PortNest.lettersAt tr (fun y M => lo (tr y M) (dualLetter y)) W N

/-- **The genuine dual word of a word before a current** (Lemma 13.25): its letters from the last to the first, each
the dual of the letter read at the current after it. -/
def foldDual (Y : Word) (N : ℕ) : List (Fin n) := foldDualR lo tr Y.reverse N

/-- The folded word of `y :: W` starts with the lowered `y` and continues from the transported
current. -/
theorem foldWordR_cons (y : Letter) (W : Word) (N : ℕ) :
    foldWordR lo tr (y :: W) N = lo N y :: foldWordR lo tr W (tr y N) := rfl

/-- The folded dual of `y :: W` starts with the lowered dual letter and continues from the
transported current. -/
theorem foldDualR_cons (y : Letter) (W : Word) (N : ℕ) :
    foldDualR lo tr (y :: W) N = lo (tr y N) (dualLetter y) :: foldDualR lo tr W (tr y N) := rfl

/-- The folded word has the length of the word. -/
theorem length_foldWordR (W : Word) (N : ℕ) : (foldWordR lo tr W N).length = W.length :=
  PortNest.length_lettersAt tr _ W N

/-- The folded dual has the length of the word. -/
theorem length_foldDualR (W : Word) (N : ℕ) : (foldDualR lo tr W N).length = W.length :=
  PortNest.length_lettersAt tr _ W N

/-- The folded dual of a word has its length. -/
theorem length_foldDual (Y : Word) (N : ℕ) : (foldDual lo tr Y N).length = Y.length := by
  rw [foldDual, length_foldDualR, List.length_reverse]

/-- **The word before a current, through its last letter**: the last letter read at the current, the rest at the current
transported through it. -/
theorem foldWord_snoc (Y : Word) (y : Letter) (N : ℕ) :
    foldWord lo tr (Y ++ [y]) N = foldWord lo tr Y (tr y N) ++ [lo N y] := by
  rw [foldWord_append]
  rfl

/-- **The letters given from the right end, read back, are the word before the current.** -/
theorem reverse_foldWordR : ∀ (W : Word) (N : ℕ), (foldWordR lo tr W N).reverse = foldWord lo tr W.reverse N
  | [], _ => rfl
  | y :: W, N => by
      rw [foldWordR_cons, List.reverse_cons, reverse_foldWordR W (tr y N), List.reverse_cons, foldWord_snoc]

/-- **The word before a current, read from its right end.** -/
theorem reverse_foldWord (Y : Word) (N : ℕ) : (foldWord lo tr Y N).reverse = foldWordR lo tr Y.reverse N := by
  rw [← List.reverse_reverse (foldWordR lo tr Y.reverse N), reverse_foldWordR, List.reverse_reverse]

/-- **The dimensions of the dual word are those of the word, in the reverse order**, when the dual of a letter at its
current has the dimension of the letter. -/
theorem map_foldDual {β : Type} (g : Fin n → β)
    (hg : ∀ (y : Letter) (M : ℕ), g (lo (tr y M) (dualLetter y)) = g (lo M y))
    (Y : Word) (N : ℕ) : (foldDual lo tr Y N).map g = ((foldWord lo tr Y N).map g).reverse := by
  have e : foldWord lo tr Y N = (foldWordR lo tr Y.reverse N).reverse := by
    rw [reverse_foldWordR, List.reverse_reverse]
  rw [e, ← List.map_reverse, List.reverse_reverse, foldDual, foldDualR, foldWordR, PortNest.lettersAt_map,
    PortNest.lettersAt_map]
  simp only [hg]

/-- At a letter map ignoring the current the duals given from the right end are the duals of the letters. -/
theorem foldDualR_const (lo₀ : Letter → Fin n) :
    ∀ (W : Word) (M : ℕ), foldDualR (fun _ => lo₀) tr W M = W.map fun y => lo₀ (dualLetter y)
  | [], _ => rfl
  | y :: W, M => by rw [foldDualR_cons, foldDualR_const lo₀ W (tr y M), List.map_cons]

/-- At a letter map ignoring the current the letters given from the right end are the letters. -/
theorem foldWordR_const (lo₀ : Letter → Fin n) :
    ∀ (W : Word) (M : ℕ), foldWordR (fun _ => lo₀) tr W M = W.map lo₀
  | [], _ => rfl
  | y :: W, M => by rw [foldWordR_cons, foldWordR_const lo₀ W (tr y M), List.map_cons]

/-- **At a letter map ignoring the current** the dual word is the genuine dual word. -/
theorem foldDual_const (lo₀ : Letter → Fin n) (Y : Word) (N : ℕ) :
    foldDual (fun _ => lo₀) tr Y N = (WordNode.dualWord Y).map lo₀ := by
  rw [foldDual, foldDualR_const]
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

end Words

/-! ## The cap of a word against its dual word -/

section Caps

variable {n : ℕ} {S : CouponSignature n} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ)
  (capG : ∀ (N : ℕ) (y : Letter), OExpr S [lo N y, lo (tr y N) (dualLetter y)] [])

/-- The folded cap of `y :: W` is the reversed folded word followed by the folded dual. -/
theorem foldCapR_eq (y : Letter) (W : Word) (N : ℕ) :
    ((foldWordR lo tr W (tr y N)).reverse ++ [lo N y, lo (tr y N) (dualLetter y)]) ++ foldDualR lo tr W (tr y N) =
      (foldWordR lo tr (y :: W) N).reverse ++ foldDualR lo tr (y :: W) N := by
  simp [foldWordR_cons, foldDualR_cons]

/-- The folded cap of `W` is the reversed folded word followed by the folded dual. -/
theorem foldCapR_mid (W : Word) (N : ℕ) :
    (foldWordR lo tr W N).reverse ++ foldDualR lo tr W N =
      ((foldWordR lo tr W N).reverse ++ []) ++ foldDualR lo tr W N := by
  simp

/-- **The cap of a word against its dual word, the word given from its right end** (Section 14): nested from the caps
of its letters at their currents, the last letter of the word innermost. -/
def foldCapR : (W : Word) → (N : ℕ) → OExpr S ((foldWordR lo tr W N).reverse ++ foldDualR lo tr W N) []
  | [], _ => SymPlGH.Evaluation.Odd.Record.Expr.id []
  | y :: W, N => castSource (foldCapR_eq lo tr y W N)
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor
            (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWordR lo tr W (tr y N)).reverse) (capG N y))
          (SymPlGH.Evaluation.Odd.Record.Expr.id (foldDualR lo tr W (tr y N))))
        (castSource (foldCapR_mid lo tr W (tr y N)) (foldCapR W (tr y N))))

/-- Unbending a cap on `Y` gives the folded word followed by the folded dual. -/
theorem unbendCap_words (Y : Word) (N : ℕ) :
    (foldWordR lo tr Y.reverse N).reverse ++ foldDualR lo tr Y.reverse N =
      foldWord lo tr Y N ++ foldDual lo tr Y N := by
  rw [reverse_foldWordR, List.reverse_reverse]
  rfl

/-- **The cap of `Y` against its dual word**: from `Y Yᵛ` to the empty word. -/
def unbendCap (Y : Word) (N : ℕ) : OExpr S (foldWord lo tr Y N ++ foldDual lo tr Y N) [] :=
  castSource (unbendCap_words lo tr Y N) (foldCapR lo tr capG Y.reverse N)

variable (cl : ℕ → Fin n)

/-- **Unbending a map into `Yᵛ N' Y`** (Section 14): the identity of `Y` beside the map, then the cap of `Y` against
`Yᵛ` beside the identity of `N' Y`. -/
def unbend (Y : Word) (N : ℕ)
    (T : SymPlGH.Evaluation.Odd.Record.Expr S [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))) :
    SymPlGH.Evaluation.Odd.Record.Expr S (foldWord lo tr Y N ++ [cl N]) (cl (trW tr Y N) :: foldWord lo tr Y N) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (foldWord lo tr Y N)) T)
    (castSource (List.append_assoc _ _ _)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (unbendCap lo tr capG Y N)
        (SymPlGH.Evaluation.Odd.Record.Expr.id (cl (trW tr Y N) :: foldWord lo tr Y N))))

end Caps

/-! ## Values -/

section Values

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- The indices of a word are below the dimensions of its letters. -/
theorem forall₂_idxList : ∀ (v : List (Fin n)) (y : WordIdx dim v),
    List.Forall₂ (fun x a => x < dim a) (idxList dim v y) v
  | [], _ => List.Forall₂.nil
  | _ :: v, y => List.Forall₂.cons y.1.isLt (forall₂_idxList v y.2)

/-- A list of numbers below the dimensions of the letters of a word is an index of the word. -/
theorem exists_idxList_of_forall₂ : ∀ (v : List (Fin n)) (l : List ℕ),
    List.Forall₂ (fun x a => x < dim a) l v → ∃ y : WordIdx dim v, idxList dim v y = l
  | [], [], _ => ⟨(), rfl⟩
  | _ :: v, x :: l, h => by
      obtain ⟨hx, hl⟩ := List.forall₂_cons.mp h
      obtain ⟨y, hy⟩ := exists_idxList_of_forall₂ v l hl
      exact ⟨(⟨x, hx⟩, y), by simp [idxList, hy]⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

/-- **The pairing of a word with its mirror**: summed against the cup condition, the indices of the mirror are the
reverse of those of the word, when the dimensions of the mirror are those of the word in the reverse order. -/
theorem lsum_mirror (u v : List (Fin n)) (hdim : v.map dim = (u.map dim).reverse) (F : List ℕ → K) :
    lsum dim (u ++ v) (fun m => F m * cupRep u.length m []) = lsum dim u (fun a => F (a ++ a.reverse)) := by
  rw [lsum_append]
  unfold lsum
  refine Finset.sum_congr rfl fun y _ => ?_
  beta_reduce
  have la : (idxList dim u y).length = u.length := length_idxList dim u y
  have hcup : ∀ b : List ℕ, (cupRep u.length (idxList dim u y ++ b) [] : K) =
      if b = (idxList dim u y).reverse then 1 else 0 := by
    intro b
    unfold cupRep
    rw [← la, List.drop_left, List.take_left]
    simp
  have hrev : List.Forall₂ (fun x a => x < dim a) (idxList dim u y).reverse v := by
    have h1 := List.forall₂_reverse_iff.mpr (forall₂_idxList u y)
    have h2 : List.Forall₂ (fun x d => x < d) (idxList dim u y).reverse (u.reverse.map dim) :=
      List.forall₂_map_right_iff.mpr h1
    rw [List.map_reverse, ← hdim] at h2
    exact List.forall₂_map_right_iff.mp h2
  obtain ⟨y0, hy0⟩ := exists_idxList_of_forall₂ v _ hrev
  rw [Finset.sum_eq_single y0]
  · rw [hcup, hy0]
    simp
  · intro b _ hb
    have hne : idxList dim v b ≠ (idxList dim u y).reverse :=
      fun e => hb (idxList_injective dim v (e.trans hy0.symm))
    rw [hcup]
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The cap representation with no outputs is the cup representation with no inputs. -/
theorem capRep_nil_eq (len : ℕ) (c : List ℕ) : (capRep len [] c : K) = cupRep len c [] := by
  simp [capRep, cupRep]

/-- A sum over the indices of a word whose summand vanishes off one index. -/
theorem lsum_eq_at (w : List (Fin n)) (y0 : WordIdx dim w) (H f : List ℕ → K)
    (h : ∀ y, H (idxList dim w y) = if idxList dim w y = idxList dim w y0 then f (idxList dim w y) else 0) :
    lsum dim w H = f (idxList dim w y0) := by
  rw [lsum_eq_single dim w y0 H (fun y hy => by
    rw [h y]
    simp only [show ¬ (idxList dim w y = idxList dim w y0) from fun e => hy (idxList_injective dim w e),
      ↓reduceIte])]
  rw [h y0]
  simp

/-- Sums over the indices of a word agree when their summands agree at the indices. -/
theorem lsum_congr_idx (w : List (Fin n)) {f f' : List ℕ → K}
    (h : ∀ y, f (idxList dim w y) = f' (idxList dim w y)) : lsum dim w f = lsum dim w f' :=
  Finset.sum_congr rfl fun y _ => h y

variable {lo : ℕ → Letter → Fin n} {tr : Letter → ℕ → ℕ}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr S [lo N y, lo (tr y N) (dualLetter y)] []}

/-- **The cap of a word against its dual word is the identity pairing.** -/
theorem mapRep_foldCapR (caps : ∀ N y, MapRep dim mat (capG N y) (capRep 1)) :
    ∀ (W : Word) (N : ℕ), MapRep dim mat (foldCapR lo tr capG W N) (capRep W.length)
  | [], _ => by
    intro y x
    obtain ⟨⟩ := y
    obtain ⟨⟩ := x
    simp only [foldCapR, SymPlGH.Evaluation.Odd.Record.Expr.value, capRep]
    simp [idxList]
    exact Matrix.one_apply_eq _
  | y :: W, N => by
    rw [foldCapR, mapRep_castSource]
    have inner := (mapRep_castSource (foldCapR_mid lo tr W (tr y N)) (foldCapR lo tr capG W (tr y N)) _).mpr
      (mapRep_foldCapR caps W (tr y N))
    have rep := mapRep_comp (mapRep_tensor (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat)
      (foldWordR lo tr W (tr y N)).reverse) (caps N y)) (mapRep_id (foldDualR lo tr W (tr y N)))) inner
    refine rep.congr fun o i => ?_
    obtain ⟨d, x', x, ww, hi⟩ := idxList_capSource i
    have ho : idxList dim ([] : List (Fin n)) o = [] := rfl
    have ld : (idxList dim _ d).length = W.length := by
      rw [length_idxList, List.length_reverse, length_foldWordR]
    have lw : (idxList dim _ ww).length = W.length := by rw [length_idxList, length_foldDualR]
    rw [ho, hi, List.length_cons, capRep_succ W.length x'.val x.val _ _ ld lw]
    let y0 : WordIdx dim (((foldWordR lo tr W (tr y N)).reverse ++ []) ++ foldDualR lo tr W (tr y N)) :=
      (appendEquiv dim ((foldWordR lo tr W (tr y N)).reverse ++ []) (foldDualR lo tr W (tr y N))).invFun
        ((appendEquiv dim (foldWordR lo tr W (tr y N)).reverse []).invFun (d, ()), ww)
    have hy0 : idxList dim _ y0 = idxList dim _ d ++ idxList dim _ ww := by
      simp only [y0, idxList_append]
      simp [idxList]
    rw [← hy0]
    have lL : (idxList dim _ d).length = (foldWordR lo tr W (tr y N)).reverse.length := length_idxList dim _ d
    set Lw := idxList dim _ d with hL
    set Rr := idxList dim _ ww with hR
    have t1 : List.take ((foldWordR lo tr W (tr y N)).reverse ++ [lo N y, lo (tr y N) (dualLetter y)]).length
        (Lw ++ [x'.val, x.val] ++ Rr) = Lw ++ [x'.val, x.val] := by
      rw [List.length_append, ← lL]
      exact List.take_left' (by simp)
    have t2 : List.drop ((foldWordR lo tr W (tr y N)).reverse ++ [lo N y, lo (tr y N) (dualLetter y)]).length
        (Lw ++ [x'.val, x.val] ++ Rr) = Rr := by
      rw [List.length_append, ← lL]; simp
    rw [t1, t2, hy0]
    refine (show _ = lsum dim ((foldWordR lo tr W (tr y N)).reverse ++ [] ++ foldDualR lo tr W (tr y N))
        (fun m => (if m = Lw ++ Rr then (1 : K) else 0) * (if x.val = x'.val then capRep W.length [] m else 0))
        from congrArg _ (funext fun m => ?_)).trans ?_
    · rw [← lL]
      by_cases hm : m = Lw ++ Rr
      · subst hm
        have lL2 : (foldWordR lo tr W (tr y N)).length = Lw.length := by rw [length_foldWordR, ld]
        simp [capRep, lL2, ← ld]
      · have : ¬ (List.take Lw.length m = Lw ∧ List.drop Lw.length m = Rr) := fun ⟨h1, h2⟩ =>
          hm (by rw [← h1, ← h2, List.take_append_drop])
        simp only [List.length_append, List.length_nil, Nat.add_zero, List.take_take,
          List.take_append_of_le_length (le_refl _), hm, ↓reduceIte, zero_mul]
        split_ifs <;> simp_all [capRep]
    · rw [← hy0, lsum_delta, hy0]

/-- **The cap of `Y` against its dual word is the identity pairing.** -/
theorem mapRep_unbendCap (caps : ∀ N y, MapRep dim mat (capG N y) (capRep 1)) (Y : Word) (N : ℕ) :
    MapRep dim mat (unbendCap lo tr capG Y N) (capRep Y.length) := by
  rw [unbendCap, mapRep_castSource]
  have h := mapRep_foldCapR (lo := lo) (tr := tr) (capG := capG) caps Y.reverse N
  rwa [List.length_reverse] at h

/-- **Unbending a map read at the reverse of the indices of the dual word** (Lemma 14.37, the snake identity): the
identity of `u` beside the map, then a cap of `u` against `v` that is the identity pairing, has the values of the map
before bending, when the dimensions of `v` are those of `u` in the reverse order. -/
theorem mapRep_unbendW (u v : List (Fin n)) (cN cN' : Fin n) (Cap : OExpr S (u ++ v) [])
    (hCap : MapRep dim mat Cap (capRep u.length)) (hdim : v.map dim = (u.map dim).reverse)
    (T : SymPlGH.Evaluation.Odd.Record.Expr S [cN] (v ++ (cN' :: u))) {GF : List ℕ → List ℕ → K}
    (hT : MapRep dim mat T (fun o i => GF (o.drop u.length) ((o.take u.length).reverse ++ i))) :
    MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id u) T)
      (castSource (List.append_assoc _ _ _)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cap (SymPlGH.Evaluation.Odd.Record.Expr.id (cN' :: u))))) GF := by
  have lv : v.length = u.length := by
    have := congrArg List.length hdim
    simpa using this
  have hU := mapRep_comp (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) u) hT)
    ((mapRep_castSource (List.append_assoc _ _ _) _ _).mpr
      (mapRep_tensor hCap (mapRep_id (S := S) (dim := dim) (mat := mat) (cN' :: u))))
  refine hU.congr fun y x => ?_
  have hyy : idxList dim ([] ++ (cN' :: u)) y = idxList dim (cN' :: u) y := rfl
  rw [hyy]
  have luv : (u ++ v).length = u.length + u.length := by rw [List.length_append, lv]
  simp only [List.length_nil, List.take_zero, List.drop_zero, luv]
  -- the input indices `a ++ k`
  have hx := idxList_append dim u [cN] x
  have la : (idxList dim u (appendEquiv dim u [cN] x).1).length = u.length := length_idxList dim u _
  have hxt : (idxList dim (u ++ [cN]) x).take u.length = idxList dim u (appendEquiv dim u [cN] x).1 := by
    rw [hx, List.take_left' la]
  -- the middle word, reassociated
  rw [lsum_congr_word dim (List.append_assoc u v (cN' :: u)).symm, lsum_append]
  -- the sum over `N' Y`: the identity of the output
  refine (lsum_congr_idx (dim := dim) _ (f' := fun c =>
      ((if c.take u.length = (idxList dim (u ++ [cN]) x).take u.length then (1 : K) else 0) *
        GF (idxList dim (cN' :: u) y) ((c.drop u.length).reverse ++ (idxList dim (u ++ [cN]) x).drop u.length)) *
      cupRep u.length c []) fun c => ?_).trans ?_
  · have lc : (idxList dim (u ++ v) c).length = u.length + u.length := by rw [length_idxList, luv]
    have ld : ((idxList dim (u ++ v) c).drop u.length).length = u.length := by
      rw [List.length_drop, lc]; omega
    refine lsum_eq_at (cN' :: u) y _ (fun b =>
      ((if (idxList dim _ c).take u.length = (idxList dim (u ++ [cN]) x).take u.length then (1 : K) else 0) *
        GF b (((idxList dim _ c).drop u.length).reverse ++ (idxList dim (u ++ [cN]) x).drop u.length)) *
      cupRep u.length (idxList dim _ c) []) fun b => ?_
    have lb : (idxList dim (cN' :: u) b).length = u.length + 1 := by
      rw [length_idxList]; simp
    rw [List.take_left' lc, List.drop_left' lc, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.drop_left' ld, List.take_left' ld, capRep_nil_eq]
    by_cases hb : idxList dim (cN' :: u) b = idxList dim (cN' :: u) y
    · simp only [hb, ↓reduceIte]
      ring
    · simp only [hb, Ne.symm hb, ↓reduceIte, mul_zero, zero_mul]
  -- the sum over the cap: the indices of `v` are the reverse of those of `u`
  rw [lsum_mirror u v hdim, hxt]
  refine (lsum_eq_at u (appendEquiv dim u [cN] x).1 _
    (fun a => GF (idxList dim (cN' :: u) y) (a ++ (idxList dim (u ++ [cN]) x).drop u.length)) fun a => ?_).trans ?_
  · have la' : (idxList dim u a).length = u.length := length_idxList dim u a
    rw [List.take_left' la', List.drop_left' la', List.reverse_reverse]
    by_cases ha : idxList dim u a = idxList dim u (appendEquiv dim u [cN] x).1 <;> simp [ha]
  · rw [← hxt, List.take_append_drop]

variable {cl : ℕ → Fin n}

/-- **Unbending a map read at the reverse of the indices of `Yᵛ` gives the map it bends** (Section 14). -/
theorem mapRep_unbend (caps : ∀ N y, MapRep dim mat (capG N y) (capRep 1))
    (hdual : ∀ (y : Letter) (M : ℕ), dim (lo (tr y M) (dualLetter y)) = dim (lo M y)) (Y : Word) (N : ℕ)
    (T : SymPlGH.Evaluation.Odd.Record.Expr S [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    {GF : List ℕ → List ℕ → K}
    (hT : MapRep dim mat T (fun o i => GF (o.drop Y.length) ((o.take Y.length).reverse ++ i))) :
    MapRep dim mat (unbend lo tr capG cl Y N T) GF := by
  have hl : (foldWord lo tr Y N).length = Y.length := length_foldWord lo tr Y N
  have hCap := mapRep_unbendCap (lo := lo) (tr := tr) (capG := capG) (dim := dim) (mat := mat) caps Y N
  rw [← hl] at hCap hT
  exact mapRep_unbendW (foldWord lo tr Y N) (foldDual lo tr Y N) (cl N) (cl (trW tr Y N)) _ hCap
    (map_foldDual lo tr dim hdual Y N) T hT

variable {tp : Letter → ℕ → Fin S.coupons} {tin : ∀ x M, S.input (tp x M) = [lo M x, cl M]}
  {tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo M x]}

/-- **Every map with the bent values of the transport unbends to the value of the transport** (Section 14). -/
theorem value_unbend (caps : ∀ N y, MapRep dim mat (capG N y) (capRep 1))
    (hdual : ∀ (y : Letter) (M : ℕ), dim (lo (tr y M) (dualLetter y)) = dim (lo M y)) (Y : Word) (N : ℕ)
    (T : SymPlGH.Evaluation.Odd.Record.Expr S [cl N] (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N)))
    {GF : List ℕ → List ℕ → K} (hF : MapRep dim mat (transportFoldS lo cl tr tp tin tout Y N) GF)
    (hT : MapRep dim mat T (fun o i => GF (o.drop Y.length) ((o.take Y.length).reverse ++ i))) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (unbend lo tr capG cl Y N T) =
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (transportFoldS lo cl tr tp tin tout Y N) := by
  have hU := mapRep_unbend caps hdual Y N T hT
  funext y x
  rw [hU y x, hF y x]

end Values

/-! ## Forced -/

section Forced

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {lo : ℕ → Letter → Fin R.letters} {cl : ℕ → Fin R.letters} {tr : Letter → ℕ → ℕ}
  {capG : ∀ (N : ℕ) (y : Letter), OExpr R.signature [lo N y, lo (tr y N) (dualLetter y)] []}

/-- The folded caps are forced when the letter caps are. -/
theorem forced_foldCapR (hFcap : ∀ N y, Forced R laws (capG N y)) :
    ∀ (W : Word) (N : ℕ), Forced R laws (foldCapR lo tr capG W N)
  | [], _ => trivial
  | y :: W, N => (forced_castSource _ _).mpr
      ⟨⟨⟨trivial, hFcap N y⟩, trivial⟩, (forced_castSource _ _).mpr (forced_foldCapR hFcap W (tr y N))⟩

/-- **The cap of `Y` against its dual word is forced** when the caps of the letters are. -/
theorem forced_unbendCap (hFcap : ∀ N y, Forced R laws (capG N y)) (Y : Word) (N : ℕ) :
    Forced R laws (unbendCap lo tr capG Y N) :=
  (forced_castSource _ _).mpr (forced_foldCapR hFcap Y.reverse N)

/-- **The unbending of a forced map is forced** when the caps of the letters are. -/
theorem forced_unbend (hFcap : ∀ N y, Forced R laws (capG N y)) (Y : Word) (N : ℕ)
    {T : SymPlGH.Evaluation.Odd.Record.Expr R.signature [cl N]
      (foldDual lo tr Y N ++ (cl (trW tr Y N) :: foldWord lo tr Y N))} (hT : Forced R laws T) :
    Forced R laws (unbend lo tr capG cl Y N T) :=
  ⟨⟨trivial, hT⟩, (forced_castSource _ _).mpr ⟨forced_unbendCap hFcap Y N, trivial⟩⟩

end Forced

end SymPlGH.Record.Direct
