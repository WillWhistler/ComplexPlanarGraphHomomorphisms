module

public import SymPlGH.Even.Direct.Compile.CompileCalculus
public import SymPlGH.Even.Direct.WordCaps

/-!
# The genuine cup and cap of a word over the datum

Lemmas 13.25 and 14.23 (caps of letters). The cup `1 → W Wᵛ` of a word is nested from the cups
of its letters, `cup_{a w} = (I_a ⊗ cup_w ⊗ I_{aᵛ}) cup_a`, and the cap `Wᵛ W → 1` from their caps,
`cap_{a w} = cap_w (I_{wᵛ} ⊗ cap_a ⊗ I_w)` (`wordCup`, `wordCap`). When the cup and the cap of every
letter are given by the identity pairing of the two indices, those of a word are given by the
functions of `Expr.eval` on `.cup` and `.cap` (Program.lean): the second half of the index list is
the reversed first half (`mapRep_wordCup`, `mapRep_wordCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- The dual letter. -/
abbrev dualLetter (a : Letter) : Letter := (a.1,!a.2)

/-- The dual word has the length of the word. -/
theorem length_dualWord (w : Word) : (WordNode.dualWord w).length = w.length := by
  simp [WordNode.dualWord]

/-- The function of `Expr.eval` on a genuine cup of a word of length `len`. -/
def cupRep {K : Type} [CommRing K] (len : ℕ) (o i : List ℕ) : K :=
  if i = [] ∧ o.drop len = (o.take len).reverse then 1 else 0

/-- The function of `Expr.eval` on a genuine cap of a word of length `len`. -/
def capRep {K : Type} [CommRing K] (len : ℕ) (o i : List ℕ) : K :=
  if o = [] ∧ i.drop len = (i.take len).reverse then 1 else 0

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCup : ∀ a : Letter, OExpr S [] [lo a,lo (dualLetter a)])
  (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a),lo a] [])

/-- The word cup of `a :: w` regroups as a letter, the word cup of `w`, and the dual letter. -/
theorem wordCup_eq (a : Letter) (w : Word) :
    ([lo a] ++ (w ++ WordNode.dualWord w).map lo) ++ [lo (dualLetter a)] =
      ((a :: w) ++ WordNode.dualWord (a :: w)).map lo := by
  simp [dualWord_cons]

/-- The word cap of `a :: w` regroups as the word cap of `w` with the dual letter and the letter in
the middle. -/
theorem wordCap_eq (a : Letter) (w : Word) :
    ((WordNode.dualWord w).map lo ++ [lo (dualLetter a),lo a]) ++ w.map lo =
      (WordNode.dualWord (a :: w) ++ (a :: w)).map lo := by
  simp [dualWord_cons]

/-- The middle of the word cap regroups with an empty middle part. -/
theorem wordCap_mid (w : Word) :
    (WordNode.dualWord w ++ w).map lo = ((WordNode.dualWord w).map lo ++ []) ++ w.map lo := by
  simp

/-- **The genuine cup of a word**, nested from the cups of its letters. -/
def wordCup : ∀ w : Word, OExpr S [] ((w ++ WordNode.dualWord w).map lo)
  | [] => SymPlGH.Evaluation.Odd.Record.Expr.id []
  | a :: w => castTarget (wordCup_eq lo a w)
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (letterCup a)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id [lo a]) (wordCup w))
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter a)])))

/-- **The genuine cap of a word**, nested from the caps of its letters. -/
def wordCap : ∀ w : Word, OExpr S ((WordNode.dualWord w ++ w).map lo) []
  | [] => SymPlGH.Evaluation.Odd.Record.Expr.id []
  | a :: w => castSource (wordCap_eq lo a w)
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id ((WordNode.dualWord w).map lo))
            (letterCap a))
          (SymPlGH.Evaluation.Odd.Record.Expr.id (w.map lo)))
        (castSource (wordCap_mid lo w) (wordCap w)))

section Values

variable (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- Summing over the assignments of a two-letter word is a double sum. -/
theorem lsum_pair (p p' : Fin n) (H : List ℕ → K) :
    lsum dim [p,p'] H = ∑ i : Fin (dim p), ∑ j : Fin (dim p'), H [i.val,j.val] := by
  change ∑ y : Fin (dim p) × (Fin (dim p') × Unit), H (y.1.val :: y.2.1.val :: []) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_unique _

/-- The pairing of two indices in range: `∑_{i,j} [x = i][z = j][j = i] c = [x = z] c`. -/
theorem sum_pairing (p p' : Fin n) (x z : ℕ) (hx : x < dim p) (hz : z < dim p') (c : K) :
    (∑ i : Fin (dim p), ∑ j : Fin (dim p'),
      (if x = i.val then 1 else 0) * (if z = j.val then 1 else 0) * (if j.val = i.val then 1 else 0) * c) =
      if x = z then c else 0 := by
  rw [Finset.sum_eq_single ⟨x,hx⟩]
  · rw [Finset.sum_eq_single ⟨z,hz⟩]
    · by_cases h : x = z
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro j _ hj
      have : z ≠ j.val := fun e => hj (Fin.ext e.symm)
      simp [this]
    · simp
  · intro i _ hi
    have : x ≠ i.val := fun e => hi (Fin.ext e.symm)
    simp [this]
  · simp

variable {lo letterCup letterCap dim mat}

/-- An index list of a word framed by two letters splits into the two end indices and the middle. -/
theorem idxList_three {p p' : Fin n} {X : List (Fin n)} (y : WordIdx dim (([p] ++ X) ++ [p'])) :
    ∃ o0 mid oz, idxList dim (([p] ++ X) ++ [p']) y = o0 :: (mid ++ [oz]) ∧ mid.length = X.length ∧
      o0 < dim p ∧ oz < dim p' := by
  obtain ⟨i,y'⟩ := (y : Fin (dim p) × WordIdx dim (X ++ [p']))
  refine ⟨i.val,idxList dim X (appendEquiv dim X [p'] y').1,((appendEquiv dim X [p'] y').2.1).val,?_,
    length_idxList dim _ _,i.isLt,((appendEquiv dim X [p'] y').2.1).isLt⟩
  show i.val :: idxList dim (X ++ [p']) y' = _
  rw [idxList_append]
  rfl

/-- The cup condition on `x, mid, z`: the middle splits as a cup and the two ends agree. -/
theorem cupRep_succ (len o0 oz : ℕ) (mid : List ℕ) (hmid : mid.length = 2 * len) :
    (cupRep (len + 1) (o0 :: (mid ++ [oz])) [] : K) = if o0 = oz then cupRep len mid [] else 0 := by
  have h1 : (o0 :: (mid ++ [oz])).drop (len + 1) = mid.drop len ++ [oz] := by
    rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
  have h2 : (o0 :: (mid ++ [oz])).take (len + 1) = o0 :: mid.take len := by
    rw [List.take_succ_cons, List.take_append_of_le_length (by omega)]
  have hl : (mid.drop len).length = (mid.take len).reverse.length := by
    simp [List.length_drop, List.length_take]; omega
  unfold cupRep
  rw [h1, h2, List.reverse_cons]
  by_cases h : o0 = oz
  · subst h
    have e : (mid.drop len ++ [o0] = (mid.take len).reverse ++ [o0]) ↔ mid.drop len = (mid.take len).reverse :=
      ⟨fun e => (List.append_inj e hl).1, fun e => by rw [e]⟩
    simp only [true_and, e, ↓reduceIte]
  · have e : ¬ (mid.drop len ++ [oz] = (mid.take len).reverse ++ [o0]) := fun e => h (by
      have := (List.append_inj e hl).2
      simp only [List.cons.injEq, and_true] at this
      exact this.symm)
    simp only [true_and, e, h, ↓reduceIte]

/-- **The cup of a word is the identity pairing** (`Expr.eval` on `.cup`). -/
theorem mapRep_wordCup (cups : ∀ a, MapRep dim mat (letterCup a) (cupRep 1)) :
    ∀ w : Word, MapRep dim mat (wordCup lo letterCup w) (cupRep w.length)
  | [] => by
    intro y x
    obtain ⟨⟩ := y
    obtain ⟨⟩ := x
    simp [wordCup, SymPlGH.Evaluation.Odd.Record.Expr.value, cupRep, idxList]
    intro h
    exact absurd rfl h
  | a :: w => by
    rw [wordCup, mapRep_castTarget]
    have rep := mapRep_comp (cups a) (mapRep_tensor (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) [lo a])
      (mapRep_wordCup cups w)) (mapRep_id [lo (dualLetter a)]))
    refine rep.congr fun y x => ?_
    obtain ⟨o0,mid,oz,ho,hmid,h0,hz⟩ := idxList_three y
    have hx : idxList dim ([] : List (Fin n)) x = [] := rfl
    have hX : ((w ++ WordNode.dualWord w).map lo).length = 2 * w.length := by
      simp [length_dualWord]; omega
    rw [hX] at hmid
    have e1 : List.take (1 + 2 * w.length) (o0 :: (mid ++ [oz])) = o0 :: mid := by
      rw [show 1 + 2 * w.length = mid.length + 1 by omega, List.take_succ_cons, List.take_left' rfl]
    have e2 : List.drop (1 + 2 * w.length) (o0 :: (mid ++ [oz])) = [oz] := by
      rw [show 1 + 2 * w.length = mid.length + 1 by omega, List.drop_succ_cons, List.drop_left' rfl]
    rw [ho, hx, lsum_pair]
    simp only [List.length_append, List.length_cons, List.length_nil, hX, Nat.zero_add, e1, e2]
    rw [cupRep_succ w.length o0 oz mid hmid]
    rw [← sum_pairing dim (lo a) (lo (dualLetter a)) o0 oz h0 hz]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [cupRep]
    simp
    split_ifs <;> simp

/-- Summing against a Kronecker delta picks out the value at the index list. -/
theorem lsum_delta (v : List (Fin n)) (y0 : WordIdx dim v) (f : List ℕ → K) :
    lsum dim v (fun m => (if m = idxList dim v y0 then 1 else 0) * f m) = f (idxList dim v y0) := by
  unfold lsum
  rw [Finset.sum_eq_single y0]
  · simp
  · intro y _ hy
    have : idxList dim v y ≠ idxList dim v y0 := fun e => hy (idxList_injective dim v e)
    simp [this]
  · simp

/-- An index list of a word with two adjacent letters in the middle splits around them. -/
theorem idxList_capSource {A B : List (Fin n)} {p p' : Fin n} (y : WordIdx dim ((A ++ [p,p']) ++ B)) :
    ∃ (d : WordIdx dim A) (x' : Fin (dim p)) (x : Fin (dim p')) (ww : WordIdx dim B),
      idxList dim ((A ++ [p,p']) ++ B) y = idxList dim A d ++ [x'.val,x.val] ++ idxList dim B ww := by
  refine ⟨(appendEquiv dim A [p,p'] (appendEquiv dim (A ++ [p,p']) B y).1).1,
    (appendEquiv dim A [p,p'] (appendEquiv dim (A ++ [p,p']) B y).1).2.1,
    (appendEquiv dim A [p,p'] (appendEquiv dim (A ++ [p,p']) B y).1).2.2.1,
    (appendEquiv dim (A ++ [p,p']) B y).2,?_⟩
  rw [idxList_append, idxList_append]
  rfl

/-- The cap representation of one more letter pair is the Kronecker delta of the pair times the
shorter cap representation. -/
theorem capRep_succ (len x' x : ℕ) (d ww : List ℕ) (hd : d.length = len) (hw : ww.length = len) :
    (capRep (len + 1) [] (d ++ [x',x] ++ ww) : K) = if x = x' then capRep len [] (d ++ ww) else 0 := by
  unfold capRep
  subst hd
  have h1 : (d ++ [x',x] ++ ww).drop (d.length + 1) = x :: ww := by simp [List.drop_append]
  have h2 : (d ++ [x',x] ++ ww).take (d.length + 1) = d ++ [x'] := by simp [List.take_append]
  have h3 : (d ++ ww).drop d.length = ww := List.drop_left' rfl
  have h4 : (d ++ ww).take d.length = d := List.take_left' rfl
  rw [h1, h2, h3, h4, List.reverse_append]
  by_cases h : x = x'
  · subst h; simp
  · simp [h]

/-- **The cap of a word is the identity pairing** (`Expr.eval` on `.cap`). -/
theorem mapRep_wordCap (caps : ∀ a, MapRep dim mat (letterCap a) (capRep 1)) :
    ∀ w : Word, MapRep dim mat (wordCap lo letterCap w) (capRep w.length)
  | [] => by
    intro y x
    obtain ⟨⟩ := y
    obtain ⟨⟩ := x
    have e : idxList dim (List.map lo (WordNode.dualWord [] ++ [])) PUnit.unit = [] := rfl
    simp only [wordCap, SymPlGH.Evaluation.Odd.Record.Expr.value, capRep, e]
    simp [idxList]
    exact Matrix.one_apply_eq _
  | a :: w => by
    rw [wordCap, mapRep_castSource]
    have inner := (mapRep_castSource (wordCap_mid lo w) (wordCap lo letterCap w) _).mpr (mapRep_wordCap caps w)
    have rep := mapRep_comp (mapRep_tensor (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat)
      ((WordNode.dualWord w).map lo)) (caps a)) (mapRep_id (w.map lo))) inner
    refine rep.congr fun y i => ?_
    obtain ⟨d,x',x,ww,hi⟩ := idxList_capSource i
    have hy : idxList dim ([] : List (Fin n)) y = [] := rfl
    have ld : (idxList dim _ d).length = w.length := by rw [length_idxList]; simp [length_dualWord]
    have lw : (idxList dim _ ww).length = w.length := by rw [length_idxList]; simp
    rw [hy, hi, List.length_cons, capRep_succ w.length x'.val x.val _ _ ld lw]
    let y0 : WordIdx dim (((WordNode.dualWord w).map lo ++ []) ++ w.map lo) :=
      (appendEquiv dim ((WordNode.dualWord w).map lo ++ []) (w.map lo)).invFun
        ((appendEquiv dim ((WordNode.dualWord w).map lo) []).invFun (d,()),ww)
    have hy0 : idxList dim _ y0 = idxList dim _ d ++ idxList dim _ ww := by
      simp only [y0, idxList_append]
      simp [idxList]
    rw [← hy0]
    have lL : (idxList dim _ d).length = (List.map lo (WordNode.dualWord w)).length := length_idxList dim _ d
    set L := idxList dim _ d with hL
    set Rr := idxList dim _ ww with hR
    have t1 : List.take (List.map lo (WordNode.dualWord w) ++ [lo (dualLetter a), lo a]).length
        (L ++ [x'.val, x.val] ++ Rr) = L ++ [x'.val, x.val] := by
      rw [List.length_append, ← lL]
      exact List.take_left' (by simp)
    have t2 : List.drop (List.map lo (WordNode.dualWord w) ++ [lo (dualLetter a), lo a]).length
        (L ++ [x'.val, x.val] ++ Rr) = Rr := by
      rw [List.length_append, ← lL]; simp
    rw [t1, t2, hy0]
    refine (show _ = lsum dim (List.map lo (WordNode.dualWord w) ++ [] ++ List.map lo w)
        (fun m => (if m = L ++ Rr then (1 : K) else 0) * (if x.val = x'.val then capRep w.length [] m else 0))
        from congrArg _ (funext fun m => ?_)).trans ?_
    · rw [← lL]
      by_cases hm : m = L ++ Rr
      · subst hm
        have lL2 : (WordNode.dualWord w).length = L.length := by rw [lL]; simp
        simp [capRep, lL2]
      · have : ¬ (List.take L.length m = L ∧ List.drop L.length m = Rr) := fun ⟨h1, h2⟩ =>
          hm (by rw [← h1, ← h2, List.take_append_drop])
        simp only [List.length_append, List.length_nil, Nat.add_zero, List.take_take,
          List.take_append_of_le_length (le_refl _), hm, ↓reduceIte, zero_mul]
        split_ifs <;> simp_all [capRep]
    · rw [← hy0, lsum_delta, hy0]

end Values

end SymPlGH.Record.Direct
