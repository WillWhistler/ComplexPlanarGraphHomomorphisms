module

public import SymPlGH.Decision.Negative.CandValue
public import SymPlGH.Decision.Run.SpecCode
public import SymPlGH.Decision.Run.Formulas
public import SymPlGH.Decision.Lists

/-!
# The table of a candidate as a fraction of complex polynomials

See Lemma 39.6. At a sheet code the two-mark table of a candidate is written as one
fraction of complex polynomials in the described variables (`candN`): the sum over the colour
lists of the inner vertices passing the sort check of the product over the inner edges of the
edge entries. Its value is the image under the field embedding of the two-mark sum of the inner
graph (`val_candN`), for any matrix whose entries are the values of the listed fractions.

The witness formula (`witnessF`) says that two entries of the table are nonzero and have
different `N`-th powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open scoped Classical

/-! ### Sums and products of fractions -/

/-- The sum of a list of fractions. -/
def sumN (l : List NumC) : NumC := l.foldr NumC.add (NumC.ofInt 0)

/-- The product of a list of fractions. -/
def prodN (l : List NumC) : NumC := l.foldr NumC.mul NumC.one

theorem val_sumN (y : ℕ → ℝ) : ∀ (l : List NumC), (∀ a ∈ l, NumC.Good y a) →
    NumC.Good y (sumN l) ∧ NumC.val y (sumN l) = (l.map (NumC.val y)).sum
  | [], _ => ⟨NumC.good_ofInt y 0, by simp [sumN]⟩
  | a :: l, h => by
      obtain ⟨g, v⟩ := val_sumN y l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ga := h a List.mem_cons_self
      refine ⟨NumC.good_add y ga g, ?_⟩
      change NumC.val y (NumC.add a (sumN l)) = _
      rw [NumC.val_add y ga g, v]
      simp

theorem val_prodN (y : ℕ → ℝ) : ∀ (l : List NumC), (∀ a ∈ l, NumC.Good y a) →
    NumC.Good y (prodN l) ∧ NumC.val y (prodN l) = (l.map (NumC.val y)).prod
  | [], _ => ⟨NumC.good_one y, by simp [prodN]⟩
  | a :: l, h => by
      obtain ⟨g, v⟩ := val_prodN y l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have ga := h a List.mem_cons_self
      refine ⟨NumC.good_mul y ga g, ?_⟩
      change NumC.val y (NumC.mul a (prodN l)) = _
      rw [NumC.val_mul, v]
      simp

/-! ### Colour lists -/

/-- All lists of `k` colours below `n`. -/
def colourings (n k : ℕ) : List (List ℕ) := (List.replicate k (List.range n)).sections

theorem list_sum_range {M : Type} [AddCommMonoid M] (h : ℕ → M) (n : ℕ) :
    ((List.range n).map h).sum = ∑ i : Fin n, h i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

theorem list_sum_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (f : α → List β)
    (g : β → M) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_colourings {M : Type} [AddCommMonoid M] (n : ℕ) : ∀ (k : ℕ) (g : List ℕ → M),
    ((colourings n k).map g).sum = ∑ f : Fin k → Fin n, g (List.ofFn fun i => (f i).val)
  | 0, g => by simp [colourings]
  | k + 1, g => by
      have hs : colourings n (k + 1) =
          (colourings n k).flatMap fun s => (List.range n).map fun a => a :: s := by
        simp [colourings, List.replicate_succ, List.sections]
      rw [hs, list_sum_flatMap]
      have := sum_colourings n k (fun s => ((List.range n).map fun a => g (a :: s)).sum)
      simp only [List.map_map, Function.comp_def] at this ⊢
      rw [this]
      simp_rw [list_sum_range]
      rw [Finset.sum_comm]
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin n).sum_comp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => ?_
      simp [Fin.consEquiv, List.ofFn_succ]

/-! ### The table of a candidate -/

/-- The colour at a vertex code: the marks have `x` and `y`, the inner vertex `j` the `j`-th
entry of the colour list. -/
def colourOf (x y : ℕ) (col : List ℕ) (v : ℕ) : ℕ :=
  if v = 0 then x else if v = 1 then y else col.getD (v - 2) 0

/-- **The table entry of a candidate** at mark colours `x`, `y`: `n` colours, the sort check
`ok` at inner vertices, the edge entries `en`. -/
def candN (cand : Cand) (n : ℕ) (ok : ℕ → ℕ → Bool) (en : ℕ → ℕ → NumC) (x y : ℕ) : NumC :=
  sumN ((colourings n cand.k).map fun col =>
    if (List.range cand.k).all (fun j => ok j (col.getD j 0)) then
      prodN (cand.edges.map fun p => en (colourOf x y col p.1) (colourOf x y col p.2))
    else NumC.ofInt 0)

theorem getD_ofFn_val {k n : ℕ} (f : Fin k → Fin n) (j : Fin k) :
    (List.ofFn fun i => (f i).val).getD j.val 0 = (f j).val := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem colourOf_lt {n k x y : ℕ} (hx : x < n) (hy : y < n) (f : Fin k → Fin n) (v : ℕ)
    (hv : v < k + 2) : colourOf x y (List.ofFn fun i => (f i).val) v < n := by
  unfold colourOf
  split_ifs
  · exact hx
  · exact hy
  · rw [getD_ofFn_val f ⟨v - 2, by omega⟩]; exact (f _).isLt

theorem colourOf_dec {n x y : ℕ} {cand : Cand} {C : Type} (ι : Fin n ≃ C) (hx : x < n)
    (hy : y < n) (f : Fin cand.k → Fin n) (v : ℕ) (hv : v < cand.k + 2) :
    ι ⟨colourOf x y (List.ofFn fun i => (f i).val) v, colourOf_lt hx hy f v hv⟩ =
      Sum.elim ![ι ⟨x, hx⟩, ι ⟨y, hy⟩] (fun j => ι (f j)) (cand.dec v) := by
  unfold colourOf Cand.dec
  by_cases h0 : v = 0
  · subst h0; simp
  · by_cases h1 : v = 1
    · subst h1; simp
    · have h2 : ¬ v < 2 := by omega
      simp only [h0, h1, h2, hv, ↓reduceIte, ↓reduceDIte, Sum.elim_inr]
      congr 1
      exact Fin.ext (getD_ofFn_val f ⟨v - 2, by omega⟩)

/-- **The value of the table entry** of a candidate: the image of the two-mark sum of its inner
graph. -/
theorem val_candN {n : ℕ} {C K : Type} [Fintype C] [CommRing K] (ι : Fin n ≃ C)
    (W : Matrix C C K) (φ : K →+* ℂ) (y : ℕ → ℝ) (cand : Cand) (hE : cand.EdgesIn)
    (ok : ℕ → ℕ → Bool) (en : ℕ → ℕ → NumC)
    (hen : ∀ a b (ha : a < n) (hb : b < n),
      NumC.Good y (en a b) ∧ NumC.val y (en a b) = φ (W (ι ⟨a, ha⟩) (ι ⟨b, hb⟩)))
    {x x' : ℕ} (hx : x < n) (hx' : x' < n) :
    NumC.Good y (candN cand n ok en x x') ∧
      NumC.val y (candN cand n ok en x x') =
        φ (gval cand.innerGraph W (fun j c => if ok j.val (ι.symm c).val then 1 else 0)
          ![ι ⟨x, hx⟩, ι ⟨x', hx'⟩]) := by
  -- the summand of one colour list
  have hbody : ∀ f : Fin cand.k → Fin n,
      let col := List.ofFn fun i => (f i).val
      NumC.Good y (if (List.range cand.k).all (fun j => ok j (col.getD j 0)) then
          prodN (cand.edges.map fun p => en (colourOf x x' col p.1) (colourOf x x' col p.2))
        else NumC.ofInt 0) ∧
      NumC.val y (if (List.range cand.k).all (fun j => ok j (col.getD j 0)) then
          prodN (cand.edges.map fun p => en (colourOf x x' col p.1) (colourOf x x' col p.2))
        else NumC.ofInt 0) =
        φ ((∏ j, (if ok j.val (ι.symm (ι (f j))).val then (1 : K) else 0)) *
          ∏ e, W (Sum.elim ![ι ⟨x, hx⟩, ι ⟨x', hx'⟩] (fun j => ι (f j)) (cand.innerGraph.src e))
            (Sum.elim ![ι ⟨x, hx⟩, ι ⟨x', hx'⟩] (fun j => ι (f j)) (cand.innerGraph.dst e))) := by
    intro f col
    have hall : (List.range cand.k).all (fun j => ok j (col.getD j 0)) = true ↔
        ∀ j : Fin cand.k, ok j.val (f j).val = true := by
      simp only [List.all_eq_true, List.mem_range]
      constructor
      · intro h j; have := h j.val j.isLt; rwa [getD_ofFn_val f j] at this
      · intro h j hj; rw [getD_ofFn_val f ⟨j, hj⟩]; exact h ⟨j, hj⟩
    simp only [Equiv.symm_apply_apply]
    by_cases hok : ∀ j : Fin cand.k, ok j.val (f j).val = true
    · simp only [hall.mpr hok, ↓reduceIte]
      have hprod : (∏ j : Fin cand.k, (if ok j.val (f j).val = true then (1 : K) else 0)) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hok j]
      rw [hprod, one_mul]
      have hgood : ∀ a ∈ cand.edges.map (fun p => en (colourOf x x' col p.1)
          (colourOf x x' col p.2)), NumC.Good y a := by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact (hen _ _ (colourOf_lt hx hx' f _ (hE p hp).1)
          (colourOf_lt hx hx' f _ (hE p hp).2)).1
      obtain ⟨g, v⟩ := val_prodN y _ hgood
      refine ⟨g, ?_⟩
      rw [v, map_prod]
      rw [← List.ofFn_getElem (xs := cand.edges), List.map_ofFn, List.map_ofFn, List.prod_ofFn]
      refine Fintype.prod_congr _ _ fun e => ?_
      have hm : cand.edges[e.val] ∈ cand.edges := List.getElem_mem _
      have hs := (hE _ hm).1
      have hd := (hE _ hm).2
      simp only [Function.comp_apply]
      rw [(hen _ _ (colourOf_lt hx hx' f _ hs) (colourOf_lt hx hx' f _ hd)).2,
        colourOf_dec ι hx hx' f _ hs, colourOf_dec ι hx hx' f _ hd]
      simp only [Cand.innerGraph]
      rw [List.getD_eq_getElem _ _ e.isLt]
    · have hn : ¬ ((List.range cand.k).all (fun j => ok j (col.getD j 0)) = true) :=
        fun h => hok (hall.mp h)
      simp only [hn]
      obtain ⟨j, hj⟩ := not_forall.mp hok
      have hprod : (∏ j : Fin cand.k, (if ok j.val (f j).val = true then (1 : K) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      rw [hprod, zero_mul, map_zero]
      exact ⟨NumC.good_ofInt y 0, by simp⟩
  have hgood : ∀ a ∈ (colourings n cand.k).map (fun col =>
      if (List.range cand.k).all (fun j => ok j (col.getD j 0)) then
        prodN (cand.edges.map fun p => en (colourOf x x' col p.1) (colourOf x x' col p.2))
      else NumC.ofInt 0), NumC.Good y a := by
    intro a ha
    obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp ha
    -- every colour list is the list of a colouring
    have hlen : col.length = cand.k ∧ ∀ c ∈ col, c < n := by
      have := List.mem_sections_replicate.mp hcol
      exact ⟨this.1, fun c hc => List.mem_range.mp (this.2 c hc)⟩
    let f : Fin cand.k → Fin n := fun i =>
      ⟨col[i.val]'(by rw [hlen.1]; exact i.isLt), hlen.2 _ (List.getElem_mem _)⟩
    have hf : (List.ofFn fun i => (f i).val) = col :=
      List.ext_getElem (by simp [hlen.1]) (fun i h1 h2 => by simp [f])
    have := (hbody f).1
    simp only [hf] at this
    exact this
  obtain ⟨g, v⟩ := val_sumN y _ hgood
  refine ⟨g, ?_⟩
  unfold candN
  rw [v, List.map_map, sum_colourings (M := ℂ) n cand.k]
  unfold gval
  rw [map_sum]
  refine Eq.trans (Fintype.sum_equiv (M := ℂ) (Equiv.arrowCongr (Equiv.refl (Fin cand.k)) ι) _
    (fun F : Fin cand.k → C => φ ((∏ j, (if ok j.val (ι.symm (F j)).val then (1 : K) else 0)) *
      ∏ e, W (Sum.elim ![ι ⟨x, hx⟩, ι ⟨x', hx'⟩] F (cand.innerGraph.src e))
        (Sum.elim ![ι ⟨x, hx⟩, ι ⟨x', hx'⟩] F (cand.innerGraph.dst e)))) fun f => ?_) ?_
  · simp only [Function.comp_apply]
    rw [(hbody f).2]
    rfl
  · congr 1
    exact Finset.ext fun _ => by simp

end SymPlGH.Decision.Negative
