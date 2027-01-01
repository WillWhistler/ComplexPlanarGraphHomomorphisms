module

public import SymPlGH.Paper.Section14OpenUnmarked

/-!
# The value of the open state summed over the colours of the marks

Lemma 14.23 reads the moves of Section 14 on a diagram with no protected vertex, and the open state of the even
reduction carries two marks. The marks enter the value only through two leaves of the root trees, each a delta at the
colour of its mark, so summing the colours of the two marks over `0, …, q-1` gives the value of the state with the two
leaves made trivial (`CTree.stripMarks`). This file gives the summations used for that:

* `sumVars_update_out`, `sumVars_sum`, `sumVars_congr_lt`: the summation over named colours with a fixed colour
  outside the summed names, with a finite sum inside, and on the summed range only;
* `prod_substAt_nil`: a product of trees, one of them with the leaf `k`, with that leaf made trivial, is the sum over
  the colour of `k`;
* `rotMap`, `legShift`: a map on a rotated list of legs, and the rotation of the legs of a rotated contour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14OpenUnmarked

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open

/-! ### Summation over named colours -/

/-- A colour fixed at a name outside the summed names can be fixed inside the summand. -/
theorem sumVars_update_out (range : ℕ → ℕ) (n a : ℕ) :
    ∀ (ns : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ), n ∉ ns →
      sumVars range ns F (Function.update base n a) = sumVars range ns (fun κ => F (Function.update κ n a)) base
  | [], F, base, _ => rfl
  | m :: ns, F, base, hn => by
      have hm : n ≠ m := fun e => hn (e ▸ List.mem_cons_self)
      have hn' : n ∉ ns := fun h => hn (List.mem_cons_of_mem _ h)
      simp only [sumVars]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Function.update_comm hm, sumVars_update_out range n a ns F _ hn']

/-- A finite sum inside the summation. -/
theorem sumVars_sum (range : ℕ → ℕ) {ι : Type} (s : Finset ι) :
    ∀ (ns : List ℕ) (F : ι → (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns (fun κ => ∑ i ∈ s, F i κ) base = ∑ i ∈ s, sumVars range ns (F i) base
  | [], F, base => rfl
  | m :: ns, F, base => by
      simp only [sumVars]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => sumVars_sum range s ns F _

theorem sumVars_congr_lt_aux (range : ℕ → ℕ) :
    ∀ (ns pre : List ℕ) (F G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ), (∀ n ∈ pre, base n < range n) →
      (∀ κ, (∀ n ∈ pre ++ ns, κ n < range n) → F κ = G κ) → sumVars range ns F base = sumVars range ns G base
  | [], pre, F, G, base, hb, h => h base (by simpa using hb)
  | m :: ns, pre, F, G, base, hb, h => by
      simp only [sumVars]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine sumVars_congr_lt_aux range ns (m :: pre) F G _ (fun n hn => ?_) (fun κ hκ => h κ fun n hn => ?_)
      · rcases List.mem_cons.mp hn with rfl | hn
        · rw [Function.update_self]; exact b.isLt
        · by_cases e : n = m
          · subst e; rw [Function.update_self]; exact b.isLt
          · rw [Function.update_of_ne e]; exact hb n hn
      · apply hκ
        simp only [List.mem_append, List.mem_cons] at hn ⊢
        tauto

/-- **The summation only reads the summand on the summed range.** -/
theorem sumVars_congr_lt (range : ℕ → ℕ) (ns : List ℕ) (F G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ)
    (h : ∀ κ, (∀ n ∈ ns, κ n < range n) → F κ = G κ) : sumVars range ns F base = sumVars range ns G base :=
  sumVars_congr_lt_aux range ns [] F G base (by simp) (by simpa using h)

/-- The colours of the marks are the base updated at the two marks. -/
theorem markBase_eq (m₁ m₂ m₁' m₂' : ℕ) :
    markBase m₁ m₂ = Function.update (Function.update (markBase m₁' m₂') markOne m₁) markTwo m₂ := by
  funext k
  by_cases h₂ : k = markTwo
  · subst h₂; simp [markBase, markOne, markTwo]
  · rw [Function.update_of_ne h₂]
    by_cases h₁ : k = markOne
    · subst h₁; simp [markBase]
    · rw [Function.update_of_ne h₁]; simp [markBase, h₁, h₂]

/-! ### A leaf made trivial -/

section Trees

variable {K : StrandKit}

/-- **A product of trees with the leaf `k` made trivial in the one tree that has it** is the sum over the colour of
`k` of the product of the trees. -/
theorem prod_substAt_nil (k : ℕ) (ℓ : ℕ → ℕ) :
    ∀ (ts : List (CTree × ℕ)), (ts.flatMap fun x => x.1.leaves).Nodup → k ∈ ts.flatMap (fun x => x.1.leaves) →
      (∀ x ∈ ts, x.2 < K.q) → ∀ κ : ℕ → ℕ,
      (ts.map fun x => (x.1.substAt k (.copy .nil)).val K x.2 κ ℓ).prod =
        ∑ c : Fin K.q, (ts.map fun x => x.1.val K x.2 (Function.update κ k c.val) ℓ).prod
  | [], _, hk, _, _ => by simp at hk
  | x :: ts, hn, hk, hp, κ => by
      rw [List.flatMap_cons, List.nodup_append] at hn
      rw [List.flatMap_cons, List.mem_append] at hk
      simp only [List.map_cons, List.prod_cons]
      by_cases hx : k ∈ x.1.leaves
      · have hr : k ∉ ts.flatMap fun x => x.1.leaves := fun h => hn.2.2 k hx k h rfl
        have hr' : ∀ y ∈ ts, k ∉ y.1.leaves := fun y hy h => hr (List.mem_flatMap.mpr ⟨y, hy, h⟩)
        rw [CTree.val_substAt k _ (by simp [CTree.leaves, CForest.leaves]) x.1 hx hn.1 x.2
          (hp x List.mem_cons_self) κ ℓ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        have e₁ : (ts.map fun y => (y.1.substAt k (.copy .nil)).val K y.2 κ ℓ) =
            ts.map fun y => y.1.val K y.2 (Function.update κ k c.val) ℓ :=
          List.map_congr_left fun y hy => by
            rw [CTree.substAt_of_not_mem k _ y.1 (hr' y hy), CTree.val_update_of_not_mem k c.val y.1 (hr' y hy)]
        rw [e₁]
        simp [CTree.val, CForest.val]
      · rcases hk with hk | hk
        · exact absurd hk hx
        rw [CTree.substAt_of_not_mem k _ x.1 hx,
          prod_substAt_nil k ℓ ts hn.2.1 hk (fun y hy => hp y (List.mem_cons_of_mem _ hy)) κ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [CTree.val_update_of_not_mem k c.val x.1 hx]

end Trees

/-! ### Rotated legs -/

/-- **A map on a rotated list of legs**: on `N.rotate i` it reads `f` on `N.rotate j`. -/
def rotMap (f : List ℕ → ℂ) (i j : ℕ) : List ℕ → ℂ := fun l => f ((l.rotate (l.length - i)).rotate j)

theorem rotMap_apply (f : List ℕ → ℂ) {i : ℕ} (j : ℕ) {N : List ℕ} (hi : i ≤ N.length) (ℓ : ℕ → ℕ) :
    rotMap f i j ((N.rotate i).map ℓ) = f ((N.rotate j).map ℓ) := by
  unfold rotMap
  rw [List.length_map, List.length_rotate, ← List.map_rotate, ← List.map_rotate, List.rotate_rotate,
    List.rotate_rotate, show i + (N.length - i + j) = N.length + j by omega, ← List.rotate_rotate,
    List.rotate_length]

theorem rotMap_apply_self (f : List ℕ → ℂ) {i : ℕ} (j : ℕ) {N : List ℕ} (hi : i ≤ N.length) :
    rotMap f i j (N.rotate i) = f (N.rotate j) := by
  have := rotMap_apply f j hi id
  simpa using this

/-- The legs of a contour rotated by `r` items are its legs rotated by `legShift`. -/
def legShift (rd : List Item) (r : ℕ) : ℕ := (itemLegs (rd.take (r % rd.length))).length

theorem itemLegs_append (A B : List Item) : itemLegs (A ++ B) = itemLegs A ++ itemLegs B := by
  unfold itemLegs; exact List.filterMap_append

theorem itemLegs_rotate (rd : List Item) (r : ℕ) : itemLegs (rd.rotate r) = (itemLegs rd).rotate (legShift rd r) := by
  rw [← List.rotate_mod rd r]
  rcases Nat.eq_zero_or_pos rd.length with h | h
  · rw [List.length_eq_zero_iff.mp h]; simp [itemLegs]
  have hr : r % rd.length ≤ rd.length := (Nat.mod_lt _ h).le
  rw [List.rotate_eq_drop_append_take hr, itemLegs_append]
  have e : itemLegs rd = itemLegs (rd.take (r % rd.length)) ++ itemLegs (rd.drop (r % rd.length)) := by
    rw [← itemLegs_append, List.take_append_drop]
  unfold legShift
  rw [e, List.rotate_append_length_eq]

theorem legShift_le (rd : List Item) (r : ℕ) : legShift rd r ≤ (itemLegs rd).length := by
  unfold legShift
  conv_rhs => rw [← List.take_append_drop (r % rd.length) rd, itemLegs_append, List.length_append]
  omega

end SymPlGH.Paper.Section14OpenUnmarked
