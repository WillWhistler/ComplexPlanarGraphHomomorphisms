module

public import SymPlGH.Paper.Section14OpenUnmarkedStrip

/-!
# The value of the strip

With one face piece and the marks read once on the outer reading, the value of the strip of a marked open state is the
sum of its values over the colours `0, …, q-1` of the two marks (`OState.value_strip`): each mark is a leaf of one
root tree, a delta at the colour of the mark, and nothing else reads the colour of a mark.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A product of root trees with the leaf `k` made trivial in the one tree that has it**, each tree on the strand
of its shore, is the sum over the colour of `k`. -/
theorem prod_substAt_nil_kit (Kt : OpenKit) (k : ℕ) (ℓ : ℕ → ℕ) {α : Type} (sh : α → Bool) (tr : α → CTree)
    (col : α → ℕ) :
    ∀ (xs : List α), (xs.flatMap fun x => (tr x).leaves).Nodup → k ∈ xs.flatMap (fun x => (tr x).leaves) →
      (∀ x ∈ xs, col x < Kt.q) → ∀ κ : ℕ → ℕ,
      (xs.map fun x => ((tr x).substAt k (.copy .nil)).val (Kt.strand (sh x)) (col x) κ ℓ).prod =
        ∑ c : Fin Kt.q, (xs.map fun x => (tr x).val (Kt.strand (sh x)) (col x) (Function.update κ k c.val) ℓ).prod
  | [], _, hk, _, _ => by simp at hk
  | x :: xs, hn, hk, hp, κ => by
      rw [List.flatMap_cons, List.nodup_append] at hn
      rw [List.flatMap_cons, List.mem_append] at hk
      simp only [List.map_cons, List.prod_cons]
      by_cases hx : k ∈ (tr x).leaves
      · have hr : k ∉ xs.flatMap fun x => (tr x).leaves := fun h => hn.2.2 k hx k h rfl
        have hr' : ∀ y ∈ xs, k ∉ (tr y).leaves := fun y hy h => hr (List.mem_flatMap.mpr ⟨y, hy, h⟩)
        rw [CTree.val_substAt k _ (by simp [CTree.leaves, CForest.leaves]) (tr x) hx hn.1 (col x)
          (hp x List.mem_cons_self) κ ℓ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        have e₁ : (xs.map fun y => ((tr y).substAt k (.copy .nil)).val (Kt.strand (sh y)) (col y) κ ℓ) =
            xs.map fun y => (tr y).val (Kt.strand (sh y)) (col y) (Function.update κ k c.val) ℓ :=
          List.map_congr_left fun y hy => by
            rw [CTree.substAt_of_not_mem k _ (tr y) (hr' y hy),
              CTree.val_update_of_not_mem k c.val (tr y) (hr' y hy)]
        rw [e₁]
        simp [CTree.val, CForest.val]
      · rcases hk with hk | hk
        · exact absurd hk hx
        rw [CTree.substAt_of_not_mem k _ (tr x) hx,
          prod_substAt_nil_kit Kt k ℓ sh tr col xs hn.2.1 hk (fun y hy => hp y (List.mem_cons_of_mem _ hy)) κ,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [CTree.val_update_of_not_mem k c.val (tr x) hx]

theorem flatMap_ite_sublist (k : ℕ) : ∀ l : List ℕ, (l.flatMap fun j => if j = k then [] else [j]).Sublist l
  | [] => List.Sublist.slnil
  | j :: l => by
      rw [List.flatMap_cons]
      by_cases h : j = k
      · rw [if_pos h, List.nil_append]; exact (flatMap_ite_sublist k l).cons j
      · rw [if_neg h]; exact (flatMap_ite_sublist k l).cons₂ j

theorem mem_flatMap_ite {k j : ℕ} (h : j ≠ k) {l : List ℕ} :
    j ∈ (l.flatMap fun i => if i = k then [] else [i]) ↔ j ∈ l := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, hj⟩
    by_cases e : i = k
    · rw [if_pos e] at hj; simp at hj
    · rw [if_neg e, List.mem_singleton] at hj; rw [hj]; exact hi
  · intro hj
    exact ⟨j, hj, by rw [if_neg h]; exact List.mem_singleton_self j⟩

theorem leaves_substAt_nil (k : ℕ) (t : CTree) :
    (t.substAt k (.copy .nil)).leaves = t.leaves.flatMap fun j => if j = k then [] else [j] := by
  rw [CTree.leaves_substAt]
  rfl

theorem flatMap_sublist_flatMap {α : Type} (f g : α → List ℕ) (h : ∀ x, (f x).Sublist (g x)) :
    ∀ xs : List α, (xs.flatMap f).Sublist (xs.flatMap g)
  | [] => List.Sublist.slnil
  | x :: xs => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h x).append (flatMap_sublist_flatMap f g h xs)

variable {D : Type} [Fintype D] [DecidableEq D]

section Value

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D}

/-- The colours with the two marks set. -/
def markUpd (κ : ℕ → ℕ) (c₁ c₂ : ℕ) : ℕ → ℕ := Function.update (Function.update κ markOne c₁) markTwo c₂

theorem markOne_ne_markTwo : markOne ≠ markTwo := by decide

/-- **The root trees of the strip** at the colours `κ` are the sum over the colours of the marks of the root trees. -/
theorem vertexProd_strip (inv : StateInv Kt letters decs PM st) (hm₁ : markOne ∈ st.verts.flatMap fun v => v.tree.leaves)
    (hm₂ : markTwo ∈ st.verts.flatMap fun v => v.tree.leaves) (κ ℓ : ℕ → ℕ)
    (hκ : ∀ n ∈ st.corners, κ n < Kt.q) :
    st.strip.frame.vertexProd Kt κ ℓ =
      ∑ c₁ : Fin Kt.q, ∑ c₂ : Fin Kt.q, st.frame.vertexProd Kt (markUpd κ c₁.val c₂.val) ℓ := by
  have hroot : ∀ v ∈ st.verts, st.cname v.root ≠ markOne ∧ st.cname v.root ≠ markTwo :=
    fun v hv => inv.cname_mark _ (inv.root_black hv)
  have hcol : ∀ v ∈ st.verts, κ (st.cname v.root) < Kt.q :=
    fun v hv => hκ _ (inv.cname_mem_corners (inv.root_black hv))
  have hnd := inv.leaves_nodup
  -- the trees with the first mark made trivial
  have hnd₁ : (st.verts.flatMap fun v => (v.tree.substAt markOne (.copy .nil)).leaves).Nodup := by
    refine List.Sublist.nodup ?_ hnd
    exact flatMap_sublist_flatMap _ _ (fun v => by rw [leaves_substAt_nil]; exact flatMap_ite_sublist _ _) _
  have hm₂' : markTwo ∈ st.verts.flatMap fun v => (v.tree.substAt markOne (.copy .nil)).leaves := by
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp hm₂
    refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
    rw [leaves_substAt_nil, mem_flatMap_ite markOne_ne_markTwo.symm]
    exact h
  show (((st.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map fun v =>
      st.deco.stripSeg.vertexVal Kt v κ ℓ)).prod = _
  rw [List.map_map]
  have e₁ := prod_substAt_nil_kit Kt markTwo ℓ (fun v : VRec D => st.C.shore v.root)
    (fun v => v.tree.substAt markOne (.copy .nil)) (fun v => κ (st.cname v.root)) st.verts hnd₁ hm₂' hcol κ
  refine (Eq.trans ?_ e₁).trans ?_
  · rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  have e₂ := prod_substAt_nil_kit Kt markOne ℓ (fun v : VRec D => st.C.shore v.root) (fun v => v.tree)
    (fun v => κ (st.cname v.root)) st.verts hnd hm₁ hcol (Function.update κ markTwo c₂.val)
  rw [e₂]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  show _ = ((st.verts.map fun v => st.deco.vertexVal Kt v (markUpd κ c₁.val c₂.val) ℓ)).prod
  congr 1
  refine List.map_congr_left fun v hv => ?_
  simp only [Deco.vertexVal, OState.deco, markUpd]
  rw [Function.update_of_ne (hroot v hv).2, Function.update_of_ne (hroot v hv).1,
    Function.update_comm markOne_ne_markTwo.symm]

/-- The host traces do not read the colour of a mark. -/
theorem hostProd_update_mark (inv : StateInv Kt letters decs PM st) {k : ℕ} (hk : k = markOne ∨ k = markTwo)
    (c : ℕ) (κ ℓ : ℕ → ℕ) : st.frame.hostProd Kt (Function.update κ k c) ℓ = st.frame.hostProd Kt κ ℓ := by
  unfold Frame.hostProd
  congr 1
  refine List.map_congr_left fun L hL => ?_
  congr 1
  unfold Deco.hostWord
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hb := black_right_of_blacks inv (List.mem_flatten.mpr ⟨L, hL, he⟩)
  have hne : st.cname (st.S.right e) ≠ k := by
    have := inv.cname_mark _ hb
    rcases hk with rfl | rfl
    · exact this.1
    · exact this.2
  congr 1
  · unfold fringeMat
    congr 1
    refine List.map_congr_left fun f hf => ?_
    have hl := (inv.fringe_ok e f hf).1
    congr 1
    funext x
    exact CTree.val_update_of_not_mem k c f.2 (by rw [hl]; exact List.not_mem_nil) x κ ℓ
  · show cornerAt Kt _ (Function.update κ k c (st.cname (st.S.right e))) = _
    rw [Function.update_of_ne hne]
    rfl

theorem hostProd_markUpd (inv : StateInv Kt letters decs PM st) (c₁ c₂ : ℕ) (κ ℓ : ℕ → ℕ) :
    st.frame.hostProd Kt (markUpd κ c₁ c₂) ℓ = st.frame.hostProd Kt κ ℓ := by
  unfold markUpd
  rw [hostProd_update_mark inv (Or.inr rfl), hostProd_update_mark inv (Or.inl rfl)]

theorem regionProd_strip (ℓ : ℕ → ℕ) : st.strip.frame.regionProd ℓ = st.frame.regionProd ℓ := by
  show (st.whites.map fun w => w.R ((itemLegs (st.deco.stripSeg.reading w.ds)).map ℓ)).prod =
    (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod
  simp only [Deco.stripSeg_reading, itemLegs_filter_notMark]

theorem outerVal_strip {ds : List D} (hp : st.pieces = [.face ds]) (κ κ' ℓ : ℕ → ℕ) :
    st.strip.frame.outerVal Kt κ ℓ = st.frame.outerVal Kt κ' ℓ := by
  have hp' : st.strip.pieces = [.face ds] := hp
  unfold Frame.outerVal
  have e₁ : st.strip.frame.outerReading = afterMark ((st.deco.reading ds).filter notMark) markOne := by
    unfold Frame.outerReading
    show (match st.strip.pieces with
      | [P] => afterMark (st.deco.stripSeg.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.stripSeg.pieceReading P₁) markOne ++
          afterMark (st.deco.stripSeg.pieceReading P₂) markTwo
      | _ => []) = _
    rw [hp']
    exact congrArg (fun r => afterMark r markOne) (st.deco.stripSeg_reading ds)
  have e₂ : st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
    unfold Frame.outerReading
    show (match st.pieces with
      | [P] => afterMark (st.deco.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
      | _ => []) = _
    rw [hp]
    rfl
  have e₃ : st.strip.frame.outerMap = st.stripMap := rfl
  have e₄ : st.stripMap = rotMap st.outerMap
      (legShift ((st.deco.reading ds).filter notMark)
        (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    unfold OState.stripMap
    rw [hp]
  have hpv : ∀ (fr : Frame D), fr.pieces = [.face ds] → ∀ κ, (fr.pieces.map fun P => pieceVal Kt P κ ℓ).prod = 1 := by
    intro fr h κ
    rw [h]
    simp [pieceVal]
  rw [hpv _ hp' κ, hpv _ hp κ', e₁, e₂, e₃, e₄, one_mul, one_mul]
  unfold afterMark
  rw [itemLegs_rotate, itemLegs_rotate, itemLegs_filter_notMark]
  refine rotMap_apply _ _ ?_ ℓ
  have := legShift_le ((st.deco.reading ds).filter notMark)
    (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1)
  rwa [itemLegs_filter_notMark] at this

/-- **The integrand of the strip** is the sum over the colours of the marks of the integrand of the state. -/
theorem integrand_strip (inv : StateInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds])
    (hm₁ : markOne ∈ st.verts.flatMap fun v => v.tree.leaves)
    (hm₂ : markTwo ∈ st.verts.flatMap fun v => v.tree.leaves) (κ ℓ : ℕ → ℕ)
    (hκ : ∀ n ∈ st.corners, κ n < Kt.q) :
    st.strip.frame.integrand Kt κ ℓ =
      ∑ c₁ : Fin Kt.q, ∑ c₂ : Fin Kt.q, st.frame.integrand Kt (markUpd κ c₁.val c₂.val) ℓ := by
  unfold Frame.integrand
  rw [vertexProd_strip inv hm₁ hm₂ κ ℓ hκ, regionProd_strip, outerVal_strip hp κ κ ℓ]
  have hh : st.strip.frame.hostProd Kt κ ℓ = st.frame.hostProd Kt κ ℓ := rfl
  rw [hh, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [hostProd_markUpd inv]
  congr 1
  exact (outerVal_strip hp κ κ ℓ).symm.trans (outerVal_strip hp κ _ ℓ)

/-- **The value of the strip** (one face piece, the marks read once on the outer reading): at any colours of the
marks, the sum of the values of the state over the colours `0, …, q-1` of the two marks. -/
theorem OState.value_strip (inv : StateInv Kt letters decs PM st) (hmk : st.MarksOnce) {ds : List D}
    (hp : st.pieces = [.face ds]) (m₁' m₂' : ℕ) :
    st.strip.value Kt m₁' m₂' = ∑ m₁ : Fin Kt.q, ∑ m₂ : Fin Kt.q, st.value Kt m₁.val m₂.val := by
  have hr : st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
    unfold Frame.outerReading
    show (match st.pieces with
      | [P] => afterMark (st.deco.pieceReading P) markOne
      | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
      | _ => []) = _
    rw [hp]
    rfl
  have hmem : ∀ k, (k = markOne ∨ k = markTwo) → k ∈ st.verts.flatMap fun v => v.tree.leaves := by
    intro k hk
    have h1 : k ∈ itemRights st.frame.outerReading := by
      rw [hmk.mem_iff]
      rcases hk with rfl | rfl <;> simp
    rw [hr] at h1
    obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp h1
    cases x with
    | inl _ => simp at hxk
    | inr j =>
        simp only [Sum.getRight?_inr, Option.some.injEq] at hxk
        subst hxk
        unfold afterMark at hx
        exact mark_mem_leaves inv hp (List.mem_rotate.mp hx)
  have hm₁ := hmem markOne (Or.inl rfl)
  have hm₂ := hmem markTwo (Or.inr rfl)
  have n₁ := mark_not_mem_corners inv (Or.inl rfl)
  have n₂ := mark_not_mem_corners inv (Or.inr rfl)
  show sumVars (fun _ => Kt.q) st.corners
      (fun κ => sumVars (st.strip.frame.ldim Kt) st.legs (fun ℓ => st.strip.frame.integrand Kt κ ℓ) (fun _ => 0))
      (markBase m₁' m₂') = _
  rw [sumVars_congr_lt (fun _ => Kt.q) st.corners _ (fun κ => ∑ c₁ : Fin Kt.q, ∑ c₂ : Fin Kt.q,
      sumVars (st.frame.ldim Kt) st.legs (fun ℓ => st.frame.integrand Kt (markUpd κ c₁.val c₂.val) ℓ) (fun _ => 0))
      (markBase m₁' m₂') fun κ hκ => by
        rw [sumVars_congr _ _ _ _ _ fun ℓ => integrand_strip inv hp hm₁ hm₂ κ ℓ hκ, sumVars_sum]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [sumVars_sum]
        rfl]
  rw [sumVars_sum]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [sumVars_sum]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  show _ = sumVars (fun _ => Kt.q) st.corners
      (fun κ => sumVars (st.frame.ldim Kt) st.legs (fun ℓ => st.frame.integrand Kt κ ℓ) (fun _ => 0))
      (markBase c₁.val c₂.val)
  rw [markBase_eq c₁.val c₂.val m₁' m₂', sumVars_update_out _ _ _ _ _ _ n₂,
    sumVars_update_out _ _ _ _ _ _ n₁]
  rfl

end Value

end SymPlGH.Decision.Even.Open
