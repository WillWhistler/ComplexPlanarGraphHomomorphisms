module

public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeafSteps
public import SymPlGH.Paper.Section14RecordMoveSizeShadedLeafTrees
public import SymPlGH.Paper.Section14RecordMoveSizeShaded

/-!
# The numbers written by the shaded doubled leaf (proof of Lemma 14.23)

The lists the shaded doubled leaf walks have at most `I` items (the entries of the face of the leaf), `2 T` items
(the stretches) or `14 T + 6` items (the contours of the closed trees), for `T` nodes of trees and `I` items of the
readings (`stretchItemsOf_lookup_le`, `closedWith_contour_le`). So, for a program of at most `L` nodes after the
move, its new nodes of the expressions have their free numbers at most `slX` and their detached trees at most `A`
nodes, when `A` bounds the nodes of the closed trees it boxes (`shadedLeafOpAt_exprs`), and the other parts of the
record are bounded by those of the record: the dart code `ubCode`, one more form, the faces kept or one, the trees
those of the record and the tree of the hub (`shadedLeafOpAt_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A step whose start already has a program of more than `L` nodes grows the record for every property. -/
theorem Grows.of_long {L : ℕ} {P Q : ENode → Prop} {s s' : Record} (g : Grows L Q s s')
    (h : L < s.program.length) : Grows L P s s' := by
  obtain ⟨⟨m, hm⟩, f, l, e, -⟩ := g
  refine ⟨⟨m, hm⟩, f, l, e, fun hL => absurd hL ?_⟩
  rw [hm, List.length_append]; omega

theorem Grows.extract {L : ℕ} {P : ENode → Prop} {r s₀ s : Record} (g : Grows L P s₀ s)
    (hL : s.program.length ≤ L) (he : s₀.exprs = r.exprs) :
    ∃ l, s.exprs = r.exprs ++ l ∧ (∀ e ∈ l, P e) ∧ s₀.program.length ≤ s.program.length := by
  have hp := g.program_length_le
  obtain ⟨-, -, l, e, hP⟩ := g
  exact ⟨l, by rw [e, he], hP hL, hp⟩

theorem stretchItemsOf_length_le_nodes (fs : List (Bool × RTree)) :
    (stretchItemsOf fs).length ≤ 2 * (fs.map fun f => f.2.nodes).sum := by
  induction fs with
  | nil => simp [stretchItemsOf]
  | cons f fs ih =>
      have := ritems_length_le f.2
      simp only [stretchItemsOf, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem stretchItemsOf_lookup_le (r : Record) (e : ℕ) :
    (stretchItemsOf ((r.stretches.lookup e).getD [])).length ≤ 2 * r.treeNodes :=
  (stretchItemsOf_length_le_nodes _).trans (by have := sum_nodes_lookup_le r e; omega)

theorem closedWith_contour_le (t g : RTree) : (closedWith t g).contour.length ≤ 2 * (t.nodes + g.nodes) := by
  have h₁ := ritems_length_le t
  have h₂ := ritems_length_le g
  have e₁ := RTree.contour_length t
  have e₂ := RTree.contour_length g
  simp only [closedWith, RTree.contour, RForest.contour, List.length_append, List.length_nil]
  omega

theorem slStubCups_le (ws : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) :
    ∀ c ∈ slStubCups ws t₀ stubs, c.2.1 ≤ t₀.contour.length * 2 ^ ws.length := by
  intro c hc
  unfold slStubCups at hc
  simp only [List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact (slLetters_le ws _).trans (Nat.mul_le_mul_right _ (by simp))

/-- The bound of the free numbers written by the shaded doubled leaf. -/
abbrev slX (r : Record) (d Y Wb A L : ℕ) : ℕ :=
  Wb + (10 * r.items + 40 * r.treeNodes + 21) * 2 ^ L + 6 * Y + 6 * (r.sbParts d).sLL.2.length + 120 * sbN r +
    5 * A + 33

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The retirement of a closed tree grows the record**, the bounds of its letters needed only when the program it
starts from has at most `L` nodes. -/
theorem slRetire_grows' {X A L : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ X) (hR : ∀ R L Q, ops.rotConst R L Q ≤ X)
    (hT : ∀ R₁ L₁ R₂ L₂, OptBank bank true R₁ → OptBank bank false L₁ → OptBank bank true R₂ →
      OptBank bank false L₂ → ops.gatherTag R₁ L₁ R₂ L₂ ≤ X) (hG : ∀ R₁ L₁ R₂ L₂, ops.gatherConst R₁ L₁ R₂ L₂ ≤ X)
    (hu : ops.unitTag ≤ X) (hq : ops.qConst ≤ X) (h2 : 2 ^ L ≤ X) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree)
    (N : ℕ) (hb : ops.baseTag N ≤ X) (hsc : scale N ≤ X) (hN : N ≤ X) (ht : AllLe X t.code) (htn : t.nodes ≤ A)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) (hrb : rf.2.Banked bank) (hNb : bank s N)
    (hpos : rf.1.program.length ≤ L → nX + t₀.contour.length * 2 ^ L + V.length * 2 ^ L ≤ X) :
    Grows L (ENode.SizeOK X A) rf.1 (slRetire ops scale s t t₀ N stubs V nX cf rf).1 := by
  by_cases hL : rf.1.program.length ≤ L
  · have hp := hpos hL
    have h2L := Nat.pow_le_pow_right (n := 2) (by norm_num) hL
    refine slRetire_grows ops hW hR hT hG hu hq h2 scale s t t₀ N hb hsc hN ht htn stubs V nX cf rf hrb hNb
      (fun c hc => (slStubCups_le _ _ _ c hc).trans (le_trans (Nat.mul_le_mul_left _ h2L) (by omega))) ?_
    have := slLetters_le rf.1.program t₀.contour
    have := Nat.mul_le_mul_left t₀.contour.length h2L
    have : slLetters rf.1.program t₀.contour - slLetters rf.1.program V ≤ slLetters rf.1.program t₀.contour :=
      Nat.sub_le _ _
    omega
  · -- the bounds of the letters are void: take them as large as needed
    refine Grows.of_long (Q := ENode.SizeOK (X + nX + t₀.contour.length * 2 ^ rf.1.program.length +
      ((slStubCups rf.1.program t₀ stubs).map fun c => c.2.1).sum + V.length * 2 ^ L) A) ?_ (by omega)
    refine slRetire_grows ops (fun s Q b => (hW s Q b).trans (by omega)) (fun R L Q => (hR R L Q).trans (by omega))
      (fun _ _ _ _ a b c e => (hT _ _ _ _ a b c e).trans (by omega)) (fun _ _ _ _ => (hG _ _ _ _).trans (by omega))
      (hu.trans (by omega)) (hq.trans (by omega)) (h2.trans (by omega)) scale s t t₀ N (hb.trans (by omega))
      (hsc.trans (by omega)) (hN.trans (by omega)) (ht.mono (by omega)) htn stubs V nX cf rf hrb hNb
      (fun c hc => le_trans (List.le_sum_of_mem (List.mem_map_of_mem (f := fun c => c.2.1) hc)) (by omega)) ?_
    have := slLetters_le rf.1.program t₀.contour
    have : slLetters rf.1.program t₀.contour - slLetters rf.1.program V ≤ slLetters rf.1.program t₀.contour :=
      Nat.sub_le _ _
    omega

theorem getD_length_le_sum {α : Type} (l : List (List α)) (k : ℕ) : (l.getD k []).length ≤ (l.map List.length).sum := by
  by_cases h : k < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem take_flatten_le {α : Type} (l : List (List α)) (k : ℕ) :
    ((l.take k).reverse.flatten).length ≤ (l.map List.length).sum := by
  rw [List.length_flatten, List.map_reverse, List.sum_reverse]
  exact (List.take_sublist _ _).map _ |>.sum_le_sum (fun _ _ => Nat.zero_le _)

theorem drop_dropLast_dropLast_sum_le {α : Type} (l : List (List α)) :
    ((((l.drop 1).dropLast).dropLast).map List.length).sum ≤ (l.map List.length).sum := by
  have h₁ : ((((l.drop 1).dropLast).dropLast).map List.length).sum ≤ (((l.drop 1).dropLast).map List.length).sum :=
    (List.dropLast_sublist _).map _ |>.sum_le_sum (fun _ _ => Nat.zero_le _)
  have h₂ := drop_dropLast_sum_le l
  omega

variable {K : RecordKit} {r : Record}

theorem sl_vu_nodes (d : ℕ) (s : Bool) :
    (if s then (r.slParts d).vy else (r.slParts d).vx).1.2.nodes ≤ r.treeNodes + 2 := by
  have h₁ := sb_vx_nodes (r := r) d
  have h₂ := sb_vy_nodes (r := r) d
  cases s
  · exact h₁
  · exact h₂

theorem sl_gu_nodes (d : ℕ) (s : Bool) :
    (if s then (r.slParts d).yg else (r.slParts d).xg).nodes ≤ 6 * r.treeNodes + 2 := by
  have h₁ := sb_xg_nodes (r := r) d
  have h₂ := sb_yg_nodes (r := r) d
  cases s
  · show (r.sbParts d).xg.nodes ≤ _; omega
  · show (r.sbParts d).yg.nodes ≤ _; omega

theorem sl_contour_le (d : ℕ) (s : Bool) :
    (closedWith (if s then (r.slParts d).vy else (r.slParts d).vx).1.2
      (if s then (r.slParts d).yg else (r.slParts d).xg)).contour.length ≤ 14 * r.treeNodes + 8 := by
  have := closedWith_contour_le (if s then (r.slParts d).vy else (r.slParts d).vx).1.2
    (if s then (r.slParts d).yg else (r.slParts d).xg)
  have := sl_vu_nodes (r := r) d s
  have := sl_gu_nodes (r := r) d s
  omega

theorem sl_contour_le' (d : ℕ) (s : Bool) :
    (closedWith (if s then (r.slParts d).vx else (r.slParts d).vy).1.2
      (if s then (r.slParts d).xg else (r.slParts d).yg)).contour.length ≤ 14 * r.treeNodes + 8 := by
  have := sl_contour_le (r := r) d (!s)
  cases s <;> simpa using this

end SymPlGH.Paper.Section14Record
