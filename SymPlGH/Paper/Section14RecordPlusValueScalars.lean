module

public import SymPlGH.Paper.Section14RecordPlusValueFold
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# Every fixed scalar is taken out once (Section 14.10, 'The expansion of the closed diagram')

"A sub-expression occurs in the expression once." From the invariants of the records of the run: every node is
referred to at most once (`RefsLinear`), refers to earlier nodes (`ExprsBackward`), no node refers to the content of a
face (`ContentsFree`), and every `scalar` node lies below the content of a face (`ScalarsReached`). The nodes below the
content are visited once each (`below_nodup`), and the fixed scalars below the content are those of the nodes visited
(`scalarsBelow_eq_below`), each once among the `scalar` nodes below it (`scalarsOnce_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The fixed scalar that a node itself takes out. -/
def ENode.emit : ENode → List ℕ
  | .scalar c _ => [c]
  | _ => []

theorem ENode.scalars_eq (e : ENode) (env : ℕ → List ℕ) : e.scalars env = e.emit ++ e.refs.flatMap env := by
  cases e <;> simp [ENode.scalars, ENode.emit, ENode.refs]

variable {r : Record}

/-- The nodes that a node refers to, by address. -/
abbrev Record.refsAt (r : Record) (j : ℕ) : List ℕ := (r.exprs.getD j (.cup 0)).refs

/-- The scalar that the node at an address takes out. -/
abbrev Record.emitAt (r : Record) (j : ℕ) : List ℕ := (r.exprs.getD j (.cup 0)).emit

theorem below_succ_perm (r : Record) : ∀ (f i : ℕ),
    (r.below (f + 1) i).Perm (i :: (r.below f i).flatMap r.refsAt)
  | 0, i => by simp [Record.below]
  | f + 1, i => by
      show (i :: (r.refsAt i).flatMap (r.below (f + 1))).Perm (i :: (r.below (f + 1) i).flatMap r.refsAt)
      refine List.Perm.cons i ?_
      have hb : r.below (f + 1) i = i :: (r.refsAt i).flatMap (r.below f) := rfl
      rw [hb, List.flatMap_cons, List.flatMap_assoc]
      refine (List.Perm.flatMap_left (r.refsAt i) (fun j _ => below_succ_perm r f j)).trans ?_
      simpa only [List.map_id, id] using (List.map_append_flatMap_perm (r.refsAt i) id
        (fun j => (r.below f j).flatMap r.refsAt)).symm

theorem getD_exprs {j : ℕ} (hj : j < r.exprs.length) (d : ENode) : r.exprs.getD j d = r.exprs[j] :=
  List.getD_eq_getElem _ _ hj

theorem refsAt_eq {j : ℕ} (hj : j < r.exprs.length) : r.refsAt j = (r.exprs[j]).refs := by
  unfold Record.refsAt; rw [getD_exprs hj]

theorem below_le (hB : r.ExprsBackward) : ∀ (f i : ℕ), i < r.exprs.length → ∀ j ∈ r.below f i, j ≤ i
  | 0, _, _, j, hj => by simp [Record.below] at hj
  | f + 1, i, hi, j, hj => by
      have hb : r.below (f + 1) i = i :: (r.refsAt i).flatMap (r.below f) := rfl
      rw [hb, List.mem_cons, List.mem_flatMap] at hj
      rcases hj with rfl | ⟨k, hk, hjk⟩
      · exact le_refl _
      · rw [refsAt_eq hi] at hk
        have hki := hB i hi k hk
        exact le_trans (below_le hB f k (by omega) j hjk) (by omega)

theorem map_getD_range (d : ENode) : (List.range r.exprs.length).map (fun j => r.exprs.getD j d) = r.exprs := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    rw [List.getElem_map, List.getElem_range, getD_exprs h2]

theorem flatMap_range_refs : (List.range r.exprs.length).flatMap r.refsAt = r.exprs.flatMap ENode.refs := by
  conv_rhs => rw [← map_getD_range (r := r) (.cup 0)]
  rw [List.flatMap_map]

theorem flatMap_range_emit : (List.range r.exprs.length).flatMap r.emitAt = r.exprs.flatMap ENode.emit := by
  conv_rhs => rw [← map_getD_range (r := r) (.cup 0)]
  rw [List.flatMap_map]

/-- **The nodes below the content of a face are visited once each.** -/
theorem below_nodup (hL : r.RefsLinear) (hB : r.ExprsBackward) {u : ℕ} (hu : u < r.exprs.length)
    (hfree : u ∉ r.exprs.flatMap ENode.refs) : ∀ f, (r.below f u).Nodup
  | 0 => by simp [Record.below]
  | f + 1 => by
      have ih := below_nodup hL hB hu hfree f
      have hT : (r.exprs.flatMap ENode.refs).Nodup := List.nodup_iff_count_le_one.mpr hL
      have hsub : r.below f u ⊆ List.range r.exprs.length := fun j hj =>
        List.mem_range.mpr (by have := below_le hB f u hu j hj; omega)
      obtain ⟨U, hUp, hUs⟩ := ih.subperm hsub
      have h1 : (U.flatMap r.refsAt).Nodup := by
        have := hUs.flatMap r.refsAt
        rw [flatMap_range_refs] at this
        exact this.nodup hT
      have h2 : ((r.below f u).flatMap r.refsAt).Nodup := (hUp.flatMap_right r.refsAt).nodup_iff.mp h1
      have h3 : u ∉ (r.below f u).flatMap r.refsAt := by
        intro hm
        apply hfree
        obtain ⟨j, hj, hjm⟩ := List.mem_flatMap.mp hm
        have hjl : j < r.exprs.length := by have := below_le hB f u hu j hj; omega
        rw [refsAt_eq hjl] at hjm
        exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hjl, hjm⟩
      exact (below_succ_perm r f u).nodup_iff.mpr (List.nodup_cons.mpr ⟨h3, h2⟩)

/-- **The fixed scalars below a node are those that the nodes visited below it take out.** -/
theorem scalarsBelow_eq_below (hB : r.ExprsBackward) :
    ∀ (f i : ℕ), i < r.exprs.length → i < f → r.scalarsBelow i = (r.below f i).flatMap r.emitAt
  | 0, _, _, h => absurd h (by omega)
  | f + 1, i, hi, hf => by
      have hb : r.below (f + 1) i = i :: (r.refsAt i).flatMap (r.below f) := rfl
      rw [hb, List.flatMap_cons, List.flatMap_assoc, scalarsBelow_eq r i hi, ENode.scalars_eq]
      congr 1
      · unfold Record.emitAt; rw [getD_exprs hi]
      · rw [refsAt_eq hi]
        refine List.flatMap_congr fun j hj => ?_
        have hji := hB i hi j hj
        rw [if_pos hji]
        exact scalarsBelow_eq_below hB f j (by omega) (by omega)

theorem flatMap_filter_eq {D : List ℕ} {p : ℕ → Bool} {g : ℕ → List ℕ} (h : ∀ a ∈ D, p a = false → g a = []) :
    (D.filter p).flatMap g = D.flatMap g := by
  induction D with
  | nil => rfl
  | cons a D ih =>
      have ih' := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      by_cases hp : p a = true
      · simp [List.filter_cons, hp, ih']
      · have := h a List.mem_cons_self (by simpa using hp)
        simp [List.filter_cons, hp, ih', this]

theorem count_flatMap_emitAt (c : ℕ) : ∀ B : List ℕ,
    (B.flatMap r.emitAt).count c =
      (B.filter fun i => match r.exprs.getD i (.cup 0) with | .scalar c' _ => decide (c' = c) | _ => false).length
  | [] => rfl
  | a :: B => by
      rw [List.flatMap_cons, List.count_append, count_flatMap_emitAt c B, List.filter_cons]
      unfold Record.emitAt
      generalize r.exprs.getD a (.cup 0) = e
      cases e <;> simp [ENode.emit, List.count_singleton] <;> split_ifs <;> simp_all <;> omega

/-- **Every fixed scalar is taken out once** at a closed record of the run: the scalars below the content are those of
the `scalar` nodes below it, each once. -/
theorem scalarsOnce_of {root m : ℕ} (hB : r.ExprsBackward) (hcl : r.IsClosed root) (hroot : root < r.exprs.length)
    (hm : ∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < m) : r.ScalarsOnce root m := by
  have hsc : r.scalarsBelow root = (r.below (r.exprs.length + 1) root).flatMap r.emitAt :=
    scalarsBelow_eq_below hB (r.exprs.length + 1) root hroot (by omega)
  have hrootN : (r.faces.headD ([], [], 0)).2.2 = root := by simp [hcl.2.2.2]
  refine ⟨fun c hc => ?_, fun c _ => ?_⟩
  · rw [hsc] at hc
    obtain ⟨j, hj, hcj⟩ := List.mem_flatMap.mp hc
    have hjN : j < r.exprs.length := by
      have := below_le hB (r.exprs.length + 1) root hroot j hj; omega
    simp only [Record.emitAt, getD_exprs hjN] at hcj
    revert hcj
    generalize he : r.exprs[j] = e
    cases e <;> simp [ENode.emit]
    rintro rfl
    exact hm _ (he ▸ List.getElem_mem hjN) _ _ rfl
  · rw [hsc, count_flatMap_emitAt]
    unfold Record.scalarExponents
    rw [hrootN]
    rfl

/-- **The content of the plane of a closed record is a box on the empty string**: it is a node of the expressions,
and its value goes from the empty string to the empty string. -/
theorem root_facts {K : RecordKit} {root : ℕ} (hcl : r.IsClosed root) (hC : r.ContentItems K) (hT : r.WellTyped K) :
    root < r.exprs.length ∧ (nodeValue K r root).src = [] ∧ (nodeValue K r root).tgt = [] := by
  have hface : (([], [], root) : List ℕ × List (List RItem) × ℕ) ∈ r.faces := by rw [hcl.2.2.2]; simp
  obtain ⟨its, hL, hF⟩ := hC _ hface
  change r.exprLegs K root = some ([], its.flatten) at hL
  have hits : its = [] := by
    have : Record.faceReading (([], [], root) : List ℕ × List (List RItem) × ℕ) = [] := by
      simp [Record.faceReading]
    rw [this] at hF
    exact (List.forall₂_nil_left_iff.mp hF)
  subst hits
  have hroot : root < r.exprs.length := by
    by_contra h
    unfold Record.exprLegs at hL
    rw [legsFrom_eq, List.getD_eq_default _ _ (by rw [length_foldApp]; omega)] at hL
    cases hL
  obtain ⟨src, tgt, hL', hs, ht, -⟩ := hT root hroot
  rw [hL, Option.some.injEq, Prod.mk.injEq] at hL'
  obtain ⟨rfl, rfl⟩ := hL'
  exact ⟨hroot, by rw [← hs]; rfl, by rw [← ht]; rfl⟩

end SymPlGH.Paper.Section14Record
