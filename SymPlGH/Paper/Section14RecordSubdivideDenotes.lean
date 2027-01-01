module

public import SymPlGH.Paper.Section14RecordSubdivideFaces

/-!
# The denotation after the subdivision of an edge (proof of Lemma 14.11)

An unmarked open state is the diagram of a record, with the enumeration `e` of its darts, exactly when the state with
the edge of the white dart `a` subdivided (`OState.subdivide`) is the diagram of the record with the edge of the dart
`(e a)` subdivided (`Record.subdivide`, the corner names of the new vertices those of the state), with the enumeration
`Equiv.subdivide` (`denotesE_subdivide_iff`). The faces of the state are white: the dart `right a` lies on none of
them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

/-! ## Lists -/

theorem perm_map_exists {α β : Type} (g : α → β) (l' : List β) :
    ∀ (l : List α), l'.Perm (l.map g) → ∃ l₀ : List α, l₀.Perm l ∧ l₀.map g = l' := by
  classical
  induction l' with
  | nil =>
    intro l h
    have : l = [] := by simpa using h.symm.eq_nil
    exact ⟨[], by rw [this], rfl⟩
  | cons x xs ih =>
    intro l h
    have hx : x ∈ l.map g := h.subset (by simp)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hl : l.Perm (y :: l.erase y) := List.perm_cons_erase hy
    have h2 : (g y :: xs).Perm (g y :: (l.erase y).map g) := h.trans (by
      simpa using hl.map g)
    obtain ⟨l₀, h3, h4⟩ := ih (l.erase y) (List.Perm.cons_inv h2)
    exact ⟨y :: l₀, (h3.cons y).trans hl.symm, by simp [h4]⟩

theorem forall₂_imp_mem_lr {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ x ∈ l₁, ∀ y ∈ l₂, R x y → S x y) →
      List.Forall₂ S l₁ l₂
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, .cons h hs, H =>
    .cons (H x (by simp) y (by simp) h) (forall₂_imp_mem_lr hs fun a ha b hb => H a (by simp [ha]) b (by simp [hb]))

theorem forall₂_exists_left_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ y ∈ l₂, ∃ x ∈ l₁, R x y
  | [], [], _, y, hy => by simp at hy
  | x :: xs, y' :: ys, .cons h hs, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨x, by simp, h⟩
    · obtain ⟨z, hz, h'⟩ := forall₂_exists_left_of_mem hs y hy
      exact ⟨z, by simp [hz], h'⟩

theorem lookup_map_key {β : Type} (κ : ℕ → ℕ) (hκ : Function.Injective κ) (k : ℕ) :
    ∀ l : List (ℕ × β), (l.map fun s => (κ s.1, s.2)).lookup (κ k) = l.lookup k
  | [] => rfl
  | s :: l => by
    have : (κ k == κ s.1) = (k == s.1) := by
      by_cases h : k = s.1
      · rw [h]; simp
      · have h' : κ k ≠ κ s.1 := fun e => h (hκ e)
        simp [h, h']
    simp only [List.map_cons, List.lookup]
    rw [this, lookup_map_key κ hκ k l]

theorem lookup_map_key_none {β : Type} (κ : ℕ → ℕ) (y : ℕ) (hy : ∀ k, κ k ≠ y) :
    ∀ l : List (ℕ × β), (l.map fun s => (κ s.1, s.2)).lookup y = none
  | [] => rfl
  | s :: l => by
    have : (y == κ s.1) = false := by simpa using (hy s.1).symm
    simp only [List.map_cons, List.lookup]
    rw [this, lookup_map_key_none κ y hy l]

theorem subKey_injective (n b : ℕ) : Function.Injective (Record.subKey n b) := by
  intro k₁ k₂ h
  unfold Record.subKey Record.subShift at h
  split_ifs at h <;> omega

theorem subKey_ne_b (n b : ℕ) (hb : b < n) (k : ℕ) : Record.subKey n b k ≠ b := by
  unfold Record.subKey Record.subShift
  split_ifs <;> omega

theorem subKey_ne_new (n b : ℕ) (i : ℕ) (hi : 0 < i) (hi4 : i < 4) (k : ℕ) : Record.subKey n b k ≠ n + i := by
  unfold Record.subKey Record.subShift
  split_ifs <;> omega

theorem subKey_b (n b : ℕ) : Record.subKey n b b = n := by simp [Record.subKey]

theorem subKey_lt (n b k : ℕ) (hk : k < n) (hkb : k ≠ b) : Record.subKey n b k = k := by
  simp [Record.subKey, Record.subShift, hk, hkb]

/-! ## The vertices -/

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {a : Dt}
variable {cn : ℕ}

/-- A vertex of the state as a vertex after the subdivision. -/
def subVert (v : VRec Dt) : VRec (Dt ⊕ Fin 4) := ⟨.inl v.root, v.ds.map .inl, v.tree⟩

theorem subdivide_verts : (st.subdivide a cn).verts = st.verts.map subVert ++
    [⟨.inr 1, [.inr 0], .copy .nil⟩, ⟨.inr 3, [.inr 2], .copy .nil⟩] := rfl

theorem matches_copy_nil_equality (s : Bool) :
    CTree.Matches Kt s (.copy .nil) ((RTree.equality .nil).toCTree r.program nm) := by
  have h : (RTree.equality .nil).toCTree r.program nm = .copy .nil := by
    simp [RTree.toCTree, RForest.toCForest]
  rw [h]
  refine ⟨⟨rfl, rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  show CTree.Merged (.copy .nil) (CForest.clean .nil).collapse
  exact .copy _ _ .nil

/-- The conjunct of the vertices. -/
def VertsMatch (Kt : OpenKit) (r : Record) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
    (e : D ≃ Fin m) (st : OState D) : Prop :=
  ∃ vs : List (VRec D), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec D) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
    vs r.vertexTrees

theorem vertsMatch_subdivide_iff (c : ℕ) :
    VertsMatch Kt r nm e st ↔ VertsMatch Kt (r.subdivide (e a).val c) nm e.subdivide (st.subdivide a cn) := by
  constructor
  · rintro ⟨vs, hp, hf⟩
    refine ⟨vs.map subVert ++ [⟨.inr 1, [.inr 0], .copy .nil⟩, ⟨.inr 3, [.inr 2], .copy .nil⟩],
      ?_, ?_⟩
    · rw [subdivide_verts]; exact (hp.map _).append_right _
    · show List.Forall₂ _ _ (r.vertexTrees ++ _)
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff]
        exact forall₂_imp_mem_lr hf fun v _ w _ h => ⟨by simpa [subVert] using h.1, h.2⟩
      · refine .cons ⟨by simp, matches_copy_nil_equality _⟩ (.cons ⟨by simp, matches_copy_nil_equality _⟩ .nil)
  · rintro ⟨vs', hp, hf⟩
    have hf' : List.Forall₂ _ vs' (r.vertexTrees ++ _) := hf
    have hlen := hf'.length_eq
    have h1 := List.forall₂_take r.vertexTrees.length hf'
    have h2 := List.forall₂_drop r.vertexTrees.length hf'
    rw [List.take_left' rfl] at h1
    rw [List.drop_left' rfl] at h2
    obtain ⟨x, y, hxy⟩ : ∃ x y, vs'.drop r.vertexTrees.length = [x, y] := by
      obtain ⟨x, u, -, hu, hxu⟩ := List.forall₂_cons_right_iff.1 h2
      obtain ⟨y, u', -, hu', hyu⟩ := List.forall₂_cons_right_iff.1 hu
      rw [List.forall₂_nil_right_iff] at hu'
      exact ⟨x, y, by rw [hxu, hyu, hu']⟩
    rw [hxy] at h2
    obtain ⟨hx, -⟩ := List.forall₂_cons.1 h2
    obtain ⟨hy, -⟩ := List.forall₂_cons.1 (List.forall₂_cons.1 h2).2
    have hroot : ∀ (z : VRec (Dt ⊕ Fin 4)) (i : Fin 4), (e.subdivide z.root).val = r.graph.count + i.val →
        z.root = .inr i := by
      intro z i h
      apply e.subdivide.injective
      apply Fin.ext
      rw [h]; simp
    have hx' : x.root = .inr 1 := hroot x 1 (by rw [hx.1]; rfl)
    have hy' : y.root = .inr 3 := hroot y 3 (by rw [hy.1]; rfl)
    have hsplit : vs' = vs'.take r.vertexTrees.length ++ [x, y] := by
      rw [← hxy, List.take_append_drop]
    rw [subdivide_verts] at hp
    have hmem : ∀ z ∈ vs', z.root = .inr 1 ∨ z.root = .inr 3 →
        z = ⟨.inr 1, [.inr 0], .copy .nil⟩ ∨ z = ⟨.inr 3, [.inr 2], .copy .nil⟩ := by
      intro z hz hr
      have := hp.subset hz
      rw [List.mem_append] at this
      rcases this with h | h
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
        rcases hr with h | h <;> simp [subVert] at h
      · simpa using h
    have hxm : x ∈ vs' := by rw [hsplit]; simp
    have hym : y ∈ vs' := by rw [hsplit]; simp
    have hxe : x = ⟨.inr 1, [.inr 0], .copy .nil⟩ := by
      rcases hmem x hxm (.inl hx') with h | h
      · exact h
      · rw [h] at hx'; simp at hx'
    have hye : y = ⟨.inr 3, [.inr 2], .copy .nil⟩ := by
      rcases hmem y hym (.inr hy') with h | h
      · rw [h] at hy'; simp at hy'
      · exact h
    rw [hsplit, hxe, hye] at hp
    have hp' := List.perm_append_right_iff _ |>.1 hp
    obtain ⟨vs, hvs, hvm⟩ := perm_map_exists subVert _ _ hp'
    refine ⟨vs, hvs, ?_⟩
    rw [← hvm, List.forall₂_map_left_iff] at h1
    exact forall₂_imp_mem_lr h1 fun v _ w _ h => ⟨by simpa [subVert] using h.1, h.2⟩

theorem vertsMatch_roots (h : VertsMatch Kt r nm e st) : ∀ w ∈ r.vertexTrees, w.1 < r.graph.count := by
  obtain ⟨vs, -, hf⟩ := h
  intro w hw
  obtain ⟨v, -, hv⟩ := forall₂_exists_left_of_mem hf w hw
  rw [← hv.1]; exact (e v.root).isLt

/-! ## The fringes -/

/-- The conjunct of the fringes. -/
def FringesMatch (Kt : OpenKit) (r : Record) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
    (e : D ≃ Fin m) (st : OState D) : Prop :=
  ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes d)
    ((r.stretches.lookup (e d).val).getD [])

theorem fringesMatch_subdivide_iff (c : ℕ) (hb : r.subB (e a).val = (e (st.S.right a)).val) :
    FringesMatch Kt r nm e st ↔
      FringesMatch Kt (r.subdivide (e a).val c) nm e.subdivide (st.subdivide a cn) := by
  have hbn : (e (st.S.right a)).val < r.graph.count := (e _).isLt
  have hst : (r.subdivide (e a).val c).stretches =
      r.stretches.map fun s => (Record.subKey r.graph.count (e (st.S.right a)).val s.1, s.2) := by
    simp only [Record.subdivide, hb]
  have hl_old : ∀ x : Dt, x ≠ st.S.right a →
      ((r.subdivide (e a).val c).stretches.lookup (e x).val) = r.stretches.lookup (e x).val := by
    intro x hx
    have hxb : (e x).val ≠ (e (st.S.right a)).val := fun h => hx (e.injective (Fin.ext h))
    rw [hst]
    conv_lhs => rw [← subKey_lt r.graph.count (e (st.S.right a)).val _ (e x).isLt hxb]
    exact lookup_map_key _ (subKey_injective _ _) _ _
  have hl_b : (r.subdivide (e a).val c).stretches.lookup (e (st.S.right a)).val = none := by
    rw [hst]; exact lookup_map_key_none _ _ (subKey_ne_b r.graph.count (e (st.S.right a)).val hbn) _
  have hl_n : (r.subdivide (e a).val c).stretches.lookup r.graph.count = r.stretches.lookup (e (st.S.right a)).val := by
    rw [hst]
    have h0 := subKey_b r.graph.count (e (st.S.right a)).val
    conv_lhs => arg 1; rw [← h0]
    exact lookup_map_key _ (subKey_injective r.graph.count (e (st.S.right a)).val) _ _
  have hl_new : ∀ i : ℕ, 0 < i → i < 4 → (r.subdivide (e a).val c).stretches.lookup (r.graph.count + i) = none := by
    intro i hi hi4
    rw [hst]; exact lookup_map_key_none _ _ (subKey_ne_new r.graph.count (e (st.S.right a)).val i hi hi4) _
  constructor
  · intro h d
    rcases d with x | i
    · rw [subdivide_fringes, Equiv.subdivide_inl]
      by_cases hx : x = st.S.right a
      · subst hx
        simp only [OState.subFringes, if_pos rfl]
        rw [hl_b]; exact .nil
      · simp only [OState.subFringes, if_neg hx]
        rw [hl_old x hx]; exact h x
    · rw [subdivide_fringes, Equiv.subdivide_inr]
      fin_cases i
      · simp only [OState.subFringes]
        simp only [Fin.zero_eta, Fin.isValue, if_true, Fin.val_zero, Nat.add_zero]
        rw [hl_n]; exact h (st.S.right a)
      · simp only [OState.subFringes]
        rw [hl_new 1 (by omega) (by omega)]; simp
      · simp only [OState.subFringes]
        rw [hl_new 2 (by omega) (by omega)]; simp
      · simp only [OState.subFringes]
        rw [hl_new 3 (by omega) (by omega)]; simp
  · intro h x
    by_cases hx : x = st.S.right a
    · subst hx
      have := h (.inr 0)
      rw [subdivide_fringes, Equiv.subdivide_inr] at this
      simp only [OState.subFringes] at this
      simp only [Fin.zero_eta, Fin.isValue, if_true, Fin.val_zero, Nat.add_zero] at this
      rw [hl_n] at this; exact this
    · have := h (.inl x)
      rw [subdivide_fringes, Equiv.subdivide_inl] at this
      simp only [OState.subFringes, if_neg hx] at this
      rw [hl_old x hx] at this; exact this

end SymPlGH.Paper.Section14Record
