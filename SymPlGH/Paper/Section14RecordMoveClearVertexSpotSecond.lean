module

public import SymPlGH.Paper.Section14RecordMoveClearVertexSpotOfState
public import SymPlGH.Paper.Section14RecordMoveClearVertexCounts

/-!
# The place of a second clearing at another vertex (proof of Theorem 14.10, `Clearing`; Lemma 14.23)

The clearing at the black corner `x` replaces the tree of the vertex of `x` only; it keeps the place in the list of
vertex trees found at every dart (`hubIndex_clearVertex`), and the tree found at a dart `y` of another vertex is the
old one, in normal form when the trees of the record are (`hubNormal_clearVertex`). So the place of a clearing at
`y` after the clearing at `x` holds whenever the cleared record describes an unmarked open state
(`clearSpot_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The first place of a list where a test holds does not change when an entry is replaced by one with the same
answer to the test. -/
theorem findIdx_set_same {α : Type} (p : α → Bool) :
    ∀ (l : List α) (i : ℕ) (a : α) (hi : i < l.length), p a = p l[i] → (l.set i a).findIdx p = l.findIdx p
  | [], _, _, hi, _ => absurd hi (by simp)
  | b :: l, 0, a, _, h => by
    simp only [List.set_cons_zero, List.findIdx_cons]
    simp only [List.getElem_cons_zero] at h
    rw [h]
  | b :: l, i + 1, a, hi, h => by
    simp only [List.set_cons_succ, List.findIdx_cons]
    rw [findIdx_set_same p l i a (by simpa using hi) (by simpa using h)]

section Second

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {S : OState Dt}

/-- A vertex tree found at a dart has its root on the rotation cycle of that dart. -/
theorem hub_sameCycle (hD : DenotesE Kt K r nm e S) {j : ℕ} (hj : j < r.vertexTrees.length) :
    ∃ u : Dt, (r.vertexTrees[j]).1 = (e u).val ∧
      ∀ y : Dt, r.graph.sameVertex (r.vertexTrees[j]).1 (e y).val = true ↔ S.S.left.SameCycle u y := by
  obtain ⟨-, ⟨hL, -, -, -, -, ⟨vs, -, hvF⟩, -⟩, -⟩ := hD
  have hF := List.forall₂_iff_get.mp hvF
  have hj' : j < vs.length := hF.1 ▸ hj
  have hFj := hF.2 j hj' hj
  simp only [List.get_eq_getElem] at hFj
  refine ⟨vs[j].root, hFj.1.symm, fun y => ?_⟩
  rw [← hFj.1]
  exact sameVertex_iff hL _ _

/-- **The clearing keeps the place of the vertex tree found at every dart.** -/
theorem hubIndex_clearVertex (hD : DenotesE Kt K r nm e S) (x y : Dt) :
    (r.clearVertex (e x).val).hubIndex (e y).val = r.hubIndex (e y).val := by
  cases hd : r.clearData (e x).val with
  | none =>
    have h : r.clearVertex (e x).val = r := by unfold Record.clearVertex; rw [hd]
    rw [h]
  | some val =>
    obtain ⟨ρ', ch, gp, ws⟩ := val
    obtain ⟨hi, -, -, -⟩ := Record.clearData_some hd
    obtain ⟨hvt, -⟩ := Record.clearVertex_some hd
    unfold Record.hubIndex
    rw [hvt, Record.clearVertex_graph]
    refine findIdx_set_same _ _ _ _ hi ?_
    obtain ⟨u, hu₁, hu₂⟩ := hub_sameCycle hD hi
    have hux : S.S.left.SameCycle u x := (hu₂ x).mp (List.findIdx_getElem (w := hi))
    simp only
    have e₁ := sameVertex_iff (r := r) (st := S) hD.2.1.1 x y
    have e₂ := hu₂ y
    rw [Bool.eq_iff_iff, e₁, e₂]
    exact ⟨fun h => hux.trans h, fun h => hux.symm.trans h⟩

/-- **After the clearing at `x`, the tree found at a dart `y` of another vertex is in normal form or dead** when the
trees of the record are. -/
theorem hubNormal_clearVertex (hD : DenotesE Kt K r nm e S) (hN : r.TreesNormal) {x y : Dt}
    (hxy : ¬ S.S.left.SameCycle x y) :
    ∀ hi : (r.clearVertex (e x).val).hubIndex (e y).val < (r.clearVertex (e x).val).vertexTrees.length,
      ((r.clearVertex (e x).val).vertexTrees[(r.clearVertex (e x).val).hubIndex (e y).val]'hi).2.VertexNormal := by
  intro hi
  have hidx := hubIndex_clearVertex hD x y
  have hmem : ∀ (L : List (ℕ × RTree)) (k : ℕ) (hk : k < L.length), (∀ w ∈ L, w.2.VertexNormal) →
      (L[k]'hk).2.VertexNormal := fun L k hk h => h _ (List.getElem_mem hk)
  cases hd : r.clearData (e x).val with
  | none =>
    have h : r.clearVertex (e x).val = r := by unfold Record.clearVertex; rw [hd]
    have key : ∀ (L : List (ℕ × RTree)) (k : ℕ) (hk : k < L.length), L = r.vertexTrees → (L[k]'hk).2.VertexNormal := by
      intro L k hk hL
      subst hL
      exact hN.mem _ (by simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨_, List.getElem_mem hk, rfl⟩)
    exact key _ _ hi (by rw [h])
  | some val =>
    obtain ⟨ρ', ch, gp, ws⟩ := val
    obtain ⟨hxi, -, -, -⟩ := Record.clearData_some hd
    obtain ⟨hvt, -⟩ := Record.clearVertex_some hd
    have hyi : r.hubIndex (e y).val < r.vertexTrees.length := by
      have := hi; rw [hidx, hvt, List.length_set] at this; exact this
    have hne : r.hubIndex (e y).val ≠ r.hubIndex (e x).val := by
      intro heq
      obtain ⟨u, -, hu₂⟩ := hub_sameCycle hD hxi
      have hux : S.S.left.SameCycle u x := (hu₂ x).mp (List.findIdx_getElem (w := hxi))
      have huy : S.S.left.SameCycle u y := by
        refine (hu₂ y).mp ?_
        have := List.findIdx_getElem (w := hyi)
        simp only [Record.hubIndex] at heq
        simp only [Record.hubIndex, heq] at this ⊢
        exact this
      exact hxy (hux.symm.trans huy)
    have key : ∀ (L : List (ℕ × RTree)) (k : ℕ) (hk : k < L.length),
        L = r.vertexTrees.set (r.hubIndex (e x).val) ((e x).val,
          RTree.collapse (ch.dropWhile fun t => t.cornerNames.isEmpty)) →
        k = r.hubIndex (e y).val → (L[k]'hk).2.VertexNormal := by
      intro L k hk hL hk'
      subst hL hk'
      rw [List.getElem_set_ne (Ne.symm hne)]
      exact hN.mem _ (by simp only [Record.trees, List.mem_append, List.mem_map]; exact .inl ⟨_, List.getElem_mem hyi, rfl⟩)
    exact key _ _ hi hvt hidx

/-- **The place of a second clearing at a dart `y` of another vertex** (proof of Theorem 14.10, `Clearing`): after the
clearing at `x` of a record in normal form describing the state `S`, when the cleared record describes an unmarked open
state `S₁` (with an enumeration of the darts agreeing with that of `S`), and `y` is a black corner of a vertex of
`S₁`, the clearing at `y` has its place. -/
theorem clearSpot_clearVertex (hD : DenotesE Kt K r nm e S) (hN : r.TreesNormal) {x y : Dt}
    (hxy : ¬ S.S.left.SameCycle x y) {nm₁ : Naming} {e₁ : Dt ≃ Fin (r.clearVertex (e x).val).graph.count}
    (he : ∀ d, (e₁ d).val = (e d).val) {S₁ : OState Dt} (hu₁ : UInv Kt letters decs PM S₁)
    (hD₁ : DenotesE Kt K (r.clearVertex (e x).val) nm₁ e₁ S₁) (hI₁ : StageInv K letters (r.clearVertex (e x).val))
    {v : VRec Dt} (hv : v ∈ S₁.verts) (hy : y ∈ v.root :: v.ds) (hyb : S₁.black y = true) :
    ClearSpot (r.clearVertex (e x).val) (e y).val := by
  have h := clearSpot_of_denotesE hu₁ hD₁ hI₁ hv hy hyb (by rw [he]; exact hubNormal_clearVertex hD hN hxy)
  rwa [he] at h

end Second

end SymPlGH.Paper.Section14Record
