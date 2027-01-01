module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesMatch
public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesState
public import SymPlGH.Decision.Even.Open.StateM2Trees

/-!
# The unshaded bigon on records: the white corners beside the leaf of the deleted `Q` (Theorem 14.10)

At the vertex of a root `ρ` the corners after the root alternate in colour. When the corner `kb = L⁻² ρ` is black and
the tree of the vertex reads, from its start, the legs `near`, the leaf `k` and the legs `far`, the white corner
`L⁻¹ ρ` holds exactly `near`, the black corner `kb` is named `k`, and the white corner `L⁻¹ kb` starts with `far`
(`vac_corner_segs`). A record tree with a crossing just above the corner leaf `k`, alone or as the first leg of an
equality tensor, reads its near legs, the leaf and its far legs from its start (`vac_items_of_shape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists of legs and leaves -/

/-- A list of legs only is the list of its legs. -/
theorem vac_eq_map_inl : ∀ {l : List SymPlGH.Decision.Even.Open.Item}, (∀ x ∈ l, ∃ n, x = Sum.inl n) → l = (itemLegs l).map Sum.inl
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨n, rfl⟩ := h x List.mem_cons_self
    have := vac_eq_map_inl fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [itemLegs, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons] at this ⊢
    exact congrArg _ this

/-- Two contours that start with legs and then a leaf agree on the legs, the leaf and the rest. -/
theorem vac_split_inl : ∀ (A B : List ℕ) {k c : ℕ} {P Q : List SymPlGH.Decision.Even.Open.Item},
    A.map Sum.inl ++ Sum.inr k :: P = B.map Sum.inl ++ Sum.inr c :: Q → A = B ∧ k = c ∧ P = Q
  | [], [], _, _, _, _, h => by
    simp only [List.map_nil, List.nil_append, List.cons.injEq, Sum.inr.injEq] at h
    exact ⟨rfl, h⟩
  | [], b :: B, _, _, _, _, h => by simp at h
  | a :: A, [], _, _, _, _, h => by simp at h
  | a :: A, b :: B, _, _, _, _, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := vac_split_inl A B h
    exact ⟨by rw [h₁], h₂, h₃⟩

/-- Legs read before the rest of a contour, against legs followed by nothing or a leaf, come first. -/
theorem vac_prefix_inl : ∀ (A B : List ℕ) {X Z : List SymPlGH.Decision.Even.Open.Item},
    A.map Sum.inl ++ X = B.map Sum.inl ++ Z → (Z = [] ∨ ∃ z Z', Z = Sum.inr z :: Z') →
      A.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) <+: B.map Sum.inl
  | [], _, _, _, _, _ => List.nil_prefix
  | a :: A, [], _, _, h, hZ => by
    rcases hZ with rfl | ⟨z, Z', rfl⟩ <;> simp at h
  | a :: A, b :: B, _, _, h, hZ => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.map_cons]
    exact (List.prefix_cons_inj _).mpr (vac_prefix_inl A B h hZ)

/-! ## The corners beside a black corner at a vertex -/

section Corners

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The white corners beside the black corner `kb = L⁻² ρ`** of the vertex of the root `ρ`, when its tree reads the
legs `near`, the leaf `k` and the legs `far` from its start. -/
theorem vac_corner_segs {t : OState Dt} (hu : UInv Kt letters decs PM t) {v : VRec Dt} (hv : v ∈ t.verts)
    (hkb : t.black (t.S.left⁻¹ (t.S.left⁻¹ v.root)) = true) {near far : List ℕ} {k : ℕ} {X : List SymPlGH.Decision.Even.Open.Item}
    (hit : v.tree.items = near.map Sum.inl ++ Sum.inr k :: (far.map Sum.inl ++ X)) :
    t.seg (t.S.left⁻¹ v.root) = near.map Sum.inl ∧ t.cname (t.S.left⁻¹ (t.S.left⁻¹ v.root)) = k ∧
      far.map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item) <+: t.seg (t.S.left⁻¹ (t.S.left⁻¹ (t.S.left⁻¹ v.root))) ∧
      t.S.left⁻¹ (t.S.left⁻¹ v.root) ≠ v.root := by
  have hmem : (v.root, v.ds) ∈ t.verts.map fun v => (v.root, v.ds) := List.mem_map_of_mem hv
  have cyc : IsCycleList t.S.left⁻¹ (v.root :: v.ds) := hu.records.vertCycle _ hmem
  have hρ : t.black v.root = true := hu.records.rootBlack _ hmem
  have h₁ : t.black (t.S.left⁻¹ v.root) = false := by
    rw [t.black_leftInv] at hkb
    simpa using hkb
  have hne₁ : t.S.left⁻¹ v.root ≠ v.root := fun e => by rw [e, hρ] at h₁; exact absurd h₁ (by decide)
  have hit₂ := hu.items v hv
  have hinr : Sum.inr k ∈ v.tree.items := by rw [hit]; simp
  by_cases hne₂ : t.S.left⁻¹ (t.S.left⁻¹ v.root) = v.root
  · exfalso
    have hds := cyc.cons_two hne₁ hne₂
    rw [hit₂, hds] at hinr
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      OState.cornerItems, h₁] at hinr
    obtain ⟨n, hn⟩ := hu.seg_legs _ h₁ _ hinr
    exact absurd hn (by simp)
  obtain ⟨rest, hds⟩ := cyc.cons_cons_cons hne₁ hne₂
  rw [hds] at cyc
  set kb := t.S.left⁻¹ (t.S.left⁻¹ v.root) with hkbdef
  have hsegA := vac_eq_map_inl (hu.seg_legs _ h₁)
  rw [hit₂, hds] at hit
  simp only [List.map_cons, List.flatten_cons, OState.cornerItems, h₁, hkb] at hit
  rw [hsegA] at hit
  simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hit
  obtain ⟨hA, hk, hrest⟩ := vac_split_inl _ _ hit.symm
  refine ⟨by rw [hsegA, hA], hk.symm, ?_, hne₂⟩
  rcases rest with _ | ⟨y, rest'⟩
  · simp only [List.map_nil, List.flatten_nil] at hrest
    have hf : far = [] := by
      rcases far with _ | ⟨a, far⟩
      · rfl
      · simp at hrest
    subst hf
    exact List.nil_prefix
  · have hy : t.S.left⁻¹ kb = y := by
      have := cyc.2.2 2 (by simp)
      have e : (2 + 1) % (v.root :: t.S.left⁻¹ v.root :: kb :: y :: rest').length = 3 :=
        Nat.mod_eq_of_lt (by simp)
      simp only [e] at this
      simpa using this
    have hyw : t.black y = false := by rw [← hy, t.black_leftInv, hkb]; rfl
    have hsegY := vac_eq_map_inl (hu.seg_legs _ hyw)
    simp only [List.map_cons, List.flatten_cons, OState.cornerItems, hyw, Bool.false_eq_true, ↓reduceIte]
      at hrest
    rw [hsegY] at hrest
    rw [hy, hsegY]
    refine vac_prefix_inl _ _ hrest ?_
    rcases rest' with _ | ⟨z, rest''⟩
    · left; simp
    · right
      have hz : t.S.left⁻¹ y = z := by
        have := cyc.2.2 3 (by simp)
        have e : (3 + 1) % (v.root :: t.S.left⁻¹ v.root :: kb :: y :: z :: rest'').length = 4 :=
          Nat.mod_eq_of_lt (by simp)
        simp only [e] at this
        simpa using this
      have hzb : t.black z = true := by rw [← hz, t.black_leftInv, hyw]; rfl
      refine ⟨t.cname z, (rest''.map t.cornerItems).flatten, ?_⟩
      simp [OState.cornerItems, hzb]

end Corners

/-! ## The record tree above the leaf -/

/-- **A record tree with a crossing just above the corner leaf `k`**, alone or as the first leg of an equality
tensor, reads the near legs of the crossing, the leaf and its far legs from its start. -/
theorem vac_items_of_shape (ws : WordProgram) (nm : Naming) {κ p k : ℕ} {b : Bool} {R : RTree}
    (hR : R = .crossing κ p b (.corner k) ∨ ∃ rest, R = .equality (.cons (.crossing κ p b (.corner k)) rest)) :
    ∃ X : List SymPlGH.Decision.Even.Open.Item, (R.toCTree ws nm).items =
      (names nm κ nearSide 0 (crossWord ws p b).length).map Sum.inl ++
        Sum.inr k :: ((names nm κ farSide 0 (crossWord ws p b).length).map Sum.inl ++ X) := by
  rcases hR with rfl | ⟨rest, rfl⟩
  · exact ⟨[], by simp [RTree.toCTree, CTree.items]⟩
  · refine ⟨(rest.toCForest ws nm).items, ?_⟩
    simp [RTree.toCTree, RForest.toCForest, CTree.items, CForest.items]

end SymPlGH.Paper.Section14Record
