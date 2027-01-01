module

public import SymPlGH.Even.Direct.RecipeAnchorsMoves
public import SymPlGH.Even.Direct.Tag3.Tag3Anchor

/-!
# The shapes of the owners through the clearing of a white bigon

Theorem 14.10 and Lemmas 14.23 and 14.34. The owners of
written data are its old nodes: the corners, the COPY nodes and the physical material are coupon nodes
(`WrittenData.owner_mem_old`). A run of steps of the clearing keeps the old nodes, appends grouping junctions and
appends words to the program (`StepsRecord`), so it keeps the shapes of the owners
(`ReplayTable.StepsRecord.ownerShapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **The owners of written data are old nodes**: the corners, the COPY nodes and the physical material are coupon
nodes. -/
theorem WrittenData.owner_mem_old {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    ∀ v ∈ m.2.2, ∀ r, v.1 = .inr r → v ∈ old := by
  intro v hv r hr
  rcases List.mem_append.mp (W.nodes.subset hv) with hv | hv
  · exfalso
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · unfold LiveMap.corners at hv
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
          cases hr
        · unfold LiveMap.copies at hv
          obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
          cases hr
      · simp at hv
    · obtain ⟨l, hl, -⟩ := W.physical_off v hv
      rw [hl] at hr
      cases hr
  · exact hv

variable {X : T.FoldedExtraction} {listOne decoder : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
  {rail : Letter → Bool} {tl : ℕ}

/-- The shapes of the owners read the drawing only. -/
theorem RouteOwnerShapes.congr_fst {p p' : MacroState} (e : p'.1 = p.1)
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl p' := by
  unfold RouteOwnerShapes at hs ⊢
  rw [e]
  exact hs

/-- **A run of steps of the clearing keeps the shapes of the owners** (Section 14): the old nodes are kept,
grouping junctions are appended, and words are appended to the program. -/
theorem ReplayTable.StepsRecord.ownerShapes {ws : WordProgram} {e₀ b k₁ k₂ : ℕ} {D D' : ClearData}
    {E : List WiringEvent} (R : T.StepsRecord ws e₀ b k₁ k₂ D D' E) {M : LiveMap} (hW : D.Written T M)
    (hW' : D'.Written T M) {p p' : MacroState} (hp : p.1 = D.m) (hp' : p'.1 = D'.m)
    (hs : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    RouteOwnerShapes T X listOne decoder tsrc rail tl p' := by
  obtain ⟨J, hJ, junc⟩ := R.olds
  obtain ⟨more, hm, -⟩ := R.prog
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have W' : WrittenData T M D'.m D'.hostIn D'.legs (T.stemPhysical M D'.root D'.stem D'.fringe) D'.old D'.root
      D'.stem D'.fringe := hW'
  refine hs.of_owners (more := more) (fun v hv r hr => ?_) (by rw [hp', hm, hp]) fun v hv r hr => ?_
  · rw [hp] at hv ⊢
    exact W.wf.recipes v hv r hr
  · rw [hp'] at hv
    have hvO := W'.owner_mem_old v hv r hr
    rw [hJ] at hvO
    rcases List.mem_append.mp hvO with hvO | hvO
    · exact Or.inl ⟨v, by rw [hp]; exact W.nodes.symm.subset (List.mem_append_right _ hvO), hr⟩
    · obtain ⟨⟨w, hw, -, -⟩, -⟩ := junc v hvO
      rw [hw] at hr
      obtain rfl := Sum.inr.inj hr
      exact Or.inr (ownerShapes_junction e₀ w)

end SymPlGH.Record.Direct
