module

public import SymPlGH.Paper.Example.Rules
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge
public import SymPlGH.Statement.PlaneGraphInjectiveSubgraph
public import PlanarHom.PlanarEdgeContractionExistence
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.PlanarTransport

/-!
# The rules of the Euler reduction keep a graph plane

Deleting edge occurrences or an isolated vertex restricts a drawing. The
degree-two elimination is the contraction of the path `u - z - v`: two edge
contractions, after orienting its two edges along the path.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type}

theorem isPlane_deleteTwo {G : MultiGraph V E} (h : G.IsPlane) (e f : E) :
    (deleteTwo G e f).IsPlane :=
  h.of_injectiveGraphMap id Subtype.val Function.injective_id Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl)

theorem isPlane_deleteVertex {G : MultiGraph V E} (h : G.IsPlane) (z : V)
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) : (deleteVertex G z hz).IsPlane :=
  h.of_injectiveGraphMap Subtype.val id Subtype.val_injective Function.injective_id
    (fun _ => rfl) (fun _ => rfl)

open Classical in
/-- Orient `e₁` from `u` to `z` and `e₂` from `z` to `v`. -/
noncomputable def pathFlip (G : MultiGraph V E) (z : V) (e₁ e₂ : E) : E → Bool :=
  fun e => decide ((e = e₁ ∧ G.src e₁ = z) ∨ (e = e₂ ∧ G.src e₂ ≠ z))

theorem isPlane_mergeAt [Finite V] [Finite E] {G : MultiGraph V E} (h : G.IsPlane)
    {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) :
    (mergeAt G hinc hu huv).IsPlane := by
  classical
  have he := edges_ne_of_joins h₁ h₂ hu hv huv
  let G₁ := (toPlanarHomGraph G).reverseWhere (pathFlip G z e₁ e₂)
  have hp₁ : G₁.Planar := (toPlanarHomGraph_planar h).reverseWhere _
  have hs₁ : G₁.src e₁ = u ∧ G₁.dst e₁ = z := by
    rcases h₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · simp [G₁, PlanarHom.MultiGraph.reverseWhere, pathFlip, toPlanarHomGraph, a1, b1]
    · have : G.src e₁ ≠ z := a1 ▸ hu
      simp [G₁, PlanarHom.MultiGraph.reverseWhere, pathFlip, toPlanarHomGraph, a1, b1,
        hu, he]
  have hs₂ : G₁.src e₂ = z ∧ G₁.dst e₂ = v := by
    rcases h₂ with ⟨a1, b1⟩ | ⟨a1, b1⟩
    · simp [G₁, PlanarHom.MultiGraph.reverseWhere, pathFlip, toPlanarHomGraph, a1, b1,
        he.symm]
    · simp [G₁, PlanarHom.MultiGraph.reverseWhere, pathFlip, toPlanarHomGraph, a1, b1,
        he.symm, hv]
  have hother : ∀ f : E, f ≠ e₁ → f ≠ e₂ → G₁.src f = G.src f ∧ G₁.dst f = G.dst f := by
    intro f hf1 hf2
    simp [G₁, PlanarHom.MultiGraph.reverseWhere, pathFlip, toPlanarHomGraph, hf1, hf2]
  have hne₁ : G₁.src e₁ ≠ G₁.dst e₁ := by rw [hs₁.1, hs₁.2]; exact hu
  let G₂ := G₁.contractEdge e₁ hne₁
  have hp₂ : G₂.Planar := hp₁.contractEdge e₁ hne₁
  let e₂' : {f : E // f ≠ e₁} := ⟨e₂, he.symm⟩
  have hsrc₂ : (G₂.src e₂').1 = u := by
    simp [G₂, e₂', PlanarHom.MultiGraph.contractEdge, PlanarHom.MultiGraph.contractVertex,
      hs₂.1, hs₁.1, hs₁.2]
  have hdst₂ : (G₂.dst e₂').1 = v := by
    simp [G₂, e₂', PlanarHom.MultiGraph.contractEdge, PlanarHom.MultiGraph.contractVertex,
      hs₂.2, hs₁.2, hv]
  have hne₂ : G₂.src e₂' ≠ G₂.dst e₂' := by
    intro heq
    exact huv (hsrc₂.symm.trans ((congrArg Subtype.val heq).trans hdst₂))
  have hp₃ : (G₂.contractEdge e₂' hne₂).Planar := hp₂.contractEdge e₂' hne₂
  let iv : {w : {w : V // w ≠ G₁.dst e₁} // w ≠ G₂.dst e₂'} ≃ {x : V // x ≠ z ∧ x ≠ v} :=
    { toFun := fun w => ⟨w.1.1, hs₁.2 ▸ w.1.2, fun hw => w.2 (Subtype.ext (hw.trans hdst₂.symm))⟩
      invFun := fun x => ⟨⟨x.1, hs₁.2.symm ▸ x.2.1⟩,
        fun hw => x.2.2 ((congrArg Subtype.val hw).trans hdst₂)⟩
      left_inv := fun w => rfl
      right_inv := fun x => rfl }
  let ie : {f : {f : E // f ≠ e₁} // f ≠ e₂'} ≃ {e : E // e ≠ e₁ ∧ e ≠ e₂} :=
    { toFun := fun f => ⟨f.1.1, f.1.2, fun hf => f.2 (Subtype.ext hf)⟩
      invFun := fun f => ⟨⟨f.1, f.2.1⟩, fun hf => f.2.2 (congrArg Subtype.val hf)⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  have hvertex : ∀ (x : V) (hx : x ≠ G₁.dst e₁) (hx' : x ≠ z),
      iv ((G₂.contractVertex e₂' hne₂ (G₁.contractVertex e₁ hne₁ x))) =
        mergeVertex hu huv x hx' := by
    intro x hx hx'
    have hc1 : G₁.contractVertex e₁ hne₁ x = ⟨x, hx⟩ := by
      simp [PlanarHom.MultiGraph.contractVertex, hx]
    rw [hc1]
    apply Subtype.ext
    by_cases hxv : x = v
    · have hc2 : G₂.contractVertex e₂' hne₂ ⟨x, hx⟩ = ⟨G₂.src e₂', hne₂⟩ := by
        have : (⟨x, hx⟩ : {w : V // w ≠ G₁.dst e₁}) = G₂.dst e₂' :=
          Subtype.ext (hxv.trans hdst₂.symm)
        simp [PlanarHom.MultiGraph.contractVertex, this]
      rw [hc2]
      simp only [iv, Equiv.coe_fn_mk, mergeVertex, dite_eq_left hxv]
      exact hsrc₂
    · have hc2 : G₂.contractVertex e₂' hne₂ ⟨x, hx⟩ = ⟨⟨x, hx⟩,
          fun h => hxv ((congrArg Subtype.val h).trans hdst₂)⟩ := by
        have : (⟨x, hx⟩ : {w : V // w ≠ G₁.dst e₁}) ≠ G₂.dst e₂' :=
          fun h => hxv ((congrArg Subtype.val h).trans hdst₂)
        simp [PlanarHom.MultiGraph.contractVertex, this]
      rw [hc2]
      simp only [iv, Equiv.coe_fn_mk, mergeVertex, dite_eq_right hxv]
  let I : PlanarHom.MultiGraph.IncidenceEquiv (G₂.contractEdge e₂' hne₂)
      (toPlanarHomGraph (mergeAt G hinc hu huv)) :=
    { vertex := iv
      edge := ie
      src_eq := by
        intro f
        have h1 := hother f.1.1 f.1.2 (fun hf => f.2 (Subtype.ext hf))
        have hs : G.src f.1.1 ≠ z := fun hz =>
          (hinc f.1.1 (Or.inl hz)).elim f.1.2 (fun hf => f.2 (Subtype.ext hf))
        change mergeVertex hu huv (G.src f.1.1) hs = iv (G₂.contractVertex e₂' hne₂
          (G₁.contractVertex e₁ hne₁ (G₁.src f.1.1)))
        rw [h1.1, hvertex _ (hs₁.2 ▸ hs) hs]
      dst_eq := by
        intro f
        have h1 := hother f.1.1 f.1.2 (fun hf => f.2 (Subtype.ext hf))
        have hs : G.dst f.1.1 ≠ z := fun hz =>
          (hinc f.1.1 (Or.inr hz)).elim f.1.2 (fun hf => f.2 (Subtype.ext hf))
        change mergeVertex hu huv (G.dst f.1.1) hs = iv (G₂.contractVertex e₂' hne₂
          (G₁.contractVertex e₁ hne₁ (G₁.dst f.1.1)))
        rw [h1.2, hvertex _ (hs₁.2 ▸ hs) hs] }
  exact fromPlanarHomGraph_isPlane (I.planar_iff.mp hp₃)

end SymPlGH.Paper.Example
