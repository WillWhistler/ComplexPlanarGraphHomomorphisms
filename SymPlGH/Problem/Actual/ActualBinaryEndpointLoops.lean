module

public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.FisherLeafAttachments

/-!
# Fixed loop bundles at exposed binary ports

The added loops stay at their chosen terminals. An extra terminal
edge certifies that the two ports remain cofacial.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.PlanarBinaryGraphValue

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Matrix Classical BigOperators

variable {C K : Type} [Fintype C] [Field K]
variable {tables : Set (Matrix C C K)} {B : Matrix C C K}

/-- A fixed nonzero scalar multiplies the exact projective value. -/
theorem unit_smul (actual : PlanarBinaryGraphValue tables B) (u : Kˣ) :
    PlanarBinaryGraphValue tables ((u : K) • B) := by
  obtain ⟨V, E, _, _, G, plane, W, labels, c, rfl⟩ := actual
  exact ⟨V, E, inferInstance, inferInstance, G, plane, W, labels, u * c,
    by rw [smul_smul, Units.val_mul]⟩

/-- Place one bundle of selected loops at each exposed port. The
two nonnegative multiplicities may differ. -/
theorem endpoint_loops (actual : PlanarBinaryGraphValue tables B)
    (A : Matrix C C K) (label : A ∈ tables) (left right : ℕ) :
    PlanarBinaryGraphValue tables (Matrix.of fun i j =>
      A i i ^ left * B i j * A j j ^ right) := by
  obtain ⟨V, E, _, _, G, plane, W, labels, c, read⟩ := actual
  let I := Fin left ⊕ Fin right
  let root : I → Bool ⊕ V := Sum.elim (fun _ => .inl false) (fun _ => .inl true)
  let H : TwoTerminal V (E ⊕ I) := G.addIndexedLoops root
  let edge : ((E ⊕ Unit) ⊕ I) ≃ ((E ⊕ I) ⊕ Unit) :=
    (Equiv.sumAssoc E Unit I).trans
      ((Equiv.sumCongr (Equiv.refl E) (Equiv.sumComm Unit I)).trans
        (Equiv.sumAssoc E I Unit).symm)
  have host : (G.withEdge (.inl false) (.inl true)).Planar := by
    obtain ⟨_, face⟩ := plane
    exact face.withEdge_planar (by simp)
  let transfer : IncidenceEquiv
      ((G.withEdge (.inl false) (.inl true)).addIndexedLoops root)
      (H.withEdge (.inl false) (.inl true)) := {
    vertex := Equiv.refl _
    edge := edge
    src_eq := by rintro ((e | ⟨⟩) | r) <;> rfl
    dst_eq := by rintro ((e | ⟨⟩) | r) <;> rfl
  }
  have hplane := planarEdgeGadget_of_withEdge_planar H
    (transfer.planar_iff.mp (host.addIndexedLoops root))
  let W' : E ⊕ I → Matrix C C K := Sum.elim W (fun _ => A)
  refine ⟨V, E ⊕ I, inferInstance, inferInstance, H, hplane, W',
    Sum.rec labels (fun _ => label), c, ?_⟩
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, read]
  unfold coloredSignature
  simp only [H, W', addIndexedLoops, I, Fintype.prod_sum_type, root, Sum.elim_inl, Sum.elim_inr,
    extend, Bool.cond_false, Bool.cond_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  ring

end SymPlGH.PlanarBinaryGraphValue
