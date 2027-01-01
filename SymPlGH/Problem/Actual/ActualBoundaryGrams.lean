module

public import SymPlGH.Problem.BoundaryGramValue
public import SymPlGH.Problem.ChannelRectangleMarginals

/-!
# Actual one-port and adjacent two-port graph Grams

The reflected graph computes an ordinary reduced Gram over the same
label set whenever each conjugate occurrence has a projective
representative. The scalar in the witness cancels the product of the
reflection factors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval SymPlGH
open scoped Matrix Classical

variable {b : ℕ} {V E C : Type} [Fintype V] [Fintype E] [Fintype C]

omit [Fintype V] [Fintype E] [Fintype C] in
/-- Every point of the support of an ordered boundary drawing has nonnegative second coordinate. -/
theorem OrderedBoundaryDrawing.support_nonnegative {n : ℕ}
    {G : MultiGraph (Fin n ⊕ V) E} (D : OrderedBoundaryDrawing G)
    {p : Plane} (hp : p ∈ D.drawing.support) : 0 ≤ p.2 := by
  have points (v : Fin n ⊕ V) : 0 ≤ (D.drawing.point v).2 := by
    rcases v with i | v
    · exact (D.boundaryAxis i).ge
    · exact (D.privateVertices v).le
  rcases hp with ⟨v,rfl⟩ | he
  · exact points v
  simp only [Set.mem_iUnion, Set.mem_range] at he
  obtain ⟨e,t,rfl⟩ := he
  rcases eq_or_ne t 0 with rfl | h0
  · rw [D.drawing.curve_zero]
    exact points _
  rcases eq_or_ne t 1 with rfl | h1
  · rw [D.drawing.curve_one]
    exact points _
  exact (D.privateCurves e t (PlaneDrawing.inside_of_ne_endpoints h0 h1)).le

/-- A physical two-port graph reads an ordinary one-port Gram. -/
theorem planarBinaryGraphValue_of_boundaryGram {K : Type} [Field K]
    {tables : Set (Matrix C C K)} (G : MultiGraph (Fin 1 ⊕ (Fin b ⊕ V)) E)
    (D : SplitBoundaryDrawing G) (W : E → Matrix C C K) (mem : ∀ e, W e ∈ tables)
    (conjugate : K →+* K)
    (reflects : ∀ A ∈ tables, ∃ Z ∈ tables, ∃ c : Kˣ, Z = (c : K) • A.map conjugate) :
    PlanarBinaryGraphValue tables
      (Matrix.of fun i j => ∑ z, splitBoundaryArray G W (fun _ => i) z *
        conjugate (splitBoundaryArray G W (fun _ => j) z)) := by
  choose Z inTables factor eq using fun e => reflects (W e) (mem e)
  let J := Fin b ⊕ (V ⊕ V)
  let index := finTwoEquiv.sumCongr (Equiv.refl J)
  let H : TwoTerminal J (E ⊕ E) := (boundaryGramGraph G).reindex index (Equiv.refl _)
  let inc := (boundaryGramGraph G).reindexEquiv index (Equiv.refl _)
  let drawing := D.fold.transport inc
  have plane : PlanarEdgeGadget H := by
    refine ⟨drawing,drawing.outerCofacial_of_upperHalfPlane ?_ (.inl false) (.inl true)
      (D.fold_axis 0) (D.fold_axis 1)⟩
    intro p hp
    have source : p ∈ D.fold.support := by
      simpa only [drawing,PlaneDrawing.support_transport] using hp
    exact D.foldOrdered.support_nonnegative source
  refine ⟨J,E ⊕ E,inferInstance,inferInstance,H,plane,Sum.elim W Z,Sum.rec mem inTables,
    (∏ e, factor e)⁻¹,?_⟩
  ext i j
  let x : Fin 1 → C := fun _ => i
  let y : Fin 1 → C := fun _ => j
  have colour (f : J → C) (v : Fin 2 ⊕ J) :
      extend i j f (index v) = Sum.elim (Fin.append x (y ∘ Fin.rev)) f v := by
    rcases v with u | v
    · fin_cases u <;> rfl
    · rfl
  have value : coloredSignature H (Sum.elim W Z) (fun _ => 1) i j =
      boundaryGraphValue (boundaryGramGraph G) (Sum.elim W Z) (fun _ => 1)
        (Fin.append x (y ∘ Fin.rev)) := by
    simp only [coloredSignature,boundaryGraphValue,H,MultiGraph.reindex,
      Equiv.refl_symm,Equiv.refl_apply,colour]
    rfl
  simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,value]
  rw [boundaryGraphValue_boundaryGramGraph_conjugate G W Z conjugate factor eq]
  have factorProduct : (↑(∏ e, factor e) : K) = ∏ e, (factor e : K) :=
    map_prod (Units.coeHom K) _ _
  rw [← factorProduct,← mul_assoc]
  simp only [← Units.val_mul, inv_mul_cancel,Units.val_one,one_mul]
  rfl

/-- Flatten the two retained ports into the row index of the Gram. -/
def adjacentBoundaryArray (G : MultiGraph (Fin 2 ⊕ (Fin b ⊕ V)) E)
    (W : E → Matrix C C ℂ) : Matrix (C × C) (Fin b → C) ℂ :=
  Matrix.of fun p z => splitBoundaryArray G W ![p.1,p.2] z

/-- A physical four-port graph reads the Choi operator of any
adjacent two-port Gram presented by a split boundary. -/
theorem planarChoiGraphValue_of_boundaryGram
    {tables : Set (Matrix C C ℂ)} (G : MultiGraph (Fin 2 ⊕ (Fin b ⊕ V)) E)
    (D : SplitBoundaryDrawing G) (W : E → Matrix C C ℂ) (mem : ∀ e, W e ∈ tables)
    (reflects : ∀ A ∈ tables, ∃ Z ∈ tables, ∃ c : ℂˣ, Z = (c : ℂ) • A.map star) :
    PlanarChoiGraphValue tables
      (adjacentChoiOperator (adjacentBoundaryArray G W * (adjacentBoundaryArray G W)ᴴ)) := by
  choose Z inTables factor eq using fun e => reflects (W e) (mem e)
  refine ⟨Fin b ⊕ (V ⊕ V), E ⊕ E, inferInstance, inferInstance, boundaryGramGraph G,
    ⟨D.foldOrdered⟩, Sum.elim W Z, Sum.rec mem inTables, (∏ e, factor e)⁻¹, ?_⟩
  ext ⟨t,t'⟩ ⟨s,s'⟩
  simp only [adjacentChoiOperator, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    boundaryGraphValue, adjacentBoundaryArray, fourTerminalChoiOperator]
  let x : Fin 2 → C := ![s,t]
  let y : Fin 2 → C := ![s',t']
  have word : (![s,t,t',s'] : Fin 4 → C) = Fin.append x (y ∘ Fin.rev) := by
    funext i
    fin_cases i <;> rfl
  change _ = (↑((∏ e, factor e)⁻¹) : ℂ) *
    boundaryGraphValue (boundaryGramGraph G) (Sum.elim W Z) (fun _ => 1) ![s,t,t',s']
  rw [word,boundaryGraphValue_boundaryGramGraph_conjugate G W Z (starRingEnd ℂ) factor eq]
  have factorProduct : (↑(∏ e, factor e) : ℂ) = ∏ e, (factor e : ℂ) :=
    map_prod (Units.coeHom ℂ) _ _
  rw [← factorProduct,← mul_assoc]
  simp only [← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.of_apply,starRingEnd_apply]
  rfl

end SymPlGH
