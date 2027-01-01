module

public import SymPlGH.Problem.Binary.BinaryDiagonalGraph
public import PlanarHom.ColoredSeriesComposition
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip
public import PlanarHom.PlanarTransport

/-!
# Projective values of labelled planar graph gadgets

The label set specifies the permitted occurrence tables. Two-terminal
graphs have their terminals on a common outer face. The same witness
keeps its edge labels when a terminal is forgotten or a pair is
identified. Scalars record equality of projective values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical Matrix

variable {C K : Type} [Fintype C] [Field K]

/-- Two exposed vertices of a plane graph with unit internal weights. -/
def PlanarBinaryGraphValue (tables : Set (Matrix C C K)) (B : Matrix C C K) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : TwoTerminal V E),
    PlanarEdgeGadget G ∧ ∃ W : E → Matrix C C K, (∀ e, W e ∈ tables) ∧
      ∃ c : Kˣ, B = (c : K) • coloredSignature G W (fun _ => 1)

/-- The value at the exposed vertex of an occurrence-labelled graph. -/
def rootedGraphValue {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Unit ⊕ V) E) (W : E → Matrix C C K) (root : C) : K :=
  ∑ colour : V → C, ∏ e,
    W e (Sum.elim (fun _ => root) colour (G.src e))
      (Sum.elim (fun _ => root) colour (G.dst e))

/-- One exposed vertex of a plane graph, with its drawing and labels. -/
def PlanarUnaryGraphValue (tables : Set (Matrix C C K)) (u : C → K) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Unit ⊕ V) E)
    (D : PlaneDrawing G), D.OuterCofacial (.inl ()) (.inl ()) ∧
      ∃ W : E → Matrix C C K, (∀ e, W e ∈ tables) ∧
        ∃ c : Kˣ, u = (c : K) • rootedGraphValue G W

namespace PlanarBinaryGraphValue

variable {tables : Set (Matrix C C K)} {A B : Matrix C C K}

/-- The entrywise product of two planar binary graph values is a planar binary graph value. -/
theorem hadamard (ha : PlanarBinaryGraphValue tables A)
    (hb : PlanarBinaryGraphValue tables B) :
    PlanarBinaryGraphValue tables (Matrix.of fun i j => A i j * B i j) := by
  rcases ha with ⟨V,E,_,_,G,hG,W,hW,a,rfl⟩
  rcases hb with ⟨V',E',_,_,H,hH,Z,hZ,b,rfl⟩
  refine ⟨V ⊕ V',E ⊕ E',inferInstance,inferInstance,G.parallel H,hG.parallel hH,
    Sum.elim W Z,Sum.rec hW hZ,a * b,?_⟩
  ext i j
  simp only [Matrix.of_apply, Units.val_mul, Matrix.smul_apply, smul_eq_mul,
    coloredSignature_parallel]
  ring

/-- The matrix product of two planar binary graph values is a planar binary graph value. -/
theorem mul (ha : PlanarBinaryGraphValue tables A)
    (hb : PlanarBinaryGraphValue tables B) :
    PlanarBinaryGraphValue tables (A * B) := by
  rcases ha with ⟨V,E,_,_,G,hG,W,hW,a,rfl⟩
  rcases hb with ⟨V',E',_,_,H,hH,Z,hZ,b,rfl⟩
  refine ⟨PUnit ⊕ (V ⊕ V'),E ⊕ E',inferInstance,inferInstance,G.series H,hG.series hH,
    Sum.elim W Z,Sum.rec hW hZ,a * b,?_⟩
  ext i j
  simp only [Matrix.mul_apply, Units.val_mul, Matrix.smul_apply, smul_eq_mul,
    coloredSignature_series, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Positive entrywise powers of a planar binary graph value are planar binary graph values. -/
theorem pointwise_pow (hb : PlanarBinaryGraphValue tables B) (n : ℕ) (hn : 0 < n) :
    PlanarBinaryGraphValue tables (Matrix.of fun i j => B i j ^ n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction n with
  | zero =>
    have h : (Matrix.of fun i j => B i j ^ (0 + 1)) = B := by
      ext i j
      simp only [Matrix.of_apply, zero_add, pow_one]
    rwa [h]
  | succ n ih =>
    simpa only [pow_succ, Matrix.of_apply] using ih.hadamard hb

private def swappedVertex (V : Type) : Bool ⊕ V ≃ Bool ⊕ V :=
  (Equiv.swap false true).sumCongr (Equiv.refl V)

private def swapPorts {V E : Type} (G : TwoTerminal V E) : TwoTerminal V E where
  src e := swappedVertex V (G.src e)
  dst e := swappedVertex V (G.dst e)

private theorem swapPorts_plane {V E : Type} {G : TwoTerminal V E}
    (hG : PlanarEdgeGadget G) : PlanarEdgeGadget (swapPorts G) := by
  let eq : IncidenceEquiv G (swapPorts G) :=
    ⟨swappedVertex V,Equiv.refl E,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨drawing,outer⟩ := hG
  have h := (drawing.outerCofacial_transport_iff eq (.inl false) (.inl true)).mpr outer
  refine ⟨drawing.transport eq,?_⟩
  have l : eq.vertex (.inl false) = .inl true := by simp [eq,swappedVertex]
  have r : eq.vertex (.inl true) = .inl false := by simp [eq,swappedVertex]
  rw [l,r] at h
  exact h.symm

/-- The transpose of a planar binary graph value is a planar binary graph value. -/
theorem transpose (hb : PlanarBinaryGraphValue tables B) :
    PlanarBinaryGraphValue tables Bᵀ := by
  rcases hb with ⟨V,E,_,_,G,hG,W,hW,b,rfl⟩
  refine ⟨V,E,inferInstance,inferInstance,swapPorts G,swapPorts_plane hG,W,hW,b,?_⟩
  have h (i j : C) (colour : V → C) (v : Bool ⊕ V) :
      extend i j colour (swappedVertex V v) = extend j i colour v := by
    rcases v with (x|v)
    · cases x <;> simp [swappedVertex,extend]
    · rfl
  ext i j
  simp only [Matrix.transpose_apply,Matrix.smul_apply,coloredSignature,swapPorts,h]

/-- The diagonal of a planar binary graph value is a planar unary graph value. -/
theorem diagonal (hb : PlanarBinaryGraphValue tables B) :
    PlanarUnaryGraphValue tables (fun i => B i i) := by
  rcases hb with ⟨V,E,_,_,G,hG,W,hW,b,rfl⟩
  obtain ⟨drawing,outer⟩ := hG.diagonalGraph_outer
  refine ⟨V,E,inferInstance,inferInstance,G.diagonalGraph,drawing,outer,W,hW,b,?_⟩
  funext i
  simp [rootedGraphValue,coloredSignature_diagonalGraph,Matrix.smul_apply]

private def forgetRightVertex (V : Type) : Bool ⊕ V ≃ Unit ⊕ (Unit ⊕ V) where
  toFun
    | .inl false => .inl ()
    | .inl true => .inr (.inl ())
    | .inr v => .inr (.inr v)
  invFun
    | .inl _ => .inl false
    | .inr (.inl _) => .inl true
    | .inr (.inr v) => .inr v
  left_inv := by rintro (b|v); cases b <;> rfl; rfl
  right_inv := by rintro (⟨⟩|(⟨⟩|v)) <;> rfl

/-- A row sum hides the right terminal as an unweighted private
vertex. It does not require an extra table in the palette. -/
theorem sum_right (hb : PlanarBinaryGraphValue tables B) :
    PlanarUnaryGraphValue tables (fun i => ∑ j, B i j) := by
  rcases hb with ⟨V,E,_,_,G,hG,W,hW,b,rfl⟩
  let H := G.reindex (forgetRightVertex V) (Equiv.refl E)
  let eq := G.reindexEquiv (forgetRightVertex V) (Equiv.refl E)
  obtain ⟨drawing,outer⟩ := hG
  have root := (drawing.outerCofacial_transport_iff eq (.inl false) (.inl false)).mpr
    (by obtain ⟨point,outside,unbounded,left,_⟩ := outer
        exact ⟨point,outside,unbounded,left,left⟩)
  refine ⟨Unit ⊕ V,E,inferInstance,inferInstance,H,drawing.transport eq,root,W,hW,b,?_⟩
  have val (i : C) (label : Unit → C) (colour : V → C) (v : Bool ⊕ V) :
      Sum.elim (fun _ => i) (Sum.elim label colour) (forgetRightVertex V v) =
        extend i (label ()) colour v := by
    rcases v with (b'|v)
    · cases b' <;> rfl
    · rfl
  funext i
  simp only [Matrix.smul_apply,smul_eq_mul,Pi.smul_apply,← Finset.mul_sum,
    coloredSignature,Finset.prod_const_one,one_mul,rootedGraphValue]
  congr 1
  rw [sum_colorings_sum]
  symm
  apply Finset.sum_equiv (Equiv.funUnique Unit C)
  · simp
  · intro f _
    simp only [Equiv.funUnique_apply]
    apply Finset.sum_congr rfl
    intro colour _
    simp only [H, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply, val]

/-- The column sums of a planar binary graph value form a planar unary graph value. -/
theorem sum_left (hb : PlanarBinaryGraphValue tables B) :
    PlanarUnaryGraphValue tables (fun j => ∑ i, B i j) :=
  hb.transpose.sum_right

/-- Applying a field map changes only the occurrence tables. A
supplied projective representative for each transformed table pays
the whole graph, with the product of the occurrence scalars. -/
theorem map {L : Type} [Field L] (φ : K →+* L) {target : Set (Matrix C C L)}
    (labels : ∀ W ∈ tables, ∃ Z ∈ target, ∃ c : Lˣ, W.map φ = (c : L) • Z)
    (hb : PlanarBinaryGraphValue tables B) :
    PlanarBinaryGraphValue target (B.map φ) := by
  rcases hb with ⟨V,E,_,_,G,hG,W,hW,b,rfl⟩
  choose Z hZ c hc using fun e => labels (W e) (hW e)
  refine ⟨V,E,inferInstance,inferInstance,G,hG,Z,hZ,
    Units.map φ.toMonoidHom b * ∏ e, c e,?_⟩
  ext i j
  have scales : (↑(∏ e, c e) : L) = ∏ e, (c e : L) :=
    map_prod (Units.coeHom L) _ _
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Units.val_mul,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul]
  rw [map_coloredSignature]
  have entry (e : E) (x y : C) : φ (W e x y) = (c e : L) * Z e x y :=
    congrArg (fun M : Matrix C C L => M x y) (hc e)
  simp only [coloredSignature, map_one, Finset.prod_const_one, one_mul, entry,
    Finset.prod_mul_distrib, ← Finset.mul_sum, scales, mul_assoc]

end PlanarBinaryGraphValue
end SymPlGH
