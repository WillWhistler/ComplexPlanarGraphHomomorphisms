module

public import SymPlGH.Problem.Native.NativeNeutralSeries
public import SymPlGH.Problem.TwoSorted.TwoSortedRootedPointPin
public import PlanarHom.RootedLoop

/-!
# Native diagonal closure of a neutral return

Both terminals are attached to the sole vertex of a planar loop.
Private vertices keep their shores and mark words, and the root
degree is the sum of the two terminal incidence degrees.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

open MultiGraph

/-- Identify the two terminal slots with the root, keeping every
private vertex. -/
def identifyTerminals {I : Type} : Bool ⊕ I → PUnit ⊕ I :=
  Sum.elim (fun _ => .inl PUnit.unit) Sum.inr

/-- The physical rooted graph of a diagonal closure. Each original
edge occurrence remains a separate occurrence. -/
def diagonalClosure {I E : Type} (G : TwoTerminal I E) : RootedGraph I E where
  src e := identifyTerminals (G.src e)
  dst e := identifyTerminals (G.dst e)

private def loopInsertionVertexEquiv (I : Type) :
    (PUnit ⊕ Fin 0) ⊕ (Fin 1 × I) ≃ PUnit ⊕ I where
  toFun
    | .inl _ => .inl PUnit.unit
    | .inr (_, i) => .inr i
  invFun
    | .inl _ => .inl (.inl PUnit.unit)
    | .inr i => .inr (0, i)
  left_inv := by
    rintro ((u | k) | ⟨e, i⟩)
    · cases u
      rfl
    · exact k.elim0
    · have he : e = 0 := Subsingleton.elim _ _
      rw [he]
  right_inv := by
    rintro (u | i)
    · cases u
      rfl
    · rfl

private def loopInsertionEdgeEquiv (E : Type) : Fin 1 × E ≃ E where
  toFun := Prod.snd
  invFun e := (0, e)
  left_inv := by
    rintro ⟨k, e⟩
    have hk : k = 0 := Subsingleton.elim _ _
    rw [hk]
  right_inv _ := rfl

private def diagonalClosureIncidenceEquiv {I E : Type} (G : TwoTerminal I E) :
    IncidenceEquiv (RootedGraph.singleLoop.insert G) G.diagonalClosure where
  vertex := loopInsertionVertexEquiv I
  edge := loopInsertionEdgeEquiv E
  src_eq := by
    rintro ⟨k, e⟩
    rcases he : G.src e with (b | i)
    · cases b <;> simp [diagonalClosure, identifyTerminals, MultiGraph.insert, insertVertex, he,
        loopInsertionVertexEquiv, loopInsertionEdgeEquiv]
    · simp [diagonalClosure, identifyTerminals, MultiGraph.insert, insertVertex, he,
        loopInsertionVertexEquiv, loopInsertionEdgeEquiv]
  dst_eq := by
    rintro ⟨k, e⟩
    rcases he : G.dst e with (b | i)
    · cases b <;> simp [diagonalClosure, identifyTerminals, MultiGraph.insert, insertVertex, he,
        loopInsertionVertexEquiv, loopInsertionEdgeEquiv]
    · simp [diagonalClosure, identifyTerminals, MultiGraph.insert, insertVertex, he,
        loopInsertionVertexEquiv, loopInsertionEdgeEquiv]

/-- A planar edge gadget may be inserted into the one-vertex loop. -/
theorem diagonalClosure_planar {I E : Type} [Finite I] [Finite E] {G : TwoTerminal I E}
    (drawing : PlanarEdgeGadget G) : G.diagonalClosure.Planar :=
  (diagonalClosureIncidenceEquiv G).planar_iff.mp (RootedGraph.singleLoop_planar.insert drawing)

/-- The single rooted vertex receives both terminal incidence degrees. -/
theorem diagonalClosure_root_degree {I E : Type} [Fintype E] (G : TwoTerminal I E) :
    G.diagonalClosure.degree (.inl PUnit.unit) = G.degree (.inl false) + G.degree (.inl true) := by
  refine ((diagonalClosureIncidenceEquiv G).degree_eq (.inl (.inl PUnit.unit))).trans ?_
  rw [insert_degree_old]
  simp [RootedGraph.singleLoop]

/-- Every private vertex keeps its exact incidence degree. -/
theorem diagonalClosure_private_degree {I E : Type} [Fintype E] (G : TwoTerminal I E) (i : I) :
    G.diagonalClosure.degree (.inr i) = G.degree (.inr i) :=
  ((diagonalClosureIncidenceEquiv G).degree_eq (.inr (0, i))).trans
    (insert_degree_private RootedGraph.singleLoop G 0 i)

private theorem extend_identifyTerminals {I C : Type} (x : C) (η : I → C) (v : Bool ⊕ I) :
    RootedGraph.extend x η (identifyTerminals v) = extend x x η v := by
  rcases v with (b | i)
  · cases b <;> rfl
  · rfl

end PlanarHom.TwoTerminal

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical Matrix BigOperators

/-- A rooted actual gadget over a residue palette. The root has
no mark and degree divisible by the order of its declared shore. -/
structure NativeNeutralUnary {q r : ℕ} (P : Presentation r q)
    (R : ResiduePalette P) (rootSide : Bool) where
  Private : Type
  Edges : Type
  privateFinite : Fintype Private
  edgeFinite : Fintype Edges
  graph : RootedGraph Private Edges
  side : PUnit ⊕ Private → Bool
  root_side : side (.inl PUnit.unit) = rootSide
  edge_alternating : ∀ e, side (graph.src e) ≠ side (graph.dst e)
  planar : graph.Planar
  left : Private → List (Fin P.leftFields.length)
  right : Private → List (Fin P.rightFields.length)
  neutral : letI := edgeFinite
    (if rootSide then R.leftOrder else R.rightOrder) ∣ graph.degree (.inl PUnit.unit)
  legal : letI := edgeFinite
    ∀ i, if side (.inr i) then
      ((left i).map R.left_grade).sum % R.leftOrder = graph.degree (.inr i) % R.leftOrder
    else
      ((right i).map R.right_grade).sum % R.rightOrder = graph.degree (.inr i) % R.rightOrder

namespace NativeNeutralUnary

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

/-- The pinned root value has the original field coordinates. Each
private vertex is summed over its assigned shore with all its marks. -/
def table (g : NativeNeutralUnary P R side) :
    NativeNeutralReturn.Colours q r side → P.field.K := by
  letI := g.privateFinite
  letI := g.edgeFinite
  exact markedRootedSignature g.graph (symmetricShoreTable P.columnBlock)
    (fun i x => if sumColourShore x = g.side (.inr i) then
      ShoreTyped.privateMarkWeight P g.left g.right i x else 0) ∘ NativeNeutralReturn.colour side

/-- Uniformity of the positive values of actual degree-neutral rooted
gadgets on a shore. -/
def PositiveValuesConstant (P : Presentation r q) (R : ResiduePalette P) (side : Bool) : Prop :=
  ∀ (g : NativeNeutralUnary P R side) (f : NativeNeutralReturn.Colours q r side → ℝ),
    (∀ i, P.field.complexEmbedding (g.table i) = (f i : ℂ)) →
      (∀ i, 0 < f i) → ∀ i j, f i = f j

end NativeNeutralUnary

namespace NativeNeutralReturn

variable {q r : ℕ} {P : Presentation r q} {R : ResiduePalette P} {side : Bool}

def diagonalClosureSide (g : NativeNeutralReturn P R side) : PUnit ⊕ g.Private → Bool
  | .inl _ => side
  | .inr i => g.typed.side (.inr i)

theorem diagonalClosureSide_identify
    (g : NativeNeutralReturn P R side) (v : Bool ⊕ g.Private) :
    g.diagonalClosureSide (identifyTerminals v) = g.typed.side v := by
  rcases v with (b | i)
  · cases b
    · exact g.typed.left_side.symm
    · exact g.typed.right_side.symm
  · rfl

/-- A native two-terminal return becomes an actual neutral unary by
identifying its two exposed slots. The rooted vertex receives no mark. -/
def diagonalClosure (g : NativeNeutralReturn P R side) : NativeNeutralUnary P R side := by
  letI := g.privateFinite
  letI := g.edgeFinite
  exact {
    Private := g.Private
    Edges := g.Edges
    privateFinite := g.privateFinite
    edgeFinite := g.edgeFinite
    graph := g.graph.diagonalClosure
    side := g.diagonalClosureSide
    root_side := rfl
    edge_alternating := by
      intro e
      simp only [TwoTerminal.diagonalClosure, diagonalClosureSide_identify]
      exact g.typed.edge_alternating e
    planar := TwoTerminal.diagonalClosure_planar g.planar
    left := g.left
    right := g.right
    neutral := (TwoTerminal.diagonalClosure_root_degree g.graph).symm ▸
      Nat.dvd_add (g.neutral false) (g.neutral true)
    legal := by
      intro i
      rw [TwoTerminal.diagonalClosure_private_degree]
      exact g.legal i
  }

/-- The root pins both former terminal slots to the very same colour. -/
theorem diagonalClosure_table (g : NativeNeutralReturn P R side)
    (i : Colours q r side) :
    g.diagonalClosure.table i = g.table i i := by
  let _ : Fintype g.Private := g.privateFinite
  let _ : Fintype g.Edges := g.edgeFinite
  let x : Fin q ⊕ Fin r := NativeNeutralReturn.colour side i
  change markedRootedSignature g.graph.diagonalClosure (symmetricShoreTable P.columnBlock)
    (fun v a => if sumColourShore a = g.typed.side (.inr v) then
      ShoreTyped.privateMarkWeight P g.left g.right v a else 0) x =
    g.typed.privateMarkedPhysicalSum P.columnBlock
      (ShoreTyped.privateMarkWeight P g.left g.right) x x
  unfold markedRootedSignature ShoreTyped.privateMarkedPhysicalSum
  refine Finset.sum_bij (fun η _ => η) (fun _ _ => by simp only [Finset.mem_univ])
    (fun _ _ _ _ eq => eq) (fun η _ => ⟨η, by simp only [Finset.mem_univ], rfl⟩) ?_
  intro η _
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro v _
    by_cases h : sumColourShore (η v) = g.typed.side (.inr v) <;> simp [h]
  · apply Finset.prod_congr rfl
    intro e _
    exact congrArg₂ (symmetricShoreTable P.columnBlock)
      (TwoTerminal.extend_identifyTerminals x η (g.graph.src e))
      (TwoTerminal.extend_identifyTerminals x η (g.graph.dst e))

/-- The unmarked neutral junction sums over the column basis. -/
theorem table_series_column (g h : NativeNeutralReturn P R false) :
    (g.series h).table = g.table * h.table := by
  let _ : Fintype g.Private := g.privateFinite
  let _ : Fintype g.Edges := g.edgeFinite
  let _ : Fintype h.Private := h.privateFinite
  let _ : Fintype h.Edges := h.edgeFinite
  funext x y
  have weights :
      ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : PUnit => []) (Sum.elim g.left h.left))
        (Sum.elim (fun _ : PUnit => []) (Sum.elim g.right h.right)) =
      Sum.elim (fun _ _ => 1)
        (Sum.elim (ShoreTyped.privateMarkWeight P g.left g.right)
          (ShoreTyped.privateMarkWeight P h.left h.right)) := by
    funext v a
    rcases v with (v | v | v) <;> rcases a with (a | a) <;> rfl
  change (g.typed.series h.typed).privateMarkedPhysicalSum P.columnBlock
    (ShoreTyped.privateMarkWeight P (Sum.elim (fun _ : PUnit => []) (Sum.elim g.left h.left))
        (Sum.elim (fun _ : PUnit => []) (Sum.elim g.right h.right)))
    (.inl x) (.inl y) = _
  rw [weights]
  refine (ShoreTyped.privateMarkedPhysicalSum_series g.typed h.typed P.columnBlock
    (ShoreTyped.privateMarkWeight P g.left g.right) (ShoreTyped.privateMarkWeight P h.left h.right)
    (fun _ => 1) (.inl x) (.inl y)).trans ?_
  rw [Fintype.sum_sum_type, Matrix.mul_apply]
  simp only [sumColourShore, Bool.true_eq_false, ite_false, ite_true, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, mul_one]
  rfl

end NativeNeutralReturn
end SymPlGH.TwoSorted
