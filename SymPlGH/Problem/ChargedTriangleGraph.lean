module

public import SymPlGH.Problem.Native.NativeNeutralDiagonalClosure
public import SymPlGH.Problem.Ordered.OrderedRootedAttachment

/-!
# Closing a marked sandwich at one root

Two cross bundles meet at a single column root. Their row ends are
joined by a supplied neutral return. Each row junction carries its
own mark word. All private chord marks and incidences are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open scoped BigOperators Classical Matrix

namespace ShoreTyped

variable {I J E F : Type} [Fintype E] [Fintype F]
variable {G : TwoTerminal I E} {H : TwoTerminal J F} {a b c : Bool}
variable {l r : ℕ} {P : Presentation l r}

end ShoreTyped

namespace NativeNeutralUnary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}

/-- Every supplied finite planar unary has a drawing with its
one port on the axis and all private vertices strictly above it. -/
theorem exists_orderedDrawing (g : NativeNeutralUnary P R side) :
    Nonempty (SymPlGH.OrderedBoundaryDrawing (SymPlGH.rootedPortGraph g.graph)) := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  have plane := (SymPlGH.rootedPortEquiv g.graph).planar_iff.mp g.planar
  obtain ⟨D⟩ := plane.exists_rootHalfPlaneDrawing (.inl (0 : Fin 1))
  let swap : C(MultiGraph.Plane, MultiGraph.Plane) :=
    ⟨Prod.swap, continuous_snd.prodMk continuous_fst⟩
  let draw := PlanarHom.HardcoreLogicGadgets.mapPlaneDrawing D.drawing swap Prod.swap_injective
  refine ⟨SymPlGH.OrderedBoundaryDrawing.ofNonnegative draw D.point_nonneg ?_ ?_ ?_⟩
  · exact D.curve_pos
  · intro i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    change (D.drawing.point (.inl 0)).1 = 0
    rw [D.root_zero]
  · intro i j lt
    exact (lt.ne (Subsingleton.elim _ _)).elim


end NativeNeutralUnary

namespace NativeNeutralReturn

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable (g : NativeNeutralReturn P R true)

private abbrev RightPath (n : ℕ) := g.graph.series (parallelEdges n)

private def rightTyped (n : ℕ) : ShoreTyped (g.RightPath n) true false :=
  g.typed.series (ShoreTyped.parallelEdges n true)

private def rowWord (marks : List (Fin P.leftFields.length)) (x : Fin l) : P.field.K :=
  (marks.map (fun mark => P.leftFields.get mark x)).prod

private def atRow (marks : List (Fin P.leftFields.length)) : Fin r ⊕ Fin l → P.field.K :=
  Sum.elim (fun _ => 1) (rowWord marks)

theorem bundleSum (n : ℕ) (side : Bool) (x y : Fin r ⊕ Fin l) :
    (ShoreTyped.parallelEdges n side).privateMarkedPhysicalSum P.columnBlock (fun _ _ => 1) x y =
      symmetricShoreTable P.columnBlock x y ^ n := by
  simp [ShoreTyped.privateMarkedPhysicalSum, parallelEdges, TwoTerminal.extend]

theorem leftBundleSum (n : ℕ) (x : Fin l) (c : Fin r) :
    (ShoreTyped.parallelEdges n false).privateMarkedPhysicalSum P.columnBlock (fun _ _ => 1)
      (.inl c) (.inr x) = P.block x c ^ n := by
  rw [bundleSum]
  simp [symmetricShoreTable, forwardShoreTable, Presentation.columnBlock]

theorem rightBundleSum (n : ℕ) (x : Fin l) (c : Fin r) :
    (ShoreTyped.parallelEdges n true).privateMarkedPhysicalSum P.columnBlock (fun _ _ => 1)
      (.inr x) (.inl c) = P.block x c ^ n := by
  rw [bundleSum]
  simp [symmetricShoreTable, forwardShoreTable, Presentation.columnBlock]

end NativeNeutralReturn

end SymPlGH.TwoSorted
