module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads

/-!
# The first checkerboard body is its original head coupon

Its entire marked graph and contour occur unchanged in the
named body when there are no splitting stages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece
open SymPlGH.TwoSorted.NativeSeamRosterNames SymPlGH.Record.CheckerboardBodyWire PlanarHom.MultiGraph
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

abbrev headSite : BodyCoupon 0 := .inr 0

instance uniqueHead : Unique (BodyCoupon 0) where
  default := headSite
  uniq := by
    rintro (⟨i,_⟩ | i)
    · exact i.elim0
    · exact congrArg Sum.inr (Subsingleton.elim _ _)

def NativeCheckerboardBodyBaseChart.headWires : Fin 5 ≃ CheckerboardBodyWire 0 where
  toFun := Fin.addCases (m := 2) (n := 3) (work 0 ∘ Fin.rev) (output 0)
  invFun
    | .inl (_,j) => Fin.natAdd 2 j
    | .inr (.inl (_,j)) => Fin.castAdd 3 j.rev
    | .inr (.inr (i,_)) => i.elim0
  left_inv i := by
    refine Fin.addCases (m := 2) (n := 3) (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left,Function.comp_apply,work,Fin.rev_rev]
    · simp only [Fin.addCases_right,output]
  right_inv := by
    rintro (⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩))
    · rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
      simp only [Fin.addCases_right,output]
    · rw [show i = 0 from Subsingleton.elim (α := Fin 1) _ _]
      simp only [Fin.addCases_left,Function.comp_apply,work,Fin.rev_rev]
    · exact i.elim0
open NativeCheckerboardBodyBaseChart

private lemma headWires_role (i : Fin 5) :
    headWires i = bodyWireEquiv 0 (bodyRole headSite i) := by
  fin_cases i <;> rfl

abbrev A_nativeCheckerboardBodyBaseChart := bodyNative D 0
abbrev headSitePorts := (A_nativeCheckerboardBodyBaseChart D).ports headSite

def NativeCheckerboardBodyBaseChart.headVertex : (A_nativeCheckerboardBodyBaseChart D).Local headSite ≃ BodyVertex D 0 :=
  (orderedPortVertexEquiv (headSitePorts D)).symm.trans
    (headWires.sumCongr (Equiv.uniqueSigma (A_nativeCheckerboardBodyBaseChart D).Private).symm)

theorem headVertex_at (v : (A_nativeCheckerboardBodyBaseChart D).Local headSite) :
    headVertex D v = bodyVertices D 0 ((A_nativeCheckerboardBodyBaseChart D).vertex headSite v) := by
  obtain ⟨p|x,rfl⟩ := (orderedPortVertexEquiv (headSitePorts D)).surjective v
  · change headWires.sumCongr (Equiv.uniqueSigma (A_nativeCheckerboardBodyBaseChart D).Private).symm
        ((orderedPortVertexEquiv (headSitePorts D)).symm
          ((orderedPortVertexEquiv (headSitePorts D)) (.inl p))) = _
    rw [Equiv.symm_apply_apply,orderedPortVertexEquiv_port,NativeSeamGraph.vertex_port]
    exact congrArg Sum.inl (headWires_role p)
  · change headWires.sumCongr (Equiv.uniqueSigma (A_nativeCheckerboardBodyBaseChart D).Private).symm
        ((orderedPortVertexEquiv (headSitePorts D)).symm
          ((orderedPortVertexEquiv (headSitePorts D)) (.inr x))) = _
    rw [Equiv.symm_apply_apply,orderedPortVertexEquiv_private,NativeSeamGraph.vertex_private]
    rfl

abbrev headCopy :=
  sameLocalInput (I := D.head.gadget.input) (J := (A_nativeCheckerboardBodyBaseChart D).input headSite)
    (congrArg Prod.fst (physicalRead_lastHead D 0).symm)

def headIncidence : IncidenceEquiv ((A_nativeCheckerboardBodyBaseChart D).localGraph headSite) (bodyGraph D 0) where
  vertex := headVertex D
  edge := (Equiv.uniqueSigma (A_nativeCheckerboardBodyBaseChart D).LocalEdge).symm
  src_eq e := (headVertex_at D (((A_nativeCheckerboardBodyBaseChart D).localGraph headSite).src e)).symm
  dst_eq e := (headVertex_at D (((A_nativeCheckerboardBodyBaseChart D).localGraph headSite).dst e)).symm

private theorem head_origin (v x : (A_nativeCheckerboardBodyBaseChart D).Local headSite) :
    (A_nativeCheckerboardBodyBaseChart D).vertex headSite x = (A_nativeCheckerboardBodyBaseChart D).vertex headSite v ↔ some x = some v := by
  rw [Option.some.injEq,← (bodyVertices D 0).injective.eq_iff,← headVertex_at,← headVertex_at,
    (headVertex D).injective.eq_iff]

theorem unchanged_left (v : (A_nativeCheckerboardBodyBaseChart D).Local headSite) :
    bodyLeftWord D 0 (headVertex D v) = leftFieldWord ((A_nativeCheckerboardBodyBaseChart D).input headSite) v := by
  rw [headVertex_at,bodyLeftWord,bodyWord_zero,Equiv.symm_apply_apply]
  exact leftPieceWord_selected _ _ (some v) (head_origin D v)

theorem unchanged_right (v : (A_nativeCheckerboardBodyBaseChart D).Local headSite) :
    bodyRightWord D 0 (headVertex D v) = rightFieldWord ((A_nativeCheckerboardBodyBaseChart D).input headSite) v := by
  rw [headVertex_at,bodyRightWord,bodyWord_zero,Equiv.symm_apply_apply]
  exact rightPieceWord_selected _ _ (some v) (head_origin D v)

/-- The head is already the complete marked body at zero splits. -/
def bodyBaseChart :
    FieldedOccurrenceChart D.head.gadget.input (bodyGraph D 0) (bodyTag D 0)
      (bodyLeftWord D 0) (bodyRightWord D 0) where
  incidence := (headCopy D).incidence.trans (headIncidence D)
  tag v := by
    change bodyTag D 0 (headVertex D ((headCopy D).incidence.vertex v)) = _
    rw [headVertex_at,bodyTag_local]
    exact (headCopy D).shore v
  leftWord v := (headCopy D).leftWord v |>.trans (unchanged_left D _).symm
  rightWord v := (headCopy D).rightWord v |>.trans (unchanged_right D _).symm

/-- The base body chart sends each head port to its contour wire. -/
theorem bodyBaseChart_port (i : Fin (2+checkerboardSiteArity 0)) :
    (bodyBaseChart D).incidence.vertex (D.head.gadget.ports i) =
      .inl (operatorContour (work (n := 0) 0) (outputs 0) i) := by
  have read : (headCopy D).incidence.vertex (D.head.gadget.ports i) = (headSitePorts D) i :=
    sameRead_port D D.head.gadget (.inr headSite) (physicalRead_lastHead D 0) (Equiv.refl _) (fun _ => rfl) i
  change headVertex D ((headCopy D).incidence.vertex (D.head.gadget.ports i)) = _
  rw [read,headVertex_at]
  refine (congrArg (bodyVertices D 0) ((A_nativeCheckerboardBodyBaseChart D).vertex_port headSite (show Port (.inr headSite) from i))).trans ?_
  fin_cases i <;> rfl

/-- The actual body of `n` sites. -/
abbrev actualBody (n : ℕ) := nativeCheckerboardSiteBody D.splitAt D.head n

/-- The actual body read at every occurrence of the flat roster,
with the original external order. -/
structure BodyIncidenceChart (n : ℕ) where
  marked : FieldedOccurrenceChart (actualBody D n).gadget.input (bodyGraph D n) (bodyTag D n)
    (bodyLeftWord D n) (bodyRightWord D n)
  exterior : ∀ i, marked.incidence.vertex ((actualBody D n).gadget.ports i) =
    .inl (operatorContour (work (n := n) 0) (outputs n) i)

/-- The incidence chart of the empty body. -/
def bodyChartZero : BodyIncidenceChart D 0 :=
  ⟨bodyBaseChart D,bodyBaseChart_port D⟩

end SymPlGH.Record.CheckerboardSiteCoupon
