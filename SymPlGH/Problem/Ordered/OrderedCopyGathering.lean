module

public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import PlanarHom.RankOne

/-!
# Identify an ordered terminal interval at an exposed root

A nonempty final block of ports is identified with one boundary
vertex. Every old edge occurrence and private vertex is retained.
The axis collapse is injective at positive height.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical BigOperators

local instance (priority := 10000) gatheringDecidableEq (α : Type*) : DecidableEq α :=
  Classical.decEq α

variable {a b : ℕ} {V E : Type}

/-- The vertex map that identifies the final `b + 1` ports with one root port and keeps the other
    vertices. -/
def copyGatherVertex : Fin (a+(b+1)) ⊕ V → Fin (a+1) ⊕ V
  | .inl i => .inl (Fin.addCases (Fin.castAdd 1) (fun _ => Fin.last a) i)
  | .inr v => .inr v

/-- Copy gathering sends the kept port `i` to boundary position `i`. -/
@[simp] theorem copyGatherVertex_kept (i : Fin a) :
    copyGatherVertex (V := V) (.inl (Fin.castAdd (b+1) i)) = .inl (Fin.castAdd 1 i) := by
  simp only [copyGatherVertex,Fin.addCases_left]

/-- Copy gathering sends every merged port to the last boundary position. -/
@[simp] theorem copyGatherVertex_merged (j : Fin (b+1)) :
    copyGatherVertex (V := V) (.inl (Fin.natAdd a j)) = .inl (Fin.last a) := by
  simp only [copyGatherVertex,Fin.addCases_right]

/-- The edges have exactly the original occurrence indices. -/
def copyGatherGraph (G : MultiGraph (Fin (a+(b+1)) ⊕ V) E) :
    MultiGraph (Fin (a+1) ⊕ V) E :=
  ⟨copyGatherVertex ∘ G.src, copyGatherVertex ∘ G.dst⟩

private theorem kept_ne_last (i : Fin a) : Fin.castAdd 1 i ≠ Fin.last a :=
  fun eq => i.isLt.ne (congrArg Fin.val eq)

def collapseFinalAxis (c : ℝ) : C(Plane, Plane) where
  toFun p := (min (p.1-c) 0 + p.2*(p.1-c),p.2)
  continuous_toFun := by fun_prop

theorem collapseFinalAxis_injective {c : ℝ} {p q : Plane}
    (pos : 0 < p.2) (eq : collapseFinalAxis c p = collapseFinalAxis c q) :
    p = q := by
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change p.2 = q.2 at y
  change min (p.1-c) 0 + p.2*(p.1-c) = min (q.1-c) 0 + q.2*(q.1-c) at x
  rw [← y] at x
  have strict : StrictMono (fun z : ℝ => min (z-c) 0 + p.2*(z-c)) :=
    fun l r lt => add_lt_add_of_le_of_lt (min_le_min_right 0 (sub_le_sub_right lt.le c))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right lt c) pos)
  exact Prod.ext (strict.injective x) y

namespace OrderedBoundaryDrawing

variable {G : MultiGraph (Fin (a+(b+1)) ⊕ V) E} (D : OrderedBoundaryDrawing G)

def gatherCut : ℝ := (D.drawing.point (.inl (Fin.natAdd a (0 : Fin (b+1))))).1

private theorem kept_before_gatherCut (i : Fin a) :
    (D.drawing.point (.inl (Fin.castAdd (b+1) i))).1 < D.gatherCut :=
  D.boundaryOrder (by simpa only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero,Nat.add_zero]
    using i.isLt)

private theorem gatherCut_le_merged (j : Fin (b+1)) :
    D.gatherCut ≤ (D.drawing.point (.inl (Fin.natAdd a j))).1 :=
  D.boundaryOrder.monotone (by simp only [Fin.le_def,Fin.val_natAdd,Fin.val_zero,Nat.add_zero,Nat.le_add_right])

def gatherPoint : Fin (a+1) ⊕ V → Plane
  | .inl i => Fin.addCases
      (fun j => ((D.drawing.point (.inl (Fin.castAdd (b+1) j))).1-D.gatherCut,0))
      (fun _ => 0) i
  | .inr v => collapseFinalAxis D.gatherCut (D.drawing.point (.inr v))

def gatherCoordinate : Fin (a+1) → ℝ := fun i => (D.gatherPoint (.inl i)).1

theorem gatherCoordinate_ordered : StrictMono D.gatherCoordinate := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro lt
  · simpa only [gatherCoordinate,gatherPoint,Fin.addCases_left] using sub_lt_sub_right
      (D.boundaryOrder (show Fin.castAdd (b+1) i < Fin.castAdd (b+1) j from lt)) D.gatherCut
  · simp only [gatherCoordinate,gatherPoint,Fin.addCases_left,Fin.addCases_right]
    change _ < (0 : ℝ)
    exact sub_neg.mpr (D.kept_before_gatherCut i)
  · have impossible : a + i.val < j.val := lt
    exact (j.isLt.not_ge ((Nat.le_add_right a i.val).trans impossible.le)).elim
  · exact (lt.ne (congrArg (Fin.natAdd a) (Subsingleton.elim i j))).elim

theorem gatherPoint_axis (i : Fin (a+1)) : (D.gatherPoint (.inl i)).2 = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [gatherPoint,Fin.addCases_left]
  · simp only [gatherPoint,Fin.addCases_right]
    rfl

theorem gatherPoint_atVertex (v : Fin (a+(b+1)) ⊕ V) :
    D.gatherPoint (copyGatherVertex v) = collapseFinalAxis D.gatherCut (D.drawing.point v) := by
  rcases v with i | v
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [copyGatherVertex_kept]
      simp only [gatherPoint,Fin.addCases_left,collapseFinalAxis,ContinuousMap.coe_mk,D.boundaryAxis,
        zero_mul,add_zero,min_eq_left (sub_nonpos.mpr (D.kept_before_gatherCut j).le)]
    · rw [copyGatherVertex_merged]
      have last : Fin.last a = Fin.natAdd a (0 : Fin 1) := rfl
      simp only [last,gatherPoint,Fin.addCases_right,collapseFinalAxis,ContinuousMap.coe_mk,D.boundaryAxis,
        zero_mul,add_zero,min_eq_right (sub_nonneg.mpr (D.gatherCut_le_merged j))]
      rfl
  · rfl

def gatheredDrawing : PlaneDrawing (copyGatherGraph G) where
  point := D.gatherPoint
  point_injective := by
    rintro (i | u) (j | v) eq
    · exact congrArg Sum.inl (D.gatherCoordinate_ordered.injective (congrArg Prod.fst eq))
    · exact ((D.privateVertices v).ne' ((congrArg Prod.snd eq).symm.trans (D.gatherPoint_axis i))).elim
    · exact ((D.privateVertices u).ne' ((congrArg Prod.snd eq).trans (D.gatherPoint_axis j))).elim
    · exact congrArg Sum.inr (Sum.inr.inj
        (D.drawing.point_injective (collapseFinalAxis_injective (D.privateVertices u) eq)))
  curve := fun e => (collapseFinalAxis D.gatherCut).comp (D.drawing.curve e)
  curve_zero e := by
    change collapseFinalAxis D.gatherCut (D.drawing.curve e 0) = D.gatherPoint (copyGatherVertex (G.src e))
    rw [D.drawing.curve_zero,D.gatherPoint_atVertex]
  curve_one e := by
    change collapseFinalAxis D.gatherCut (D.drawing.curve e 1) = D.gatherPoint (copyGatherVertex (G.dst e))
    rw [D.drawing.curve_one,D.gatherPoint_atVertex]
  interior_injective e f s t hs ht eq :=
    D.drawing.interior_injective e f s t hs ht
      (collapseFinalAxis_injective (D.privateCurves e s hs) eq)
  interior_avoids e t ht z eq := by
    rcases z with i | v
    · exact (D.privateCurves e t ht).ne' ((congrArg Prod.snd eq).trans (D.gatherPoint_axis i))
    · exact D.drawing.interior_avoids e t ht (.inr v)
        (collapseFinalAxis_injective (D.privateCurves e t ht) eq)

/-- Place a COPY contraction of the chosen final interval on the
ordered boundary, keeping one new exposed port for its common state. -/
def gatherCopyTail : OrderedBoundaryDrawing (copyGatherGraph G) :=
  ⟨D.gatheredDrawing,D.gatherPoint_axis,D.gatherCoordinate_ordered,D.privateVertices,D.privateCurves⟩

end OrderedBoundaryDrawing

variable [Fintype E]

private theorem copyGatherVertex_eq_kept (v : Fin (a+(b+1)) ⊕ V) (i : Fin a) :
    copyGatherVertex v = .inl (Fin.castAdd 1 i) ↔ v = .inl (Fin.castAdd (b+1) i) := by
  rcases v with j | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [copyGatherVertex_kept,Sum.inl.injEq,Fin.castAdd_inj]
    · simp only [copyGatherVertex_merged,Sum.inl.injEq,Ne.symm (kept_ne_last i),false_iff]
      exact fun eq => i.isLt.not_ge (show a ≤ i.val from congrArg Fin.val eq ▸ Nat.le_add_right a k.val)
  · simp only [copyGatherVertex,reduceCtorEq]

/-- Copy gathering keeps the degrees of the kept boundary vertices. -/
theorem copyGather_degree_kept (G : MultiGraph (Fin (a+(b+1)) ⊕ V) E) (i : Fin a) :
    (copyGatherGraph G).degree (.inl (Fin.castAdd 1 i)) =
      G.degree (.inl (Fin.castAdd (b+1) i)) := by
  simp only [MultiGraph.degree,copyGatherGraph,Function.comp_apply,copyGatherVertex_eq_kept]

/-- Copy gathering keeps the degrees of private vertices. -/
theorem copyGather_degree_private (G : MultiGraph (Fin (a+(b+1)) ⊕ V) E) (v : V) :
    (copyGatherGraph G).degree (.inr v) = G.degree (.inr v) := by
  have same (u : Fin (a+(b+1)) ⊕ V) : copyGatherVertex u = .inr v ↔ u = .inr v := by
    cases u <;> simp [copyGatherVertex]
  simp only [MultiGraph.degree,copyGatherGraph,Function.comp_apply,same]

private theorem copyGatherVertex_indicator (v : Fin (a+(b+1)) ⊕ V) :
    (if copyGatherVertex v = .inl (Fin.last a) then 1 else 0 : ℕ) =
      ∑ j : Fin (b+1), if v = .inl (Fin.natAdd a j) then 1 else 0 := by
  rcases v with i | v
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [copyGatherVertex_kept,Sum.inl.injEq,kept_ne_last,ite_false]
      symm
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro eq
      exact k.isLt.not_ge (show a ≤ k.val from (congrArg Fin.val eq).symm ▸ Nat.le_add_right a j.val)
    · simp only [copyGatherVertex_merged,ite_true,Sum.inl.injEq,Fin.natAdd_inj]
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
      · intro j _ ne
        exact ite_eq_right ne.symm
      · simp
  · simp [copyGatherVertex]

/-- All original incidences at the merged ports contribute to its
new degree, including repeated edges. -/
theorem copyGather_degree_root (G : MultiGraph (Fin (a+(b+1)) ⊕ V) E) :
    (copyGatherGraph G).degree (.inl (Fin.last a)) =
      ∑ j : Fin (b+1), G.degree (.inl (Fin.natAdd a j)) := by
  have count (endpoint : E → Fin (a+(b+1)) ⊕ V) :
      (∑ e, if copyGatherVertex (endpoint e) = .inl (Fin.last a) then 1 else 0 : ℕ) =
        ∑ j : Fin (b+1), ∑ e, if endpoint e = .inl (Fin.natAdd a j) then 1 else 0 := by
    simp_rw [copyGatherVertex_indicator]
    exact Finset.sum_comm
  change (Finset.univ.filter (fun e : E => copyGatherVertex (G.src e) = .inl (Fin.last a))).card +
      (Finset.univ.filter (fun e : E => copyGatherVertex (G.dst e) = .inl (Fin.last a))).card = _
  rw [Finset.card_filter,Finset.card_filter,count G.src,count G.dst]
  simp only [MultiGraph.degree,Finset.card_filter,Finset.sum_add_distrib]

end SymPlGH
