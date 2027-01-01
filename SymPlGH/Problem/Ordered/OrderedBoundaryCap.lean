module

public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import SymPlGH.Problem.BoundaryGraphValue

/-!
# Closing two consecutive ports of an ordered graph

The first two ports are identified and summed at one new private
vertex. A continuous collapse on the axis preserves all edge
interiors, the remaining port order, and every edge occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal unitInterval
open scoped Classical

variable {n : ℕ} {V E : Type}

def OrderedBoundaryCap.capVertex : Fin (2+n) ⊕ V → Fin n ⊕ (Unit ⊕ V)
  | .inl i => Fin.addCases (fun _ => .inr (.inl ())) Sum.inl i
  | .inr v => .inr (.inr v)
open OrderedBoundaryCap

/-- Close the initial two ports and leave every later port exposed. -/
def capInitialBoundaryGraph (G : MultiGraph (Fin (2+n) ⊕ V) E) :
    MultiGraph (Fin n ⊕ (Unit ⊕ V)) E where
  src := capVertex ∘ G.src
  dst := capVertex ∘ G.dst

def collapseInitialAxis (c : ℝ) : C(Plane, Plane) where
  toFun p := (max (p.1-c) 0 + p.2*(p.1-c),p.2)
  continuous_toFun := by fun_prop

theorem collapseInitialAxis_injective {c : ℝ} {p q : Plane}
    (pos : 0 < p.2) (eq : collapseInitialAxis c p = collapseInitialAxis c q) :
    p = q := by
  have x : max (p.1-c) 0 + p.2*(p.1-c) = max (q.1-c) 0 + q.2*(q.1-c) :=
    congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change p.2 = q.2 at y
  rw [← y] at x
  have strict : StrictMono (fun z : ℝ => max (z-c) 0 + p.2*(z-c)) := by
    intro l r lt
    exact add_lt_add_of_le_of_lt (max_le_max_right 0 (sub_le_sub_right lt.le c))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right lt c) pos)
  exact Prod.ext (strict.injective x) y

private theorem collapseInitialAxis_before {c : ℝ} {p : Plane}
    (axis : p.2 = 0) (before : p.1 ≤ c) : collapseInitialAxis c p = 0 := by
  change (max (p.1-c) 0 + p.2*(p.1-c),p.2) = (0,0)
  rw [max_eq_right (sub_nonpos.mpr before),axis,zero_mul,add_zero]

private theorem collapseInitialAxis_after {c : ℝ} {p : Plane}
    (axis : p.2 = 0) (after : c < p.1) : collapseInitialAxis c p = (p.1-c,0) := by
  change (max (p.1-c) 0 + p.2*(p.1-c),p.2) = _
  rw [max_eq_left (sub_nonneg.mpr after.le),axis,zero_mul,add_zero]

namespace OrderedBoundaryDrawing

variable {G : MultiGraph (Fin (2+n) ⊕ V) E} (D : OrderedBoundaryDrawing G)

def capCut : ℝ := (D.drawing.point (.inl (Fin.castAdd n (1 : Fin 2)))).1

theorem capCut_before_survivor (i : Fin n) :
    D.capCut < (D.drawing.point (.inl (Fin.natAdd 2 i))).1 := by
  apply D.boundaryOrder
  simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd,Fin.val_one]
  omega

def cappedPoint : Fin n ⊕ (Unit ⊕ V) → Plane
  | .inl i => ((D.drawing.point (.inl (Fin.natAdd 2 i))).1-D.capCut,0)
  | .inr (.inl _) => 0
  | .inr (.inr v) => collapseInitialAxis D.capCut (D.drawing.point (.inr v))

theorem cappedPoint_atVertex (v : Fin (2+n) ⊕ V) :
    D.cappedPoint (capVertex v) = collapseInitialAxis D.capCut (D.drawing.point v) := by
  rcases v with i | v
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have before : (D.drawing.point (.inl (Fin.castAdd n j))).1 ≤ D.capCut :=
        D.boundaryOrder.monotone
          (show Fin.castAdd n j ≤ Fin.castAdd n (1 : Fin 2) from Fin.le_last j)
      rw [collapseInitialAxis_before (D.boundaryAxis _) before]
      simp [capVertex,cappedPoint]
    · rw [collapseInitialAxis_after (D.boundaryAxis _) (D.capCut_before_survivor j)]
      simp only [capVertex,Fin.addCases_right,cappedPoint]
  · rfl

def capDrawing : PlaneDrawing (capInitialBoundaryGraph G) where
  point := D.cappedPoint
  point_injective := by
    rintro (i | (⟨⟩ | u)) (j | (⟨⟩ | v)) eq
    · have w := congrArg Prod.fst eq
      change (D.drawing.point (.inl (Fin.natAdd 2 i))).1 - D.capCut =
        (D.drawing.point (.inl (Fin.natAdd 2 j))).1 - D.capCut at w
      have same := D.boundaryOrder.injective (sub_left_injective w)
      exact congrArg Sum.inl (Fin.ext (Nat.add_left_cancel (congrArg Fin.val same)))
    · have w := congrArg Prod.fst eq
      exact ((sub_pos.mpr (D.capCut_before_survivor i)).ne' w).elim
    · exact ((D.privateVertices v).ne' (congrArg Prod.snd eq).symm).elim
    · have w := congrArg Prod.fst eq
      exact ((sub_pos.mpr (D.capCut_before_survivor j)).ne' w.symm).elim
    · rfl
    · exact ((D.privateVertices v).ne' (congrArg Prod.snd eq).symm).elim
    · exact ((D.privateVertices u).ne' (congrArg Prod.snd eq)).elim
    · exact ((D.privateVertices u).ne' (congrArg Prod.snd eq)).elim
    · have same := D.drawing.point_injective
        (collapseInitialAxis_injective (D.privateVertices u) eq)
      exact congrArg (fun x => Sum.inr (Sum.inr x)) (Sum.inr.inj same)
  curve e := (collapseInitialAxis D.capCut).comp (D.drawing.curve e)
  curve_zero e := by
    rw [ContinuousMap.comp_apply,D.drawing.curve_zero]
    exact (D.cappedPoint_atVertex (G.src e)).symm
  curve_one e := by
    rw [ContinuousMap.comp_apply,D.drawing.curve_one]
    exact (D.cappedPoint_atVertex (G.dst e)).symm
  interior_injective e f s t hs ht eq :=
    D.drawing.interior_injective e f s t hs ht
      (collapseInitialAxis_injective (D.privateCurves e s hs) eq)
  interior_avoids e t ht u eq := by
    rcases u with i | (⟨⟩ | u)
    · exact (D.privateCurves e t ht).ne' (congrArg Prod.snd eq)
    · exact (D.privateCurves e t ht).ne' (congrArg Prod.snd eq)
    · exact D.drawing.interior_avoids e t ht (.inr u)
        (collapseInitialAxis_injective (D.privateCurves e t ht) eq)

/-- The capped graph retains a strict ordered drawing on the
surviving ports. -/
def capInitial : OrderedBoundaryDrawing (capInitialBoundaryGraph G) :=
  OrderedBoundaryDrawing.ofNonnegative D.capDrawing
    (fun v => by
      rcases v with i | (⟨⟩ | v)
      · exact le_rfl
      · exact le_rfl
      · exact (D.privateVertices v).le)
    (fun e t ht => D.privateCurves e t ht)
    (fun _ => rfl)
    (fun i j lt => sub_lt_sub_right (D.boundaryOrder (show Fin.natAdd 2 i < Fin.natAdd 2 j by
      simpa only [Fin.lt_def,Fin.val_natAdd,Nat.add_lt_add_iff_left] using lt)) _)

end OrderedBoundaryDrawing

variable {C K : Type} [Fintype C] [Fintype V] [Fintype E] [CommSemiring K]

/-- The planar cap sums the common colour of the two closed ports. -/
theorem boundaryGraphValue_capInitial (G : MultiGraph (Fin (2+n) ⊕ V) E)
    (W : E → Matrix C C K) (x : Fin n → C) :
    boundaryGraphValue (capInitialBoundaryGraph G) W (fun _ => 1) x =
      ∑ c : C, boundaryGraphValue G W (fun _ => 1) (Fin.append (fun _ : Fin 2 => c) x) := by
  have colours (c : Unit → C) (p : V → C) (v : Fin (2+n) ⊕ V) :
      Sum.elim x (Sum.elim c p) (capVertex v) =
        Sum.elim (Fin.append (fun _ : Fin 2 => c ()) x) p v := by
    rcases v with i | v
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [capVertex,Fin.addCases_left,Sum.elim_inr,Sum.elim_inl,Fin.append_left]
      · simp only [capVertex,Fin.addCases_right,Sum.elim_inl,Fin.append_right]
    · rfl
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul,sum_colorings_sum,
    capInitialBoundaryGraph,Function.comp_apply,colours]
  let _ : DecidableEq Unit := Classical.decEq _
  apply Fintype.sum_equiv (Equiv.funUnique Unit C)
  intro c
  rfl

end SymPlGH
