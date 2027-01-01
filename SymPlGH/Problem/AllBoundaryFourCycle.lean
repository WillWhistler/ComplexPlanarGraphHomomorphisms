module

public import SymPlGH.Problem.Field.FieldReaderCycleDrawing

/-!
# A four-cycle with every corner on its ordered boundary

Three arcs have disjoint unit horizontal intervals. The fourth
arches over all three. The vertex and edge names are those of
the original bipartite four-cycle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.AllBoundaryFourCycle

open PlanarHom.MultiGraph unitInterval
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)
open SymPlGH.TwoSorted.FieldReaderCycle (code code_valid)

def point_allBoundaryFourCycle : (Fin code.leftVertices ⊕ Fin code.rightVertices) → Plane
  | .inl i => (2*(i.val : ℝ)+1,0)
  | .inr i => (2*(i.val : ℝ),0)

def lower_allBoundaryFourCycle : Fin 4 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 1

def ProblemAllBoundaryFourCycle.upper : Fin 4 → ℝ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 2
open ProblemAllBoundaryFourCycle

def ProblemAllBoundaryFourCycle.along (e : Fin 4) (t : I) : ℝ :=
  match e with
  | 0 => 1-(t : ℝ)
  | 1 => 3-3*(t : ℝ)
  | 2 => 3-(t : ℝ)
  | 3 => 1+(t : ℝ)

def ProblemAllBoundaryFourCycle.height (e : Fin 4) (x : ℝ) : ℝ :=
  (x-lower_allBoundaryFourCycle e) * (upper e-x)

def ProblemAllBoundaryFourCycle.curve (e : Fin 4) : C(I,Plane) where
  toFun t := (along e t,height e (along e t))
  continuous_toFun := by
    fin_cases e <;> simp only [along,height,lower_allBoundaryFourCycle,upper]
    all_goals fun_prop

theorem inside_horizontal (e : Fin 4) (t : I) (inside : Inside t) :
    lower_allBoundaryFourCycle e < along e t ∧ along e t < upper e := by
  have h0 : 0 < (t : ℝ) := inside.1
  have h1 : (t : ℝ) < 1 := inside.2
  fin_cases e <;> simp only [along,lower_allBoundaryFourCycle,upper] <;> constructor <;> linarith only [h0,h1]

theorem open_height (e : Fin 4) (t : I) (inside : Inside t) :
    0 < (curve e t).2 :=
  mul_pos (sub_pos.mpr (inside_horizontal e t inside).1) (sub_pos.mpr (inside_horizontal e t inside).2)

def drawing_allBoundaryFourCycle : PlaneDrawing (toPlanarHomGraph (code.toGraph code_valid)) where
  point := point_allBoundaryFourCycle
  point_injective := by
    rintro (a|a) (b|b) h
    all_goals
      change Fin 2 at a b
      have x := congrArg Prod.fst h
      fin_cases a <;> fin_cases b <;> first | rfl | norm_num [point_allBoundaryFourCycle,FieldReaderCycle.code] at x
  curve e := curve e
  curve_zero := by
    intro e
    fin_cases e <;> norm_num [curve,along,height,lower_allBoundaryFourCycle,upper,point_allBoundaryFourCycle,toPlanarHomGraph,GraphCode.toGraph,FieldReaderCycle.code]
  curve_one := by
    intro e
    fin_cases e <;> norm_num [curve,along,height,lower_allBoundaryFourCycle,upper,point_allBoundaryFourCycle,toPlanarHomGraph,GraphCode.toGraph,FieldReaderCycle.code]
  interior_injective := by
    intro e f s t hs ht meet
    have sameX : along e s = along f t := congrArg Prod.fst meet
    have sameHeight : height e (along e s) = height f (along e s) :=
      (congrArg Prod.snd meet).trans (congrArg (height f) sameX.symm)
    have here := inside_horizontal e s hs
    have there := inside_horizontal f t ht
    rw [← sameX] at there
    by_cases same : e = f
    · subst f
      refine ⟨rfl, Subtype.ext ?_⟩
      fin_cases e <;> simp only [along] at sameX <;> linarith only [sameX]
    · let x := along e s
      change lower_allBoundaryFourCycle e < x ∧ x < upper e at here
      change lower_allBoundaryFourCycle f < x ∧ x < upper f at there
      change height e x = height f x at sameHeight
      exfalso
      fin_cases e <;> fin_cases f
      all_goals first
        | exact same rfl
        | norm_num [height,lower_allBoundaryFourCycle,upper] at here there sameHeight
          first
            | nlinarith only [here.1,here.2,there.1,there.2,sameHeight]
            | rcases sameHeight with impossible | endPoint
              · linarith only [impossible]
              · linarith only [here.2,endPoint]
  interior_avoids := by
    intro e t inside v eq
    have y := congrArg Prod.snd eq
    have positive := open_height e t inside
    cases v <;> simp only [point_allBoundaryFourCycle] at y <;> linarith

/-- The four originally numbered corner vertices remain exposed. -/
def plane : PlaneInput := ⟨code,code_valid,fromPlanarHomGraph_isPlane ⟨drawing_allBoundaryFourCycle⟩⟩

/-- The contour starts at right zero and alternates shores. -/
def ports : Fin 4 ↪ (Fin 2 ⊕ Fin 2) :=
  ⟨![Sum.inr 0,Sum.inl 0,Sum.inr 1,Sum.inl 1],by decide⟩

/-- The alternating colour word of the four corners. -/
def word : Fin 4 → Bool := ![true,false,true,false]

/-- The plane drawing of the four-cycle has its ports in order on the boundary. -/
theorem plane_ordered : plane.HasOrderedBoundary ports := by
  refine ⟨drawing_allBoundaryFourCycle,?_,open_height,?_,?_⟩
  · rintro (v|v) <;> exact le_rfl
  · intro i
    fin_cases i <;> rfl
  · have address (i : Fin 4) : (point_allBoundaryFourCycle (ports i)).1 = (i.val : ℝ) := by
      fin_cases i <;> norm_num [ports,point_allBoundaryFourCycle,Fin.isValue]
    intro i j order
    change (point_allBoundaryFourCycle (ports i)).1 < (point_allBoundaryFourCycle (ports j)).1
    rw [address,address]
    exact_mod_cast (show i.val < j.val from order)

end SymPlGH.TwoSorted.AllBoundaryFourCycle
