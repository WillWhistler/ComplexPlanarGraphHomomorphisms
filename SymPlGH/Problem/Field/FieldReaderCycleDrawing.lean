module

public import SymPlGH.Problem.Local.LocalPeriodOrderedBoundary
public import SymPlGH.Statement.PlaneGraphPlanarHomBridge

/-!
# Ordered drawing for the mixed field reader

The private right vertex is above the three ordered ports. A lower
arc and an upper segment share each horizontal interval without
crossing. Replicating the four edges does not move the ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open PlanarHom.MultiGraph unitInterval
open PlanarCounting.Statement (toPlanarHomGraph fromPlanarHomGraph_isPlane)

/-- The two left sites are the outputs. Right site zero carries the
field and right site one is the exposed control. -/
def code : GraphCode where
  leftVertices := 2
  rightVertices := 2
  edges := [(0,0),(1,0),(1,1),(0,1)]

/-- The field reader cycle code is valid. -/
theorem code_valid : code.Valid := by
  intro e
  fin_cases e <;> decide

def FieldReaderCycleDrawing.point : (Fin code.leftVertices ⊕ Fin code.rightVertices) → Plane
  | .inl i => (2*(i.val : ℝ),0)
  | .inr i => (1,1-(i.val : ℝ))
open FieldReaderCycleDrawing

def FieldReaderCycleDrawing.lower (t : I) : ℝ := (t : ℝ)*(1-(t : ℝ))

private theorem lower_pos (t : I) (h : Inside t) : 0 < lower t :=
  mul_pos h.1 (sub_pos.mpr h.2)

theorem lower_lt (t : I) (h : Inside t) : lower t < (t : ℝ) := by
  unfold lower
  exact mul_lt_of_lt_one_right h.1 (sub_lt_self _ h.1)

def FieldReaderCycleDrawing.path : Fin 4 → C(I,Plane)
  | 0 => ⟨fun t => ((t : ℝ),(t : ℝ)), by fun_prop⟩
  | 1 => ⟨fun t => (2-(t : ℝ),(t : ℝ)), by fun_prop⟩
  | 2 => ⟨fun t => (2-(t : ℝ),lower t), by unfold lower; fun_prop⟩
  | 3 => ⟨fun t => ((t : ℝ),lower t), by unfold lower; fun_prop⟩

def FieldReaderCycleDrawing.drawing : PlaneDrawing (toPlanarHomGraph (code.toGraph code_valid)) where
  point := point
  point_injective := by
    rintro (a|a) (b|b) h <;> fin_cases a <;> fin_cases b <;>
      first | rfl | norm_num [point,Prod.ext_iff] at h
  curve e := path e
  curve_zero := by
    intro e
    fin_cases e <;> norm_num [path,point,lower,toPlanarHomGraph,GraphCode.toGraph,code]
  curve_one := by
    intro e
    fin_cases e <;> norm_num [path,point,lower,toPlanarHomGraph,GraphCode.toGraph,code]
  interior_injective := by
    intro e f s t hs ht h
    have hs0 : (0 : ℝ) < s := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    fin_cases e <;> fin_cases f
    all_goals
      simp only [path, ContinuousMap.coe_mk] at hx hy
    all_goals
      first
      | exact ⟨rfl,Subtype.ext (by linarith)⟩
      | exfalso
        linarith
      | have eq : s = t := Subtype.ext (by linarith)
        subst t
        exfalso
        exact (lower_lt s hs).ne (by linarith)
  interior_avoids := by
    intro e t ht v h
    have ht0 : (0 : ℝ) < t := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hx := congrArg Prod.fst h
    rcases v with v | v <;> fin_cases e <;> fin_cases v <;> norm_num [path,point] at hx
    all_goals
      first
      | linarith
      | exact (ne_of_gt (show (0 : I) < t from ht.1)) hx
      | exact (ne_of_lt (show t < (1 : I) from ht.2)) hx

/-- A four-cycle with its three consecutive boundary states exposed. -/
def frame : PlaneInput := ⟨code,code_valid,fromPlanarHomGraph_isPlane ⟨drawing⟩⟩

/-- Left output, right control, then the second left output. -/
def ports : Fin 3 ↪ (Fin 2 ⊕ Fin 2) :=
  ⟨![Sum.inl 0,Sum.inr 1,Sum.inl 1],by decide⟩

/-- The colour word of the reader cycle. -/
def word : Fin 3 → Bool := ![false,true,false]

/-- The field reader cycle frame has its ports in order on the boundary. -/
theorem frame_ordered : frame.HasOrderedBoundary ports := by
  refine ⟨drawing,?_,?_,?_,?_⟩
  · rintro (v|v) <;> fin_cases v <;> norm_num [drawing,point]
  · intro e t ht
    fin_cases e
    · exact ht.1
    · exact ht.1
    · exact lower_pos t ht
    · exact lower_pos t ht
  · intro i
    change (point (ports i)).2 = 0
    fin_cases i
    · rfl
    · change (point (Sum.inr (1 : Fin 2))).2 = 0
      norm_num [point]
    · rfl
  · have horizontal (i : Fin 3) : (point (ports i)).1 = (i.val : ℝ) := by
      fin_cases i
      · change (2 * ((0 : ℕ) : ℝ)) = ((0 : ℕ) : ℝ)
        norm_num
      · change (1 : ℝ) = ((1 : ℕ) : ℝ)
        norm_num
      · change (2 * ((1 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ)
        norm_num
    intro i j h
    change (point (ports i)).1 < (point (ports j)).1
    rw [horizontal,horizontal]
    exact_mod_cast (show i.val < j.val from h)

end SymPlGH.TwoSorted.FieldReaderCycle
