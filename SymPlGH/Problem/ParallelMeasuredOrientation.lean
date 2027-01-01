module

public import SymPlGH.Problem.Measured.MeasuredOccurrenceTheta
public import SymPlGH.Problem.CoherentMeasuredReflection
public import PlanarHom.ParallelSourceEuler

/-!
# Coherent orientation from the three actual parallel copies

At the ends of one original nonloop wire, the three measured
parallel paths have opposite cyclic orders. The stored copy rows
also have opposite orders at the two ends, so these rows have the
same orientation sign throughout an original connected component.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization ParallelSource CirclePoleChart
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

private def copyPath (e : E) (apart : G.src e ≠ G.dst e) (i : Fin 3) : NumberedOccurrencePath (G.thicken 3) 1 where
  vertex := ![G.src e,G.dst e]
  step := fun _ => ((e,i),true)
  simple := by
    intro a b equal
    fin_cases a <;> fin_cases b
    · rfl
    · exact (apart equal).elim
    · exact (apart equal.symm).elim
    · rfl
  endpoints p := by fin_cases p; rfl

variable (D : MeasuredPlaneDrawing (ParallelSource.rows R 3))

private theorem copyCyclicOrder_read (d : Dart E) :
    CyclicHeightOrder (D.dartHeight (copyDart d (0 : Fin 3))) (D.dartHeight (copyDart d (1 : Fin 3)))
      (D.dartHeight (copyDart d (2 : Fin 3))) ↔ (D.row (G.dartPair d).1).Forward := by
  let u := (G.dartPair d).1
  let a : Dart (E × Fin 3) := copyDart d 0
  have atHost : ((G.thicken 3).dartPair a).1 = u := by
    rw [thicken_host,base_copy]
  have enough : 2 < ((ParallelSource.rows R 3).row u).length := by
    rw [row_length]
    have seen : d ∈ R.row u := (R.mem _ _).mpr rfl
    have positive : 0 < (R.row u).length := List.length_pos_of_mem seen
    omega
  have first : (ParallelSource.rows R 3).rotation a = copyDart d 1 := rotation_inner R d (0 : Fin 3) (by decide)
  have second : (ParallelSource.rows R 3).rotation (copyDart d (1 : Fin 3)) = copyDart d 2 := rotation_inner R d (1 :
      Fin 3) (by decide)
  have two : ((ParallelSource.rows R 3).rotation ^ 2) a = copyDart d 2 := by
    rw [pow_two,Equiv.Perm.mul_apply,first,second]
  have read := (D.row u).forward_powers ⟨a,atHost⟩ (j := 1) (k := 2) (by decide) (by decide) enough
  change CyclicHeightOrder (D.dartHeight a) (D.dartHeight (((ParallelSource.rows R 3).rotation ^ 1) a))
    (D.dartHeight (((ParallelSource.rows R 3).rotation ^ 2) a)) ↔ _ at read
  rw [pow_one,first,two] at read
  exact read

/-- The endpoints of one original nonloop have the same measured
rotation sign after the three actual parallel copies. -/
theorem parallelMeasuredRow_forward_iff (e : E) (apart : G.src e ≠ G.dst e) :
    (D.row (G.src e)).Forward ↔ (D.row (G.dst e)).Forward := by
  let arm := copyPath e apart
  have actual := D.drawing.theta_cyclicHeights_of_numberedPaths apart (fun _ => 0) arm
    (fun _ => rfl) (fun _ => rfl)
    (fun i j different _ _ equal => different (congrArg Prod.snd equal))
    (fun i _ _ a _ _ => by
      change Fin 2 at a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl)
    D.ray D.unit D.germ D.pole D.poleCircle D.away
  change CyclicHeightOrder (D.dartHeight (((e,0),true) : Dart (E × Fin 3)))
    (D.dartHeight (((e,1),true) : Dart (E × Fin 3))) (D.dartHeight (((e,2),true) : Dart (E × Fin 3))) ↔
    CyclicHeightOrder (D.dartHeight (((e,0),false) : Dart (E × Fin 3)))
    (D.dartHeight (((e,2),false) : Dart (E × Fin 3))) (D.dartHeight (((e,1),false) : Dart (E × Fin 3))) at actual
  have beginOrder := copyCyclicOrder_read R D (e,true)
  have endOrder := copyCyclicOrder_read R D (e,false)
  have rotate : CyclicHeightOrder (D.dartHeight (((e,0),false) : Dart (E × Fin 3)))
      (D.dartHeight (((e,2),false) : Dart (E × Fin 3))) (D.dartHeight (((e,1),false) : Dart (E × Fin 3))) ↔
      CyclicHeightOrder (D.dartHeight (((e,2),false) : Dart (E × Fin 3)))
      (D.dartHeight (((e,1),false) : Dart (E × Fin 3))) (D.dartHeight (((e,0),false) : Dart (E × Fin 3))) := by
    unfold CyclicHeightOrder
    clear * -
    tauto
  exact beginOrder.symm.trans (actual.trans (rotate.trans endOrder))

variable [Fintype E]

/-- Each component has one measured orientation in the expanded
rotation, independent of which original wire path connects its sites. -/
theorem parallelMeasuredRow_forward_of_component (nonloop : ∀ e, G.src e ≠ G.dst e)
    {u v : V} (path : G.componentSetoid Finset.univ u v) : (D.row u).Forward ↔ (D.row v).Forward := by
  induction path with
  | rel _ _ edge =>
    obtain ⟨e,_,rfl,rfl⟩ := edge
    exact parallelMeasuredRow_forward_iff R D e (nonloop e)
  | refl => rfl
  | symm _ _ _ same => exact same.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- After one possible reflection all original directions in a
connected expanded drawing are forward. -/
theorem exists_forward_parallelMeasuredDrawing (D : MeasuredPlaneDrawing (ParallelSource.rows R 3))
    (nonloop : ∀ e, G.src e ≠ G.dst e)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ M : MeasuredPlaneDrawing (ParallelSource.rows R 3), ∀ v, (M.row v).Forward := by
  by_cases all : ∀ v, (D.row v).Forward
  · exact ⟨D,all⟩
  · obtain ⟨root,back⟩ := not_forall.mp all
    exact D.exists_forward_of_coherent (Or.inr (fun v =>
      ((D.row v).order).resolve_left (fun forward => back
        ((parallelMeasuredRow_forward_of_component R D nonloop (connected v root)).mp forward))))

end SymPlGH.Bridge.RotationWheel
