module

public import SymPlGH.Bridge.RotationWheelCircleArcs
public import SymPlGH.Bridge.RotationWheelPlanarity

/-!
# The measured spoke order of a drawn wheel

A supplied clipped wheel determines actual cut heights. Sorting
only these measured heights recovers the rim's specified cyclic
order, with the two allowed orientations of the centre disk.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Bridge.RotationContour
open scoped Classical

private theorem exists_heightRanks {n : ℕ} (height : Fin n → ℝ)
    (injective : Function.Injective height) :
    ∃ rank : Fin n ≃ Fin n, ∃ sorted : Fin n → ℝ,
      StrictMono sorted ∧ ∀ i, sorted (rank i) = height i := by
  let compare (i j : Fin n) := decide (height i ≤ height j)
  let sorted := (List.finRange n).mergeSort compare
  have reorder : sorted.Perm (List.finRange n) := List.mergeSort_perm _ _
  have length : sorted.length = n := reorder.length_eq.trans List.length_finRange
  have increasing : sorted.Pairwise (fun i j => height i ≤ height j) := by
    have compareTrans (i j k : Fin n) (hij : compare i j = true) (hjk : compare j k = true) :
        compare i k = true :=
      decide_eq_true ((of_decide_eq_true hij).trans (of_decide_eq_true hjk))
    have compareTotal (i j : Fin n) : compare i j || compare j i := by
      simpa only [compare,Bool.or_eq_true,decide_eq_true_eq] using le_total (height i) (height j)
    exact (List.pairwise_mergeSort compareTrans compareTotal _).imp
      (fun h => of_decide_eq_true h)
  have unique : sorted.Nodup := reorder.symm.nodup (List.nodup_finRange n)
  have all (i : Fin n) : i ∈ sorted := reorder.mem_iff.mpr (List.mem_finRange i)
  have strictly : sorted.Pairwise (fun i j => height i < height j) :=
    (increasing.and unique).imp (fun ⟨le,ne⟩ => lt_of_le_of_ne le (injective.ne ne))
  let get := List.Nodup.getEquivOfForallMemList sorted unique all
  let rankToOld := (finCongr length.symm).trans get
  refine ⟨rankToOld.symm,height ∘ rankToOld,?_,fun i => congrArg height (rankToOld.apply_symm_apply i)⟩
  intro i j before
  exact (List.pairwise_iff_getElem.mp strictly) i.val j.val
    (Fin.cast length.symm i).isLt (Fin.cast length.symm j).isLt before

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] (R : RotationRows G)
variable {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
    {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
    (C : CircleClipping F (ContinuousMap.id unitInterval))
    {v : V} (H : HostFanChart F (.inr v))

/-- The measured height map is injective. -/
theorem measuredHeight_injective : Function.Injective (measuredHeight R H) := by
  intro a b equality
  have h : (centrePort R a,(0 : unitInterval)) = (centrePort R b,(0 : unitInterval)) := H.injective equality
  have PortEquality : spokeCenter a.val = spokeCenter b.val :=
    congrArg Subtype.val (congrArg Prod.fst h)
  exact Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst PortEquality)))

include C in
/-- A port word whose successor is the original rotation can be
read from an actual clipped wheel up to changing the cut and
reversing the whole local order. -/
theorem measuredOrder_forward_or_backward {m : ℕ}
    (port : Fin (m+3) ≃ HostDart G v)
    (reads : ∀ i, port (finRotate (m+3) i) = nextCentrePort R (port i)) :
    ∃ rank : Fin (m+3) ≃ Fin (m+3), ∃ sorted : Fin (m+3) → ℝ,
      StrictMono sorted ∧
      (∀ i, sorted (rank i) = measuredHeight R H (port i)) ∧
      (Function.Semiconj rank (finRotate (m+3)) (finRotate (m+3)) ∨
        Function.Semiconj rank (finRotate (m+3)) (finRotate (m+3)).symm) := by
  obtain ⟨rank,sorted,strict,fit⟩ := exists_heightRanks (measuredHeight R H ∘ port)
    ((measuredHeight_injective R H).comp port.injective)
  let arcs (i : Fin (m+3)) :
      OutsideCircleArc (0 : Plane) C.radius (sorted (rank i)) (sorted (rank (finRotate (m+3) i))) :=
    ⟨(exteriorRimArc R C H (port i)).path,
      by rw [fit]; exact (exteriorRimArc R C H (port i)).start,
      by rw [fit,Function.comp_apply,reads]; exact (exteriorRimArc R C H (port i)).finish,
      (exteriorRimArc R C H (port i)).outside⟩
  refine ⟨rank,sorted,strict,fit,rimOrder_of_disjoint_exteriorArcs C.radius_pos rank sorted strict arcs ?_⟩
  intro i j different across along s t
  apply exteriorRimArcs_distinct R C H (port i) (port j)
  · exact fun read => different (port.injective (Subtype.ext read))
  · intro equal
    apply across
    apply port.injective
    rw [reads]
    apply Subtype.ext
    exact equal
  · intro equal
    apply along
    apply port.injective
    rw [reads]
    apply Subtype.ext
    exact equal

omit [Fintype V] [Fintype E] in
/-- Index each exact original rotation row by its literal positions. -/
def rowPort (v : V) : Fin (R.row v).length ≃ HostDart G v :=
  Equiv.ofBijective (fun i => ⟨(R.row v).get i,(R.mem v _).mp (List.get_mem _ i)⟩)
    ⟨fun _ _ same => (R.nodup v).get_inj_iff.mp (congrArg Subtype.val same),fun a => by
      obtain ⟨i,read⟩ := List.mem_iff_get.mp ((R.mem v a.val).mpr a.property)
      exact ⟨i,Subtype.ext read⟩⟩

omit [Fintype V] [Fintype E] in
/-- The row port of the cyclic successor is the next centre port. -/
theorem rowPort_succ (v : V) (i : Fin (R.row v).length) :
    rowPort R v (finRotate (R.row v).length i) = nextCentrePort R (rowPort R v i) := by
  apply Subtype.ext
  let a := rowPort R v i
  change (R.row v).get (finRotate (R.row v).length i) = R.rotation a.val
  rw [RotationRows.rotation_apply,a.property]
  change (R.row v).get (finRotate (R.row v).length i) = (R.row v).formPerm ((R.row v).get i)
  have value : (finRotate (R.row v).length i).val = (i.val+1) % (R.row v).length := by
    rw [finRotate_value]
    split_ifs with inside
    · exact (Nat.mod_eq_of_lt inside).symm
    · have atLast : i.val+1 = (R.row v).length := by omega
      rw [atLast,Nat.mod_self]
  calc
    _ = (R.row v).get ⟨(i.val+1) % (R.row v).length,Nat.mod_lt _ (by omega)⟩ :=
      congrArg (R.row v).get (Fin.ext value)
    _ = _ := (List.formPerm_apply_getElem _ (R.nodup v) i.val i.isLt).symm

private theorem small_rank_forward {n : ℕ} (small : n ≤ 2) (rank : Fin n ≃ Fin n) :
    Function.Semiconj rank (finRotate n) (finRotate n) := by
  intro i
  interval_cases n
  · exact i.elim0
  · exact Subsingleton.elim _ _
  · have changes (j : Fin 2) : finRotate 2 j ≠ j := by fin_cases j <;> decide
    have first := rank.injective.ne (changes i)
    have second := changes (rank i)
    have firstVal : (rank (finRotate 2 i)).val ≠ (rank i).val := fun eq => first (Fin.ext eq)
    have secondVal : (finRotate 2 (rank i)).val ≠ (rank i).val := fun eq => second (Fin.ext eq)
    apply Fin.ext
    have a := (rank (finRotate 2 i)).isLt
    have b := (finRotate 2 (rank i)).isLt
    have c := (rank i).isLt
    omega

include C in
private theorem measuredOrder_at_ports {n : ℕ} (ports : Fin n ≃ HostDart G v)
    (reads : ∀ i, ports (finRotate n i) = nextCentrePort R (ports i)) :
    ∃ rank : Fin n ≃ Fin n, ∃ sorted : Fin n → ℝ, StrictMono sorted ∧
      (∀ i, sorted (rank i) = measuredHeight R H (ports i)) ∧
      (Function.Semiconj rank (finRotate n) (finRotate n) ∨
        Function.Semiconj rank (finRotate n) (finRotate n).symm) := by
  by_cases large : 3 ≤ n
  · obtain ⟨m, size⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
    subst n
    exact measuredOrder_forward_or_backward R C H ports reads
  · obtain ⟨rank,sorted,strict,fit⟩ := exists_heightRanks (measuredHeight R H ∘ ports)
      ((measuredHeight_injective R H).comp ports.injective)
    exact ⟨rank,sorted,strict,fit,Or.inl (small_rank_forward (by omega) rank)⟩

include C in
/-- Every literal rotation row has measured ranks in an actual
clipped wheel. They keep the original successor up to reversing
the orientation of that disk. -/
theorem measured_original_row :
    let n := (R.row v).length
    ∃ rank : Fin n ≃ Fin n, ∃ sorted : Fin n → ℝ,
      StrictMono sorted ∧
      (∀ i, sorted (rank i) = measuredHeight R H (rowPort R v i)) ∧
      (Function.Semiconj rank (finRotate n) (finRotate n) ∨
        Function.Semiconj rank (finRotate n) (finRotate n).symm) :=
  measuredOrder_at_ports R C H (rowPort R v) (rowPort_succ R v)

/-- Realize a planar rotation as a clipped wheel with the exact
measured order on every original row. -/
theorem exists_labelled_clipping (plane : (rotationSystem R).planarEulerMeasure = 0) :
    ∃ d : PolygonalDrawing (graph R), ∃ D : d.refineSingle.TwoSidedStripData,
      ∃ rays : Dart (Edge E) → Plane, ∃ F : ∀ a, D.EndpointFan true a (rays a),
        ∃ _C : CircleClipping F (ContinuousMap.id unitInterval),
          ∃ charts : ∀ x, HostFanChart F x,
            ∀ v : V,
              let n := (R.row v).length
              ∃ rank : Fin n ≃ Fin n, ∃ sorted : Fin n → ℝ,
                StrictMono sorted ∧
                (∀ i, sorted (rank i) = measuredHeight R (charts (.inr v)) (rowPort R v i)) ∧
                (Function.Semiconj rank (finRotate n) (finRotate n) ∨
                  Function.Semiconj rank (finRotate n) (finRotate n).symm) := by
  obtain ⟨d,D,rays,_,F,clip,⟨charts⟩⟩ := (planar R plane).exists_circlePortRows true
  exact ⟨d,D,rays,F,clip,charts,fun v => measured_original_row R clip (charts (.inr v))⟩

end SymPlGH.Bridge.RotationWheel
