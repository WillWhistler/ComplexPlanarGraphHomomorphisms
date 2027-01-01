module

public import SymPlGH.Hardness.Sorted.PolynomialsNet
public import SymPlGH.Geometry.PlanarBoundaryValue
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler
public import SymPlGH.Source.Map.MapNumberedPermutations

/-!
# The map of a plane network cut at one link

A plane network (`PlaneNet`) with the link `a` subdivided at a new vertex of degree two.
The new vertex is the boundary row of `SymPlGH.Geometry.boundaryValue_mem`; the constraints
and the variables are the interior rows, in their rotation order.

* `PlaneNet.cutCode`: the numbered map of the selected subdivision of `a`
  (`SymPlGH.Source.Permutation.selectedSubdivisionRotation`).
* `PlaneNet.cutCode_isPlanar`: it is planar (`selectedSubdivision_euler`).
* `PlaneNet.cutRows`: the boundary row (the two new darts) and the rows of the vertices
  form vertex rows of the map.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.Rows
open scoped Classical

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]
variable {N : Net Lk Cn V}

namespace PlaneNet

variable (P : PlaneNet N) (a : Lk)

/-- The darts of the link `a`. -/
def cutTake (d : Dart Lk) : Bool := decide (d.1 = a)

/-- The cut selection is invariant under dart reversal. -/
theorem cutTake_stable (d : Dart Lk) : cutTake a (reversePerm Lk d) = cutTake a d := rfl

/-- Reversing darts is an involution. -/
theorem reverse_involutive : Function.Involutive (reversePerm Lk) := fun d => by
  cases d; simp [reversePerm]

/-- Reversing a dart never fixes it. -/
theorem reverse_ne (d : Dart Lk) : reversePerm Lk d ≠ d := fun h => by
  cases d with
  | mk x b => cases b <;> simp [reversePerm] at h

/-- The darts of the cut map. -/
abbrev CutDart := SubdividedDart (cutTake a)

/-- The rotation of the cut map. -/
def cutRot : Equiv.Perm (CutDart a) :=
  selectedSubdivisionRotation (cutTake a) (reversePerm Lk) (cutTake_stable a) P.rows.rotation

/-- The edge pairing of the cut map. -/
def cutPair : Equiv.Perm (CutDart a) :=
  selectedSubdivisionMate (cutTake a) (reversePerm Lk) (cutTake_stable a) reverse_involutive

/-- The numbering of the darts of the cut map. -/
def cutName : CutDart a ≃ Fin (Fintype.card (CutDart a)) := Fintype.equivFin _

/-- **The cut map.** -/
def cutCode : MapCode := MapCode.ofNumberedPermutations (cutName a) (P.cutRot a) (cutPair a)

/-- The code of a plane network cut at a link is planar. -/
theorem cutCode_isPlanar : (P.cutCode a).IsPlanar := by
  apply MapCode.ofNumberedPermutations_isPlanar
  · exact selectedSubdivisionMate_involutive _ _ _ _
  · exact selectedSubdivisionMate_fixedPointFree _ _ _ _ reverse_ne
  · have hE := selectedSubdivision_euler (cutTake a) (reversePerm Lk) (cutTake_stable a)
      reverse_involutive P.rows.rotation reverse_ne
    have hC := Nat.card_congr (selectedSubdivisionComponentEquiv (cutTake a) (reversePerm Lk)
      (cutTake_stable a) reverse_involutive P.rows.rotation)
    have hP := P.plane
    unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at hP
    change (orbitCount (P.cutRot a) : ℤ) + orbitCount (P.cutRot a * cutPair a) -
      (Fintype.card (CutDart a) / 2 : ℕ) = _ at hE
    rw [hE, show (eulerComponentSystem (P.cutRot a) (cutPair a)).componentCount =
      (Bridge.RotationContour.rotationSystem P.rows).componentCount from hC]
    have hP' : 2 * ((Bridge.RotationContour.rotationSystem P.rows).componentCount : ℤ) -
        (orbitCount P.rows.rotation : ℤ) - orbitCount (P.rows.rotation * reversePerm Lk) +
        (Fintype.card (Dart Lk) / 2 : ℕ) = 0 := hP
    omega

/-- The numbering of the darts, as darts of the cut map. -/
def dname : CutDart a ≃ Fin (P.cutCode a).dartCount := cutName a

/-- The new dart at the source side of `a`. -/
def bdSrc : SelectedDart (cutTake a) := ⟨(a, true), by simp [cutTake]⟩

/-- The new dart at the target side of `a`. -/
def bdTgt : SelectedDart (cutTake a) := ⟨(a, false), by simp [cutTake]⟩

/-- The boundary row: the two new darts. -/
def bRow : List (Fin (P.cutCode a).dartCount) := [P.dname a (.inr (bdSrc a)), P.dname a (.inr (bdTgt a))]

/-- The row of a vertex of the network. -/
def vRow (v : Cn ⊕ V) : List (Fin (P.cutCode a).dartCount) :=
  (P.rows.row v).map (P.dname a ∘ Sum.inl)

/-- The rotation of the cut code is the cut rotation. -/
theorem cutCode_rotation (x : CutDart a) :
    (P.cutCode a).rotation (P.dname a x) = P.dname a (P.cutRot a x) :=
  MapCode.ofNumberedPermutations_rotation _ _ _ x

/-- The pairing of the cut code sends each cut dart to its partner. -/
theorem cutCode_pairing (x : CutDart a) :
    (P.cutCode a).pairing (P.dname a x) = P.dname a (cutPair a x) :=
  MapCode.ofNumberedPermutations_pairing _ _ _ x

/-- The naming of old darts in the cut code is injective. -/
theorem name_inl_injective : Function.Injective (P.dname a ∘ (Sum.inl : Dart Lk → CutDart a)) :=
  (P.dname a).injective.comp Sum.inl_injective

/-- A dart in the row of a vertex is hosted by that vertex. -/
theorem host_of_mem {v : Cn ⊕ V} {d : Dart Lk} (h : d ∈ P.rows.row v) : (N.graph.dartPair d).1 = v :=
  (P.rows.mem v d).mp h

/-- The selected darts of the cut are the two boundary darts. -/
theorem mem_selected (d : SelectedDart (cutTake a)) : d = bdSrc a ∨ d = bdTgt a := by
  obtain ⟨⟨x, b⟩, hd⟩ := d
  have hx : x = a := by simpa [cutTake] using hd
  subst hx
  cases b
  · right; rfl
  · left; rfl

/-- **The rows of the cut map.** -/
theorem cutRows :
    VertexRows (P.cutCode a).rotation
      (P.bRow a :: (Finset.univ.toList : List (Cn ⊕ V)).map (P.vRow a)) := by
  set vs : List (Cn ⊕ V) := Finset.univ.toList
  have hflat : (P.bRow a :: vs.map (P.vRow a)).flatten =
      (([Sum.inr (bdSrc a), Sum.inr (bdTgt a)] : List (CutDart a)) ++
        ((vs.map P.rows.row).flatten.map Sum.inl)).map (P.dname a) := by
    have hv : P.vRow a = fun v => (P.rows.row v).map (P.dname a ∘ Sum.inl) := rfl
    simp [bRow, hv, List.map_flatten, List.map_map, Function.comp_def]
  have hnd : (vs.map P.rows.row).flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact P.rows.nodup v
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hvw => ?_
      exact List.disjoint_left.mpr fun {d} hv hw => hvw ((P.host_of_mem hv).symm.trans (P.host_of_mem hw))
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat]
    refine List.Nodup.map (P.dname a).injective ?_
    rw [List.nodup_append]
    refine ⟨?_, hnd.map Sum.inl_injective, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, Sum.inr.injEq]
      intro h
      have := congrArg (fun d => d.val.2) h
      simp [bdSrc, bdTgt] at this
    · intro x hx y hy
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
      rcases hx with rfl | rfl <;> simp
  · intro x
    rw [hflat]
    obtain ⟨y, rfl⟩ := (P.dname a).surjective x
    refine List.mem_map_of_mem ?_
    rcases y with d | d
    · refine List.mem_append_right _ (List.mem_map_of_mem ?_)
      refine List.mem_flatten.mpr ⟨P.rows.row (N.graph.dartPair d).1,
        List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _)), (P.rows.mem _ _).mpr rfl⟩
    · rcases mem_selected a d with rfl | rfl <;> simp
  · intro row hrow x hx
    rcases List.mem_cons.mp hrow with rfl | hrow
    · simp only [bRow, List.formPerm_pair] at hx ⊢
      rcases List.mem_pair.mp hx with rfl | rfl
      · rw [Equiv.swap_apply_left, cutCode_rotation]
        congr 1
      · rw [Equiv.swap_apply_right, cutCode_rotation]
        congr 1
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      rw [vRow, map_formPerm_apply _ (P.name_inl_injective a) _ (P.rows.nodup v) hd]
      simp only [Function.comp_apply]
      rw [cutCode_rotation]
      congr 1
      change _ = Sum.inl (P.rows.rotation d)
      rw [RotationRows.rotation_apply, P.host_of_mem hd]

end PlaneNet

end SymPlGH.Hardness.Sorted.Cycles
