module

public import SymPlGH.Problem.Black.BlackCollarVisitOrder
public import SymPlGH.Problem.BlackFace.BlackFacePreservedTours
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorContours
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import PlanarHom.FinitePermutationCycleTransport

/-!
# Numbered starts for the physical black-face fans

The representative is the least printed dart of that same face.
The measured visit clock starts there and has the literal printed length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open Classical Function SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH.Record PlanarHom.MultiGraph
open PlanarHom.FinitePermutationReturnWords PlanarHom.FinitePermutationCycles

variable {A : Type} [Finite A] (P : Equiv.Perm A) (map : MapCode) (well : map.WellFormed)
    (number : A ≃ Fin map.dartCount)
    (step : ∀ a, number (P a) = (map.facePermutation well) (number a))
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables map)).1 = true)

local notation "face" => map.facePermutation well
local notation "black" => computedCheckerboardBit map ∘ number
local notation "O" => DisplacedBlackOrbit P black

def numberedRoot (o : O) : A :=
  number.symm (permutationOrbitId face (number o.property.choose))

include step in
theorem numberedRoot_same (o : O) : P.SameCycle (numberedRoot P map well number o) o.property.choose := by
  apply (sameCycle_iff_of_step P face number step _ _).mpr
  rw [numberedRoot,Equiv.apply_symm_apply]
  exact (permutationOrbitId_sameCycle face _).symm

/-- Use the numbered writer's exact starting occurrence on each disk. -/
@[instance_reducible] def numberedDisplacedBlackRoots : DisplacedBlackOrbitRoots P black where
  rep := numberedRoot P map well number
  dark o := (computedCheckerboardBit_of_sameFace map well success
    ((sameCycle_iff_of_step P face number step _ _).mp (numberedRoot_same P map well number step o))).trans
      o.property.choose_spec.1
  atOrbit o := by
    apply Subtype.ext
    refine (Quotient.sound ((sameCycle_displacedCorner_iff P _ _).mpr
      (numberedRoot_same P map well number step o))).trans ?_
    exact o.property.choose_spec.2

theorem numberedRoot_listed (o : O) :
    number ((numberedDisplacedBlackRoots P map well number step success).rep o) ∈ blackFaceRoots map well := by
  simp only [blackFaceRoots,List.mem_filter,mem_canonicalOrbitSeeds]
  refine ⟨?_,(numberedDisplacedBlackRoots P map well number step success).dark o⟩
  let d := permutationOrbitId face (number o.property.choose)
  change number (number.symm d) = permutationOrbitId face (number (number.symm d))
  rw [Equiv.apply_symm_apply]
  exact (permutationOrbitId_idempotent face _).symm

omit [Finite A] in
theorem listed_black (r : Fin (blackFaceRoots map well).length) :
    computedCheckerboardBit map ((blackFaceRoots map well).get r) = true :=
  (List.mem_filter.mp (List.get_mem _ r)).2

def orbitAtRoot (r : Fin (blackFaceRoots map well).length) : O :=
  displacedBlackOrbitAt P black (number.symm ((blackFaceRoots map well).get r)) (by
    change computedCheckerboardBit map (number (number.symm _)) = true
    rw [Equiv.apply_symm_apply]
    exact listed_black map well r)

/-- The index of each printed black contour pairs with exactly its
physical disk, preserving the original chosen dart. -/
def numberedDisplacedBlackOrbit : Fin (blackFaceRoots map well).length ≃ O := by
  refine Equiv.ofBijective (orbitAtRoot P map well number) ⟨?_,?_⟩
  · intro i j eq
    have onFace : P.SameCycle (number.symm ((blackFaceRoots map well).get i))
        (number.symm ((blackFaceRoots map well).get j)) :=
      (sameCycle_displacedCorner_iff P _ _).mp (Quotient.exact (congrArg Subtype.val eq))
    have numbered := (sameCycle_iff_of_step P face number step _ _).mp onFace
    simp only [Equiv.apply_symm_apply] at numbered
    have distinct := (canonicalOrbitSeeds_nodup face).filter (computedCheckerboardBit map)
    apply distinct.get_inj_iff.mp
    have first := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ i)).1
    have last := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ j)).1
    exact first.trans (((permutationOrbitId_eq_iff_sameCycle face _ _).mpr numbered).trans last.symm)
  · intro o
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (numberedRoot_listed P map well number step success o)
    let r : Fin (blackFaceRoots map well).length := ⟨i,hi⟩
    refine ⟨r,?_⟩
    have atRoot : number.symm ((blackFaceRoots map well).get r) =
        (numberedDisplacedBlackRoots P map well number step success).rep o := by
      rw [show (blackFaceRoots map well).get r = _ from eq,Equiv.symm_apply_apply]
    have atOrbit := (numberedDisplacedBlackRoots P map well number step success).atOrbit o
    apply Subtype.ext
    simpa only [orbitAtRoot,displacedBlackOrbitAt,atRoot] using congrArg Subtype.val atOrbit

/-- The measured start is the precise root in that numbered row. -/
theorem numberedDisplacedBlackOrbit_atRoot (r : Fin (blackFaceRoots map well).length) :
    number ((numberedDisplacedBlackRoots P map well number step success).rep
      (numberedDisplacedBlackOrbit P map well number step success r)) =
      (blackFaceRoots map well).get r := by
  let o := numberedDisplacedBlackOrbit P map well number step success r
  let chosen := (numberedDisplacedBlackRoots P map well number step success).rep o
  have same : P.SameCycle chosen (number.symm ((blackFaceRoots map well).get r)) :=
    (sameCycle_displacedCorner_iff P _ _).mp (Quotient.exact (congrArg Subtype.val
      ((numberedDisplacedBlackRoots P map well number step success).atOrbit o)))
  have numbered := (sameCycle_iff_of_step P face number step _ _).mp same
  simp only [Equiv.apply_symm_apply] at numbered
  have first := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp
    (numberedRoot_listed P map well number step success o)).1
  have last := (mem_canonicalOrbitSeeds face _).mp (List.mem_filter.mp (List.get_mem _ r)).1
  exact first.trans (((permutationOrbitId_eq_iff_sameCycle face _ _).mpr numbered).trans last.symm)

include step in
private theorem orbitLength (a : A) :
    (MapCode.orbitPortList face (number a)).length = minimalPeriod P a := by
  let row := MapCode.orbitPortList face (number a)
  have iterate : ∀ n, number (P^[n] a) = face^[n] (number a) :=
    fun n => (Semiconj.iterate_right step n a)
  have eq : (orbitPrefix P row.length a).map number = row := by
    dsimp only [row]
    conv_rhs => rw [MapCode.orbitPortList_eq_range_iterate]
    simp only [orbitPrefix,List.map_map,Function.comp_def,iterate]
  have distinct : (orbitPrefix P row.length a).Nodup := by
    apply List.Nodup.of_map (f := number)
    rw [eq]
    exact MapCode.orbitPortList_nodup face (number a)
  exact (period_eq_of_prefix_nodup P a row.length (MapCode.orbitPortList_nonempty face (number a))
    (number.injective ((iterate _).trans (MapCode.orbitPortList_iterate_length face (number a)))) distinct).symm

/-- The entire literal printed tour is the measured forward visit word
at its numbered start. -/
theorem numberedDisplacedBlackOrbit_word (r : Fin (blackFaceRoots map well).length)
    (stable : ∀ a, black (P a) = black a) :
    letI := numberedDisplacedBlackRoots P map well number step success
    let o := numberedDisplacedBlackOrbit P map well number step success r
    MapCode.orbitPortList face ((blackFaceRoots map well).get r) =
      List.ofFn (fun i : Fin (displacedBlackVisitTail P black o+1) =>
        number (displacedBlackVisitRead P black stable ⟨o,i⟩).val) := by
  let inst := numberedDisplacedBlackRoots P map well number step success
  intro o
  let a := @displacedBlackOrbitRep _ P black inst o
  have first : number a = (blackFaceRoots map well).get r :=
    numberedDisplacedBlackOrbit_atRoot P map well number step success r
  rw [← first]
  have period : (MapCode.orbitPortList face (number a)).length = @displacedBlackVisitTail _ P black inst o+1 :=
    (orbitLength P map well number step a).trans (@displacedBlackVisitTail_succ _ P black inst _ o).symm
  conv_lhs => rw [MapCode.orbitPortList_eq_range_iterate,period]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact (Semiconj.iterate_right step i a).symm

end SymPlGH.ProjectingSpider
