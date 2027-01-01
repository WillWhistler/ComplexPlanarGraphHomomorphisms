module

public import PlanarHom.PlanarityLRForestFaceCount

/-!
# Rotation rows from exact host orbits

When the cycles of a prescribed dart permutation are its
vertex fibres, the ordered cycle at each vertex gives the
rotation rows of that same occurrence graph.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlanarityLRRealization.RotationRows

open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.FinitePermutationReturnWords
open scoped Classical

variable {V E : Type} [Finite E] [DecidableEq (Dart E)]
    (G : MultiGraph V E) (turn : Equiv.Perm (Dart E))

abbrev orbitRow (a : Dart E) :=
  orbitPrefix turn (Function.minimalPeriod turn a) a

omit [DecidableEq (Dart E)] in
theorem mem_orbitRow (a b : Dart E) :
    b ∈ orbitRow turn a ↔ turn.SameCycle a b := by
  constructor
  · intro member
    obtain ⟨k,_,same⟩ := (mem_orbitPrefix turn _ a b).mp member
    exact ⟨(k : ℤ),by rw [zpow_natCast,← Equiv.Perm.iterate_eq_pow]; exact same⟩
  · intro same
    obtain ⟨k,read⟩ := same.exists_nat_pow_eq
    have positive := Function.minimalPeriod_pos_of_mem_periodicPts (turn.injective.mem_periodicPts a)
    apply (mem_orbitPrefix turn _ a b).mpr
    refine ⟨k % Function.minimalPeriod turn a,Nat.mod_lt _ positive,?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq,Equiv.Perm.iterate_eq_pow]
    exact read

omit [Finite E] in
private theorem formPerm_orbitRow (a b : Dart E) (member : b ∈ orbitRow turn a) :
    (orbitRow turn a).formPerm b = turn b := by
  have nodup := orbitPrefix_nodup turn a (le_refl (Function.minimalPeriod turn a))
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp member
  rw [← read,List.formPerm_apply_getElem _ nodup i hi]
  simp only [orbitRow,orbitPrefix,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  rw [Function.iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']

def hostRow (v : V) : List (Dart E) :=
  if hasDart : ∃ a : Dart E, (G.dartPair a).1 = v
  then orbitRow turn (Classical.choose hasDart)
  else []

/-- The orbit rows retain the original vertices and the original
edge incidences, including empty rows at isolated vertices. -/
def ofHostOrbits (host_orbit : ∀ a b : Dart E,
    turn.SameCycle a b ↔ (G.dartPair a).1 = (G.dartPair b).1) : RotationRows G where
  row := hostRow G turn
  nodup v := by
    unfold hostRow
    split
    · exact orbitPrefix_nodup turn _ (le_refl _)
    · exact List.nodup_nil
  mem v b := by
    unfold hostRow
    split
    · rename_i hasDart
      rw [mem_orbitRow,host_orbit,Classical.choose_spec hasDart,eq_comm]
    · rename_i none
      exact iff_of_false (List.not_mem_nil) (fun has => none ⟨b,has⟩)

/-- Reading the rotation of those rows gives the prescribed
successor on each literal dart. -/
theorem ofHostOrbits_rotation (host_orbit : ∀ a b : Dart E,
    turn.SameCycle a b ↔ (G.dartPair a).1 = (G.dartPair b).1) :
    (ofHostOrbits G turn host_orbit).rotation = turn := by
  apply Equiv.ext
  intro b
  let v := (G.dartPair b).1
  have hasDart : ∃ a : Dart E, (G.dartPair a).1 = v := ⟨b,rfl⟩
  change (hostRow G turn v).formPerm b = turn b
  rw [hostRow,dite_eq_left hasDart]
  exact formPerm_orbitRow turn _ b ((mem_orbitRow turn _ b).mpr
    ((host_orbit _ _).mpr (Classical.choose_spec hasDart)))

end PlanarHom.PlanarityLRRealization.RotationRows
