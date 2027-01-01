module

public import SymPlGH.Problem.Projected.ProjectedArchiveCornerWindows
public import SymPlGH.Problem.Cyclic.CyclicOpenedLeafSlots
public import SymPlGH.Problem.White.WhiteBigonOriginalHostRows
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRotation

/-!
# The original flags of a projected white host

The ordered host expression follows the inverse face turn.
An original flag still has the shore printed by its public
dart. Rebasing the face only changes the start of the list.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH.Source.MapCode Equiv.Perm

/-- The projector mark of an original flag: its opened leaf shore and its dart. -/
def originalProjectedHostMark (dart : ℕ) : LiveHostProjectorMark := (openedLeafShore dart,dart)

/-- Distinct darts have distinct projected host marks. -/
theorem originalProjectedHostMark_injective : Function.Injective originalProjectedHostMark :=
  fun _ _ same => congrArg Prod.snd same

/-- The placed projected row reads the inverse face using its
old physical names and its own chosen base flag. -/
def ProjectedHostReadsInverseFace {n : ℕ} (turn : Equiv.Perm (Fin n)) (original : Fin n → ℕ)
    (base : Fin n) (tree : ProjectedHostTree) : Prop :=
  (projectedHostCornerOccurrences tree).map Prod.fst =
    (orbitPortList turn.symm base).map (originalProjectedHostMark ∘ original)

/-- A marked original dart occurs precisely on the read face. -/
theorem ProjectedHostReadsInverseFace.mark_mem_iff {n : ℕ} {turn : Equiv.Perm (Fin n)}
    {original : Fin n → ℕ} {base d : Fin n} {tree : ProjectedHostTree}
    (face : ProjectedHostReadsInverseFace turn original base tree)
    (named : Function.Injective original) :
    originalProjectedHostMark (original d) ∈ (projectedHostCornerOccurrences tree).map Prod.fst ↔
      turn.SameCycle base d := by
  unfold ProjectedHostReadsInverseFace at face
  rw [face,List.mem_map]
  constructor
  · rintro ⟨j,atOrbit,eq⟩
    have same : j = d := named (originalProjectedHostMark_injective eq)
    subst j
    exact sameCycle_inv.mp ((mem_orbitPortList_iff_sameCycle _ _ _).mp atOrbit)
  · intro on
    exact ⟨d,(mem_orbitPortList_iff_sameCycle _ _ _).mpr (sameCycle_inv.mpr on),rfl⟩

end SymPlGH.Record
