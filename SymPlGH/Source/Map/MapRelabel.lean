module

public import SymPlGH.Source.Map.MapIsomorphismComponents

/-!
# Relabel a finite combinatorial map by a dart equivalence

This is a literal change of dart names. Both successor functions are
conjugated through the same finite equivalence; the resulting map is
canonically isomorphic to the original. It is useful when a local
splice appends a fixed cell but the next stage expects grouped dart
blocks.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Relabel the darts of a map code along an equivalence. -/
noncomputable def relabel
    (code : MapCode) (newCount : ℕ)
    (dartEquiv : Fin code.dartCount ≃ Fin newCount) : MapCode where
  dartCount := newCount
  rotation := fun dart =>
    dartEquiv (code.rotation (dartEquiv.symm dart))
  pairing := fun dart =>
    dartEquiv (code.pairing (dartEquiv.symm dart))

/-- A map code is isomorphic to its relabelling. -/
noncomputable def relabelIsomorphism
    (code : MapCode) (newCount : ℕ)
    (dartEquiv : Fin code.dartCount ≃ Fin newCount) :
    Isomorphism code (code.relabel newCount dartEquiv) where
  dartEquiv := dartEquiv
  rotation_commutes := by
    intro dart
    change dartEquiv (code.rotation dart) =
      dartEquiv (code.rotation (dartEquiv.symm (dartEquiv dart)))
    rw [Equiv.symm_apply_apply]
  pairing_commutes := by
    intro dart
    change dartEquiv (code.pairing dart) =
      dartEquiv (code.pairing (dartEquiv.symm (dartEquiv dart)))
    rw [Equiv.symm_apply_apply]

/-- Relabelling the darts keeps a map well formed. -/
theorem relabel_wellFormed
    (code : MapCode) (newCount : ℕ)
    (dartEquiv : Fin code.dartCount ≃ Fin newCount)
    (hwell : code.WellFormed) :
    (code.relabel newCount dartEquiv).WellFormed :=
  (code.relabelIsomorphism newCount dartEquiv).wellFormed hwell

end SymPlGH.Source.MapCode
