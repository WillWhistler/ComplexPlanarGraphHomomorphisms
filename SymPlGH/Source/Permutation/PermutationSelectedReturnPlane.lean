module

public import SymPlGH.Source.Permutation.PermutationSelectedReturnComponents
public import SymPlGH.Source.Permutation.PermutationEulerPairRemovalPlane

/-!
# Euler equality on the retained paired darts

Removing unused edges first fixes their flags. Compressing their
now-idle flag positions preserves all represented vertex and face
orbits. This gives the plane Euler equality on exactly the surviving
flags with their first-return rotation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.Permutation

open Classical

variable {A : Type} [Fintype A] [DecidableEq A]
variable (rot mate : Equiv.Perm A) (keep : A → Prop)
variable (stable : ∀ d, keep (mate d) ↔ keep d)
variable (fixed : ∀ d, ¬ keep d → mate d = d)
variable (moved : ∀ d, keep d → mate d ≠ d)

include fixed moved in
private theorem supportCard_of_kept :
    mate.supportFinset.card = Fintype.card {d // keep d} := by
  have equivalence : {d // d ∈ mate.supportFinset} ≃ {d // keep d} :=
    Equiv.subtypeEquivRight fun d => by
      rw [Equiv.Perm.mem_supportFinset_iff]
      exact ⟨fun h => Classical.byContradiction (fun missing => h (fixed d missing)),moved d⟩
  exact (Fintype.card_coe _).symm.trans (Fintype.card_congr equivalence)

include fixed moved in
/-- Once every rotation cycle retains a flag, compressing a
partially paired plane map retains the plane Euler equality
with exactly the kept pairs. -/
theorem eulerOrbitEquality_selectedReturn
    (covers : ∀ d, ∃ a : {d // keep d}, rot.SameCycle d a.val)
    (ambientEuler :
      (orbitCount rot : ℤ) + orbitCount (rot * mate) - (mate.supportFinset.card / 2 : ℕ) =
        2 * ((eulerComponentSystem rot mate).componentCount : ℤ)) :
    let R := selectedReturn rot keep
    let Q := mate.subtypePerm stable
    (orbitCount R : ℤ) + orbitCount (R * Q) - (Fintype.card {d // keep d}/2 : ℕ) =
      2 * ((eulerComponentSystem R Q).componentCount : ℤ) := by
  intro R Q
  have vertices : orbitCount R = orbitCount rot := orbitCount_eq_of_orbitQuotient_equiv
    ((selectedReturn_firstReturn rot keep).orbitQuotientEquivOfCoverage Subtype.val_injective covers)
  have faces : orbitCount (R * Q) = orbitCount (rot * mate) := orbitCount_eq_of_orbitQuotient_equiv
    ((selectedReturn_faceFirstReturn fixed stable).orbitQuotientEquivOfCoverage
      Subtype.val_injective (faceCycle_hits_of_rotation_hits fixed covers))
  rw [vertices,faces,selectedReturn_componentCount rot mate keep stable fixed covers,← supportCard_of_kept mate keep fixed moved]
  exact ambientEuler

/-- A plane full pairing can be restricted to any actual edge set
that keeps at least one flag at every site. The induced rotation
uses no unused or dangling original flag. -/
theorem eulerOrbitEquality_selectedPairs
    (involution : mate * mate = 1) (noFixed : ∀ d, mate d ≠ d)
    (selected : Finset A) (pairStable : ∀ d, mate d ∈ selected ↔ d ∈ selected)
    (covers : ∀ d, ∃ a : {d // d ∈ selected}, rot.SameCycle d a.val)
    (plane :
      (orbitCount rot : ℤ) + orbitCount (rot * mate) - (mate.supportFinset.card / 2 : ℕ) =
        2 * ((eulerComponentSystem rot mate).componentCount : ℤ)) :
    let R := selectedReturn rot (· ∈ selected)
    let Q := mate.subtypePerm pairStable
    (orbitCount R : ℤ) + orbitCount (R * Q) - (selected.card / 2 : ℕ) =
      2 * ((eulerComponentSystem R Q).componentCount : ℤ) := by
  intro R Q
  let part := partialInvolution mate involution selected pairStable
  have stable' (d : A) : part d ∈ selected ↔ d ∈ selected := by
    by_cases retained : d ∈ selected
    · simpa only [part,partialInvolution_apply,ite_eq_left retained] using pairStable d
    · simp [part,retained]
  have fixed' (d : A) (missing : d ∉ selected) : part d = d := by simp [part,missing]
  have moved' (d : A) (present : d ∈ selected) : part d ≠ d := by simp [part,present,noFixed]
  have ambient :=
    eulerOrbitEquality_of_partialPairing rot mate part involution
      (by
        intro d
        by_cases live : d ∈ selected
        · exact Or.inr (by simp [part,live])
        · exact Or.inl (fixed' d live)) plane
  have paired : part.subtypePerm stable' = Q := by
    apply Equiv.ext
    intro d
    apply Subtype.ext
    change part d.val = mate d.val
    simp [part,d.property]
  have exactEuler := eulerOrbitEquality_selectedReturn rot part (· ∈ selected) stable' fixed' moved' covers ambient
  dsimp only at exactEuler
  rw [paired,Fintype.card_coe] at exactEuler
  simp only [← card_orbitQuotient] at exactEuler ⊢
  exact exactEuler

end SymPlGH.Source.Permutation
