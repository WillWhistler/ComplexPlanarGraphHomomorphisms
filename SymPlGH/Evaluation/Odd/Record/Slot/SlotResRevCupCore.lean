module

public import SymPlGH.Evaluation.Frames.ResolutionCupsRev
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResCupCore

/-!
# The labelled reversed resolution read by code cups: the identity in the regular coordinates

Lemma 13.27, Lemma 15.23.

For the reversed resolution the leg of the line `j` is read on the SECOND frame, at the place of its leg value `u_j`,
and its partner on the first frame at the place `lineSlot j` of the line. `mergedTests_resRev`: for a merged frame, the
projections of the slot permutations moving the place of `u_j` to the place of the line `j` sum to the labelled
reversed resolution at `u` (`π_{g'}ᴴ π_{g'}` for the frame permutation `g'` of `g⁻¹` when `u` is the block of `g`, zero
otherwise). For a slot resolution, `tests_resRev`: the compressed product of the pair tests `T(lineSlot j, slotOf u_j)`
is the labelled reversed resolution at `u`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.CopyPartition Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} (D : RecordDatum L)

/-- The slot block of `g` at a global slot is the global slot of the permuted slot. -/
theorem RecordDatum.slotBlock_globalSlot (g : D.Perms) (x : Σ s, Fin (D.slots s)) :
    D.slotBlock (le_refl _) g (D.globalSlot x) = D.globalSlot ⟨x.1, g x.1 x.2⟩ :=
  D.slotBlock_at_globalSlot (le_refl _) g x

/-- **The block of the inverse permutation undoes the block.** -/
theorem RecordDatum.slotBlock_inv (g : D.Perms) (p : Fin D.slotWidth) :
    D.slotBlock (le_refl _) g⁻¹ (D.slotBlock (le_refl _) g p) = p := by
  conv_lhs => rw [← D.globalSlot_slotAt' p]
  rw [D.slotBlock_globalSlot, D.slotBlock_globalSlot]
  rw [show (g⁻¹ : D.Perms) (D.slotAt p).1 = (g (D.slotAt p).1)⁻¹ from rfl]
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact D.globalSlot_slotAt' p

variable (laws : D.Laws)

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)

include laws hslot onto typed in
/-- **The code cups of the reversed resolution read it**: for a typed list `u` of leg values, the projections of the
slot permutations moving the place of `u j` to the place of the line `j` sum to the labelled reversed resolution at
`u`. -/
theorem mergedTests_resRev (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ g ∈ Finset.univ.filter (fun g => ∀ w, MF.move g (slotOf (u.1 w)) = lineSlot D slotOf w), MF.resProj g =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).resRev u.1).map L.complexEmbedding := by
  classical
  have hlb := lineSlot_bijective' D slotOf hslot fun j => (onto j).imp fun _ h => h.2
  by_cases hg : ∃ g, (RecordCodeLegs.ofSlots D (le_refl _) laws).resBlock g = u.1
  · obtain ⟨g, hgu⟩ := hg
    rw [← hgu, (RecordCodeLegs.ofSlots D (le_refl _) laws).resRev_block g]
    obtain ⟨g', hmove, hα⟩ := hact g⁻¹
    rw [mergedAction_resolution D laws MF hmul g⁻¹ g' hα]
    have hgw : ∀ w, MF.move g' (slotOf ((RecordCodeLegs.ofSlots D (le_refl _) laws).resBlock g w)) =
        lineSlot D slotOf w := by
      intro w
      rw [hmove]
      change slotOf (D.slotBlock (le_refl _) g⁻¹ (D.slotBlock (le_refl _) g (Fin.cast D.length_slotWord w))) = _
      rw [D.slotBlock_inv]
    have hsurj : Function.Surjective
        (fun w => slotOf ((RecordCodeLegs.ofSlots D (le_refl _) laws).resBlock g w)) := by
      intro q
      obtain ⟨w, hw⟩ := hlb.2 (MF.move g' q)
      refine ⟨w, (MF.move g').injective ?_⟩
      rw [hgw w, hw]
    exact MF.sum_resProj_of_surjective _ _ hsurj g' hgw
  · rw [(RecordCodeLegs.ofSlots D (le_refl _) laws).resRev_off u.1 (fun g e => hg ⟨g, e⟩),
      Matrix.map_zero _ (map_zero _)]
    refine MF.sum_resProj_of_not_exists _ _ fun ⟨g', hg'⟩ => hg ?_
    have uinj : Function.Injective u.1 := by
      intro x y hxy
      have e : lineSlot D slotOf x = lineSlot D slotOf y := by
        rw [← hg' x, ← hg' y, hxy]
      exact hlb.1 e
    obtain ⟨g, hg''⟩ := D.exists_slotBlock (u.1 ∘ Fin.cast D.length_slotWord.symm)
      (uinj.comp (Fin.cast_injective _)) (fun p => by
        have h := u.2 (Fin.cast D.length_slotWord.symm p)
        simp only [resSorts, RecordDatum.get_slotWord] at h
        simpa using h)
    refine ⟨g, ?_⟩
    funext j
    change D.slotBlock (le_refl _) g (Fin.cast D.length_slotWord j) = u.1 j
    rw [hg'']
    exact congrArg u.1 (Fin.ext rfl)

end Merged

section Copy

variable (F : CodeFamily D.sorts) {n : ℕ} {sort : Fin (n + 2) → D.sorts}
  (R : F.SlotResolution sort D.rdim) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)

end Copy

end SymPlGH.Evaluation.Odd.Record
