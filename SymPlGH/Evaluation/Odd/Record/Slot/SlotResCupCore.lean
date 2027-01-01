module

public import SymPlGH.Evaluation.Frames.ResolutionCups
public import SymPlGH.Evaluation.Frames.MergedFrameCups
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotResHolds

/-!
# The labelled resolution read by code cups: the identity in the regular coordinates (Lemma 13.27 rule 3)

Lemma 13.27 (the entire list can be read using one variable at each slot; `d_i` takes a
leg on the first side to the second reference and merges it there; the product for all slots is zero for an
impossible list and the single projection for the specified permutation otherwise).

For a record datum `D` tied to a merged frame `MF` (the product of `D` is the product of the regular part, and its
slot action is the slot action of the frame, `MergedActionTie`), with the global slots placed bijectively on the
places of the frame by `slotOf`:

* `RecordDatum.exists_slotBlock`: every injective typed list of leg values is the block of a slot permutation;
* `resolution_eq_resolvedPi`: the resolution of `D` at `g` is `π_{g'}ᴴ π_{g'}` of a resolved frame whose product and
  action carry those of `D`; `mergedAction_resolution` at the regular part of `MF`;
* `mergedTests_res`: the projections of the slot permutations moving the places of the lines (`lineSlot`) to the
  places of the leg values `u` sum to the labelled resolution `res u` of the code legs on the slots (complexified).

For a slot resolution `R` (`SlotActionTie`, `slotAction_resolution`) the pair tests of the slots read the labelled
resolution in the commutative algebra of pair tests (`tests_res`).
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

/-- The global slot of the slot at a global index is the index. -/
theorem RecordDatum.globalSlot_slotAt' (p : Fin D.slotWidth) : D.globalSlot (D.slotAt p) = p :=
  (Fintype.equivFin _).apply_symm_apply p

/-- The slot at the global index of a slot is the slot. -/
theorem RecordDatum.slotAt_globalSlot' (x : Σ s, Fin (D.slots s)) : D.slotAt (D.globalSlot x) = x :=
  (Fintype.equivFin _).symm_apply_apply x

/-- The slot at a global index is among the slot legs of its sort. -/
theorem RecordDatum.mem_slotLegs_slotAt (p : Fin D.slotWidth) : p ∈ slotLegs D (D.slotAt p).1 := by
  rw [slotLegs, RecordDatum.mem_slotLegSet]
  exact ⟨(D.slotAt p).2, by simp [RecordDatum.globalSlot_slotAt']⟩

/-- **Every injective typed list of leg values on the slots is the block of a slot permutation.** -/
theorem RecordDatum.exists_slotBlock (u : Fin D.slotWidth → Fin D.slotWidth) (inj : Function.Injective u)
    (typed : ∀ p, u p ∈ slotLegs D (D.slotAt p).1) : ∃ g : D.Perms, D.slotBlock (le_refl _) g = u := by
  classical
  have ex : ∀ (s : D.sorts) (i : Fin (D.slots s)), ∃ i' : Fin (D.slots s),
      D.globalSlot ⟨s, i'⟩ = u (D.globalSlot ⟨s, i⟩) := by
    intro s i
    have h := typed (D.globalSlot ⟨s, i⟩)
    rw [D.slotAt_globalSlot', slotLegs, RecordDatum.mem_slotLegSet] at h
    obtain ⟨i', hi'⟩ := h
    exact ⟨i', by simpa using hi'⟩
  let h : ∀ s, Fin (D.slots s) → Fin (D.slots s) := fun s i => Classical.choose (ex s i)
  have hspec : ∀ s i, D.globalSlot ⟨s, h s i⟩ = u (D.globalSlot ⟨s, i⟩) := fun s i => Classical.choose_spec (ex s i)
  have hinj : ∀ s, Function.Injective (h s) := by
    intro s i j hij
    have e : u (D.globalSlot ⟨s, i⟩) = u (D.globalSlot ⟨s, j⟩) := by rw [← hspec, ← hspec, hij]
    have := D.globalSlot_injective (inj e)
    simpa using this
  refine ⟨fun s => Equiv.ofBijective (h s) (Finite.injective_iff_bijective.1 (hinj s)), ?_⟩
  funext p
  simp only [RecordDatum.slotBlock, Equiv.ofBijective_apply, Fin.castLE_refl]
  rw [hspec]
  congr 1
  exact D.globalSlot_slotAt' p

variable (laws : D.Laws)

include laws in
/-- **The resolution of the datum is the resolution of a resolved frame** (Lemma 13.27) whose product and slot action
carry the product and the slot action of the datum. -/
theorem resolution_eq_resolvedPi {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (Fr : ResolvedFrame Γ D.rdim)
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = Fr.mul r (r₁, r₂))
    (g : D.Perms) (g' : Γ) (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = Fr.α g' r r') :
    (D.resolution g).map L.complexEmbedding = (framePi Fr.mul Fr.α g')ᴴ * framePi Fr.mul Fr.α g' := by
  have hpi : (D.pi g).map L.complexEmbedding = framePi Fr.mul Fr.α g' := by
    ext i ⟨a, b⟩
    simp only [RecordDatum.pi, Matrix.map_apply, Matrix.of_apply, framePi, map_sum, map_mul, hmul, hα]
  unfold RecordDatum.resolution
  rw [Matrix.map_mul, hpi, ← hpi]
  congr 1
  ext i j
  simp [RecordDatum.adj, Matrix.conjTranspose_apply, laws.conj_embedding]

/-- The places carrying the code lines of the labelled resolution, one line for each global slot. -/
abbrev lineSlot {Q : Type} (slotOf : Fin D.slotWidth → Q) (j : Fin D.slotWord.length) : Q :=
  slotOf (Fin.cast D.length_slotWord j)

/-- The line slot map is bijective. -/
theorem lineSlot_bijective' {Q : Type} (slotOf : Fin D.slotWidth → Q) (hslot : Function.Injective slotOf)
    (onto : ∀ j, ∃ u, slotOf u = j) : Function.Bijective (lineSlot D slotOf) := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · have := hslot h
    exact Fin.cast_injective _ this
  · obtain ⟨u, hu⟩ := onto i
    exact ⟨Fin.cast D.length_slotWord.symm u, by simp [lineSlot, hu]⟩

section Merged

variable {slots : D.sorts → ℕ} (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)

/-- **The slot action of the datum is the slot action of the frame** (Lemma 13.27): every slot permutation `g` of the
datum is carried by a slot permutation `g'` of the frame, moving the place of each global slot to the place of its
image, with `α_g = α_{g'}` on the regular part. -/
def MergedActionTie : Prop :=
  ∀ g : D.Perms, ∃ g' : SlotPerm slots,
    (∀ v, MF.move g' (slotOf v) = slotOf (D.slotBlock (le_refl _) g v)) ∧
      ∀ r r', L.complexEmbedding (D.slotAction g r r') = MF.Fr.α g' r r'

include laws in
/-- **The resolution of the datum is the resolution of the regular part of the frame.** -/
theorem mergedAction_resolution
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (g : D.Perms) (g' : SlotPerm slots) (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = MF.Fr.α g' r r') :
    (D.resolution g).map L.complexEmbedding = MF.resProj g' :=
  resolution_eq_resolvedPi D laws MF.Fr hmul g g' hα

variable (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (onto : ∀ j, ∃ u, u ∈ slotLegs D (MF.sortQ j) ∧ slotOf u = j)

include laws hslot onto typed in
/-- **The code cups read the labelled resolution**: for a typed list `u` of leg values, the projections of the slot
permutations moving the place of the line `j` to the place of `u j` sum to the labelled resolution at `u` (the
resolution `π_{g'}ᴴ π_{g'}` when `u` is the block of `g`, zero otherwise). -/
theorem mergedTests_res (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = MF.Fr.mul r (r₁, r₂))
    (hact : MergedActionTie D MF slotOf) (u : TypedLegs (slotLegs D) (resSorts D)) :
    ∑ g ∈ Finset.univ.filter (fun g => ∀ w, MF.move g (lineSlot D slotOf w) = slotOf (u.1 w)), MF.resProj g =
      ((RecordCodeLegs.ofSlots D (le_refl _) laws).res u.1).map L.complexEmbedding := by
  classical
  have hbij := lineSlot_bijective' D slotOf hslot fun j => (onto j).imp fun _ h => h.2
  by_cases hg : ∃ g, (RecordCodeLegs.ofSlots D (le_refl _) laws).resBlock g = u.1
  · obtain ⟨g, hgu⟩ := hg
    rw [← hgu, (RecordCodeLegs.ofSlots D (le_refl _) laws).res_block g]
    obtain ⟨g', hmove, hα⟩ := hact g
    rw [mergedAction_resolution D laws MF hmul g g' hα]
    exact MF.sum_resProj_of_surjective _ _ hbij.2 g' fun w => hmove _
  · rw [(RecordCodeLegs.ofSlots D (le_refl _) laws).res_off u.1 (fun g e => hg ⟨g, e⟩),
      Matrix.map_zero _ (map_zero _)]
    refine MF.sum_resProj_of_not_exists _ _ fun ⟨g', hg'⟩ => hg ?_
    have uinj : Function.Injective u.1 := by
      intro x y hxy
      have e : MF.move g' (lineSlot D slotOf x) = MF.move g' (lineSlot D slotOf y) := by
        rw [hg' x, hg' y, hxy]
      exact hbij.1 ((MF.move g').injective e)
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

/-- **The slot action of the datum is the compressed slot action of the frame** (Lemma 13.27): every slot
permutation `g` of the datum is carried by a slot permutation `g'` of the frame, moving the slot of each global
slot to the slot of its image, with `α_g = α_{g'}` in the regular coordinates. -/
def SlotActionTie : Prop :=
  ∀ g : D.Perms, ∃ g' : SlotPerm (F.slotCount sort),
    (∀ v, slotPerm sort g' (slotOf v) = slotOf (D.slotBlock (le_refl _) g v)) ∧
      ∀ r r', L.complexEmbedding (D.slotAction g r r') = R.α g' r r'

/-- The slot action tie holds exactly when the merged action tie holds. -/
theorem slotActionTie_iff (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    SlotActionTie D F R slotOf ↔ MergedActionTie D (R.toMergedFrame full) slotOf :=
  Iff.rfl

include laws in
/-- **The resolution of the datum is the compressed resolution of the frame.** -/
theorem slotAction_resolution
    (hmul : ∀ r r₁ r₂, L.complexEmbedding (D.mul r (r₁, r₂)) = F.compMulOf sort R.ι r (r₁, r₂))
    (g : D.Perms) (g' : SlotPerm (F.slotCount sort))
    (hα : ∀ r r', L.complexEmbedding (D.slotAction g r r') = R.α g' r r') :
    (D.resolution g).map L.complexEmbedding = (F.compPi sort R.ι R.α g')ᴴ * F.compPi sort R.ι R.α g' := by
  rw [SymPlGH.Even.Record.compPi_resolvedFrame]
  exact resolution_eq_resolvedPi D laws R.resolvedFrame hmul g g' hα

variable (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (onto : ∀ j, ∃ u, u ∈ slotLegs D (sort j) ∧ slotOf u = j)

end Copy

end SymPlGH.Evaluation.Odd.Record
