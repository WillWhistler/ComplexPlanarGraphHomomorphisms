module

public import SymPlGH.Even.Direct.Route.RouteDatumAt

/-!
# The entries of the datum of the route lie in the field of its letters

For the proof of Theorem 14.1: one fixed number field, stable under conjugation and containing every fixed
constant (Lemma 14.37), and a placed diagram carries multipliers of the fixed field only.

The range of the complex embedding of the field of the letters of the route (`routeRange`) is a subfield of `ℂ` closed
under conjugation (`starClosed_routeRange`). The numbers fixed with the frame and the carriers, and the entries of the
copy reorders, lie in it by the choice of the field (`routeValues_mem`, `mem_routeRange_of_reorderEntries`), the letter
coordinates by the reading of the letters (`letterJ_mem`). So every entry
of the datum of the route lies in it (`routeDatum_entries_range`): the frame parts are entries of the frame datum, the
carriers and readers of the names lie in it (`routeNameCarriers_mem`), the coupons are images of entries of the table,
and the cups and caps have the entries `0` and `1`. The section of the embedding on its range reads the datum in the
field of the letters (`routeDatum_rangeSection`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The range of the complex embedding of the field of the letters of the route.** -/
abbrev routeRange : Subfield ℂ := (routeLetters X).K.complexEmbedding.fieldRange

/-- The range is closed under complex conjugation: the conjugation of the field reads as complex conjugation. -/
theorem starClosed_routeRange : SymPlGH.FieldEntries.StarClosed (routeRange X) :=
  SymPlGH.FieldEntries.starClosed_fieldRange _ (routeLetters X).star_emb

/-- **The numbers of the route fixed before the letters lie in the range** (for Lemma 14.32), by the
choice of the field. -/
theorem routeValues_mem (i : RouteValueIdx X) : routeValues X i ∈ routeRange X := by
  obtain ⟨x, hx⟩ := routeValues_range X i
  exact ⟨x, hx⟩

/-- **The letter coordinates of the table lie in the range** (Theorem 14.1): they are read from the letters. -/
theorem letterJ_mem (k : EntranceTableKey D period phasePeriod DL DR) :
    ∀ y i, letterJ (routeLetters X) k y i ∈ routeRange X := by
  intro y i
  have h := (routeLetters X).read k ((routeLetters X).eX k (letterCoordEquiv (routeLetters X) k i)) y
  rw [Equiv.symm_apply_apply] at h
  exact ⟨_, h⟩

/-- The entries of the frame datum lie in the route range. -/
theorem mem_routeRange_of_frame {z : ℂ}
    (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) : z ∈ routeRange X :=
  routeValues_mem X (.inl (.inl ⟨z, hz⟩))

/-- The tag values lie in the route range. -/
theorem mem_routeRange_of_tagValues {tag : RightCarryLabel period phasePeriod} {z : ℂ}
    (hz : z ∈ tagValues D DL DR C tag) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inl ⟨tag, z, hz⟩))

/-- The left bank values lie in the route range. -/
theorem mem_routeRange_of_bankLValues {z : ℂ} (hz : z ∈ bankLValues X) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inr (.inl ⟨z, hz⟩)))

/-- The right bank values lie in the route range. -/
theorem mem_routeRange_of_bankRValues {z : ℂ} (hz : z ∈ bankRValues X) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inr (.inr (.inl ⟨z, hz⟩))))

/-- The rail values lie in the route range. -/
theorem mem_routeRange_of_railValues {z : ℂ} (hz : z ∈ railValues X) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inr (.inr (.inr (.inl ⟨z, hz⟩)))))

/-- **The entries of the copy reorders of the route lie in the range** (Lemma 14.24), by the choice of the
field. -/
theorem mem_routeRange_of_reorderEntries {z : ℂ} (hz : z ∈ routeReorderEntries X) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inr (.inr (.inr (.inr (.inl ⟨z, hz⟩))))))

/-- **The numbers of the lines of the datum of the typed names in the reference coordinates, and those coordinates, lie
in the range** (for Lemma 14.32), by the choice of the field. -/
theorem mem_routeRange_of_refValues {z : ℂ} (hz : z ∈ routeRefValues X) : z ∈ routeRange X :=
  routeValues_mem X (.inr (.inr (.inr (.inr (.inr (.inr ⟨z, hz⟩))))))

/-- **The carriers and readers of the names of the route lie in the range** (for Lemma 14.13). -/
theorem routeNameCarriers_range (R : RouteTyping) (i : Fin (routeKeyData X R).names.length) :
    NameCarriers.EntriesIn (routeRange X) (routeNameCarriers X R i) :=
  routeNameCarriers_mem X R (routeRange X) (starClosed_routeRange X) (fun k => letterJ_mem X k)
    (fun s i j => mem_routeRange_of_bankLValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun a i j => mem_routeRange_of_bankLValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun s i j => mem_routeRange_of_bankRValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun a i j => mem_routeRange_of_bankRValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun _ c i j => mem_routeRange_of_tagValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun _ y a => mem_routeRange_of_tagValues X (Finset.mem_union_right _ (mem_matrixEntries.mpr ⟨y, a, rfl⟩)))
    (fun s i j => mem_routeRange_of_railValues X (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩)))
    (fun s i j => mem_routeRange_of_railValues X (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_matrixEntries.mpr ⟨i, j, rfl⟩⟩))) i

variable (R : RouteTyping)

/-- **Every entry of the datum of the route lies in the range** (the fixed field of Lemma 14.37): the frame parts are
entries of the frame datum at the root of the frame, the names carry carriers in the range, the coupons are read from
the table and the genuine cups and caps have the entries `0` and `1`. -/
theorem routeDatum_entries_range : ∀ z ∈ (routeDatumAt X R).complexData.entries, z ∈ routeRange X := by
  have hframe := fun z (hz : z ∈ (frameDatumAt (routeResolution X) (routeRoot X) (routeReading X)).entries) =>
    mem_routeRange_of_frame X hz
  have hN := routeNameCarriers_range X R
  intro z hz
  exact oldFrameDatumAt_entries_mem (routeDatumAt X R).resolution (2 * (routeKeyData X R).names.length)
    (routeDatumAt X R).dim (routeDatumAt X R).letterCarrier dualAt (routeDatumAt X R).inputs
    (routeDatumAt X R).letterReader (routeRange X) (starClosed_routeRange X) (routeRoot X) (routeReading X)
    (fun i p => hframe _ ((frameDatumAt _ _ _).mul_mem i p)) (fun i => hframe _ ((frameDatumAt _ _ _).unit_mem i))
    (fun g i j => hframe _ ((frameDatumAt _ _ _).slotAction_mem g i j))
    (fun i => hframe _ ((frameDatumAt _ _ _).root_mem i)) (fun i => hframe _ ((frameDatumAt _ _ _).reading_mem i))
    (fun x i => routeValues_mem X (.inl (.inr (.inl (x, i)))))
    (fun s i x t => routeValues_mem X (.inl (.inr (.inr ⟨s, i, x, t⟩))))
    (fun a => (hN (nameOf a)).1 (orientOf a)) (fun a => (hN (nameOf a)).2 (orientOf a))
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => SymPlGH.FieldEntries.indicator _)
    (fun _ _ _ => SymPlGH.FieldEntries.indicator _) z hz

/-- **The datum of the route is read in the field of its letters** (for Lemma 14.13): the section of
the complex embedding
on its range returns every entry of the datum. -/
theorem routeDatum_rangeSection : ∀ z ∈ (routeDatumAt X R).complexData.entries,
    (routeLetters X).K.complexEmbedding (rangeSection (routeLetters X).K z) = z := fun z hz =>
  rangeSection_spec _ (routeDatum_entries_range X R z hz)

end SymPlGH.Record.Direct
