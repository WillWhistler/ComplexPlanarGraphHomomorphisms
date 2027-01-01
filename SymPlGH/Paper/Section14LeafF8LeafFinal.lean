module

public import SymPlGH.Paper.Section14LeafF8LeafRoute
public import SymPlGH.Paper.Section14LeafF8SlotCombinatorics
public import SymPlGH.Paper.Section14LeafF8RouteMonoPermit
public import SymPlGH.Paper.Section14LeafF8PermitFacts
public import SymPlGH.Paper.Section14LeafF8CurrentRoute
public import SymPlGH.Paper.Section14LeafF8RouteLeaf

/-!
# A leaf with two lists at the route of an `F₈` datum (Section 14)

An `F₈` datum with an entrance of its route, the normalized state of the constant weight of the right side at the
half-degree one, and the variants `c₁`, `c₃` of the sources `1`, `3` (`exists_leafF8_datum_full`,
`exists_normalState_one`). At this route the readout of the constant weight at the half-degree one has a decoder coupon,
and at every block of it the components at the copies `D_{c₁}`, `D_{c₃}` of the lists with a nonzero column are
exactly the lists of the two reflections `r₀(K) = -K` and `r₁(K) = 2 - K`, the same reflection on both copies; the two
reflections agree at no number (`leaf_two_lists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
  SymPlGH.Paper.MonoFrame

/-- **An `F₈` datum with an entrance of its route**: fourier block, residue orders `2`, grades `0`, fields `1`, nonempty
fields on the right, and a tag of power one from the source `3` to the source `1`. -/
theorem exists_leafF8_datum_full :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 8),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val)) ∧
      D.residuePalette.leftOrder = 2 ∧ D.residuePalette.rightOrder = 2 ∧
      (∀ m, D.residuePalette.left_grade m = 0) ∧ (∀ m, D.residuePalette.right_grade m = 0) ∧
      (∀ m x, D.presentation.leftFields.get m x = 1) ∧ (∀ m y, D.presentation.rightFields.get m y = 1) ∧
      D.presentation.rightFields ≠ [] ∧ Nonempty (EvenRouteEntrance D Cy) ∧
      ∃ tag : RightCarryLabel Cy.tagPeriod 8, tag.power.val = 1 ∧ tag.start.val.val = 3 ∧ tag.finish.val.val = 1 := by
  obtain ⟨F, z, hz, conj, roots⟩ := SymPlGH.Paper.LeafF8Datum.exists_fourierEight_field
  obtain ⟨Cy, hper, raw⟩ := SymPlGH.Paper.LeafF8Datum.exists_cyclic hz
  refine ⟨_, _, SymPlGH.Paper.LeafF8Datum.frameOf F z, Cy,
    fourier_of_exp (SymPlGH.Paper.LeafF8Datum.embed_frameOf_block hz), rfl, rfl,
    fun m => (SymPlGH.Paper.LeafF8Datum.leftField_eq_one F z m).2,
    fun m => (SymPlGH.Paper.LeafF8Datum.rightField_eq_one F z m).2,
    fun m x => by rw [(SymPlGH.Paper.LeafF8Datum.leftField_eq_one F z m).1, Pi.one_apply],
    fun m y => by rw [(SymPlGH.Paper.LeafF8Datum.rightField_eq_one F z m).1, Pi.one_apply],
    SymPlGH.Paper.LeafF8Datum.rightFields_ne_nil F z,
    (exists_evenRouteEntrance Cy (SymPlGH.Paper.LeafF8Datum.frameOf_isEvenDatum F z) raw
      ⟨conj, fun n hn => roots n (by norm_num at hn; exact hn)⟩).2, ?_⟩
  rw [hper]
  exact ⟨⟨(⟨1, by norm_num⟩, ⟨⟨3, by norm_num⟩, by norm_num⟩, ⟨⟨1, by norm_num⟩, by norm_num⟩), by decide⟩,
    rfl, rfl, rfl⟩

/-- **The normalized state of the constant weight at the half-degree one** on the right shore. -/
theorem exists_normalState_one {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    (N : ℕ) (hN : 0 < N) (hR2 : D.residuePalette.rightOrder = 2) (gR : ∀ m, D.residuePalette.right_grade m = 0)
    (fR : ∀ m y, D.presentation.rightFields.get m y = 1) (hne : D.presentation.rightFields ≠ []) (hq : 0 < q) :
    ∃ m : NormalState D N true, m.1.2.val = 0 ∧ ∀ k,
      D.presentation.field.complexEmbedding (D.presentation.rightFields.get
        ⟨m.1.1.val, lt_of_lt_of_eq m.1.1.isLt (colourFields_length _)⟩ k) = 1 := by
  have hlen : 0 < D.presentation.rightFields.length := List.length_pos_of_ne_nil hne
  have hlen' : 0 < (framedFieldsOf D true).length := by
    rw [framedFieldsOf_length]; simpa using hlen
  refine ⟨⟨(⟨0, hlen'⟩, ⟨0, hN⟩), ?_, ⟨0, hq, ?_⟩⟩, rfl, fun k => by rw [fR, map_one]⟩
  · show framedGrade D true 0 ≡ 2 * (0 + 1) [MOD framedOrder D true]
    simp only [framedGrade, framedOrder, hR2, dif_pos hlen, gR]
    decide
  · show ((framedFieldsOf D true).getD 0 fun _ => 0) 0 ≠ 0
    have := colourFields_getD D.presentation.rightFields ⟨0, hlen⟩ 0 hq
    change ((colourFields D.presentation.rightFields).getD 0 fun _ => 0) 0 ≠ 0
    rw [this, fR]
    exact one_ne_zero

/-- **A leaf with two lists** (Section 14): there is an `F₈` datum (`C(x, y) = ζ₈^(xy)`) with an entrance of its route
and the normalized state `m` of the constant weight of the right side at the half-degree one, such that the decoder of
`m` is a coupon of the route, and at every block of every Morita lines of the datum of the typed names of the route
the components at the copies `D_{c₁}`, `D_{c₃}` (the variants of the sources `1` and `3`) of the lists with a nonzero
column there are exactly the lists of the reflections `r₀(K) = -K` and `r₁(K) = 2 - K`, read from the twisted tuple to
the tuple of the block, the same reflection on both copies; and the two reflections agree at no number. -/
theorem leaf_two_lists :
    ∃ (P₀ : Presentation 8 8) (R₀ : ResiduePalette P₀) (D : FramedProductData P₀ R₀)
      (Cy : FramedCyclicPresentation D 8) (E : EvenRouteEntrance D Cy) (m : NormalState D Cy.tagPeriod true)
      (t₁ t₃ : NativeSourceUnit Cy.tagPeriod 8) (h : RegularNumbering E.X),
      (∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val)) ∧
      m.1.2.val = 0 ∧ t₁.val.val = 1 ∧ t₃.val.val = 3 ∧ (∃ k, IsDecoderCoupon E.X m k) ∧
      LeafColumnLists₂ E.X h m t₁ t₃ 1 ∧ ∀ K : ZMod 4, (0 : ZMod 4) - K ≠ 2 - K := by
  obtain ⟨P₀, R₀, D, Cy, fourier, hL2, hR2, gL, gR, fLv, fRv, hne, ⟨E⟩, tag, -, hts, htf⟩ := exists_leafF8_datum_full
  obtain ⟨m, hm, hf⟩ := exists_normalState_one (D := D) Cy.tagPeriod (Nat.zero_lt_of_lt E.C.large) hR2 gR fRv hne
    (by norm_num)
  have h := regularNumbering E.X fourier
  have hmono : FusedMono (routeFamily E.X) :=
    mono_F8 E.X hL2 hR2 (fun i => by rw [gL]; exact ⟨0, rfl⟩) (fun i => by rw [gR]; exact ⟨0, rfl⟩)
      (fun i x => by rw [fLv, fLv]) (fun i x => by rw [fRv, fRv]) fourier
  refine ⟨P₀, R₀, D, Cy, E, m, tag.finish, tag.start, h, fourier, hm, htf, hts, exists_decoderCoupon E.X m, ?_, ?_⟩
  · exact leafColumnLists₂ hmono h (fun v hv => hv) (routeLeafInputs E.X fourier m hm hf tag.finish tag.start 1)
      (slotCombinatorics E.X h tag.finish tag.start)
  · intro K hK
    have := congrArg (· + K) hK
    simp at this
    exact absurd this (by decide)

end SymPlGH.Paper.LeafF8.Permit
