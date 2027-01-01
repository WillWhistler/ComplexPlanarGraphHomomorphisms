module

public import SymPlGH.Even.Direct.Route.RouteFrameAt
public import SymPlGH.Even.Direct.Route.RouteField
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Even.Direct.Route.RouteRefDatum
public import SymPlGH.Evaluation.Odd.Record.TwistRealise

/-!
# The numbers fixed with the frame and the names of the route

Lemma 14.37 (coordinates in one fixed number field, stable under conjugation and containing every fixed constant),
Lemmas 14.24 and 14.32 (the carriers and the readers of the names), Section 14 (a placed diagram carries multipliers
of the fixed field only), Lemma 14.24 (the copy reorders of the regular range).

Before the letter coordinates of the table are chosen, the numbers of the route that do not depend on them are fixed:
the numbers of the frame at its root (`frameValues`); for every tag the code passages through its carrier `W` and the
chart of its packet (`tagValues`); for every bank the probe passages and the atoms of its pointed code (`bankLValues`,
`bankRValues`); the probe passages through the rails (`railValues`); the entries of the copy reorders of the regular
range (`routeReorderEntries`), which twist the datum of the typed names; the matrix units and the letter lines of the
datum of the typed names in reference letter coordinates, and those coordinates (`routeRefValues`), from which the
letter lines in the coordinates of the letters are read. The carriers of the names of the datum are these carriers
moved to the letter coordinates `Jᴴ K`, `K` the chart of the packet and `J` the letter coordinates of the table; for a
bank the carried atom chart drops out of `K`. The letters of the table are taken over a field containing all these
numbers (`routeLetters`, by `exists_routeField`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted
  FieldReaderCycle

/-- The entries of a matrix. -/
def matrixEntries {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : Finset ℂ :=
  Finset.univ.image fun p : m × n => A p.1 p.2

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- A value is a matrix entry exactly when it is some entry. -/
theorem mem_matrixEntries {m n : Type} [Fintype m] [Fintype n] {A : Matrix m n ℂ} {z : ℂ} :
    z ∈ matrixEntries A ↔ ∃ i j, A i j = z := by
  simp [matrixEntries]

variable (D DL DR C) in
/-- **The numbers of the carrier `W` of a tag fixed before the letter coordinates** (Section 14 and
Lemmas 14.24 and 14.32):
the entries of the passages of the codes through its packet, read in the chart of the packet, and of that chart (the
phased class chart). The currents, pads and field currents of a bank carry the numbers of their bank (`bankLValues`,
`bankRValues`): their chart is `pin K'`, and `K'` drops out of the carriers in letter coordinates. -/
def tagValues (tag : RightCarryLabel period phasePeriod) : Finset ℂ :=
  (Finset.univ.biUnion fun c => matrixEntries (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator) ∪
    matrixEntries (C.packetAt DL.control tag).val.cut.chart

variable (D DL DR C) in
/-- **The numbers of the carrier `W` of a tag are algebraic** (for Lemma 14.13). -/
theorem tagValues_algebraic (tag : RightCarryLabel period phasePeriod) :
    ∀ z ∈ tagValues D DL DR C tag, IsAlgebraic ℚ z := by
  intro z hz
  simp only [tagValues, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_matrixEntries] at hz
  rcases hz with ⟨c, i, j, rfl⟩ | ⟨y, a, rfl⟩
  · exact carrierPassOperator_algebraic D DL DR C tag c i j
  · exact carrierCutChart_algebraic D DL DR C tag y a

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The numbers of the currents of `Bank_L`** read by `Q_L` (Lemma 13.23): the entries of the probe passages of the
local codes through `A_L` and of the atoms of `Q_L`. In letter coordinates `Jᴴ K` the carried atom chart drops out, so
these and the letter coordinates give the carriers and readers of every current of the bank. -/
def bankLValues : Finset ℂ :=
  (Finset.univ.biUnion fun s => matrixEntries
    (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage) ∪
    Finset.univ.biUnion fun a => matrixEntries (L.split.codeAtom a)

/-- **The numbers of the currents of `Bank_R`** read by `Q_R` (Lemma 13.23). -/
def bankRValues : Finset ℂ :=
  (Finset.univ.biUnion fun s => matrixEntries
    (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage) ∪
    Finset.univ.biUnion fun a => matrixEntries (T.split.codeAtom a)

/-- **The numbers of the rails fixed before the letter coordinates**: the entries of the probe passages of the local
codes through `A_L` and `A_R`, the passages of the rails; their point readers are blocks of these passages. -/
def railValues : Finset ℂ :=
  (Finset.univ.biUnion fun s => matrixEntries
    (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage) ∪
    Finset.univ.biUnion fun s => matrixEntries
      (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage

/-- The left bank values are algebraic. -/
theorem bankLValues_algebraic : ∀ z ∈ bankLValues X, IsAlgebraic ℚ z := by
  intro z hz
  simp only [bankLValues, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_matrixEntries] at hz
  rcases hz with ⟨s, i, j, rfl⟩ | ⟨a, i, j, rfl⟩
  · exact (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic
      (localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes s) i j
  · exact L.codeAtom_algebraic a i j

/-- The right bank values are algebraic. -/
theorem bankRValues_algebraic : ∀ z ∈ bankRValues X, IsAlgebraic ℚ z := by
  intro z hz
  simp only [bankRValues, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_matrixEntries] at hz
  rcases hz with ⟨s, i, j, rfl⟩ | ⟨a, i, j, rfl⟩
  · exact (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic
      (localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes s) i j
  · exact T.codeAtom_algebraic a i j

/-- **The numbers of the rails are algebraic** (for Lemma 14.13): probe passages with algebraic charts. -/
theorem railValues_algebraic : ∀ z ∈ railValues X, IsAlgebraic ℚ z := by
  intro z hz
  simp only [railValues, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_matrixEntries] at hz
  rcases hz with ⟨s, i, j, rfl⟩ | ⟨s, i, j, rfl⟩
  · exact (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic
      (localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes s) i j
  · exact (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic
      (localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes s) i j

/-- **The entries of the copy reorders of the regular range of the route** (Lemma 14.24): the twists of the
datum of the typed names, read in the field of the letters. -/
abbrev routeReorderEntries : Finset ℂ :=
  reorderEntries (F₀ := carrierCodes D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
    X.keep X.finite) (routeSort X) (routeResolution X) (routeSort_full X)

/-- **The entries of the copy reorders of the route are algebraic** (for Lemma 14.13). -/
theorem routeReorderEntries_algebraic : ∀ z ∈ routeReorderEntries X, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨⟨t, i, j⟩, -, rfl⟩ := Finset.mem_image.mp hz
  exact copyReorderComp_algebraic (F₀ := carrierCodes D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left
    X.right X.conjK X.keep X.finite) (routeSort X) (routeResolution X) (routeSort_full X)
    (routeFamily_cross_algebraic X) (routeResolution_algebraic X) t i j

/-- The indices of the numbers of the route fixed before the letter coordinates. -/
abbrev RouteValueIdx : Type :=
  FrameValueIdx (routeResolution X) (routeRoot X) (routeReading X) ⊕
    (Σ tag : RightCarryLabel period phasePeriod, tagValues D DL DR C tag) ⊕ bankLValues X ⊕ bankRValues X ⊕
    (railValues X ⊕ routeReorderEntries X ⊕ routeRefValues X)

/-- **The numbers of the route fixed before the letter coordinates** (for Lemma 14.13): those of the frame at its root,
of the carriers `W` of the tags, of the two banks, of the rails, of the copy reorders, and of the lines of the datum of
the typed names in the reference coordinates with those coordinates. -/
def routeValues : RouteValueIdx X → ℂ
  | .inl v => frameValues _ _ _ v
  | .inr (.inl z) => z.2.1
  | .inr (.inr (.inl z)) => z.1
  | .inr (.inr (.inr (.inl z))) => z.1
  | .inr (.inr (.inr (.inr (.inl z)))) => z.1
  | .inr (.inr (.inr (.inr (.inr (.inl z))))) => z.1
  | .inr (.inr (.inr (.inr (.inr (.inr z))))) => z.1

/-- **The numbers of the route fixed before the letter coordinates are algebraic** (for Lemma 14.13). -/
theorem routeValues_algebraic : ∀ i, IsAlgebraic ℚ (routeValues X i)
  | .inl v => frameValues_algebraic _ (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeRoot_frameRootAt X).algebraic (routeRoot_frameRootAt X).reading_algebraic v
  | .inr (.inl z) => tagValues_algebraic D DL DR C z.1 z.2.1 z.2.2
  | .inr (.inr (.inl z)) => bankLValues_algebraic X z.1 z.2
  | .inr (.inr (.inr (.inl z))) => bankRValues_algebraic X z.1 z.2
  | .inr (.inr (.inr (.inr (.inl z)))) => railValues_algebraic X z.1 z.2
  | .inr (.inr (.inr (.inr (.inr (.inl z))))) => routeReorderEntries_algebraic X z.1 z.2
  | .inr (.inr (.inr (.inr (.inr (.inr z))))) => routeRefValues_algebraic X z.1 z.2

/-- **The letters of the route over a field containing its fixed numbers** (Lemma 14.37, Theorem 14.1). -/
theorem exists_routeLetters : ∃ (E : EvenTableLetters D DL DR C) (ι : D.presentation.field.K →ₐ[ℚ] E.K.K),
    E.ι = ι.toRingHom ∧ ∀ i, routeValues X i ∈ Set.range E.K.complexEmbedding :=
  exists_routeField (routeValues X) (routeValues_algebraic X) X.fixed

/-- **The letters of the replay table of the route** (Theorem 14.1). -/
def routeLetters : EvenTableLetters D DL DR C := (exists_routeLetters X).choose

/-- The field of the datum in the field of the letters of the route. -/
def routeLettersι : D.presentation.field.K →ₐ[ℚ] (routeLetters X).K.K := (exists_routeLetters X).choose_spec.choose

/-- The embedding of the route letters is the route ring map. -/
theorem routeLetters_ι : (routeLetters X).ι = (routeLettersι X).toRingHom :=
  (exists_routeLetters X).choose_spec.choose_spec.1

/-- Every route value lies in the range of the complex embedding. -/
theorem routeValues_range : ∀ i, routeValues X i ∈ Set.range (routeLetters X).K.complexEmbedding :=
  (exists_routeLetters X).choose_spec.choose_spec.2

end SymPlGH.Record.Direct
