module

public import SymPlGH.Even.Direct.Route.RouteReplayLedger
public import SymPlGH.Even.Direct.Route.RouteTableSide
public import SymPlGH.Even.Direct.Even.EvenIslandInputs
public import SymPlGH.Even.Direct.Even.EvenReplayCubes
public import SymPlGH.Even.Direct.Seed.SeedOwnersProgram
public import SymPlGH.Even.Direct.Route.RouteSeedFacts
public import SymPlGH.Even.Direct.Seed.SeedSitesFramed

/-!
# The table side of the move identities at the route

See Section 14, Lemmas 14.13, 14.22, 14.23, 14.34 and 14.37, with Lemma 14.21 (the seed).

The move identities of the replay at the route (`routePrefixMoves`) read the table of the route through its folded
extraction (`routeExtraction`): the island completion of its two shores (`routeIslands`), whose equality candidates
exist in the bank since the field decoders of the seed are actual (`routeIslandCandidates`), the source cube of its old
words (`routeOldWordCubes`), the decoders of the two shores apart (`routeDecoders_apart`), the vacua listed at their
currents (`routeVacua_typed`) and the closures of the charts of the vacua listed at the dual currents
(`routeClosures_typed`). The labels and letters the retirement and the move of tag 1 read are at most `routeLam`
(`routeLam_retire`, `routeLam_tag1`), so at most every bound above it.

The block of the entrance coupons of the seed of the route is the block of the datum (`routeEntBlock_eq`): the Hadamard
matrix of the table is the block of the datum read in the letters. So for a design whose seed is the seed program with
every owner on its own block and whose outside factor is the factor program, both at the entrance coupons of the seed of
the route, the seed state denotes the live map at the clock `0` and the outside factor times the value of the seed state
is the value of the input (`routeSeed_moveFields`), the root order of the fields the tag period of a cyclic presentation
of the datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Decision.Even.Exist
open scoped NumberField

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-! ## The island completion and the types of the vacua -/

/-- **The vacuum of a current of a bank carries the letter of the current** in the folded extraction of the table of
the route (for Lemma 14.13). -/
theorem routeExtraction_vacLetter (s : Bool) (M : TableBank DL DR s) :
    (routeExtraction X).vacLetter (EvenTableInputs.labelNumber
      (.vacuum s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period))) =
        (routeLetters X).bankN s M :=
  (routeTableInputs X).tableFoldedExtraction_vacLetter X.fixed X.finite (route_fd X) (routeTyping X) rfl s M

/-- **The island completion of the table of the route** (for Lemma 14.13) at its folded extraction. -/
def routeIslands (b : Bool) : (routeTable X (routeTyping X)).IslandCompletion (routeExtraction X) b :=
  (routeTableInputs X).replayTable_islandCompletion (route_fd X) (routeTyping X) (routeExtraction X)
    (routeExtraction_vacLetter X) b

/-- **The equality candidate of every island of the table of the route exists in the bank** (for
Lemma 14.13): the field decoders of the seed of the route are actual. -/
theorem routeIslandCandidates (b : Bool) :
    (routeTable X (routeTyping X)).IslandCandidates (routeExtraction X) b (routeIslands X b) :=
  (routeTableInputs X).replayTable_islandCandidates_of_fields (route_fd X) (routeTyping X) (routeExtraction X)
    (routeExtraction_vacLetter X) (routeInputs_spec X (routeTyping X)).1 b

/-- **The old words of the table of the route carry the source cube** (Theorem 14.1). -/
theorem routeOldWordCubes : (routeTable X (routeTyping X)).OldWordCubes :=
  (routeTableInputs X).replayTable_oldWordCubes (route_fd X) (routeTyping X)

/-- **The decoders of the two shores of the table of the route are apart** (for Lemma 14.13): a decoder label names its
shore. -/
theorem routeDecoders_apart :
    ∀ l ∈ (routeTable X (routeTyping X)).decoders true, l ∉ (routeTable X (routeTyping X)).decoders false :=
  fun _ hl => TableLabel.not_mem_numbersWhere_of (p := TableLabel.IsDecoder true) (p' := TableLabel.IsDecoder false)
    (fun l h => by cases l <;> simp_all [TableLabel.IsDecoder]) hl

/-- **An old label of the table of the route is listed at its own type only** at the typing of the route. -/
theorem routeTyping_types_old {l : ℕ} (hl : l ∈ (routeTable X (routeTyping X)).oldLabels) :
    (routeTyping X).types l = [(routeTableInputs X).couponType l] :=
  EvenTableInputs.routeTypingAt_types_old hl

/-- **A vacuum of the table of the route is listed at its current** (for Lemma 14.13): its one listed type is its
own, the flagged letter of its current (the hypothesis `hvac` of `routePrefixMoves`). -/
theorem routeVacua_typed : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, (routeTyping X).listOne ω = false →
    (([] : Word), [((routeExtraction X).vacLetter ω, true)]) ∈ (routeTyping X).types ω := by
  intro b ω hω _
  have hold := (routeTable X (routeTyping X)).vacuaOld b ω hω
  obtain ⟨M, rfl⟩ := EvenTableInputs.exists_vacuum_of_mem_vacua (route_fd X) (routeTyping X) hω
  rw [routeTyping_types_old X hold, (routeTableInputs X).couponType_vacuum b M, routeExtraction_vacLetter X b M]
  exact List.mem_singleton_self _

/-- **The closure of the chart of a vacuum is listed at the dual current** (for Lemma 14.13): the chart of the
vacuum is listed on `[N, Aᵛ, A]`, `N` the letter of the current, and its closure, a further label of the key data of
the route, at `[Nᵛ] → [Aᵛ, A]` (the hypothesis `hcl` of `routePrefixMoves`). -/
theorem routeClosures_typed : ∀ b, ∀ ω ∈ (routeTable X (routeTyping X)).vacua b,
    ([((routeExtraction X).vacLetter ω, true)],
      [((routeTable X (routeTyping X)).L.strand b, true), ((routeTable X (routeTyping X)).L.strand b, false)]) ∈
      (routeTyping X).types ((routeTable X (routeTyping X)).islandLabel
        (.cl ((routeTable X (routeTyping X)).L.strand b) 0 ((routeIslands X b).chartRaw ω))) := by
  intro b ω hω
  have hch : (routeIslands X b).chartRaw ω ∈ (routeTable X (routeTyping₀ X)).charts b :=
    (routeIslands X b).chartRawMem ω hω
  have hold : (routeTable X (routeTyping₀ X)).islandLabel
      (.cl ((routeTable X (routeTyping₀ X)).L.strand b) 0 ((routeIslands X b).chartRaw ω)) ∉
        (routeTable X (routeTyping₀ X)).oldLabels :=
    ((routeTable X (routeTyping₀ X)).islandLabel_apart _).1
  have ht : (([] : Word), [((routeTableInputs X).foldVacLetter ω, false),
      ((routeTable X (routeTyping₀ X)).L.strand b, true), ((routeTable X (routeTyping₀ X)).L.strand b, false)]) ∈
        routeChartTypes X (routeTyping₀ X) ((routeIslands X b).chartRaw ω) := by
    unfold routeChartTypes
    refine List.mem_flatMap.mpr ⟨b, by cases b <;> simp, List.mem_filterMap.mpr ⟨ω, hω, ?_⟩⟩
    exact ite_eq_left rfl
  exact RouteKeyData.mem_routeTypes_withClosures (T := routeTable X (routeTyping₀ X))
    (lab := (routeTable X (routeTyping₀ X)).islandLabel) (chartTypes := routeChartTypes X (routeTyping₀ X))
    ((routeKeyData₀ X (routeTyping₀ X)).withDecoders (routeTable X (routeTyping₀ X))
      (routeTableInputs X).decoderTypes) hch hold ht rfl

/-! ## The bound on the labels and letters -/

/-- The labels and letters read by the retirement and by the move of tag 1 at the route: COPY, the strips and the
corners, and on each shore the island labels, the decoders, the vacua and the letters of their currents. -/
def routeLamList : List ℕ :=
  [(routeTable X (routeTyping X)).L.copy, (routeTable X (routeTyping X)).strip false,
    (routeTable X (routeTyping X)).strip true, (routeTable X (routeTyping X)).L.corner false,
    (routeTable X (routeTyping X)).L.corner true] ++
  [false, true].flatMap fun b => (routeTable X (routeTyping X)).islandLabels b ++
    (routeTable X (routeTyping X)).decoders b ++ (routeTable X (routeTyping X)).vacua b ++
    ((routeTable X (routeTyping X)).vacua b).map (routeExtraction X).vacLetter

/-- **A bound on the labels and letters read by the moves at the route** (for Lemma 14.13): the sum of
`routeLamList`. -/
def routeLam : ℕ := (routeLamList X).sum

/-- Every member of the route growth list is at most the route growth constant. -/
theorem le_routeLam {l : ℕ} (h : l ∈ routeLamList X) : l ≤ routeLam X := List.le_sum_of_mem h

/-- **The labels and letters read by the retirement are at most every bound above `routeLam`** (the hypothesis `hΛ` of
`routePrefixMoves`): the island labels, the decoders and the vacua of each shore and the letters of their currents. -/
theorem routeLam_retire {Λ : ℕ} (hΛ : routeLam X ≤ Λ) : ∀ b,
    (∀ l ∈ (routeTable X (routeTyping X)).islandLabels b, l ≤ Λ) ∧
      (∀ l ∈ (routeTable X (routeTyping X)).decoders b, l ≤ Λ) ∧
        ∀ ω ∈ (routeTable X (routeTyping X)).vacua b, ω ≤ Λ ∧ (routeExtraction X).vacLetter ω ≤ Λ := by
  have hmem : ∀ b, ∀ l ∈ (routeTable X (routeTyping X)).islandLabels b ++ (routeTable X (routeTyping X)).decoders b ++
      (routeTable X (routeTyping X)).vacua b ++ ((routeTable X (routeTyping X)).vacua b).map
        (routeExtraction X).vacLetter, l ≤ Λ := fun b l hl =>
    (le_routeLam X (List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, by cases b <;> simp, hl⟩))).trans hΛ
  intro b
  refine ⟨fun l hl => hmem b l (by simp [hl]), fun l hl => hmem b l (by simp [hl]), fun ω hω => ⟨hmem b ω ?_,
    hmem b _ ?_⟩⟩
  · simp [hω]
  · exact List.mem_append_right _ (List.mem_map_of_mem hω)

/-- **COPY, the strips, the corners and the decoders are at most every bound above `routeLam`** (the hypothesis `hΛ₁`
of `routePrefixMoves`). -/
theorem routeLam_tag1 {Λ : ℕ} (hΛ : routeLam X ≤ Λ) :
    (routeTable X (routeTyping X)).L.copy ≤ Λ ∧ ∀ t, (routeTable X (routeTyping X)).strip t ≤ Λ ∧
      (routeTable X (routeTyping X)).L.corner t ≤ Λ ∧ ∀ l ∈ (routeTable X (routeTyping X)).decoders t, l ≤ Λ := by
  have hhead : ∀ l ∈ [(routeTable X (routeTyping X)).L.copy, (routeTable X (routeTyping X)).strip false,
      (routeTable X (routeTyping X)).strip true, (routeTable X (routeTyping X)).L.corner false,
      (routeTable X (routeTyping X)).L.corner true], l ≤ Λ :=
    fun l hl => (le_routeLam X (List.mem_append_left _ hl)).trans hΛ
  refine ⟨hhead _ List.mem_cons_self, fun t => ⟨hhead _ ?_, hhead _ ?_, (routeLam_retire X hΛ t).2.1⟩⟩
  · cases t <;> simp
  · cases t <;> simp

/-! ## The seed -/

/-- **The block of the entrance coupons of the seed of the route is the block of the datum** (Lemma 14.13): the Hadamard
matrix of the table is the block of the datum read in the letters, and the map of the field of the datum into the
letters is injective. -/
theorem routeEntBlock_eq (a b : ℕ) (ha : a < q) (hb : b < q) :
    routeEntBlock X a b = D.presentation.block ⟨a, ha⟩ ⟨b, hb⟩ := by
  have e := (routeEnt X).hadamard a b ha hb
  change (if h : a < q ∧ b < q then (routeLetters X).H ⟨a, h.1⟩ ⟨b, h.2⟩ else 0) = _ at e
  rw [dite_eq_left ⟨ha, hb⟩] at e
  change (routeLetters X).ι (D.presentation.block ⟨a, ha⟩ ⟨b, hb⟩) ^ 1 = _ at e
  rw [pow_one] at e
  exact ((routeLetters X).ι.injective e).symm

variable {n : ℕ} (Cp : FramedCyclicPresentation D n)

/-- **The two seed fields of the move identities at the route** (for Lemma 14.13): for a design whose
seed is the seed program with every owner on its own block and whose outside factor is the factor program, both at the
entrance coupons of the seed of the route, the fields of the datum and its legal placements, with the root order the
tag period of a cyclic presentation of the datum, the seed state denotes the live map at the clock `0`, and the outside
factor times the value of the ledger and of the seed state is the value of the input, read through `routeIota` (the
fields `seedDenotes` and `seedValue` of `routePrefixMoves`). -/
theorem routeSeed_moveFields (d : ℕ) [NumberField (Fld D d)]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d)))) {G : Type} [CommGroup G]
    [Fintype (CommGroup.torsion G)] {k : ℕ} (embedding : ScalarLedger G k →* S.unit (Fld D d))
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (hseed : design.seed = seedOwnerProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 G k)
    (hfactor : design.factor = factorProgramOf (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
      (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 d) :
    (∀ x, StateDenotes (routeTable X (routeTyping X)) (design.seed.run x).1 (liveMapAt (fun y => dartShore y) x 0)
      (design.seed.run x).1) ∧
    (∀ x, routeIota X d (fieldedValue D.presentation x.val.val.val.val) =
      routeIota X d (design.factor.run x) * (routeIota X d (ledgerValue S embedding (design.seed.run x).2) *
        stateDenote (routeTable X (routeTyping X)).alphabet (design.seed.run x).1)) := by
  have hL := colourFields_length D.presentation.leftFields
  have hR := colourFields_length D.presentation.rightFields
  have hleft : ∀ (j : Fin D.presentation.leftFields.length) (c : Fin q),
      (framedFieldsOf D false).getD j.val (fun _ => 0) c.val = D.presentation.leftFields.get j c :=
    fun j c => colourFields_getD D.presentation.leftFields j c.val c.isLt
  have hright : ∀ (j : Fin D.presentation.rightFields.length) (c : Fin q),
      (framedFieldsOf D true).getD j.val (fun _ => 0) c.val = D.presentation.rightFields.get j c :=
    fun j c => colourFields_getD D.presentation.rightFields j c.val c.isLt
  obtain ⟨den, val⟩ := seedOwner_moveFields (routeTable X (routeTyping X)) (routeEnt X) (framedFieldsOf D)
    (framedLegal D) Cp.tagPeriod (routeEnt_spec X).2.2.2.2.1 d S embedding design hseed hfactor
    (routeTable X (routeTyping X)).q_nonzero rfl Cp.tag_period_positive
    (routeSeed_roots X Cp)
    sitesLegal_framed (marksBounded_of_length (framedFieldsOf D) hL hR) (routeEntBlock_eq X) hleft hright
  refine ⟨den, fun x => ?_⟩
  have e := val x
  rw [routeLetters_ι X] at e
  exact e

end Route

end SymPlGH.Record.Direct
