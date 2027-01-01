module

public import SymPlGH.Even.Direct.Route.RouteValues
public import SymPlGH.Decision.Even.Exist.SeedColumnShaped
public import SymPlGH.Even.Direct.Route.RouteDatum
public import SymPlGH.Even.Direct.Route.RouteChartsUnlisted
public import SymPlGH.Even.Direct.Route.RouteDecoderKeys
public import SymPlGH.Even.Direct.Even.EvenIslandCompletion
public import SymPlGH.Even.Direct.IslandLabels
public import SymPlGH.Even.Direct.Table.TableWordPacket
public import SymPlGH.Even.Direct.PhysicalEntries
public import SymPlGH.Even.Direct.CornerLaws

/-!
# The datum of the route at the replay table of its letters

See Section 14 (the table is fixed with the datum), Lemma 14.20 (the entrance
input of the seed), Lemmas 14.24 and 13.23 (the carriers and readers of the names), and Lemmas 14.34 and 14.37
(the coupons of the route catalogue and the closures of the charts).

Over the letters of the route (`routeLetters`) the completed coupons, the field decoders and their squares of the seed
are chosen before any typing of the route (`routeInputsShaped`, from `exists_entranceInput_typed_at_period_shaped`). For every
typing `R` the replay table of these inputs (`routeTable`) carries the key data of the route catalogue
(`routeKeyData`): the own types of the old labels, the closures of the charts at the chart words of the vacua whose
unnormalised chart they read (`routeChartTypes`), the names (the old letters, the two strands and the host), the rail
letters (the two strands in both orientations), the letter transports of the table and the passages of the dual rails.
The names carry the carriers of their keys or of the rails (`routeNameCarriers`), with their entries in every
conjugation-closed subfield of `ℂ` containing the letter coordinates and the numbers of the carriers
(`routeNameCarriers_mem`), and the datum of the route is the datum of the catalogue on the frame of the route
(`routeDatumAt`, rooted at the root of the frame).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted SymPlGH.Decision.Even.Exist FieldReaderCycle
open SymPlGH.FieldEntries (algebraicSubfield mem_algebraicSubfield starClosed_algebraicSubfield)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The inputs of the seed before the typing of the route, with the explicit column decoders** (Lemmas 14.20
and 14.13, Step 5 of the proof of Lemma 14.13): every field decoder of the shore `R` is the explicit decoder of a column
vertex. -/
theorem routeInputsShaped :
    ∃ (dd : ∀ s, NormalState D period s → (routeLetters X).FieldDecoderDatum)
      (Cpl : (routeLetters X).CompletedCoupons (SeedCat D period))
      (FD : (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport).FieldDecoderSquares),
      (∀ typing : RouteTyping,
        (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport).FieldDecodersActual FD typing ∧
        EntranceInputTyped (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport) FD typing
          (framedFieldsOf D) (framedLegal D) period) ∧
      ∀ m, (routeLetters X).ColumnShaped X.divides X.twoPower (dd true m) m :=
  exists_entranceInput_typed_at_period_shaped (routeLetters X) X.divides X.twoPower

/-- **The inputs of the seed before the typing of the route** (Lemmas 14.20 and 14.13). -/
theorem routeInputsExist :
    ∃ (dd : ∀ s, NormalState D period s → (routeLetters X).FieldDecoderDatum)
      (Cpl : (routeLetters X).CompletedCoupons (SeedCat D period))
      (FD : (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport).FieldDecoderSquares),
      ∀ typing : RouteTyping,
        (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport).FieldDecodersActual FD typing ∧
        EntranceInputTyped (EvenTableInputs.ofData (routeLetters X) Cpl dd (routeLetters X).tableTransport) FD typing
          (framedFieldsOf D) (framedLegal D) period := by
  obtain ⟨dd, Cpl, FD, h, -⟩ := routeInputsShaped X
  exact ⟨dd, Cpl, FD, h⟩

/-- The field decoders of the seed of the route. -/
def routeDD : ∀ s, NormalState D period s → (routeLetters X).FieldDecoderDatum := (routeInputsShaped X).choose

/-- The completed coupons of the seed of the route. -/
def routeCpl : (routeLetters X).CompletedCoupons (SeedCat D period) := (routeInputsShaped X).choose_spec.choose

/-- **The inputs of the replay table of the route** (Theorem 14.1). -/
abbrev routeTableInputs : EvenTableInputs (routeLetters X) (NormalState D period) (SeedCat D period) :=
  EvenTableInputs.ofData (routeLetters X) (routeCpl X) (routeDD X) (routeLetters X).tableTransport

/-- The field decoder squares of the seed of the route. -/
theorem route_fd : (routeTableInputs X).FieldDecoderSquares := (routeInputsShaped X).choose_spec.choose_spec.choose

/-- The route table inputs have actual field decoders and typed entrances. -/
theorem routeInputs_spec (typing : RouteTyping) :
    (routeTableInputs X).FieldDecodersActual (route_fd X) typing ∧
      EntranceInputTyped (routeTableInputs X) (route_fd X) typing (framedFieldsOf D) (framedLegal D) period :=
  (routeInputsShaped X).choose_spec.choose_spec.choose_spec.1 typing

/-- **The field decoders of the shore `R` of the route are the explicit column decoders** (Lemmas 14.13 and 14.20,
Step 5 of the proof of Lemma 14.13): the decoder of every normalized state of the shore `R` is `columnDatum` at the
carry of the opposite power of the string of its grade and a field current of `Bank_L` containing the class range of
its requested rows. -/
theorem routeDD_shaped (m : NormalState D period true) :
    (routeLetters X).ColumnShaped X.divides X.twoPower (routeDD X true m) m :=
  (routeInputsShaped X).choose_spec.choose_spec.choose_spec.2 m

/-- **The replay table of the route at a typing** (Theorem 14.1). -/
abbrev routeTable (R : RouteTyping) : ReplayTable (routeLetters X).K.K :=
  (routeTableInputs X).replayTable (route_fd X) R

/-- **The types of the charts read by the closures** (for Lemma 14.13): at the label `ch`, the chart words
`[(N, false), (A_s, true), (A_s, false)]` of the vacua of the shore `s` whose unnormalised chart has the label `ch`,
`N` the letter of the current of the vacuum. -/
def routeChartTypes (R : RouteTyping) (ch : ℕ) : List (Word × Word) :=
  [false, true].flatMap fun s => ((routeTable X R).vacua s).filterMap fun ω =>
    if EvenTableInputs.atVacuum (St := NormalState D period) (Cat := SeedCat D period) s
        (fun M => EvenTableInputs.labelNumber
          (.chartRaw s M : TableLabel (TableBank DL DR) (NormalState D period) (SeedCat D period)))
        0 ω = ch then
      some (([] : Word), [((routeTableInputs X).foldVacLetter ω, false), ((routeTable X R).L.strand s, true),
        ((routeTable X R).L.strand s, false)])
    else none

/-- **The key data of the route catalogue without the closures** (for Lemma 14.13): the own types of the old
labels, the names (the old letters, the two strands and the host), the rail letters (the strands in both
orientations), the letter transports of the table with their entries, the passages of the dual rails, and the bank
letters as the currents of the transports. -/
def routeKeyData₀ (R : RouteTyping) : RouteKeyData (K := (routeLetters X).K.K) where
  couponType := (routeTableInputs X).couponType
  extraLabels := []
  extraTypes := fun _ => []
  names := (routeTable X R).oldLetters ++
    [(routeTable X R).L.strandL, (routeTable X R).L.strandR, (routeTable X R).L.host]
  railLetters := [((routeTable X R).L.strandL, false), ((routeTable X R).L.strandL, true),
    ((routeTable X R).L.strandR, false), ((routeTable X R).L.strandR, true)]
  tr := (routeLetters X).letterTr
  transE := fun x M => (routeTable X R).alphabet.coupon (routeTable X R).transportLabel [x, (M, false)]
    [((routeLetters X).letterTr x M, false), x]
  rotW := fun s z => ([z, ((routeTable X R).L.strand s, true)], [((routeTable X R).L.strand s, true), z])
  rotE := rotRailEntry (routeTable X R)
  isCurrent := fun M => decide (M ∈ (routeLetters X).bankLetterList)

/-- **The key data of the route catalogue** (for Lemma 14.13): with the decoders at the types of the table
(in an island core a decoder carries its own list variables), then the closures of the charts. -/
def routeKeyData (R : RouteTyping) : RouteKeyData (K := (routeLetters X).K.K) :=
  ((routeKeyData₀ X R).withDecoders (routeTable X R) (routeTableInputs X).decoderTypes).withClosures (routeTable X R)
    (routeTable X R).islandLabel (routeChartTypes X R)

variable (R : RouteTyping)

/-- The names of the route key data are the old letters followed by the physical letters. -/
theorem routeKeyData_names : (routeKeyData X R).names = (routeTable X R).oldLetters ++
    [(routeTable X R).L.strandL, (routeTable X R).L.strandR, (routeTable X R).L.host] := rfl

/-- The route has names. -/
theorem routeNames_pos : 0 < (routeKeyData X R).names.length := by
  rw [routeKeyData_names]
  simp

/-- Every old letter is a route name. -/
theorem routeNames_old : ∀ x ∈ (routeTable X R).oldLetters, x ∈ (routeKeyData X R).names := fun x hx => by
  rw [routeKeyData_names]
  exact List.mem_append_left _ hx

/-- The strand and host letters are route names. -/
theorem routeNames_phys : (routeTable X R).L.strandL ∈ (routeKeyData X R).names ∧
    (routeTable X R).L.strandR ∈ (routeKeyData X R).names ∧ (routeTable X R).L.host ∈ (routeKeyData X R).names := by
  rw [routeKeyData_names]
  simp

/-- The route names have no repeats. -/
theorem routeNames_nodup : (routeKeyData X R).names.Nodup := by
  rw [routeKeyData_names]
  obtain ⟨hL, hR, hH⟩ := (routeTable X R).physicalLetters
  refine List.Nodup.append (show (List.range _).Nodup from List.nodup_range) ?_ ?_
  · show [(routeLetters X).letterCount, (routeLetters X).letterCount + 1, (routeLetters X).letterCount + 2].Nodup
    simp
  · intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact hL hx
    · exact hR hx
    · exact hH hx

/-- An old letter of the table is not a physical letter, so its dimension is that of the old letters. -/
theorem routeTable_dim_old {x : ℕ} (hx : x ∈ (routeTable X R).oldLetters) :
    (routeTable X R).alphabet.dim x = (routeTable X R).old.dim x := by
  obtain ⟨hL, hR, hH⟩ := (routeTable X R).physicalLetters
  have h1 : x ≠ (routeTable X R).L.strandL := fun e => hL (e ▸ hx)
  have h2 : x ≠ (routeTable X R).L.strandR := fun e => hR (e ▸ hx)
  have h3 : x ≠ (routeTable X R).L.host := fun e => hH (e ▸ hx)
  simp [ReplayTable.alphabet, physicalAlphabet, h1, h2, h3]

/-- A name that is not an old letter is a physical letter, of dimension `q`. -/
theorem routeName_dim_phys {i : Fin (routeKeyData X R).names.length}
    (h : (routeKeyData X R).names[i] ∉ (routeTable X R).oldLetters) :
    (routeTable X R).alphabet.dim (routeKeyData X R).names[i] = q := by
  have hmem := List.getElem_mem i.2
  change _ ∈ (routeTable X R).oldLetters ++
    [(routeTable X R).L.strandL, (routeTable X R).L.strandR, (routeTable X R).L.host] at hmem
  rcases List.mem_append.mp hmem with hold | hphys
  · exact absurd hold h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hphys
    rcases hphys with e | e | e <;> rw [show (routeKeyData X R).names[i] = _ from e]
    · exact (routeTable X R).dim_strand false
    · exact (routeTable X R).dim_strand true
    · exact (routeTable X R).dim_host

/-- The dimension of an old letter is that of the letter of its key. -/
theorem routeName_dim_key {x : ℕ} (h : x ∈ (routeTable X R).oldLetters) :
    (routeLetters X).dim (tableLetterIndex D DL DR ((routeLetters X).keyOf x)) = (routeTable X R).alphabet.dim x := by
  rw [routeTable_dim_old X R h, (routeLetters X).index_keyOf h]
  rfl

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- The carriers of a name moved along an equality of dimensions. -/
def NameCarriers.castDim {n n' : ℕ} (h : n = n') (N : NameCarriers F n) : NameCarriers F n' :=
  h ▸ N

/-- A property of the carriers of names at every dimension passes along `NameCarriers.castDim`. -/
theorem NameCarriers.castDim_prop {n n' : ℕ} (h : n = n') (N : NameCarriers F n) (P : ∀ m, NameCarriers F m → Prop)
    (hP : P n N) : P n' (NameCarriers.castDim h N) := by
  subst h
  exact hP

/-- The carriers and readers of a name have algebraic entries. -/
def NameCarriers.AlgebraicEntries {n : ℕ} (N : NameCarriers F n) : Prop :=
  (∀ o s u v, IsAlgebraic ℚ ((N.carrier o).pass s u v)) ∧ ∀ o x u v, IsAlgebraic ℚ ((N.reader o).proj x u v)

/-- The carriers and readers of a name have their entries in a subfield. -/
def NameCarriers.EntriesIn {n : ℕ} (S : Subfield ℂ) (N : NameCarriers F n) : Prop :=
  (∀ o s u v, (N.carrier o).pass s u v ∈ S) ∧ ∀ o x u v, (N.reader o).proj x u v ∈ S

end Carriers

/-- **The carriers of the names of the route** (for Lemma 14.32): an old letter carries the carrier of its
key in its letter coordinates, `A_R` the rail of the shore R, and `A_L` and the host the rail of the shore L (the host
read in the chart of `A_L`). -/
def routeNameCarriers (i : Fin (routeKeyData X R).names.length) :
    NameCarriers (routeFamily X) ((routeTable X R).alphabet.dim (routeKeyData X R).names[i]) :=
  if h : (routeKeyData X R).names[i] ∈ (routeTable X R).oldLetters then
    NameCarriers.castDim (routeName_dim_key X R h) (keyNameCarriers D DL DR C X.ex X.opposite X.fixes X.probes X.M
      X.edge X.left X.right X.conjK X.keep X.finite X.fixed (routeLetters X) X.colR X.colL
      ((routeLetters X).keyOf (routeKeyData X R).names[i]))
  else if (routeKeyData X R).names[i] = (routeTable X R).L.strandR then
    railRNameCarriers D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
      X.fixed X.colR (routeName_dim_phys X R h)
  else
    railLNameCarriers D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep X.finite
      X.fixed X.colL (routeName_dim_phys X R h)

/-- **The carriers and readers of the names of the route have their entries in a conjugation-closed subfield**
(for Lemma 14.32) when the letter coordinates of the table, the probe passages and atoms of the pointed codes, the code
passages through the carriers `W` and the charts of their packets, and the probe passages through the rails do. -/
theorem routeNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hJ : ∀ k y i, letterJ (routeLetters X) k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S)
    (hUL : ∀ s i j, (localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (hUR : ∀ s i j, (localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage i j ∈ S)
    (i : Fin (routeKeyData X R).names.length) : NameCarriers.EntriesIn S (routeNameCarriers X R i) := by
  unfold routeNameCarriers
  split
  · exact NameCarriers.castDim_prop _ _ (fun _ N => NameCarriers.EntriesIn S N)
      (keyNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK X.keep
        X.finite X.fixed (routeLetters X) X.colR X.colL S hS _ (hJ _) hL hLa hR hRa hW hWc)
  · split
    · exact railRNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
        X.keep X.finite X.fixed X.colR S hS hUR _
    · exact railLNameCarriers_mem D DL DR C X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right X.conjK
        X.keep X.finite X.fixed X.colL S hS hUL _

/-- **The carriers and readers of the names of the route are algebraic** (for Lemma 14.32):
`routeNameCarriers_mem` at the
algebraic numbers. -/
theorem routeNameCarriers_algebraic (i : Fin (routeKeyData X R).names.length) :
    NameCarriers.AlgebraicEntries (routeNameCarriers X R i) := by
  have chart := localChart_algebraic D DL DR C X.ex X.opposite X.fixes X.probes
  obtain ⟨h₁, h₂⟩ := routeNameCarriers_mem X R algebraicSubfield starClosed_algebraicSubfield
    (fun k y i => mem_algebraicSubfield.mpr (letterJ_algebraic (routeLetters X) k y i))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic (chart s) i j))
    (fun a i j => mem_algebraicSubfield.mpr (L.codeAtom_algebraic a i j))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).matrixPassage_algebraic (chart s) i j))
    (fun a i j => mem_algebraicSubfield.mpr (T.codeAtom_algebraic a i j))
    (fun tag c i j => mem_algebraicSubfield.mpr (carrierPassOperator_algebraic D DL DR C tag c i j))
    (fun tag y a => mem_algebraicSubfield.mpr (carrierCutChart_algebraic D DL DR C tag y a))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeL D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic (chart s) i j))
    (fun s i j => mem_algebraicSubfield.mpr
      ((localProbeR D DL DR C X.ex X.opposite X.fixes X.probes X.fixed s).passage_algebraic (chart s) i j)) i
  exact ⟨fun o s u v => mem_algebraicSubfield.mp (h₁ o s u v), fun o x u v => mem_algebraicSubfield.mp (h₂ o x u v)⟩

/-- **The datum of the route at a typing** (for Lemma 14.32): the datum of the route catalogue on the
frame of the route, with the carriers of the names. -/
def routeDatumAt : EvenDatumCore (routeLetters X).K.K (routeLetters X).K.complexEmbedding (routeKeyData X R).names
    (routeTable X R).alphabet.dim :=
  routeDatum (routeKeyData X R) (T := routeTable X R) (routeNames_pos X R) (routeFamily X) (routeSort X)
    (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeNameCarriers X R) (fun i => (routeNameCarriers_algebraic X R i).1)
    (fun i => (routeNameCarriers_algebraic X R i).2) (fun x => (routeLetters X).K.isAlgebraic_complexEmbedding x)
    (routeActualsAt X)

/-- **The datum of the route has the coupons of its catalogue** (for Lemma 14.13). -/
theorem routeCouponsAt : RouteCoupons (routeKeyData X R) (T := routeTable X R) (routeDatumAt X R) :=
  routeCoupons_routeDatum (routeKeyData X R) (T := routeTable X R) (routeNames_pos X R) (routeFamily X) (routeSort X)
    (routeResolution X) (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeNameCarriers X R) (fun i => (routeNameCarriers_algebraic X R i).1)
    (fun i => (routeNameCarriers_algebraic X R i).2) (fun x => (routeLetters X).K.isAlgebraic_complexEmbedding x)
    (routeActualsAt X)

/-- **The charts have no listed type in the key data of the route** (for Lemma 14.13): the closures
read them, the island
labels of the closures are apart from the charts, and so are the decoders. -/
theorem routeTypes_chart_nil {s : Bool} {ch : ℕ} (hch : ch ∈ (routeTable X R).charts s) :
    routeTypes (routeTable X R) (routeKeyData X R).couponType (routeKeyData X R).extraTypes ch = [] := by
  have hdec : ch ∉ decoderLabels (routeTable X R) := fun h => by
    rcases List.mem_append.mp h with h | h
    · exact (((routeTable X R).chartsApart s ch hch).2.2.2.2.1 false).2 h
    · exact (((routeTable X R).chartsApart s ch hch).2.2.2.2.1 true).2 h
  exact RouteKeyData.routeTypes_withClosures_chart
    ((routeKeyData₀ X R).withDecoders (routeTable X R) (routeTableInputs X).decoderTypes) hch
    (by simp [RouteKeyData.withDecoders, routeKeyData₀, decoderTypesAt, hdec]) fun _ _ _ e =>
      (routeTable X R).islandLabel_not_mem_charts _ s (e ▸ hch)

/-- **At a decoder the further types of the key data of the route contain the types of the decoder**
(for Lemma 14.13). -/
theorem routeKeyData_extraTypes_decoder {s : Bool} {d : ℕ} (hd : d ∈ (routeTable X R).decoders s) {t : Word × Word}
    (ht : t ∈ (routeTableInputs X).decoderTypes d) : t ∈ (routeKeyData X R).extraTypes d :=
  List.mem_append_left _ (List.mem_append_right _ (by rw [decoderTypesAt_of_mem hd]; exact ht))

/-- **A decoder at a type of the table is a key of the route catalogue** (Lemmas 14.13, 14.34 and 14.37). -/
theorem routeKey_decoder {s : Bool} {d : ℕ} (hd : d ∈ (routeTable X R).decoders s) {t : Word × Word}
    (ht : t ∈ (routeTableInputs X).decoderTypes d) :
    CouponKey.occ d t.1 t.2 ∈ (routeKeyData X R).keys (T := routeTable X R) :=
  RouteKeyData.keys_subset_withClosures _ (RouteKeyData.mem_keys_withDecoders _ hd ht)

/-- **The typing of the route at the table with the further types of its key data lists every decoder at its types**
(for Lemma 14.13): a decoder is a further label of the typing, listed at the further types of the key data, which
contain the types of the decoder. -/
theorem routeTypingAt_decoder (R' : RouteTyping) (extraLabels : List ℕ) (rail : Letter → Bool)
    (stripShape : Bool → Word → Word → Prop) (hrail : ∀ M ∈ (routeLetters X).bankLetterList, rail (M, false) = false)
    (hR : R = (routeTableInputs X).routeTypingAt (route_fd X) extraLabels (routeKeyData X R').extraTypes rail
      stripShape hrail)
    {s : Bool} {d : ℕ} (hd : d ∈ (routeTable X R).decoders s) (hx : d ∈ extraLabels) {t : Word × Word}
    (ht : t ∈ (routeTableInputs X).decoderTypes d) :
    R.listOne d = false ∧ t ∈ R.types d ∧ d ∈ R.extraLabels := by
  subst hR
  refine ⟨EvenTableInputs.routeTypingAt_listOne_decoder (route_fd X) hx, ?_, hx⟩
  rw [EvenTableInputs.routeTypingAt_types_decoder (route_fd X) _ hd]
  exact routeKeyData_extraTypes_decoder X R' hd ht

/-- **The decoder of every vacuum is listed at its type at the typing of the route** (for Lemma 14.13): at the
folded extraction of the table, the hypothesis `vacDec` of the fold of a petal (`ReplayTable.petalFold_typed`), when
the decoders are further labels. -/
theorem routeTypingAt_vacDec (R' : RouteTyping) (extraLabels : List ℕ) (rail : Letter → Bool)
    (stripShape : Bool → Word → Word → Prop) (hrail : ∀ M ∈ (routeLetters X).bankLetterList, rail (M, false) = false)
    (hR : R = (routeTableInputs X).routeTypingAt (route_fd X) extraLabels (routeKeyData X R').extraTypes rail
      stripShape hrail)
    (hx : ∀ s, ∀ d ∈ (routeTable X R).decoders s, d ∈ extraLabels) (Xf : (routeTable X R).FoldedExtraction)
    (hXd : Xf.vacDecoder = (routeTableInputs X).foldVacDecoder)
    (hXf : Xf.vacLetter = (routeTableInputs X).foldVacLetter)
    {s : Bool} {ω : ℕ} (hω : ω ∈ (routeTable X R).vacua s) :
    R.listOne (Xf.vacDecoder ω) = false →
      (([] : Word), [(Xf.vacLetter ω, true), ((routeTable X R).L.strand s, false)]) ∈ R.types (Xf.vacDecoder ω) ∧
        (Xf.vacDecoder ω ∈ (routeTable X R).oldLabels ∨ Xf.vacDecoder ω ∈ R.extraLabels) := by
  intro _
  have hd : (routeTableInputs X).foldVacDecoder ω ∈ (routeTable X R).decoders s :=
    (routeTableInputs X).fold_decoderMem (route_fd X) R s ω hω
  rw [hXd, hXf]
  obtain ⟨-, ht, hext⟩ := routeTypingAt_decoder X R R' extraLabels rail stripShape hrail hR hd (hx s _ hd)
    (EvenTableInputs.foldVacDecoder_mem_decoderTypes (I := routeTableInputs X) (route_fd X) R hω)
  exact ⟨ht, Or.inr hext⟩

end SymPlGH.Record.Direct
