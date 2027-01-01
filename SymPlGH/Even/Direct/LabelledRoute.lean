module

public import SymPlGH.Even.Direct.Even.EvenRouteAssembly
public import SymPlGH.Even.Direct.RecordCommonAssembly
public import SymPlGH.Evaluation.Odd.Record.TypeLift
public import SymPlGH.Evaluation.Odd.Record.TwistedRecord

/-!
# The record of the route read through the twisted lifted terms

See the proof of Theorem 14.1 with Theorem 12.10, read in the labelled frame of Lemmas 13.25 and 14.37,
which give the record proof and its inputs: the
record of the route is the lifted record of the compiled expression over a datum of the typed names, the resolution at
a node of twist `t` being the twisted resolution `(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)` (Lemma 13.25), read at the root lift
`1`.

* `liftedTextRecord`, `sum_liftedTextRecord`: the lifted record of a closed expression of the route, on tuples, read on
  selected labels; it sums to the value of the expression over the untyped datum.
* `EvenDatumCore.evenLabelledRecordRoute`: the even record route whose record is the lifted record of a compiled
  expression of the respelled final state over a datum of the typed names with twisted resolutions; its sum is the
  scaled value of the final state, given the value of the compiled expression at the terminal states
  (`stateDenote_respellState`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

/-! ## The lifted record of the text -/

section LiftedRecord

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)

/-- **The lifted record of the text** (Lemmas 14.34 and 14.37): the lifted record of a closed
expression of the route over a datum of the typed names, at the root lift `1`, on tuples of labels, read on the
selected labels. -/
def liftedTextRecord (laws : (TD.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf) {G : Type} [Fintype G]
    (Pi : Equiv.Perm V → G → Matrix ((TD.datum f conj).Reg × (TD.datum f conj).Reg)
      ((TD.datum f conj).Reg × (TD.datum f conj).Reg) L.K)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {labels : ℕ} (code : G ↪ Fin labels) (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) [] [])
    {m : ℕ} (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E)) : (Fin m → Fin labels) → L.K :=
  marginal sel (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code
    (fun ℓ => routeLiftRecord TD s laws C₀ Pi readers hreaders 1 E ℓ))

/-- **The lifted record of the text sums to the value of the expression** (Lemma 14.34): for
resolutions summing to the identity at every twist. -/
theorem sum_liftedTextRecord (laws : (TD.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf) {G : Type}
    [Fintype G] (Pi : Equiv.Perm V → G → Matrix ((TD.datum f conj).Reg × (TD.datum f conj).Reg)
      ((TD.datum f conj).Reg × (TD.datum f conj).Reg) L.K)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {labels : ℕ} (code : G ↪ Fin labels) (hr : ∀ a, readers a ≤ labels)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E)) :
    ∑ z, liftedTextRecord TD s laws C₀ Pi readers hreaders code E sel z =
      SymPlGH.Evaluation.Odd.Record.Expr.value C₀.dim (routeMat C₀ f conj) E () () := by
  unfold liftedTextRecord
  rw [sum_marginal, SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord_sum code hr]
  exact routeLiftRecord_sum TD s laws C₀ Pi complete readers hreaders 1 E

end LiftedRecord

/-! ## The labelled record route -/

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {Cy : FramedCyclicPresentation D period}

/-- **The even record route of the labelled frame** (Theorem 14.1 and Lemmas 14.34 and 14.37): from the replay, the even
datum `C` of the route with its compilation and scalar, a datum `TD` of the typed names in the same record field, and
twists `A` with their laws, the even record route whose record is the lifted record of the compiled expression over
`TD` with the twisted resolutions `(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`, read on the variables of the text; the inputs (ii)–(iv)
of Lemma 14.38 are stated on that record. The route compiles the final state of the replay
respelled (`respellState`, Lemma 14.34) to the expression `term`, with the value of the state times the scale at the
terminal states (`term_value`). -/
def EvenDatumCore.evenLabelledRecordRoute
    (d : ℕ) [numberField : NumberField (Fld D d)] (G : Type) [group : CommGroup G]
    [torsion : Fintype (CommGroup.torsion G)] (k : ℕ)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G k →* S.unit (Fld D d)) (finiteS : S.Finite) (faithful : Function.Injective embedding)
    (L : ExactFieldPresentation) (ι : D.presentation.field.K →ₐ[ℚ] L.K) [starRing : StarRing L.K]
    (T : ReplayTable L.K) (shoreBit : Input D → ℕ → Bool)
    (design : DirectDesign D (G := G) (k := k) d MacroState macroStateBits)
    (moves : PrefixMoves S embedding ι.toRingHom T shoreBit design)
    {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
    (C : EvenDatumCore K' e names T.alphabet.dim) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (islandScale : WordProgram → SymPlGH.Record.Direct.Expr → L.K)
    (term : MacroState → SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature [] [])
    (term_value : ∀ x, TerminalState T (respellState (design.replay.run x).1) →
      SymPlGH.Evaluation.Odd.Record.Expr.value (C.datum f conj).letterDim (C.datum f conj).signatureMat
          (term (respellState (design.replay.run x).1)) () () =
        EvenDatumCore.routeScale T islandScale (respellState (design.replay.run x).1) *
          stateDenote T.alphabet (respellState (design.replay.run x).1))
    {V : Type} [Fintype V] [DecidableEq V]
    (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf T.alphabet.dim))
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (s : Letter → Equiv.Perm V)
    {A : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    (hA : TwistLaws (TD.datum f conj) A act) (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (textArity : MacroState → ℕ)
    (select : ∀ p, Fin (textArity p) ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity
      (term p)))
    (labels : ℕ) (labels_pos : 0 < labels) (code : (TD.datum f conj).Perms ↪ Fin labels)
    (hr : ∀ a, readers a ≤ labels)
    (frameLabels : ℕ) (frameLabels_pos : 0 < frameLabels) (kinds : ℕ) (width : Fin kinds → ℕ)
    (decode : (κ : Fin kinds) → Fin labels → Option (Fin (width κ) → Fin frameLabels))
    (decode_injective : ∀ κ a a' t, decode κ a = some t → decode κ a' = some t → a = a')
    (kindOf : (x : Input D) → Fin (textArity (respellState (design.replay.run x).1)) → Fin kinds)
    (kindProgram : Program (Input D) (List (Fin kinds)) (InputBits D) (listBitEncoding (finBitEncoding kinds)))
    (kindProgram_eq : ∀ x, kindProgram.run x = List.ofFn (kindOf x))
    (support : ∀ x z, liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A)
      readers hreaders code (term (respellState (design.replay.run x).1))
        (select (respellState (design.replay.run x).1)) z ≠ 0 → ∀ j, ∃ t, decode (kindOf x j) (z j) = some t)
    (family : ClosedRecordFamily (L.toMatrixValuePresentation frameLabels))
    (finite : ∀ n, (projectiveRay (L.toMatrixValuePresentation frameLabels).K '' family.functions n).Finite)
    (member : ∀ x : Input D,
      let r := liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers
        hreaders code (term (respellState (design.replay.run x).1))
        (select (respellState (design.replay.run x).1))
      blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) r = 0 ∨
        blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j)) r ∈
          family.scaled.functions (∑ j, width (kindOf x j)))
    (witness : Program (Input D) (List Unit × List (List (Fin frameLabels))) (InputBits D)
      (physicalTypeSearchSourceEncoding frameLabels))
    (witness_sound : ∀ x : Input D,
      IsSupportWitness L (blockRecord (fun j => width (kindOf x j)) (fun j => decode (kindOf x j))
        (liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers hreaders
          code (term (respellState (design.replay.run x).1))
          (select (respellState (design.replay.run x).1))))
        (witness.run x))
    [recordNumberField : NumberField L.K] (ledgerGroup : Type) [ledgerCommGroup : CommGroup ledgerGroup]
    [ledgerTorsion : Fintype (CommGroup.torsion ledgerGroup)] (ledgerRank : ℕ)
    (units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K))) (units_finite : units.Finite)
    (ledgerEmbedding : ScalarLedger ledgerGroup ledgerRank →* units.unit L.K)
    (ledger_faithful : Function.Injective ledgerEmbedding)
    (entry : Program (RecordEntryQuery (Input D) labels) (Option (ScalarLedger ledgerGroup ledgerRank))
      (recordEntryQueryBits (InputBits D)) (optionBitEncoding (scalarLedgerBits ledgerGroup ledgerRank)))
    (entry_eq : ∀ (x : Input D) (z : Fin (textArity (respellState (design.replay.run x).1)) → Fin labels),
      probeCoordinateValue ((units.unit L.K).subtype.comp ledgerEmbedding) (entry.run (x, List.ofFn z)) =
        liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers hreaders code
          (term (respellState (design.replay.run x).1))
          (select (respellState (design.replay.run x).1)) z)
    (φ : ScalarLedger G k →* ScalarLedger ledgerGroup ledgerRank)
    (φ_val : ∀ l, ((ledgerEmbedding (φ l)).val : L.K) = ι ((embedding l).val : Fld D d))
    (scale : Program (Input D) (ScalarLedger ledgerGroup ledgerRank) (InputBits D)
      (scalarLedgerBits ledgerGroup ledgerRank))
    (scale_val : ∀ x, EvenDatumCore.routeScale T islandScale (respellState (design.replay.run x).1) =
      ((ledgerEmbedding (scale.run x)).val : L.K)) :
    EvenRecordRoute D Cy where
  d := d
  numberField := numberField
  G := G
  group := group
  torsion := torsion
  k := k
  S := S
  embedding := embedding
  finiteS := finiteS
  faithful := faithful
  L := L
  ι := ι
  starRing := starRing
  T := T
  shoreBit := shoreBit
  design := design
  moves := moves
  compileScale p := EvenDatumCore.routeScale T islandScale (respellState p)
  textArity p := textArity (respellState p)
  labels := labels
  labels_pos := labels_pos
  record x := liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A) readers hreaders
    code (term (respellState (design.replay.run x).1))
    (select (respellState (design.replay.run x).1))
  record_sum x terminal := by
    have t' := respellState_terminal T _ terminal (probesWithin_of_denotes (moves.result x).2.1)
    have hv := term_value x t'
    rw [stateDenote_respellState T.alphabet _ terminal.wellFormed] at hv
    exact (sum_liftedTextRecord TD s (TD.datum_laws hfT hc) C (twistedResolution (TD.datum f conj) A)
      (twistedResolution_complete (TD.datum_laws hfT hc) hA) readers hreaders code hr
      (term (respellState (design.replay.run x).1))
      (select (respellState (design.replay.run x).1))).trans hv
  frameLabels := frameLabels
  frameLabels_pos := frameLabels_pos
  kinds := kinds
  width := width
  decode := decode
  decode_injective := decode_injective
  kindOf := kindOf
  kindProgram := kindProgram
  kindProgram_eq := kindProgram_eq
  support := support
  family := family
  finite := finite
  member := member
  witness := witness
  witness_sound := witness_sound
  recordNumberField := recordNumberField
  ledgerGroup := ledgerGroup
  ledgerCommGroup := ledgerCommGroup
  ledgerTorsion := ledgerTorsion
  ledgerRank := ledgerRank
  units := units
  units_finite := units_finite
  ledgerEmbedding := ledgerEmbedding
  ledger_faithful := ledger_faithful
  entry := entry
  entry_eq := entry_eq
  correction := routeCorrection design φ scale
  factor := routeFactor ι design
  scalar_eq := routeScalar_eq S embedding ι design units ledgerEmbedding φ φ_val scale
    (fun p => EvenDatumCore.routeScale T islandScale (respellState p)) scale_val
  valueSize := routeValueSize ι

end SymPlGH.Record.Direct
