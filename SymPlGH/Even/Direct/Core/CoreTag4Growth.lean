module

public import SymPlGH.Even.Direct.Tag4MoveGrowth
public import SymPlGH.Even.Direct.Core.CoreTag4
public import SymPlGH.Even.Direct.White.WhitePetalStateFuses

/-!
# The growth of the move of tag 4 at a state and a row

Lemmas 14.11 and 14.23 (the count). At a white petal of a route-typed shape whose
hub has degree at least four, at a row whose map is the live map, the move of tag 4 at the state and the row grows the
state as `MoveGrowth` asks (`CoreProg.tag4Core_moveGrowth`): it is the move of the white petal at written data of the
shape (`CoreProg.tag4Core_eq`), the interior of the petal fuses (`ReplayTable.Shape.tag4Fuses`), and the factor of the
fusion, when there is one, is a vacuum of the shore (`CoreProg.gatherL_spec`), whose decoder has a scale that is the
value of a ledger with bounded exponents (`CoreProg.ScaleLedgers.Correct.vac_rep`: the ledgers of the vacuum decoders
give one).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap

section VacBound

variable {G : Type} [CommGroup G] {k : ℕ}

/-- The sum of the bounds on the exponents of the ledgers of the scales of the vacuum decoders. -/
def ScaleLedgers.vacBound (lt : ScaleLedgers G k) : ℕ := (lt.vac.map fun p => ledgerMagnitude p.2).sum

/-- The magnitude of a looked-up ledger is at most the sum of the magnitudes in the table. -/
theorem lookup_getD_magnitude_le (ω : ℕ) : ∀ l : List (ℕ × ScalarLedger G k),
    ledgerMagnitude ((l.lookup ω).getD 1) ≤ (l.map fun p => ledgerMagnitude p.2).sum
  | [] => by simp [List.lookup, ledgerMagnitude_one]
  | (a, b) :: l => by
      have ih := lookup_getD_magnitude_le ω l
      simp only [List.lookup, List.map_cons, List.sum_cons]
      split
      · simp only [Option.getD_some]
        omega
      · omega

/-- The magnitude of a vacuum scale ledger is at most the vacuum bound. -/
theorem ScaleLedgers.vacScaleOf_magnitude_le (lt : ScaleLedgers G k) (ω : ℕ) :
    ledgerMagnitude (lt.vacScaleOf ω) ≤ lt.vacBound :=
  lookup_getD_magnitude_le ω lt.vac

/-- **The scales of the vacuum decoders are values of ledgers with bounded exponents**: with ledgers of the folded
extraction, the scale of the decoder of a vacuum is the value of its ledger, whose exponents are at most
`ScaleLedgers.vacBound`. -/
theorem ScaleLedgers.Correct.vac_rep {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}
    {val : ScalarLedger G k →* K} {lt : ScaleLedgers G k} (hlt : lt.Correct X val) :
    ∀ s, ∀ ω ∈ T.vacua s, LedgerRep val lt.vacBound (X.vacScale ω : K) := fun s ω hω =>
  ⟨lt.vacScaleOf ω, (hlt.vac s ω hω).symm, lt.vacScaleOf_magnitude_le ω⟩

end VacBound

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

open scoped Classical in
/-- **The move of tag 4 at a state and a row grows the state as `MoveGrowth` asks**
(Lemmas 14.11 and 14.23): at a written
route-typed shape whose corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and
whose dart is a white petal whose hub has degree at least four, with tables and ledgers of the folded extraction, when
the scale factors of the extraction and the scales of the vacuum decoders are values of ledgers whose exponents are at
most `C` and `Cv`. -/
theorem tag4Core_moveGrowth [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (inj : Function.Injective val) (htab : tab.Correct T X) (hlt : lt.Correct X val) {C Cv : ℕ}
    (hX : X.FactorsRep val C) (hv : ∀ s', ∀ ω ∈ T.vacua s', LedgerRep val Cv (X.vacScale ω : K))
    (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep)
    {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (w : M.WhitePetalAt (stepDart step))
    (hub : M.face (M.rot (stepDart step)) ≠ M.pair (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word), [(X.vacLetter ω, true), (T.L.strand s', false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) {n : ℕ} (hn : M.count ≤ n) :
    MoveGrowth T (tag4GrowthConst X.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) k C Cv) n s
      (tag4Core T tab lt s step) := by
  have fuses := ReplayTable.Shape.tag4Fuses T X entrance M M' s.1 hostIn legs physical old shape w hub P typed vacOne
    vacTypes vacPorts cupsOld col' cut W F
  obtain ⟨hu, hf, hsc⟩ := (tag4Core_eq X val htab hlt s hM W hcn w).1 hub fuses
  exact ReplayTable.Shape.tag4_moveGrowth T X entrance M M' s _ hostIn legs physical old shape w hub P FR typed vacOne
    vacTypes vacPorts cupsOld decTyped col' sh' cut W F fuses val inj hX
    (fun hb ω hω => hv _ ω (gatherL_spec tab lt X val htab hlt _ _ _ _ _ ω 0 (fuses hb) hω).2.2) hn hu
    (by rw [hf, hsc])

end SymPlGH.Record.Direct.CoreProg
