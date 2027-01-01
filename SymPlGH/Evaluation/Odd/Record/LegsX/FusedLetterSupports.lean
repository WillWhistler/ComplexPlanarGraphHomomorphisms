module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportChartSep
public import SymPlGH.Evaluation.Odd.Record.Support.SupportPsiRange
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWirePivot
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPlacement

/-!
# The supports of the selected piece of a shore of the fused charged datum

Lemmas 15.16 and 15.17.

At the fused charged datum with the wire of a shore adjoined, the inputs of the support generators of the piece of the
shore (`ResolvedChargedData.FusedSupportInputs`; on a slot resolution `ChargedInputData.FusedSupportInputs`, the inputs
at the data on its resolved frame) are the lifts of the neutral ranges of the three support pieces with their
passage data, the closure and copairing laws of the ranges, the multiplicities of the
blocks, the laws of the compressions `P_b ψ_j P_j`, `P_b ψ_i P_i` (Lemma 15.17: multiplicative and unital between
the compressed letter algebras, with images commuting through the cable of the passages of the piece over `V`), and the
spins and parities of the pieces. The pivotal
bends of the fused wire are those of its genuine bends (`fusedWire_pivotD`, `fusedWire_pivotV`), and the fibre values
of the two generators are zero, as they do not enter the physical readings (`FusedSupportInputs.gens`). The letter
algebra of the piece of the shore has the supports of the two support letters at every component under the support
of algebra charts of the three ranges (`FusedSupportInputs.letterSupports`), given the separability of the blocks of the
two support charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

namespace ResolvedChargedData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws)

open ChargedInputData (shoreIdx shoreIdx_eq_one)

/-- **The inputs of the support generators of the piece of a shore of the fused charged datum**
(Section 15): the lifts of the neutral ranges of the three support pieces (`Dl`, with the passages `ρ` and the range
projections `Pp` read as theirs), the closure of the ranges under the products and the
invariance of the copairings, the multiplicities of the blocks, the laws of the compressions `P_b ψ_j P_j`,
`P_b ψ_i P_i` (Lemma 15.17), and the spins and parities of the pieces. -/
structure FusedSupportInputs (s : Bool) (q : ℕ) where
  /-- The lifts of the neutral ranges of the support pieces. -/
  Dl : LiftPassageData (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
    (supportBase (shoreIdx s))
  Nl : Dl.Natural
  /-- The passages of the support pieces. -/
  ρ : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).Passages (supportBase (shoreIdx s))
  /-- The neutral projections of the support pieces. -/
  Pp : ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).LetterProjections (supportBase (shoreIdx s))
  hρb : ∀ a c, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).OBimod
    (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (ρ a c)
  hPb : ∀ a, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).OBimod
    (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (Pp a)
  hρ : ∀ a c, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).openedHom
    (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (ρ a c) (hρb a c) = Dl.ρhat a c
  hP : ∀ a, ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).openedHom
    (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (Pp a) (hPb a) = Dl.Phat a
  /-- The closure of the ranges under the products. -/
  hmul : ∀ a, ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
      (projWord (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) Pp [a])
      (ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (letterMul (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) a)
        (projWord (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) Pp [a, a])) =
    ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
      (letterMul (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) a)
      (projWord (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) Pp [a, a])
  /-- The invariance of the copairings of the letter algebras under the projections. -/
  hcopair : ∀ a, ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
      (otensor (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)) (Pp a)
        (oid (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          [supportBase (shoreIdx s) a,
            ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).dual (supportBase (shoreIdx s) a)]))
      (ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          (letterMul (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
            (base := supportBase (shoreIdx s)) a))
        (ocup (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          (supportBase (shoreIdx s) a))) =
    ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
      (otensor (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (oid (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          [supportBase (shoreIdx s) a,
            ((X.fused srt reader).adjoinWire (X.fusedWire srt reader s)).dual (supportBase (shoreIdx s) a)])
        (Pp a))
      (ocomp (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
        (oadj (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          (letterMul (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
            (base := supportBase (shoreIdx s)) a))
        (ocup (adjoinWire_laws (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s))
          (supportBase (shoreIdx s) a)))
  /-- The multiplicities of the blocks in the wire. -/
  mj : ℕ
  mi : ℕ
  mj_pos : 0 < mj
  mi_pos : 0 < mi
  mj_le : mj ≤ q
  mi_le : mi ≤ q
  /-- The compressed maps are multiplicative between the compressed letter algebras. -/
  mulR : FusedCoords.MapMul (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (Pp supportPieceJ)
    (Pp supportPieceB) ((X.fusedCoordsAt srt reader hR s).psiRComp Pp (ρ supportPieceJ wireDual))
  mulL : FusedCoords.MapMul (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (Pp supportPieceI)
    (Pp supportPieceB) ((X.fusedCoordsAt srt reader hR s).psiLComp Pp)
  /-- The compressed maps carry the compressed units of their pieces to the compressed unit of the piece of the
  shore. -/
  unitR : FusedCoords.MapUnit (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (Pp supportPieceJ)
    (Pp supportPieceB) ((X.fusedCoordsAt srt reader hR s).psiRComp Pp (ρ supportPieceJ wireDual))
  unitL : FusedCoords.MapUnit (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (Pp supportPieceI)
    (Pp supportPieceB) ((X.fusedCoordsAt srt reader hR s).psiLComp Pp)
  /-- The images of the compressed maps commute through the cable of the passages of the piece over `V`. -/
  cross : FusedCoords.MapCross (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (Pp supportPieceJ)
    (Pp supportPieceI) (Pp supportPieceB) ((X.fusedCoordsAt srt reader hR s).psiRComp Pp (ρ supportPieceJ wireDual))
    ((X.fusedCoordsAt srt reader hR s).psiLComp Pp)
    (wireCable (laws := X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s) (ρ supportPieceJ wire)
      (ρ supportPieceJ wireDual))
  /-- The spins and parities of the three pieces. -/
  spin : Fin 3 → ℕ
  parity : Fin 3 → ℕ → ZMod 2

namespace FusedSupportInputs

variable {X srt reader hR} {s : Bool} {q : ℕ} (I : X.FusedSupportInputs srt reader hR s q)

/-- **The support generators of the piece of a shore** from their inputs: the inputs from the lifts of the neutral
ranges (`SupportGensInput.ofLifts`), with the pivotal bends of the fused wire and the fibre values of the two
generators zero (the fibre values do not enter the physical readings, `VDiag.phys_withWval`; a fibre chosen on the
structure diagrams gives them, `VGens.withWval`). -/
def gens : SupportGensInput (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)
    (X.fusedCoordsAt srt reader hR s) q :=
  SupportGensInput.ofLifts (X.fusedCoordsAt srt reader hR s) q I.Dl I.Nl I.hρb I.hPb I.hρ I.hP I.hmul
    I.hcopair (X.fusedWire_pivotD srt reader hR s) (X.fusedWire_pivotV srt reader hR s) I.mj I.mi I.mj_pos I.mi_pos
    I.mj_le I.mi_le I.mulR I.mulL I.unitR I.unitL I.cross I.spin I.parity 0 0

end FusedSupportInputs

end ResolvedChargedData

namespace ChargedInputData

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}
  (X : ChargedInputData D period R V W letterSort rd) (srt : Fin 2 → X.base.sorts)
  (reader : ∀ k, Fin (X.base.slots (srt k)) →
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf k)) X.L.K)
  (hR : ((X.pairGrouping srt reader).fuseData).ReaderLaws)

/-- **The inputs of the support generators of the piece of a shore of the fused charged datum**
(Section 15): the lifts of the neutral ranges of the three support pieces (`Dl`, with the passages `ρ` and the range
projections `Pp` read as theirs), the closure of the ranges under the products and the
invariance of the copairings, the multiplicities of the blocks, the laws of the compressions `P_b ψ_j P_j`,
`P_b ψ_i P_i` (Lemma 15.17), and the spins and parities of the pieces. -/
abbrev FusedSupportInputs (s : Bool) (q : ℕ) := X.toResolved.FusedSupportInputs srt reader hR s q

namespace FusedSupportInputs

variable {X srt reader hR} {s : Bool} {q : ℕ} (I : X.FusedSupportInputs srt reader hR s q)

/-- **The support generators of the piece of a shore** from their inputs: the inputs from the lifts of the neutral
ranges (`SupportGensInput.ofLifts`), with the pivotal bends of the fused wire and the fibre values of the two
generators zero (the fibre values do not enter the physical readings, `VDiag.phys_withWval`; a fibre chosen on the
structure diagrams gives them, `VGens.withWval`). -/
abbrev gens : SupportGensInput (X.fused_laws srt reader hR) (X.fusedWire_laws srt reader s)
    (X.fusedCoordsAt srt reader hR s) q :=
  ResolvedChargedData.FusedSupportInputs.gens I

end FusedSupportInputs

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
