module

public import SymPlGH.Problem.Reverse.ReverseFacePublicVisits
public import SymPlGH.Problem.Reverse.ReverseFaceEmissionValue
public import SymPlGH.Problem.Reverse.ReverseBlackFacePaidPlane
public import SymPlGH.Problem.Reverse.ReverseFaceQueryWriter

/-!
# The public reverse face query on its placed source

The input's numbered checkerboard supplies every printed row. The
chosen polygonal drawing certifies this output as plane and proves
the exact field correction on its original ordered boundary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.Record SymPlGH.TwoSorted PlanarCounting.Statement
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open Matrix Set
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

/-- A public reverse face source: a plane graph input with its face flags. -/
abbrev ReverseFacePublicSource := PlaneGraphInput × List Bool

/-- The bit encoding of public reverse face sources. -/
abbrev reverseFacePublicSourceBits :=
  prodBitEncoding SymPlGH.GHStatement.publicInputBits.toFinEncoding (listBitEncoding boolBitEncoding)

/-- The actual finite writer uses the public face map, signed
row reader and paid-column emitter in succession. -/
def reverseFacePublicEmitterProgram : Program ReverseFacePublicSource ReverseFaceEmitterOutput
    reverseFacePublicSourceBits reverseFaceEmitterOutputBits :=
  reverseFaceEmitterProgram.comp reverseFacePublicRowsProgram

variable (x : ReverseFacePublicSource) (valid : x.1.val.Valid)

abbrev ReverseFacePublicPaidQuery.g := x.1.val
open ReverseFacePublicPaidQuery
abbrev mixed_reverseFacePublicPaidQuery := (g x).toPlanarHomMixedCode
abbrev G_reverseFacePublicPaidQuery := (mixed_reverseFacePublicPaidQuery x).toMultiGraph ((g x).toPlanarHomMixedCode_valid valid)
abbrev E_reverseFacePublicPaidQuery := Fin (mixed_reverseFacePublicPaidQuery x).edges.length
abbrev R_reverseFacePublicPaidQuery := (g x).computedCheckerboardRows valid
abbrev ReverseFacePublicPaidQuery.code := (g x).computedMap valid
abbrev ReverseFacePublicPaidQuery.face := (R_reverseFacePublicPaidQuery x valid).rotation * reversePerm (E_reverseFacePublicPaidQuery x)
abbrev ReverseFacePublicPaidQuery.black := (g x).computedTypedBlack valid

/-- An even source pays the actual finite face assignment; this law
has no input recording a face colouring. -/
theorem reverseFacePublicCheckerboard_succeeds
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree (g x) valid) :
    (numberedCheckerboardProgram.run (numericCheckerboardTables (code x valid))).1 = true := by
  have accepted := publicFaceCheckerboardProgram_succeeds_of_even x.1
    (show SymPlGH.GHStatement.GraphCode.EvenDegree (g x) (Classical.choose x.1.property) from even)
  rw [publicFaceCheckerboardProgram_exact x.1] at accepted
  exact accepted

def visitNumber (well : (code x valid).WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (code x valid))).1 = true)
    (stable : ∀ a, black x valid (face x valid a) = black x valid a)
    (contrasts : ∀ a, black x valid (reversePerm _ a) = !black x valid a) :
    letI := reverseFacePublicRoots (g x) valid well success
    DisplacedBlackVisit (face x valid) (black x valid) ≃ Fin (g x).edges.length := by
  letI := reverseFacePublicRoots (g x) valid well success
  exact ((displacedBlackVisitEquiv (face x valid) (black x valid) stable).trans
    (reverseBlackEdgeEquiv (black x valid) contrasts)).trans (finCongr (List.length_map _))

set_option maxHeartbeats 300000 in
/-- The actual output incidence on the printed source, before any
placement or scalar recovery is chosen. -/
theorem reverseFacePublicEmitter_atVisits (well : (code x valid).WellFormed)
    (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (code x valid))).1 = true)
    (stable : ∀ a, black x valid (face x valid a) = black x valid a)
    (contrasts : ∀ a, black x valid (reversePerm _ a) = !black x valid a) :
    letI := reverseFacePublicRoots (g x) valid well success
    let orbit := reverseFacePublicOrbit (g x) valid well success
    let visit := visitNumber x valid well success stable contrasts
    let arrive := reverseBlackFaceArrival (R := R_reverseFacePublicPaidQuery x valid) (black x valid) stable
    let signed := reverseBlackFaceSign (R_reverseFacePublicPaidQuery x valid) (black x valid) stable (reverseFacePublicSign (g x) x.2)
    reverseFacePublicEmitterProgram.run x = reverseFaceEmit (reverseFaceTypedRows orbit visit signed arrive) := by
  intro orbit visit arrive signed
  rw [reverseFacePublicEmitterProgram,Program.comp_run,reverseFaceEmitterProgram_run,
    reverseFacePublicRowsProgram_atVisits (g x) valid well success x.1 rfl x.2 stable]
  rfl

attribute [local irreducible] reverseFacePublicEmitterProgram reverseFacePaidQueryProgram

set_option maxHeartbeats 400000 in
/-- The value of the exact issued pure-block query, with every original
row weight at its old number. The placement proof certifies the code. -/
theorem reverseFacePublicPaidValue_atEmission
    (even : SymPlGH.GHStatement.GraphCode.EvenDegree (g x) valid)
    (admitted : ReverseFaceEmittedPlane (reverseFacePublicEmitterProgram.run x))
    {q : ℕ} (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
    {K : Type} [Field K] (conjugate : K →+* K)
    (embed : K →+* ℂ) (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (block : Matrix (Fin q) (Fin q) K) (readBlock : block.map embed = P.scale • B)
    (period : ℕ) (factor : Kˣ)
    (bundle : block.map conjugate = (factor : K) •
      (PlanarHom.TwoTerminal.parallelEdges (period-1)).signature block (fun _ => 1)) :
    letI : DecidableEq (Fin (g x).vertices) := Classical.decEq _
    let out : ReverseFaceCertifiedEmission := ⟨reverseFacePublicEmitterProgram.run x, admitted⟩
    let query := (reverseFacePaidQueryProgram period).run out
    let ledger := out.val.2.2
    let payment := embed (factor : K)
    ∃ (left : Fin (g x).vertices ↪ Fin query.val.leftVertices)
      (liftWeight : (Fin (g x).vertices → Fin q → ℂ) → Fin query.val.leftVertices → Fin q → ℂ),
      (∀ v, (left v).val = v.val) ∧
      (∀ w v, liftWeight w (left v) = w v) ∧
      (∀ a t, liftWeight (fun _ _ => 1) a t = 1) ∧
      (∀ w a t, (∀ v, left v ≠ a) → liftWeight w a t = 1) ∧
      ∀ weight : Fin (g x).vertices → Fin q → ℂ,
        ((q : ℂ)/payment) ^ ledger.1 *
          (∑ old : Fin (g x).vertices → Fin q,
            (∏ e, faceEdgeSign (reverseFacePublicSign (g x) x.2 e)
              (P.H (old ((G_reverseFacePublicPaidQuery x valid).src e)) (old ((G_reverseFacePublicPaidQuery x valid).dst e)))) *
              ∏ v, weight v (old v)) =
          (P.scale⁻¹ ^ ledger.2.1 * payment ^ ledger.2.2) *
            weightedEdgeTableValue query.val (Classical.choose query.property) (fun _ => P.scale • B)
              (liftWeight weight) (fun _ _ => 1) := by
  have well := ((g x).computedMap_isPlanar valid (Classical.choose_spec x.1.property)).1
  have success := reverseFacePublicCheckerboard_succeeds x valid even
  have colours := publicComputedCheckerboardBit_sound x.1 valid even
  have stable : ∀ a, black x valid (face x valid a) = black x valid a := colours.1
  have contrasts : ∀ a, black x valid (reversePerm _ a) = !black x valid a := colours.2
  let := reverseFacePublicRoots (g x) valid well success
  let signed := reverseBlackFaceSign (R_reverseFacePublicPaidQuery x valid) (black x valid) stable (reverseFacePublicSign (g x) x.2)
  let arrive := reverseBlackFaceArrival (R := R_reverseFacePublicPaidQuery x valid) (black x valid) stable
  let orbit := reverseFacePublicOrbit (g x) valid well success
  let visit := visitNumber x valid well success stable contrasts
  let read := reverseFaceEmitRead orbit visit signed arrive
  let emitted := reverseFaceEmit (reverseFaceTypedRows orbit visit signed arrive)
  have written : reverseFacePublicEmitterProgram.run x = emitted :=
    reverseFacePublicEmitter_atVisits x valid well success stable contrasts
  have placed : ReverseFaceEmittedPlane emitted := written ▸ admitted
  obtain ⟨D⟩ := read.incidence.planar_iff.mpr
    (PlanarCounting.Statement.toPlanarHomGraph_planar
      (show ((reverseFaceEmittedCode emitted).toGraph read.valid).IsPlane from placed.choose_spec))
  let query := (read.flagged D).replicateEdges 1 (period-1)
  have same : (⟨reverseFacePublicEmitterProgram.run x,admitted⟩ : ReverseFaceCertifiedEmission) =
      ⟨emitted,(read.flagged D).val.1.property⟩ := Subtype.ext written
  dsimp only
  rw [same,reverseFacePaidQueryProgram_run]
  simp only [written]
  let ledger := emitted.2.2
  let payment := embed (factor : K)
  let left : Fin (g x).vertices ↪ Fin query.val.leftVertices :=
    Function.Embedding.inl.trans read.left.toEmbedding
  refine ⟨left,read.weights,read.oldAt,read.weights_old,?_,?_,?_⟩
  · intro a t
    change Sum.elim (fun _ _ => (1 : ℂ)) (fun _ _ => 1) (read.left.symm a) t = 1
    cases read.left.symm a <;> rfl
  · intro w a t outside
    cases cell : read.left.symm a with
    | inl v =>
      have hit : left v = a := by
        change read.left (.inl v) = a
        rw [← cell,Equiv.apply_symm_apply]
      exact (outside v hit).elim
    | inr v =>
      change Sum.elim w (fun _ _ => (1 : ℂ)) (read.left.symm a) t = 1
      rw [cell]
      rfl
  · intro weight
    have entry (i j : Fin q) : embed (block i j) = (P.scale • B) i j :=
      congrArg (fun F : Matrix (Fin q) (Fin q) ℂ => F i j) readBlock
    rw [PlanarHom.TwoTerminal.signature_parallelEdges] at bundle
    have copies (i j : Fin q) : star ((P.scale • B) i j) = payment * ((P.scale • B) i j) ^ (period-1) := by
      have edge := congrArg (fun F : Matrix (Fin q) (Fin q) K => embed (F i j)) bundle
      change embed (conjugate (block i j)) =
        embed ((factor : K) * (block i j)^(period-1)) at edge
      simpa only [compatible,map_mul,map_pow,entry] using edge
    have paid := MeasuredPlaneDrawing.reverseBlackFaceValue_cross_mul (R_reverseFacePublicPaidQuery x valid) P B triangle unitary
      period payment ((map_ne_zero embed).2 (Units.ne_zero factor)) copies (black x valid)
      stable contrasts (reverseFacePublicSign (g x) x.2) weight
    have sleeves : ledger.1 = Fintype.card (DisplacedBlackVisit (face x valid) (black x valid)) := by
      change (reverseFaceEmit (reverseFaceTypedRows orbit visit signed arrive)).2.2.1 = _
      rw [reverseFaceEmit_ledger]
    rw [sleeves, ← reverseFaceEmit_charge P payment orbit visit signed arrive]
    exact paid.trans (congrArg (reversePaidFaceCharge signed P payment * ·)
      (read.value D (P.scale • B) period weight).symm)

end SymPlGH.ProjectingSpider
