module

public import SymPlGH.Hardness.Sorted.Writer.Access

/-!
# The graph writer: access of the balanced graphs from the Holant problem

See Section 37. Every balanced
plane graph over the binary labels `M` is written as a plane code over any palette holding the
labels and `eq3` on the left and the identity on the right; the value of the graph is
`|colours| ^ (isolated vertices)` times the Holant value of the code. Composed with the access of
the palette this gives the access of the graphs (`graphHolantWriter`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open scoped Classical

/-- An element of a list satisfying a predicate occurs at some index. -/
theorem exists_index {α : Type} {L : List α} {P : α → Prop} (h : ∃ σ ∈ L, P σ) :
    ∃ i, ∃ hi : i < L.length, P (L.get ⟨i, hi⟩) := by
  obtain ⟨σ, hσ, hP⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hσ
  exact ⟨i.val, i.isLt, hP⟩

variable {e d b : ℕ} (P : SymPlGH.Statement.Presentation d) {I : Indices P.palette b}
  {cube : Fin d ≃ Cube e} {M : Fin b → Matrix (Cube e) (Cube e) P.K}

/-- The certified plane query of a source graph. -/
def planeQueryProgram (T : I.Tables cube M) :
    Program (Src b) (PlaneInput P) (srcEnc b) (planeInputBitEncoding P) := by
  let backed := (rawQueryProgram I).certifyOutput
    (predicate := fun code : RawCode => code.WellFormed P.palette ∧ code.IsPlane)
    (fun s => ⟨queryCode_wellFormed T s, queryCode_isPlane s⟩)
  have hpoly : PolytimeComputable (srcEnc b) (planeInputRawBackedBitEncoding P)
      (fun s : Src b => (⟨queryCode I s, queryCode_wellFormed T s, queryCode_isPlane s⟩ :
        PlaneInput P)) := by
    apply PolytimeComputable.transport_encoding (inputMap := id) (rawFunction := backed.run)
      (raw := backed.polytime)
    · intro _; rfl
    · intro _; rfl
  exact (planeInputRawBackedToOfficialProgram P).comp (Program.ofPolytime _ _ _ hpoly)

/-- The plane query program computes the query code. -/
theorem planeQueryProgram_run_val (T : I.Tables cube M) (s : Src b) :
    ((planeQueryProgram P T).run s).val = queryCode I s := rfl

/-- The recovery: multiply by `d` for every isolated vertex. -/
def recoverProgram (b : ℕ) :
    Program (Src b × P.K) P.K (prodBitEncoding (srcEnc b) P.bitEncoding) P.bitEncoding := by
  let graph := projectFirst (srcEnc b) P.bitEncoding
  let answer := projectSecond (srcEnc b) P.bitEncoding
  let markers := unaryMarkers.comp ((isoProgram.restrictInput
    (predicate := BalancedPlaneValid (fun _ : Fin b => (0 : ℤ)))).comp graph)
  let scalar := constant (prodBitEncoding (srcEnc b) P.bitEncoding) P.bitEncoding (d : P.K)
  let power := P.fieldPowerMarkersProgram.comp (scalar.fanout markers)
  exact P.multiplicationProgram.comp (power.fanout answer)

/-- The recovery program multiplies the answer by `d` to the number of isolated vertices of the
    source. -/
theorem recoverProgram_run (s : Src b) (v : P.K) :
    (recoverProgram P b).run (s, v) = (d : P.K) ^ isoNat s.val * v := by
  simp [recoverProgram, unaryMarkers]

/-- **The graph writer** as a one-query reduction to the Holant problem of the palette. -/
def writerQuery (T : I.Tables cube M) :
    StructuredFiniteQuery (srcEnc b) (planeInputBitEncoding P) P.bitEncoding P.bitEncoding
      (fun s : Src b => totalEvaluation M (fun l : Fin 0 => l.elim0) (fun _ => 1) s.val)
      (planarHolantTarget P) :=
  ProgramRecovery.toStructuredFiniteQuery
    { transformProgram := planeQueryProgram P T
      recoverProgram := recoverProgram P b
      correct := by
        intro s
        rw [recoverProgram_run]
        change _ * holant P.palette ((planeQueryProgram P T).run s).val = _
        rw [planeQueryProgram_run_val, totalEvaluation_eq_queryCode T s] } 0

/-- **The graph writer** (for Theorem 37.6): balanced plane graphs over binary labels on the cube
reduce to the plane Holant problem of
every palette over the exact field whose left side holds the labels and `eq3` and whose right side
holds the identity binary. -/
theorem graphHolantWriter (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e) :
    SymPlGH.Hardness.Sorted.PumpOne.GraphHolantWriter F cube := by
  intro h b host M pal' hM heq hid access
  let P := SymPlGH.Hardness.Sorted.Cycles.exactPresentation F pal'
  choose idx hidx hlab using fun l => exists_index (hM l)
  obtain ⟨eqI, heqI, heqT⟩ := exists_index heq
  obtain ⟨idI, hidI, hidT⟩ := exists_index hid
  let I : Indices P.palette b := ⟨idx, eqI, idI⟩
  have T : I.Tables cube M := ⟨fun l => ⟨hidx l, hlab l⟩, ⟨heqI, heqT⟩, ⟨hidI, hidT⟩⟩
  let writeSource : Program P.K P.K P.bitEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding :=
    (PlanarHomFieldAnswerReverse.presentation_to_source_basis_fp P F.planarHomBasis
      (LinearMap.id : P.K →ₗ[ℚ] F.K)).toLocalProgram _ (fun _ => rfl)
  let readTarget : Program P.K P.K (valueBitEncoding P) P.bitEncoding :=
    (presentation_value_encoding_adapters P).toCoordinatesProgram
  let first := (writerQuery P T).recodeValues writeSource readTarget (fun _ => rfl) (fun _ => rfl)
  obtain ⟨query⟩ := access
  exact ⟨query.comp first⟩

end SymPlGH.Hardness.Sorted.Writer
