module

public import SymPlGH.Problem.Rooted.RootedOrbitPolynomial
public import SymPlGH.Problem.Planar.PlanarHomInputWriter
public import SymPlGH.Problem.Planar.PlanarHomReverseInputWriter
public import SymPlGH.Problem.Public.PublicBitPromise
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import PlanarHom.RootedCodeMachines
public import PlanarHom.FixedVectorMachines
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Public writer for a fixed rooted planar GH attachment

The fixed rooted graph is compiled into the original public graph word
by composing the copied attachment machine with the two proved GH
encoding conversions. On the nonempty promise, vertex zero is a valid
root and the attachment is planar.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

noncomputable section

/-- The plane graph inputs with at least one vertex. -/
abbrev NonemptyPlaneGraphInput :=
  {input : PlaneGraphInput // 0 < input.val.vertices}

/-- The public word of a nonempty plane graph input. -/
def encodeNonemptyPlaneGraphInput
    (input : NonemptyPlaneGraphInput) : List Alphabet :=
  encodePlaneGraphInput input.val

/-- The input with a fixed rooted planar graph attached at vertex zero. -/
def attachAtZero (H : PlanarHom.FiniteRootedPlanar)
    (input : NonemptyPlaneGraphInput) : PlaneGraphInput :=
  attachFiniteRootedPlanar H input.val ⟨0, input.property⟩

/-- The bit encoding of `NonemptyPlaneGraphInput`. -/
def nonemptyPublicBits : PlanarHom.Complexity.BitEncoding NonemptyPlaneGraphInput :=
  publicInputBits.restrict (fun input => 0 < input.val.vertices)

private theorem publicGraph_to_mixedCode_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode MixedCode.encoding.encode
      GraphCode.toPlanarHomMixedCode) := by
  obtain ⟨machine⟩ := GraphCode.toPlanarHomMixedCode_polytime
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := by
      intro g
      simpa only [id_eq] using machine.outputsFun g
  }⟩

private theorem fp_zeroRootPair :
    FP MixedCode.encoding PlanarHom.RootedCodeMachines.inputEncoding
      (fun g : MixedCode => (0, g)) := by
  exact (fp_const MixedCode.encoding BitEncoding.nat 0).pair
    (fp_id MixedCode.encoding)

/-- The raw total program attaches the fixed test at numeric vertex
zero, whether or not the raw graph has a valid vertex zero. -/
theorem rawAttachAtZero_polytime
    (H : PlanarHom.FiniteRootedPlanar) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeGraphCode encodeGraphCode
      (fun g : PlanarCounting.Statement.GraphCode =>
        PlanarCounting.Statement.GraphCode.ofPlanarHomCode
          (PlanarHom.RootedCodeMachines.attach H.2.2.val 0
            (0, g.toPlanarHomMixedCode)).underlying)) := by
  have hsource := publicGraph_to_mixedCode_polytime
  have hpair := fp_zeroRootPair
  have hattach := PlanarHom.RootedCodeMachines.fp_attach H.2.2.val 0
  have hforget := MixedCode.fp_underlying
  have hpublic := planarHomGraph_to_public_polytime
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hsource hpair
  have h₂ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h₁ hattach
  have h₃ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h₂ hforget
  have h₄ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h₃ hpublic
  simpa only [Function.comp_def] using h₄

/-- Fixed planar rooted attachment writes the exact official GH input
encoding in standard polynomial time on the nonempty graph promise. -/
theorem attachAtZero_polytime
    (H : PlanarHom.FiniteRootedPlanar) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeNonemptyPlaneGraphInput encodePlaneGraphInput
      (attachAtZero H)) := by
  obtain ⟨machine⟩ := rawAttachAtZero_polytime H
  exact ⟨{
    tm := machine.tm
    inputAlphabet := machine.inputAlphabet
    outputAlphabet := machine.outputAlphabet
    time := machine.time
    outputsFun := by
      intro input
      simpa [encodeNonemptyPlaneGraphInput,
        encodePlaneGraphInput, attachAtZero,
        attachFiniteRootedPlanar,
        PlaneGraphInput.ofPlanarHomMixedInput,
        PlaneGraphInput.ofPlanarHomPlanarValid] using
          machine.outputsFun input.val.val
  }⟩

/-- The bitized public writer used by fixed finite query batches. -/
theorem fp_attachAtZero
    (H : PlanarHom.FiniteRootedPlanar) :
    FP nonemptyPublicBits publicInputBits (attachAtZero H) := by
  have hunbit : Nonempty (Turing.TM2ComputableInPolyTime
      nonemptyPublicBits.encode encodeNonemptyPlaneGraphInput
      (id : NonemptyPlaneGraphInput → NonemptyPlaneGraphInput)) := by
    exact ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeAnyWitness
      encodeNonemptyPlaneGraphInput⟩
  have hattach := attachAtZero_polytime H
  have hbit : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlaneGraphInput publicInputBits.encode
      (id : PlaneGraphInput → PlaneGraphInput)) := by
    exact ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
      encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hunbit hattach
  have h₂ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    h₁ hbit
  change Nonempty (Turing.TM2ComputableInPolyTime
    nonemptyPublicBits.toFinEncoding.encode
    publicInputBits.toFinEncoding.encode
    (fun input => (id : PlaneGraphInput → PlaneGraphInput)
      (attachAtZero H ((id : NonemptyPlaneGraphInput →
        NonemptyPlaneGraphInput) input)))) at h₂
  change Nonempty (Turing.TM2ComputableInPolyTime
    nonemptyPublicBits.toFinEncoding.encode
    publicInputBits.toFinEncoding.encode (attachAtZero H))
  simpa only [Function.comp_def, id_eq] using h₂

/-- The empty monomial writes the host itself; a nonempty monomial
writes one fixed merged planar rooted test. -/
def attachTestsAtZero (tests : List PlanarHom.FiniteRootedPlanar)
    (input : NonemptyPlaneGraphInput) : PlaneGraphInput :=
  attachRootedTests tests input.val ⟨0, input.property⟩

/-- Attaching tests at vertex zero is polynomial-time computable. -/
theorem fp_attachTestsAtZero
    (tests : List PlanarHom.FiniteRootedPlanar) :
    FP nonemptyPublicBits publicInputBits
      (attachTestsAtZero tests) := by
  cases h : gluedRootedTests tests with
  | none =>
      have hid : FP nonemptyPublicBits publicInputBits
          (Subtype.val : NonemptyPlaneGraphInput → PlaneGraphInput) :=
        FP.transportInput Subtype.val (fun _ => rfl)
          (fp_id publicInputBits)
      exact hid.congr (fun input => by
        simp [attachTestsAtZero, attachRootedTests, h])
  | some H =>
      exact (fp_attachAtZero H).congr (fun input => by
        simp [attachTestsAtZero, attachRootedTests, attachAtZero, h])

/-- The fixed polynomial's ordered queries, one planar graph per
monomial and with no runtime search for separating tests. -/
def rootedPolynomialQueriesAtZero {q : ℕ} (P : Presentation q)
    (poly : RootedQueryPolynomial P)
    (input : NonemptyPlaneGraphInput) : List PlaneGraphInput :=
  poly.map (fun term => attachTestsAtZero term.2 input)

/-- A proof-carrying structured program for one fixed monomial query. -/
def attachTestsAtZeroProgram
    (tests : List PlanarHom.FiniteRootedPlanar) :
    Program NonemptyPlaneGraphInput PlaneGraphInput
      nonemptyPublicBits.toFinEncoding
      publicInputBits.toFinEncoding :=
  Program.ofPolytime _ _ (attachTestsAtZero tests)
    (fp_attachTestsAtZero tests)

/-- The entire fixed orbit-indicator query batch in the framed-list
encoding used by structured finite-query reductions. -/
def rootedPolynomialQueriesAtZeroProgram {q : ℕ}
    (P : Presentation q) (poly : RootedQueryPolynomial P) :
    Program NonemptyPlaneGraphInput (List PlaneGraphInput)
      nonemptyPublicBits.toFinEncoding
      (SymPlGH.listBitEncoding publicInputBits.toFinEncoding) :=
  listFixedPrograms nonemptyPublicBits.toFinEncoding
    publicInputBits.toFinEncoding
    (poly.map (fun term => attachTestsAtZeroProgram term.2))

/-- The zero writer program writes the rooted polynomial queries at zero. -/
@[simp] theorem rootedPolynomialQueriesAtZeroProgram_run {q : ℕ}
    (P : Presentation q) (poly : RootedQueryPolynomial P)
    (input : NonemptyPlaneGraphInput) :
    (rootedPolynomialQueriesAtZeroProgram P poly).run input =
      rootedPolynomialQueriesAtZero P poly input := by
  simp [rootedPolynomialQueriesAtZeroProgram,
    rootedPolynomialQueriesAtZero, attachTestsAtZeroProgram,
    Program.ofPolytime_run]
  intro a b hab
  rfl

/-- Pair the fixed polynomial coefficients with an ordered list of
exact GH answers. Extra or missing answers are handled by `zipWith`;
correctness uses the full query list. -/
def rootedPolynomialRecover {q : ℕ} (P : Presentation q)
    (poly : RootedQueryPolynomial P)
    (answers : List P.field.K) : P.field.K :=
  (List.zipWith (fun term answer => term.1 * answer)
    poly answers).sum

end
end SymPlGH.GHStatement
