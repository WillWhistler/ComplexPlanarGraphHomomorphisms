module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarSignedNandSource
public import SymPlGH.Problem.Graph.GraphPlanarityDecision
public import SymPlGH.Problem.Source.SourceMixedPublicFiniteQuery
public import PlanarHom.RuntimePolynomialEvaluationMachines
public import PlanarHom.FisherExpansionMachines
public import PlanarHom.LocalProgramBridge

/-!
# Paid public query for repeated signed NAND marks

The interpolation query repeats each marked vertex `k` times and attaches one
private NAND leaf per repetition. This module prints the literal public graph
word by standard TM2 programs; the repetition count uses unary input bits.
The construction is valid for arbitrary source lists, including duplicate
marks and isolated vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured
open PlanarHom.FixedGadgetNetwork

noncomputable abbrev SignedSourceBits :=
  MixedCode.encoding.restrict (MixedCode.PlanarValid 1 1)

noncomputable abbrev LeafInputBits :=
  (BitEncoding.unaryNat.prod BitEncoding.nat.list).prod publicInputBits

/-- A paid list of `k` leaf sites per marked vertex, in mark-list order. -/
theorem xzzMarkedLeafSites_rawFP :
    FP (BitEncoding.unaryNat.prod BitEncoding.nat.list)
      BitEncoding.nat.list
      (fun pair : ℕ × List ℕ =>
        pair.2.flatMap (List.replicate pair.1)) := by
  have hbody : FP (BitEncoding.unaryNat.prod BitEncoding.nat)
      BitEncoding.nat.list
      (fun pair : ℕ × ℕ => List.replicate pair.1 pair.2) :=
    PlanarHom.RuntimePolynomialEvaluationMachines.fp_replicate BitEncoding.nat
  exact PlanarHom.FisherCodeMachines.fp_flatMap
    BitEncoding.unaryNat BitEncoding.nat BitEncoding.nat
    (fun count vertex => List.replicate count vertex) hbody

/-- The raw graph code printed from unary multiplicity, numeric marks, and
one certified source plane graph. This definition is total on malformed mark
lists too; the type-level plane certificate is supplied only for valid marks. -/
def xzzMarkedLeafRawPublicCode
    (input : (ℕ × List ℕ) × PlaneGraphInput) :
    PlanarCounting.Statement.GraphCode :=
  pendantNetworkPublicCode
    (input.1.2.flatMap (List.replicate input.1.1), input.2)

/-- Standard-TM2 printer for the literal public graph code. -/
theorem xzzMarkedLeafRawPublicCode_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      LeafInputBits.encode encodeGraphCode
      xzzMarkedLeafRawPublicCode) := by
  have hfirst : FP LeafInputBits
      (BitEncoding.unaryNat.prod BitEncoding.nat.list) Prod.fst :=
    fp_fst _ _
  have hsecond : FP LeafInputBits publicInputBits Prod.snd :=
    fp_snd _ _
  have hsites : FP LeafInputBits BitEncoding.nat.list
      (fun input : (ℕ × List ℕ) × PlaneGraphInput =>
        input.1.2.flatMap (List.replicate input.1.1)) :=
    hfirst.comp xzzMarkedLeafSites_rawFP
  have hpair : FP LeafInputBits
      (BitEncoding.nat.list.prod publicInputBits)
      (fun input : (ℕ × List ℕ) × PlaneGraphInput =>
        (input.1.2.flatMap (List.replicate input.1.1), input.2)) :=
    hsites.pair hsecond
  exact SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    hpair pendantNetworkPublicCode_polytime

/-- Bitized output of the public graph code uses the standard public graph
encoding, with the private leaves already printed. -/
theorem xzzMarkedLeafRawPublicCode_fp :
    FP LeafInputBits graphCodeBits xzzMarkedLeafRawPublicCode := by
  have hbitized :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      xzzMarkedLeafRawPublicCode_polytime
      ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
        encodeGraphCode encodeGraphCode_injective⟩
  exact hbitized

/-- The polynomial-time program sending `input` to `xzzMarkedLeafRawPublicCode input`. -/
noncomputable def xzzMarkedLeafRawPublicProgram :
    Program ((ℕ × List ℕ) × PlaneGraphInput)
      PlanarCounting.Statement.GraphCode
      LeafInputBits.toFinEncoding graphCodeBits.toFinEncoding :=
  xzzMarkedLeafRawPublicCode_fp.toLocalProgram
    graphCodeBits.toFinEncoding (by intro _; rfl)

/-- The marked leaf program computes the marked leaf public code. -/
@[simp] theorem xzzMarkedLeafRawPublicProgram_run
    (input : (ℕ × List ℕ) × PlaneGraphInput) :
    xzzMarkedLeafRawPublicProgram.run input =
      xzzMarkedLeafRawPublicCode input :=
  FP.toLocalProgram_run _ _ _ _

/-- On the typed mark list, the paid raw graph word is precisely the
public planar leaf query used in the interpolation identity. -/
theorem xzzMarkedLeafRawPublicProgram_typed
    (input : PlaneGraphInput)
    (marks : List (Fin input.val.vertices)) (k : ℕ) :
    xzzMarkedLeafRawPublicProgram.run
      ((k, marks.map Fin.val), input) =
        (xzzMarkedLeafPublicQuery input marks k).val := by
  rw [xzzMarkedLeafRawPublicProgram_run]
  change pendantNetworkPublicCode
      ((marks.map Fin.val).flatMap (List.replicate k), input) = _
  simpa only [xzzMarkedLeafSites, List.flatMap_map,
    Function.comp_def, xzzMarkedLeafPublicQuery] using
    pendantNetworkPublicCode_eq_attach input
      (xzzMarkedLeafSites marks k)
      (xzzMarkedLeafSites_valid marks k)

/-- The actual signed source's unary rows supply numeric mark sites by
reading their first coordinate; no proof-dependent mark extraction is run. -/
theorem xzzSignedNandRawMarks_fp :
    FP SignedSourceBits BitEncoding.nat.list
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        source.val.unaries.map Prod.fst) := by
  have hraw : FP MixedCode.encoding BitEncoding.nat.list
      (fun g : MixedCode => g.unaries.map Prod.fst) :=
    MixedCode.fp_unaries.comp
      (PlanarHom.ListMapMachines.fp_map
        (BitEncoding.nat.prod BitEncoding.nat) BitEncoding.nat Prod.fst
        (fp_fst BitEncoding.nat BitEncoding.nat))
  exact hraw.transportInput Subtype.val (by intro _; rfl)

/-- Erasing the signed unary rows and exposing their original ordered
binary edges as a certified public plane graph is a paid source conversion. -/
theorem xzzSignedNandPlainInput_fp :
    FP SignedSourceBits publicInputBits xzzSignedNandPlainInput := by
  let Raw := MixedCode.encoding.restrict (MixedCode.PlanarValid 1 0)
  have hraw : FP SignedSourceBits MixedCode.encoding
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        PlanarHom.HomogeneousSourceOrientation.eraseDomains source.val) :=
    PlanarHom.HomogeneousSourceOrientation.fp_eraseDomains.transportInput
      Subtype.val (by intro _; rfl)
  have hcert : FP SignedSourceBits Raw
      (fun source : {g : MixedCode // g.PlanarValid 1 1} =>
        ⟨PlanarHom.HomogeneousSourceOrientation.eraseDomains source.val,
          eraseDomains_planarValid source.val source.property⟩) :=
    hraw.transportOutput (by intro _; rfl)
  have hbitized :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      PlaneGraphInput.ofPlanarHomMixedInput_polytime
      ⟨SymPlGH.Bridge.AlphabetMachine.bitizeOutputWitness
        encodePlaneGraphInput encodePlaneGraphInput_injective⟩
  have hpublic : FP Raw publicInputBits
      PlaneGraphInput.ofPlanarHomMixedInput := by
    simpa only [Raw, FP, BitEncoding.toFinEncoding,
      publicInputBits, BitEncoding.ofLocal,
      Function.comp_def, id_eq] using hbitized
  exact hcert.comp hpublic

noncomputable abbrev SignedLeafInputBits :=
  BitEncoding.unaryNat.prod SignedSourceBits

/-- A source-facing leaf query keeps the original signed NAND word as its
input and reads every marked occurrence from its actual unary row list. -/
def xzzSignedNandLeafRawPublicCode
    (input : ℕ × {g : MixedCode // g.PlanarValid 1 1}) :
    PlanarCounting.Statement.GraphCode :=
  xzzMarkedLeafRawPublicCode
    ((input.1, input.2.val.unaries.map Prod.fst),
      xzzSignedNandPlainInput input.2)

/-- The signed leaf raw public code is computable in polynomial time. -/
theorem xzzSignedNandLeafRawPublicCode_fp :
    FP SignedLeafInputBits graphCodeBits
      xzzSignedNandLeafRawPublicCode := by
  have hcount : FP SignedLeafInputBits BitEncoding.unaryNat Prod.fst :=
    fp_fst _ _
  have hsource : FP SignedLeafInputBits SignedSourceBits Prod.snd :=
    fp_snd _ _
  have hmarks : FP SignedLeafInputBits BitEncoding.nat.list
      (fun input : ℕ × {g : MixedCode // g.PlanarValid 1 1} =>
        input.2.val.unaries.map Prod.fst) :=
    hsource.comp xzzSignedNandRawMarks_fp
  have hplane : FP SignedLeafInputBits publicInputBits
      (fun input : ℕ × {g : MixedCode // g.PlanarValid 1 1} =>
        xzzSignedNandPlainInput input.2) :=
    hsource.comp xzzSignedNandPlainInput_fp
  have hinput : FP SignedLeafInputBits LeafInputBits
      (fun input : ℕ × {g : MixedCode // g.PlanarValid 1 1} =>
        ((input.1, input.2.val.unaries.map Prod.fst),
          xzzSignedNandPlainInput input.2)) :=
    (hcount.pair hmarks).pair hplane
  exact hinput.comp xzzMarkedLeafRawPublicCode_fp

/-- The polynomial-time program sending `input` to `xzzSignedNandLeafRawPublicCode input`. -/
noncomputable def xzzSignedNandLeafRawPublicProgram :
    Program (ℕ × {g : MixedCode // g.PlanarValid 1 1})
      PlanarCounting.Statement.GraphCode
      SignedLeafInputBits.toFinEncoding graphCodeBits.toFinEncoding :=
  xzzSignedNandLeafRawPublicCode_fp.toLocalProgram
    graphCodeBits.toFinEncoding (by intro _; rfl)

/-- The signed NAND leaf program computes the leaf public code. -/
@[simp] theorem xzzSignedNandLeafRawPublicProgram_run
    (input : ℕ × {g : MixedCode // g.PlanarValid 1 1}) :
    xzzSignedNandLeafRawPublicProgram.run input =
      xzzSignedNandLeafRawPublicCode input :=
  FP.toLocalProgram_run _ _ _ _

private theorem xzzSignedNandRawMarks_eq_typed
    (source : {g : MixedCode // g.PlanarValid 1 1}) :
    (xzzSignedNandMarks source).map Fin.val =
      source.val.unaries.map Prod.fst := by
  simp only [xzzSignedNandMarks, List.map_map,
    Function.comp_def]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst)
      (List.attach_map_subtype_val source.val.unaries)

/-- The paid query's exact encoded graph is the certified planar leaf
sample used by the signed NAND interpolation theorem. -/
theorem xzzSignedNandLeafRawPublicProgram_typed
    (source : {g : MixedCode // g.PlanarValid 1 1}) (k : ℕ) :
    xzzSignedNandLeafRawPublicProgram.run (k, source) =
      (xzzMarkedLeafPublicQuery
        (xzzSignedNandPlainInput source)
        (xzzSignedNandMarks source) k).val := by
  rw [xzzSignedNandLeafRawPublicProgram_run]
  change xzzMarkedLeafRawPublicCode
      ((k, source.val.unaries.map Prod.fst),
        xzzSignedNandPlainInput source) = _
  rw [← xzzSignedNandRawMarks_eq_typed source]
  exact xzzMarkedLeafRawPublicProgram_typed
    (xzzSignedNandPlainInput source)
    (xzzSignedNandMarks source) k

end SymPlGH.Bridge
