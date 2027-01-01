module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicCosetAllPairIndicesProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableProgram
public import SymPlGH.Statement.FieldInverseProgram

/-!
# Paid quadratic coefficients from a field reader on a Smith coset
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Core
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticAffineCosetSamples := natBitEncoding
abbrev Word_presentedQuadraticAffineCosetSamples := listBitEncoding N_presentedQuadraticAffineCosetSamples
abbrev PresentedQuadraticAffineCosetSamples.Generators := listBitEncoding Word_presentedQuadraticAffineCosetSamples
open PresentedQuadraticAffineCosetSamples
abbrev PresentedQuadraticAffineCosetSamples.Samples := prodBitEncoding Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples))
abbrev Triple_presentedQuadraticAffineCosetSamples {d : ℕ} (P : Presentation d) :=
  prodBitEncoding P.bitEncoding (prodBitEncoding P.bitEncoding P.bitEncoding)
abbrev PresentedQuadraticAffineCosetSamples.Table {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (listBitEncoding P.bitEncoding) (listBitEncoding (listBitEncoding P.bitEncoding))

variable {X : Type} {d : ℕ} (bits : BitEncoding X) (P : Presentation d)
  (read : Program (X × List ℕ) P.K (prodBitEncoding bits Word_presentedQuadraticAffineCosetSamples) P.bitEncoding)

def sampleTripleProgram :
    Program (X × (List ℕ × (List ℕ × (List ℕ × List ℕ)))) (P.K × (P.K × P.K))
      (prodBitEncoding bits Samples) (Triple_presentedQuadraticAffineCosetSamples P) := by
  let input := projectFirst bits Samples
  let samples := projectSecond bits Samples
  let base := (projectFirst Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples))).comp samples
  let translated := (projectSecond Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples))).comp samples
  let pair := (projectFirst Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples)).comp translated
  let singles := (projectSecond Word_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples)).comp translated
  let first := (projectFirst Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples).comp singles
  let second := (projectSecond Word_presentedQuadraticAffineCosetSamples Word_presentedQuadraticAffineCosetSamples).comp singles
  let readBase := read.comp (input.fanout base)
  let normalized atWord := P.divisionProgram.comp ((read.comp (input.fanout atWord)).fanout readBase)
  exact (normalized pair).fanout ((normalized first).fanout (normalized second))

private theorem sampleTripleProgram_run
    (x : X) (words : List ℕ × (List ℕ × (List ℕ × List ℕ))) :
    (sampleTripleProgram bits P read).run (x,words) =
      (read.run (x,words.2.1) / read.run (x,words.1),
        (read.run (x,words.2.2.1) / read.run (x,words.1),
          read.run (x,words.2.2.2) / read.run (x,words.1))) := by
  simp [sampleTripleProgram]

abbrev Source_presentedQuadraticAffineCosetSamples (bits : BitEncoding X) := prodBitEncoding bits cosetEncoding

def cosetSampleTriplesProgram (modulus : ℕ) :
    Program (X × CosetWord) (List (P.K × (P.K × P.K)))
      (Source_presentedQuadraticAffineCosetSamples bits) (listBitEncoding (Triple_presentedQuadraticAffineCosetSamples P)) := by
  let input := projectFirst bits cosetEncoding
  let coset := projectSecond bits cosetEncoding
  let pairs := cosetAllGeneratorPairsProgram.comp coset
  let packets := (cosetGeneratorPairFlatPacketsProgram modulus).comp (coset.fanout pairs)
  exact (retainedWordRow (sampleTripleProgram bits P read)).comp (input.fanout packets)

private theorem cosetSampleTriplesProgram_run (modulus : ℕ) (x : X) (coset : CosetWord) :
    (cosetSampleTriplesProgram bits P read modulus).run (x,coset) =
      (allTypedGeneratorPairs coset).map fun indices =>
        (sampleTripleProgram bits P read).run (x,
          (cosetGeneratorPairFlatPacketProgram modulus).run (coset,(indices.1.val,indices.2.val))) := by
  simp only [cosetSampleTriplesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedWordRow_run,cosetGeneratorPairFlatPacketsProgram_run,
    cosetAllGeneratorPairsProgram_eq_typed,List.map_map,Function.comp_def]

/-- Read the scalar at the printed offset and the normalized unary
and polar tables on exactly the printed Smith generators. Pair
enumeration is quadratic in the size of that generator list. -/
def cosetReadPhaseTableProgram (modulus : ℕ) :
    Program (X × CosetWord) (P.K × (List P.K × List (List P.K)))
      (Source_presentedQuadraticAffineCosetSamples bits) (prodBitEncoding P.bitEncoding (Table P)) := by
  let input := projectFirst bits cosetEncoding
  let coset := projectSecond bits cosetEncoding
  let tail := (projectSecond N_presentedQuadraticAffineCosetSamples (prodBitEncoding Word_presentedQuadraticAffineCosetSamples Generators)).comp coset
  let offset := (projectFirst Word_presentedQuadraticAffineCosetSamples Generators).comp tail
  let generators := (projectSecond Word_presentedQuadraticAffineCosetSamples Generators).comp tail
  let output := (read.comp (input.fanout offset))
  let phases := P.quadraticSmithPhaseTableProgram.comp
    (generators.fanout (cosetSampleTriplesProgram bits P read modulus))
  let ordered := swapProduct (listBitEncoding (listBitEncoding P.bitEncoding)) (listBitEncoding P.bitEncoding)
  exact output.fanout (ordered.comp phases)

private theorem cosetReadPhaseTableProgram_run (modulus : ℕ) (x : X) (coset : CosetWord) :
    (cosetReadPhaseTableProgram bits P read modulus).run (x,coset) =
      (read.run (x,coset.2.1),
        (P.quadraticSmithPhaseTableProgram.run
          (coset.2.2,(cosetSampleTriplesProgram bits P read modulus).run (x,coset))).swap) := by
  simp [cosetReadPhaseTableProgram]

/-- The actual source reads yield the offset, generator phases and
polarization in the fixed field. Exactness refers only to canonical
words in the printed affine solution set. -/
theorem cosetReadPhaseTableProgram_exact (modulus : ℕ)
    (x : X) (coset : CosetWord) (valid : CosetValid modulus coset)
    (phase : (cosetTypedGeneratorHom modulus coset).range → P.K)
    (baseLive : read.run (x,coset.2.1) ≠ 0)
    (exactPhase : ∀ (word : List ℕ) (kernel : (cosetTypedGeneratorHom modulus coset).range),
      word.length = coset.1 → (∀ a ∈ word, a < modulus) →
      cosetTypedVector modulus coset.1 word =
        cosetTypedVector modulus coset.1 coset.2.1 + kernel.val →
      read.run (x,word) = read.run (x,coset.2.1) * phase kernel) :
    let generator (i : Fin coset.2.2.length) := (cosetTypedGeneratorHom modulus coset).rangeRestrict
      (groupCopyCyclicUnit modulus coset.2.2.length i)
    (cosetReadPhaseTableProgram bits P read modulus).run (x,coset) =
      (read.run (x,coset.2.1),
        ((List.finRange coset.2.2.length).map (fun i => phase (generator i)),
          (List.finRange coset.2.2.length).map fun i =>
            (List.finRange coset.2.2.length).map fun j => phase (generator i + generator j) /
              (phase (generator i) * phase (generator j)))) := by
  intro generator
  have triple (i j : Fin coset.2.2.length) :
      (sampleTripleProgram bits P read).run
          (x,(cosetGeneratorPairFlatPacketProgram modulus).run (coset,(i.val,j.val))) =
        (phase (generator i+generator j),(phase (generator i),phase (generator j))) := by
    let sample := (cosetGeneratorPairFlatPacketProgram modulus).run (coset,(i.val,j.val))
    have shape := cosetGeneratorPairFlatPacketProgram_shape modulus coset valid i.val j.val
    have canonical := cosetGeneratorPairFlatPacketProgram_canonical modulus coset valid i.val j.val
    have typed := cosetGeneratorPairFlatPacketProgram_typed modulus coset valid i j
    have offset : sample.1 = coset.2.1 := by
      simp only [sample,cosetGeneratorPairFlatPacketProgram_run]
    have atSum := exactPhase sample.2.1 (generator i+generator j) shape.2.1 canonical.2.1 (by
      change _ = _ + (cosetTypedGeneratorHom modulus coset (groupCopyCyclicUnit modulus coset.2.2.length i) +
        cosetTypedGeneratorHom modulus coset (groupCopyCyclicUnit modulus coset.2.2.length j))
      rw [← map_add]
      exact typed.2.1)
    have atFirst := exactPhase sample.2.2.1 (generator i) shape.2.2.1 canonical.2.2.1 typed.2.2.1
    have atSecond := exactPhase sample.2.2.2 (generator j) shape.2.2.2 canonical.2.2.2 typed.2.2.2
    change (sampleTripleProgram bits P read).run (x,sample) = _
    simp only [sampleTripleProgram_run,offset,atSum,atFirst,atSecond,mul_div_cancel_left₀ _ baseLive]
  have triples : (cosetSampleTriplesProgram bits P read modulus).run (x,coset) =
      (List.finRange coset.2.2.length).flatMap fun i =>
        (List.finRange coset.2.2.length).map fun j =>
          (phase (generator i+generator j),(phase (generator i),phase (generator j))) := by
    rw [cosetSampleTriplesProgram_run]
    simp only [allTypedGeneratorPairs,List.map_flatMap,List.map_map,Function.comp_def,triple]
  rw [cosetReadPhaseTableProgram_run,triples,P.quadraticSmithPhaseTableProgram_leftMajor_exact _ _ rfl]
  rfl

end SymPlGH.Bridge
