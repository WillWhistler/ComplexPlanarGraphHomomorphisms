module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.ChallengeListDeserializer.Run
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Encoding.Product
public import PlanarHom.LocalProgramBridge
public import PlanarHom.MachinePairing
public import PlanarHom.PairProjectionMachines

/-!
# Concatenating two statement-alphabet words

The source machine appends raw Boolean words. Recode its product frame
and transport along the literal three-bit alphabet encoding. This
preserves its standard TM2 time certificate for arbitrary words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

/-- Standard TM2 concatenation of two statement words in their
three-bit physical encoding. -/
noncomputable def alphabetWordConcatProgram :
    Program (List Alphabet × List Alphabet) (List Alphabet)
      (prodBitEncoding alphabetWordBitEncoding alphabetWordBitEncoding)
      alphabetWordBitEncoding := by
  let B := PlanarHom.Complexity.BitEncoding.bits
  let I := prodBitEncoding alphabetWordBitEncoding alphabetWordBitEncoding
  let W := BitEncoding.ofLocal alphabetWordBitEncoding
  let view : List Alphabet × List Alphabet → List Bool × List Bool :=
    fun pair => (encodeAlphabetWord pair.1, encodeAlphabetWord pair.2)
  have hfirst : FP (BitEncoding.ofLocal I) W Prod.fst :=
    FP.ofLocalProgram
      (projectFirst alphabetWordBitEncoding alphabetWordBitEncoding)
  have hsecond : FP (BitEncoding.ofLocal I) W Prod.snd :=
    FP.ofLocalProgram
      (projectSecond alphabetWordBitEncoding alphabetWordBitEncoding)
  have hpair : FP (BitEncoding.ofLocal I) (W.prod W)
      (id : List Alphabet × List Alphabet →
        List Alphabet × List Alphabet) := by
    convert hfirst.pair hsecond using 1
    funext pair
    cases pair
    rfl
  have hview : FP (W.prod W) (B.prod B) view := by
    apply (fp_id (W.prod W)).transportOutput
    intro pair
    rfl
  have hraw : FP (BitEncoding.ofLocal I) B
      (fun pair : List Alphabet × List Alphabet =>
        encodeAlphabetWord pair.1 ++ encodeAlphabetWord pair.2) := by
    simpa [view, Function.comp_def] using
      ((hpair.comp hview).comp
        PlanarHom.Complexity.PairProjectionMachines.fp_append)
  have houtput (pair : List Alphabet × List Alphabet) :
      B.encode (encodeAlphabetWord pair.1 ++
        encodeAlphabetWord pair.2) =
      (BitEncoding.ofLocal alphabetWordBitEncoding).encode
        (pair.1 ++ pair.2) := by
    exact (ListDeserializer.encodeAlphabetWord_append
      pair.1 pair.2).symm
  have h : FP (BitEncoding.ofLocal I)
      (BitEncoding.ofLocal alphabetWordBitEncoding)
      (fun pair : List Alphabet × List Alphabet =>
        pair.1 ++ pair.2) :=
    hraw.transportOutput houtput
  exact Program.ofPolytime I alphabetWordBitEncoding
    (fun pair => pair.1 ++ pair.2) h

/-- The concatenation program concatenates two words. -/
@[simp] theorem alphabetWordConcatProgram_run
    (first second : List Alphabet) :
    alphabetWordConcatProgram.run (first, second) =
      first ++ second := by
  unfold alphabetWordConcatProgram
  simp [Program.ofPolytime]

end SymPlGH.Bridge
