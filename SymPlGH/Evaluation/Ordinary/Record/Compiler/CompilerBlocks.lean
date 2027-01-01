module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScalarProgram
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.EncodingTransport
public import Mathlib.Data.Set.Finite.List

/-!
# The blocks as line words of trivial charge

Lemma 17.9: the blocks of the compiler are the line words of trivial total charge and
length at most the order of the charge group (`LineBlock`), with `words := Subtype.val`. They form a
finite type, encoded by the bits of the word. With the collector `collectBlocks` this fixes the
parameters of the group printer and of the scalar program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Geometry Strand PlanarCounting.Statement

variable {N : ℕ} {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)

/-- The blocks are finitely many. -/
instance lineBlockFinite : Finite (LineBlock charge) :=
  Set.Finite.to_subtype (s := {w | chargeOf charge w = 1 ∧ w.length ≤ Fintype.card G})
    ((List.finite_length_le (LineLetter N) (Fintype.card G)).subset fun _ hw => hw.2)

/-- The finite type of blocks. -/
instance lineBlockFintype : Fintype (LineBlock charge) := Fintype.ofFinite _

/-- Bits of a block: the bits of its word. -/
abbrev blockBits : BitEncoding (LineBlock charge) :=
  BitEncoding.restrict (wordBits N) fun w => chargeOf charge w = 1 ∧ w.length ≤ Fintype.card G

/-- The word of a block. -/
def blockWordsProgram : Program (LineBlock charge) (List (LineLetter N)) (blockBits charge) (wordBits N) :=
  Program.eraseSubtype (wordBits N) _

/-- The role index of the block role of a block. -/
def blockCodeProgram {M : ℕ} (roleCode : CompiledRole N (LineBlock charge) ≃ Fin M) :
    Program (LineBlock charge) (Fin M) (blockBits charge) (finBitEncoding M) :=
  ofFiniteDomain (blockBits charge) (finBitEncoding M) fun w => roleCode (.block w)

variable (gBits : BitEncoding G)

/-- The encoding of the collected blocks is the encoding of the collected words. -/
theorem collectBlocks_encode (occ : List (LineLetter N)) :
    (optionBitEncoding (listBitEncoding (wordBits N))).encode ((collectProgram charge gBits).run occ) =
      (optionBitEncoding (listBitEncoding (blockBits charge))).encode (collectBlocks charge occ) := by
  rw [collectProgram_run, ← collectBlocks_map]
  rcases collectBlocks charge occ with _ | bs
  · rfl
  · change true :: (listBitEncoding (wordBits N)).encode (bs.map Subtype.val) =
      true :: (listBitEncoding (blockBits charge)).encode bs
    rw [listBitEncoding_encode_map_of_encode_eq (blockBits charge) (wordBits N) Subtype.val (fun _ => rfl)]

/-- **The collector into blocks**: the same machine as `collectProgram`, its output read as blocks. -/
def collectBlocksProgram : Program (List (LineLetter N)) (Option (List (LineBlock charge))) (wordBits N)
    (optionBitEncoding (listBitEncoding (blockBits charge))) where
  run := collectBlocks charge
  outputSize := PolynomialOutputSize.transport_encoding (inputMap := id) (function := collectBlocks charge)
    (fun _ => rfl) (collectBlocks_encode charge gBits) (collectProgram charge gBits).outputSize
  polytime := PolytimeComputable.transport_encoding (inputMap := id) (function := collectBlocks charge)
    (fun _ => rfl) (collectBlocks_encode charge gBits) (collectProgram charge gBits).polytime

/-! ## The instantiated printer and scalar -/

variable (hN : 0 < N) {M : ℕ} (roleCode : CompiledRole N (LineBlock charge) ≃ Fin M)

/-- **The group codes of the compiled expression** of a plane tree code, with the blocks of trivial
charge. -/
def blockGroupsOfProgram : Program (List WalkStep × List ℕ) (List (GroupCode M)) walkCapsBits (codesBits M) :=
  compiledGroupsOfProgram hN roleCode (blockWordsProgram charge) (blockCodeProgram charge roleCode)
    (collectBlocksProgram charge gBits)

/-- The block group program prints the encoded compiled groups of the collected blocks. -/
theorem blockGroupsOfProgram_run (code : PlaneTreeCode) :
    (blockGroupsOfProgram charge gBits hN roleCode).run code.2 =
      (compiledGroupsOf hN Subtype.val (collectBlocks charge) code).map (encodeGroup roleCode) :=
  compiledGroupsOfProgram_run hN roleCode _ _ _ Subtype.val (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl) code

/-- **The scalar of the compiled expression** of a plane tree code, with the blocks of trivial charge. -/
def blockScalarProgram {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K) :
    Program (List WalkStep × List ℕ) L.K walkCapsBits L.toValueCodecPresentation.bitEncoding :=
  compiledScalarProgram hN (collectBlocksProgram charge gBits) s single κ

/-- The block scalar program computes the compiled scalar of the collected blocks. -/
theorem blockScalarProgram_run {L : ExactFieldPresentation} (s single : L.K) (κ : LineLetter N → L.K)
    (code : PlaneTreeCode) :
    (blockScalarProgram charge gBits hN s single κ).run code.2 =
      compiledScalar hN (collectBlocks charge) s single κ code :=
  compiledScalarProgram_run hN _ s single κ _ (fun _ => rfl) code

end SymPlGH.Evaluation.Ordinary.TypedRecord
