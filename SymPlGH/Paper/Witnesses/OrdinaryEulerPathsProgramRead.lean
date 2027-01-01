module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerPathsProgramMachines
public import SymPlGH.Paper.Witnesses.PinnedFacePin
public import SymPlGH.Paper.Witnesses.ProperShoreProgram

/-!
# Reading the plain data of a pinned plane input

The bits of a pinned plane input are read into the bits of its plain data: the
multigraph code, the rotation rows, the face dart and the pins. A bitized list
word of wrapped element words is split into the list of its bitized elements; a
bitized dart is read as a natural number and a bit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge

/-- Bit encodings of the machine interface. -/
local notation "Bits" => PlanarHom.Complexity.BitEncoding

/-- A bitized list word of wrapped element words is read as the list of the
bitized elements. -/
theorem fp_readList {α : Type} (A : α → List Alphabet) (hA : Function.Injective A)
    (hL : Function.Injective (encodeList A)) (hw : ∀ a, WrappedBracketWord (A a)) :
    FP (bz (encodeList A) hL) (bz A hA).list id := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness (encodeList A) hL⟩
    (statement_wrapped_list_to_framed_polynomial_time A hA hw)
  have h₂ : FP (bz (encodeList A) hL)
      (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.listBitEncoding (bitizedEncoding A hA)))
          id :=
    tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)
  have h₃ : FP (PlanarHom.Complexity.BitEncoding.ofLocal
      (SymPlGH.listBitEncoding (bitizedEncoding A hA)))
      (bz A hA).list id :=
    (PlanarHom.SourceListRecode.fp_recode (bz A hA)).transportInput id (fun _ => rfl)
  exact h₂.comp h₃

/-- A bitized bit is read as a bit. -/
theorem fp_readBool :
    FP (bz encodeBool selfDelimiting_encodeBool.injective) PlanarHom.Complexity.BitEncoding.bool
        id := by
  have h₀ : Nonempty (Turing.TM2ComputableInPolyTime encodeBool
      PlanarHom.Complexity.BitEncoding.bool.toFinEncoding.encode (id : Bool → Bool)) :=
    tm2_pullback ⟨decodeBitsPolytimeWitness⟩ (fun b : Bool => [b]) (fun _ => rfl) (fun _ => rfl)
  have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness encodeBool selfDelimiting_encodeBool.injective⟩ h₀
  exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

/-- A bitized dart is read as its edge index and its side. -/
theorem fp_readDart : FP (bz dartWord dartWord_injective) PlanarHom.PlanarityRotationCode.dartCode
    id := by
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetDecodeMachine.unbitizeInputWitness dartWord dartWord_injective⟩
    ⟨PublicPairUnpacker.pairPolytimeWitness encodeNat encodeBool encodeNat_injective
      selfDelimiting_encodeBool.injective comma_not_mem_encodeNat'⟩
  have h₄ : FP (bz dartWord dartWord_injective) (PlanarHom.Complexity.BitEncoding.ofLocal
      (SymPlGH.prodBitEncoding (bitizedEncoding encodeNat encodeNat_injective)
        (bitizedEncoding encodeBool selfDelimiting_encodeBool.injective))) id :=
    tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)
  have h₂ : FP (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeNat encodeNat_injective)
      (bitizedEncoding encodeBool selfDelimiting_encodeBool.injective)))
      (bz encodeNat encodeNat_injective) Prod.fst :=
    FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectFirst _ _)
  have h₂' : FP (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding
      (bitizedEncoding encodeNat encodeNat_injective)
      (bitizedEncoding encodeBool selfDelimiting_encodeBool.injective)))
      (bz encodeBool selfDelimiting_encodeBool.injective) Prod.snd :=
    FP.ofLocalProgram (SymPlGH.Complexity.Structured.projectSecond _ _)
  have h₃ : FP (bz encodeNat encodeNat_injective) PlanarHom.Complexity.BitEncoding.nat id := by
    have h := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness encodeNat encodeNat_injective⟩
      ⟨statementToNaturalPolytimeWitness⟩
    exact tm2_pullback h id (fun _ => rfl) (fun _ => rfl)
  exact ((h₄.comp (h₂.comp h₃)).pair (h₄.comp (h₂'.comp fp_readBool))).congr fun _ => rfl

theorem dartsWord_injective : Function.Injective (encodeList dartWord) :=
  (selfDelimiting_encodeList _ selfDelimiting_dartWord).injective

/-- The bitized rows are read as lists of darts. -/
theorem fp_readRows : FP (bz rowsWord rowsWord_injective)
    PlanarHom.PlanarityRotationCode.dartCode.list.list id := by
  have h₁ : FP (bz rowsWord rowsWord_injective)
      (bz (encodeList dartWord) dartsWord_injective).list id :=
    fp_readList (encodeList dartWord) dartsWord_injective rowsWord_injective
      (fun row => wrapped_encodeList _ _ fun d _ => bracketWord_dartWord d)
  have h₂ : FP (bz (encodeList dartWord) dartsWord_injective)
      PlanarHom.PlanarityRotationCode.dartCode.list id :=
    ((fp_readList dartWord dartWord_injective dartsWord_injective wrapped_dartWord).comp
      (PlanarHom.ListMapMachines.fp_map _ _ id fp_readDart)).congr fun l => List.map_id _
  exact (h₁.comp (PlanarHom.ListMapMachines.fp_map _ _ id h₂)).congr fun l => List.map_id _

/-- The rows, the face dart and the pins of a record. -/
theorem fp_recordRest : FP (bz recordWord recordWord_injective)
    (PlanarHom.PlanarityRotationCode.dartCode.list.list.prod
      (PlanarHom.PlanarityRotationCode.dartCode.prod
        (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).list))
    (fun r : PinRecord => (r.2.1, (r.2.2.1, r.2.2.2))) := by
  exact ((fp_recordRowsWord.comp fp_readRows).pair ((fp_recordDartWord.comp fp_readDart).pair
    (fp_recordPinsWord.comp fp_readPins))).congr fun _ => rfl

/-- **The plain data of a pinned plane input is read in polynomial time.** -/
theorem fp_pathsData {q : ℕ} :
    FP (pinnedBits q) pathsDataBits (fun input : PinnedFaceInput q => input.pathsData) := by
  have hrest : FP (pinnedBits q) (PlanarHom.PlanarityRotationCode.dartCode.list.list.prod
      (PlanarHom.PlanarityRotationCode.dartCode.prod
        (PlanarHom.Complexity.BitEncoding.nat.prod PlanarHom.Complexity.BitEncoding.nat).list))
      (fun input : PinnedFaceInput q =>
      (input.record.2.1, (input.record.2.2.1, input.record.2.2.2))) := by
    refine tm2_pullback fp_recordRest PinnedFaceInput.record (fun input => ?_) (fun _ => rfl)
    change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
      SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
    rw [encodePinnedFaceInput_eq_record]
  have hrows := hrest.comp (fp_fst _ _)
  have hface := hrest.comp ((fp_snd _ _).comp (fp_fst _ _))
  have hpins := hrest.comp ((fp_snd _ _).comp (fp_snd _ _))
  exact (((fp_pinnedMixedCode.pair hrows).pair hface).pair hpins).congr fun _ => rfl

end SymPlGH.Paper.Witnesses
