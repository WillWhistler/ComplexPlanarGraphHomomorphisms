module

public import SymPlGH.Even.Direct.Core.CoreFuseData
public import SymPlGH.Even.Direct.Route.RouteTypingAt
public import SymPlGH.Even.Direct.Table.TableBankLetters

/-!
# The tables of the fusion at the replay table of even inputs

Lemma 14.37. The fusion reads
the folded extraction of the table through finite tables (`CoreProg.FuseTables`). At the replay table of even inputs
they are (`EvenTableInputs.fuseTables`): the vacua of the two shores, the letter of the current of each vacuum, the bank
letters of both shores as the currents with their vacua, the one-letter transports of the bank letters through the old
letters in both orientations, their product letters and adjoint products, the transport label of the table, and the
current cup and the decoder of each vacuum. None of them depends on the field decoder squares or on the typing of the
route.

These are the tables of the folded extraction of the table (`EvenTableInputs.fuseTables_correct`): the letter of the
current of a vacuum is a bank letter, and the bank letters (`EvenTableLetters.bankLetterList`) are closed under the
letter transports (`EvenTableLetters.letterTr_mem_bankLetterList`, from the strand laws of the letter transports).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The old letters in both orientations, each with every bank letter: the keys of the one-letter transports. -/
def transportKeys : List (Letter × ℕ) :=
  (E.oldLetters.flatMap fun x => [(x, false), (x, true)]).flatMap fun y => E.bankLetterList.map fun M => (y, M)

/-- Old letters and bank letters give transport keys. -/
theorem mem_transportKeys {y : Letter} (hy : y.1 ∈ E.oldLetters) {M : ℕ} (hM : M ∈ E.bankLetterList) :
    (y, M) ∈ E.transportKeys := by
  obtain ⟨x, o⟩ := y
  refine List.mem_flatMap.mpr ⟨(x, o), List.mem_flatMap.mpr ⟨x, hy, ?_⟩, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
  cases o <;> simp

/-- The pairs of bank letters: the keys of the products of two currents. -/
def productKeys : List (ℕ × ℕ) :=
  E.bankLetterList.flatMap fun A => E.bankLetterList.map fun B => (A, B)

/-- Pairs of bank letters give product keys. -/
theorem mem_productKeys {A B : ℕ} (hA : A ∈ E.bankLetterList) (hB : B ∈ E.bankLetterList) :
    (A, B) ∈ E.productKeys :=
  List.mem_flatMap.mpr ⟨A, hA, List.mem_map.mpr ⟨B, hB, rfl⟩⟩

end EvenTableLetters

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The tables of the fusion at the table** (Lemma 14.37): the vacua of the two shores, the letter
of the current of each vacuum, the bank letters as the currents with their vacua, the one-letter transports of the bank
letters through the old letters, their product letters and adjoint products, the transport label, and the current cup
and the decoder of each vacuum. -/
def fuseTables : CoreProg.FuseTables where
  vacT := TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) true
  vacF := TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) false
  vacLetter := (TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) true ++
    TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) false).map fun ω => (ω, I.foldVacLetter ω)
  vacuumOf := E.bankLetterList.map fun M => (M, I.foldVacuumOf M)
  currents := E.bankLetterList
  oldLetters := E.oldLetters
  transport1 := E.transportKeys.map fun k => (k, E.letterTr k.1 k.2)
  productLetter := E.productKeys.map fun k => (k, I.foldProductLetter k.1 k.2)
  productAdjoint := E.productKeys.map fun k => (k, I.foldProductAdjoint k.1 k.2)
  transportLabel := tableTransportLabel
  currentCup := (TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) true ++
    TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) false).map fun ω => (ω, I.foldCurrentCup ω)
  vacDecoder := (TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) true ++
    TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) false).map fun ω => (ω, I.foldVacDecoder ω)

variable {fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n}
  {finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite}
  (FD : I.FieldDecoderSquares) (typing : RouteTyping)

/-- **The tables of the fusion are those of the folded extraction of the table** (Lemma 14.37). -/
theorem fuseTables_correct (hI : I.transportEntry = E.tableTransport) :
    I.fuseTables.Correct (I.replayTable FD typing) (I.tableFoldedExtraction fixed finite FD typing hI) where
  vacT := rfl
  vacF := rfl
  vacLetter s ω hω := by
    refine List.lookup_graph I.foldVacLetter ?_
    cases s
    · exact List.mem_append_right _ hω
    · exact List.mem_append_left _ hω
  currentsVac s ω hω := by
    obtain ⟨M, rfl⟩ := I.exists_vacuum_of_mem_vacua FD typing hω
    show I.foldVacLetter _ ∈ E.bankLetterList
    rw [I.foldVacLetter_vacuum]
    exact E.mem_bankLetterList.mpr ⟨s, M, rfl⟩
  vacuumOf M hM := List.lookup_graph I.foldVacuumOf hM
  oldLetters := rfl
  transport1 y hy M hM := List.lookup_graph (fun k : Letter × ℕ => E.letterTr k.1 k.2) (E.mem_transportKeys hy hM)
  transportClosed y _ M hM := E.letterTr_mem_bankLetterList y hM
  transportNil _ _ := rfl
  productLetter A hA B hB :=
    List.lookup_graph (fun k : ℕ × ℕ => I.foldProductLetter k.1 k.2) (E.mem_productKeys hA hB)
  productAdjoint A hA B hB :=
    List.lookup_graph (fun k : ℕ × ℕ => I.foldProductAdjoint k.1 k.2) (E.mem_productKeys hA hB)
  transportLabel := rfl
  currentCup s ω hω := by
    refine List.lookup_graph I.foldCurrentCup ?_
    cases s
    · exact List.mem_append_right _ hω
    · exact List.mem_append_left _ hω
  vacDecoder s ω hω := by
    refine List.lookup_graph I.foldVacDecoder ?_
    cases s
    · exact List.mem_append_right _ hω
    · exact List.mem_append_left _ hω

end EvenTableInputs

end SymPlGH.Record.Direct
