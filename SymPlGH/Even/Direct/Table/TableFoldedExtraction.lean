module

public import SymPlGH.Even.Direct.FoldedExtractionOfTable
public import SymPlGH.Even.Direct.Table.TableCodeGatesOf
public import SymPlGH.Even.Direct.Table.TableVariantSquares
public import SymPlGH.Even.Direct.TransportFields
public import SymPlGH.Even.Direct.Table.TableStrandLawsClosed

/-!
# The folded extraction of the replay table of even inputs

See Section 14. On the replay table of even inputs whose transport label is the transport of
the table, the folded extraction (`EvenTableInputs.foldedExtractionOf`) takes two inputs. The code squares of the letter
transports for the codes other than the class code follow from the gate squares of the codes at every letter
(`EvenTableLetters.codeGates`, `EvenTableLetters.transportCodeSquares`). The copies of the class code are labelled by
the class variants (`EvenTableInputs.tableVariantCodes`), and the transports are natural for their packed code by the
local squares of the letter transports (`EvenTableLetters.tableVariant_localSquares`,
`TransportLabel.transportNaturalVariants_of_letters`).

* `EvenTableInputs.fold_transportNaturalVariants`: the field `transportNaturalVariants` at the copies of the class
  code.
* `EvenTableInputs.tableFoldedExtraction`, `EvenTableInputs.tableFoldedExtraction_vacLetter`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat) (FD : I.FieldDecoderSquares) (typing : RouteTyping)

include fixed finite in
/-- **The field `transportNaturalVariants`** (for Lemma 14.13): through every word of old letters based at
the source one, the transport label read on the type of the transport is natural for the packed code of the copies of
the class code. -/
theorem fold_transportNaturalVariants (hI : I.transportEntry = E.tableTransport) :
    ∀ X M, (∀ a ∈ X, a.1 ∈ (I.replayTable FD typing).oldLetters) → M ∈ (I.replayTable FD typing).oldLetters →
      PathChain (I.replayTable FD typing).letterPath 1 X →
      IsNaturalState (I.replayTable FD typing).old.dim (I.tableVariantCodes fixed finite FD typing).size
        (I.tableVariantCodes fixed finite FD typing).packedPass (transportWord X M (trW E.letterTr X M))
        (fun y => (I.replayTable FD typing).old.coupon (I.replayTable FD typing).transportLabel []
          (transportWord X M (trW E.letterTr X M)) y []) := by
  intro X M hX hM based
  obtain ⟨-, -, closed, -⟩ := E.strandLaws_closed
  exact TransportLabel.transportNaturalVariants_of_letters (I.replayTable FD typing) E.letterTr E.letterBeta
    (I.replayTable_transportState FD typing hI) (I.tableVariantCodes fixed finite FD typing)
    (E.tableVariant_localSquares fixed finite) closed X M hX hM based

/-- **The folded extraction of the replay table of even inputs** (for Lemma 14.13): when the
transport entry of the inputs is the transport of the table, with the code
squares of the letter transports from the gate squares of the codes and the copies of the class code labelled by the
class variants. -/
def tableFoldedExtraction (hI : I.transportEntry = E.tableTransport) : (I.replayTable FD typing).FoldedExtraction :=
  I.foldedExtractionOf FD typing hI (E.transportCodeSquares (E.codeGates fixed finite))
    (I.tableVariantCodes fixed finite FD typing) rfl (I.fold_transportNaturalVariants fixed finite FD typing hI)

/-- **The vacuum of a current of a bank carries the letter of the current** (Lemma 14.13). -/
theorem tableFoldedExtraction_vacLetter (hI : I.transportEntry = E.tableTransport) (s : Bool)
    (M : TableBank DL DR s) :
    (I.tableFoldedExtraction fixed finite FD typing hI).vacLetter
        (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M :=
  I.foldedExtractionOf_vacLetter FD typing hI _ _ rfl _ s M

end EvenTableInputs

end SymPlGH.Record.Direct
