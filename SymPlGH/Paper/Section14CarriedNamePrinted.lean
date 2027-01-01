module

public import SymPlGH.Paper.Section14CarriedName
public import SymPlGH.Paper.Section14RulesPrinted
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordTableLedgerEntriesLifts

/-!
# Lemma 14.46 (the name carried by a run) at the expansion `D⁺`

Lemma 14.46 read at the typed datum of the expansion (`plusTDatum`): the lifted letters of its untyped datum, the
twists of its lifts (`plusTwist`, `plusAct`), its coupon matrices with mirrors, and the readers of its letters. The
twists satisfy the twist laws and twist the typed letters and their readers, so the lemma holds there with no further
hypothesis.

* `lemma_14_46_printed`: **Lemma 14.46** at `D⁺`: the label at the start of a run determines the name of the letter
  at the end of every part of the run, changed only across the edges of the discs led through the letter, by their
  lists; inserting the projection of that name there does not change the labelled diagram, and the projection of any
  other number gives zero; read from the end, the name changes across every edge by the inverse of the list.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)

/-- **Lemma 14.46 (the name carried by a run)** at the expansion `D⁺`. For a letter `a` at the right offset `ρ` and
a run `r` of it through the edges of discs, the label `i` at the start (the projection of the number `i` inserted
there) is the name of the letter there, and it determines the name `runName … r i` of the letter at the end of the
run, which changes only where the edge of a disc is led through the letter, and there by the list `𝐠_Δ` of the disc.
Inserting the projection onto the numbered part of the number so obtained at that further place does not change the
labelled diagram, and the projection of any other number `j` gives zero. Read from the end of the run, the label
`i` at the start survives the projection of `j` at the end only if the lists carry `i` to `j`: going back, the name
changes at every edge by the inverse of the list. -/
theorem lemma_14_46_printed (ρ : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (plusRD X R ex).letters)
    {u w : List (Fin (plusRD X R ex).letters)}
    (r : LetterRun (routeSignatureM (plusCore X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (𝐫𝐝) (plusTDatum X R ex).Perms u w)
    (i j : Fin ((plusRD X R ex).readerCount a)) :
    (readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a w j *
        runVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a r *
        readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a u i =
      if j = runName (𝐓𝐋𝐔) (𝐡𝐫) ρ a r i then
        runVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a r *
          readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a u i
      else 0) ∧
    (readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a w j *
        runVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a r *
        readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a u i =
      if runName (𝐓𝐋𝐔) (𝐡𝐫) ρ a r i = j then
        readVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a w j *
          runVal (plusTD_laws X R ex) (𝐓𝐋𝐔) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ a r
      else 0) :=
  ⟨carriedName (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex)
      (plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)) ρ a r i j,
    carriedName_backward (plusTwist_lawsAct X R ex) (plus_twistsLettersU X R ex)
      (plusTD_twistsReaders X R ex (routePerm X) (𝐫𝐝) (𝐡𝐫)) ρ a r i j⟩

end SymPlGH.Paper.Section14Record
