module

public import SymPlGH.Even.Direct.Even.EvenReplayTable
public import SymPlGH.Even.Direct.HostChain

/-!
# The source cube of the old words of the replay table of an even datum

Theorem 14.1 (the source cube of every letter, from `s_1` to `s_1`),
Lemma 14.22 (Lemma 14.22: the transparency of a pure closed root tree for the opposite strand). Every old word
based at the source one passes the two strands by the source cube of the crossing `s_1` (`ReplayTable.OldWordCubes`):
the letters of the table have their cubes from their paths (`EvenTableLetters.cube`), chained along the word
(`wordCube_of_chain`).

* `ReplayTable.OldWordCubes`, `EvenTableInputs.replayTable_oldWordCubes`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted

/-- **The source cube of the old words** (Theorem 14.1): every old word based at the source one carries the source cube
of the crossing of the table, `s_1 → s_1`. -/
def ReplayTable.OldWordCubes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) : Prop :=
  ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 W →
    WordCube T.old.dim T.q (T.pass false) (T.pass true) W (crossingEntry T.H) (crossingEntry T.H)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **The old words of the replay table of an even datum carry the source cube** (Theorem 14.1). -/
theorem replayTable_oldWordCubes (FD : I.FieldDecoderSquares) (typing : RouteTyping) :
    (I.replayTable FD typing).OldWordCubes := by
  intro W hW chain
  exact wordCube_of_chain (unitCrossing D E.ι) E.letterPath E.oldLetters
    (fun a ha => E.cube a ((E.mem_oldLetters a.1).mp ha)) W 1 hW chain

end EvenTableInputs

end SymPlGH.Record.Direct
