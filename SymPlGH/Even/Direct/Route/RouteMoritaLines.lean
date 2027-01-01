module

public import SymPlGH.Even.Direct.Route.RouteOpenInputs

/-!
# The Morita lines of the typed datum of the route

See Section 14.

The typed datum of the route read in the field of its letters (`routeTDatum`) has Morita lines whose lines are the
orientations of the typed names read as lines, total at both ends on these (`routeTD_exists_moritaLines`). One such
choice is fixed (`routeML`), with its blocks of positive size (`routeML_size_pos`), its line letters
(`routeML_isLine`), its totality on the right and on the left (`routeML_col`, `routeML_row`), the line test of the
typed letters of the old letters at every lift (`routeML_lineOld`), the lines with multiplicities of its selected words
(`routeMLs`) and their word lines (`routeWL`), which on words of line letters are the lines with multiplicities at
their only index, with the same norms (`routeWL_line`, `routeWL_norm`). The entry and the support witness of the
record of the route are read at these lines.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The Morita lines of the typed datum of the route** (Lemmas 13.23 and 14.37): Morita lines of the
typed datum in the field of its letters whose lines are the orientations of the typed names read as lines, total at
both ends on these. -/
def routeML : MoritaLines (routeTDatum X) (routeTD_laws X (routeTyping X)) :=
  Classical.choose (routeTD_exists_moritaLines X (routeTyping X))

/-- **The blocks of the Morita lines of the route have positive sizes.** -/
theorem routeML_size_pos : ∀ b, 0 < (routeML X).size b :=
  (routeML X).size_pos

/-- **The lines of the Morita lines of the route are the orientations of the typed names read as lines.** -/
theorem routeML_isLine :
    (routeML X).isLine = EvenDatumCore.nameIsLine (typedNameCarriers
      (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X)
      (routeLabelledName X (routeTyping X))) :=
  (Classical.choose_spec (routeTD_exists_moritaLines X (routeTyping X))).1

/-- **The lines of the route are total on the right**: the selected piece at every slot of a line letter meets every
block on the right. -/
theorem routeML_col : ∀ x, (routeML X).isLine x → ∀ i c, ∃ b, 0 < (routeML X).mult x i b c :=
  (Classical.choose_spec (routeTD_exists_moritaLines X (routeTyping X))).2.1

/-- **The lines of the route are total on the left**: the selected piece at every slot of a line letter meets every
block on the left. -/
theorem routeML_row : ∀ x, (routeML X).isLine x → ∀ i b, ∃ c, 0 < (routeML X).mult x i b c :=
  (Classical.choose_spec (routeTD_exists_moritaLines X (routeTyping X))).2.2

/-- **The typed letters of the old letters pass the line test at every lift** (Lemma 13.23): the
line hypothesis of the data of the island cores of the route at its Morita lines. -/
theorem routeML_lineOld (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (2 * (routeKeyData X (routeTyping X)).names.length))
    (ha : coreGood (routeTable X (routeTyping X)) a) :
    lineTest (routeML X) ((routeLifted (routeTD X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (tablePerm D DL DR C X.fixed X.finite)).lo l a) = true :=
  routeTD_lineTest_old (routeML X) (routeML_isLine X) _ l a ha

/-- **The lines with multiplicities of the selected words of the route** (Lemmas 13.23 and 14.37): the
relative tensor products of the lines of the letters. -/
abbrev routeMLs : MultLines (routeML X) (routeML_size_pos X) :=
  (routeML X).multLines (routeML_size_pos X)

/-- **The word lines of the selected words of the route**: those of the partial bijections of the lines with
multiplicities. -/
abbrev routeWL : WordLines (routeML X) :=
  (routeMLs X).toWordLines

end Route

end SymPlGH.Record.Direct
