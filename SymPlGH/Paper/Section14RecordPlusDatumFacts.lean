module

public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue
public import SymPlGH.Paper.Section14RecordPlusRunsFlowStarts
public import SymPlGH.Even.Direct.Route.RouteDatumFacts
public import SymPlGH.Even.Direct.Compile.CompileProgramRoute

/-!
# Two facts of the catalogue of the expansion at the kit (Lemma 14.40, (R1))

* `plusCatalogue_lettersApart`: the expansion tells the listed letters apart. A listed letter is a name of the route
  in an orientation, and its letter of the datum is the place of its name among the names, doubled, plus its
  orientation.
* `plusCatalogue_transColour`: the transports keep the colour letters. A current of a bank is an old letter, its
  transports through any word stay currents of the banks, and the colour letters are the strands, which are no old
  letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

theorem nameLetterNat_inj {names : List ℕ} {a b : Letter} (ha : a.1 ∈ names) (hb : b.1 ∈ names)
    (h : nameLetterNat names a = nameLetterNat names b) : a = b := by
  have hia : names.idxOf a.1 < names.length := List.idxOf_lt_length_iff.mpr ha
  have hib : names.idxOf b.1 < names.length := List.idxOf_lt_length_iff.mpr hb
  simp only [nameLetterNat, hia, hib, ite_true] at h
  have h12 : names.idxOf a.1 = names.idxOf b.1 ∧ a.2 = b.2 := by
    cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp only [ha2, hb2, Bool.false_eq_true, ite_false, ite_true] at h <;>
      first | exact ⟨by omega, rfl⟩ | omega
  obtain ⟨h1, h2⟩ := h12
  have h1' : a.1 = b.1 := by
    rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]
    simp only [h1]
  exact Prod.ext h1' h2

/-- **The expansion at the kit tells the listed letters apart.** -/
theorem plusCatalogue_lettersApart : (plusCatalogue X B V).LettersApart := by
  intro a ha b hb h
  have hva : ((plusDataKit X B V).X.letterOf a).val = nameLetterNat (routeKeyData X (routeTyping X)).names a :=
    EvenDatumCore.lo_val (plusCore X (routeTyping X) (kitExtra X B V)) a
  have hvb : ((plusDataKit X B V).X.letterOf b).val = nameLetterNat (routeKeyData X (routeTyping X)).names b :=
    EvenDatumCore.lo_val (plusCore X (routeTyping X) (kitExtra X B V)) b
  have hval := congrArg Fin.val h
  rw [hva, hvb] at hval
  exact nameLetterNat_inj (mem_nameLetters.mp ha) (mem_nameLetters.mp hb) hval

theorem routeTrW_bank (Y : Word) {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) :
    trW (routeTr (routeKeyData X (routeTyping X))) Y M ∈ (routeLetters X).bankLetterList := by
  induction Y with
  | nil => exact hM
  | cons y Y ih => exact routeCur_closed X (routeTyping X) _ ih y

theorem isColour_bank {M : ℕ} (hM : M ∈ (routeLetters X).bankLetterList) (o : Bool) :
    (plusCatalogue X B V).isColour (M, o) = false := by
  have hold := routeBankLetter_old X (routeTyping X) hM
  obtain ⟨hL, hR, -⟩ := (routeTable X (routeTyping X)).physicalLetters
  have hne : ∀ s, M ≠ (routeTable X (routeTyping X)).L.strand s := by
    intro s hs
    cases s
    · exact hL (by simpa [PhysicalLabels.strand, hs] using hold)
    · exact hR (by simpa [PhysicalLabels.strand, hs] using hold)
  simp only [PlusCatalogue.isColour, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨hne false, hne true⟩

/-- **The transports of the catalogue at the kit keep the colour letters**: neither a current of a bank nor its
transports are colour letters. -/
theorem plusCatalogue_transColour : (plusCatalogue X B V).TransColour := by
  intro Y M hM
  have hM' : M ∈ (routeLetters X).bankLetterList := hM
  rw [isColour_bank X B V hM' false]
  exact isColour_bank X B V (routeTrW_bank X Y hM') false

end SymPlGH.Paper.Section14Record
