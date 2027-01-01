module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSiteTables
public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoordsKit
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusRotLettersKit
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# No word node of `D⁺` under the site map is a leaf of its own on a colour run (Section 14.10; Lemma 14.37)

No bend of `D⁺` bends a colour letter (`bend_letters_good`, from `Record.plusWith_bendsGood`), and the table of a word
node of `D⁺` under the site map is a transport of the current of a bank (`privSiteMap_table_bank`), whose new letter
is that current (`privSiteMap_table_letter`). So when no letter spelling a letter and no current of a bank is a colour
letter, no bend of `D⁺` and no table of `D⁺` under the site map is a leaf of its own on a colour run
(`not_colourHead_bendD`, `not_colourHead_privSiteMap`); at the kit all these hold (`kit_not_colourHead_privSiteMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

theorem bg_of_mem_wordNodes {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} :
    ∀ (c : CExpr P.R.signature) (off o : ℕ), Cat.BG ws c → ∀ e ∈ wordNodesFrom c off o, Cat.BG ws e.2.2
  | .comp f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact bg_of_mem_wordNodes f _ _ h.1 e he
      · exact bg_of_mem_wordNodes g _ _ h.2 e he
  | .tensor f g, off, o, h, e, he => by
      rcases List.mem_append.mp he with he | he
      · exact bg_of_mem_wordNodes f _ _ h.1 e he
      · exact bg_of_mem_wordNodes g _ _ h.2 e he
  | .table _ _ _, _, _, h, e, he | .identity _, _, _, h, e, he | .cup _, _, _, h, e, he
  | .cap _, _, _, h, e, he => by rw [List.mem_singleton.mp he]; exact h
  | .occ _, _, _, _, e, he => absurd he List.not_mem_nil
  | .read _, _, _, _, e, he => absurd he List.not_mem_nil
  | .select _, _, _, _, e, he => absurd he List.not_mem_nil

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (r : Record)
  (hwl : ∀ x, ∀ a ∈ Cat.wl x, Cat.isColour a = false) (hbank : ∀ M, Cat.bank M → Cat.isColour (M, false) = false)

include hwl hbank in
/-- **No bend of `D⁺` bends a colour letter.** -/
theorem bend_letters_good (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {q : ℕ × Bool} (hq : e.2.2 = .cup q ∨ e.2.2 = .cap q) :
    ∀ A ∈ portWordAt (Cat.plusProgram r.program) q, Cat.isColour A = false := by
  have hB := bg_of_mem_wordNodes _ 0 0 (Record.plusWith_bendsGood Cat (Record.runStarts Cat K r) K r hwl hbank hwt hcov)
    e he
  rcases hq with hq | hq <;> rw [hq] at hB <;> exact hB

include hwl hbank in
/-- **No bend of `D⁺` is a leaf of its own on a colour run.** -/
theorem not_colourHead_bendD (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {q : ℕ × Bool} (hq : e.2.2 = .cup q ∨ e.2.2 = .cap q) :
    ¬ Record.ColourHead Cat K r e := by
  intro hC
  have hlit := hC.1 q hq
  obtain ⟨c0, o0, hg⟩ : ∃ c0 o0, (Cat.plusProgram r.program).getD q.1 .empty = .letter c0 o0 := by
    unfold isLitNode at hlit
    split at hlit
    · rename_i c0 o0 h; exact ⟨c0, o0, h⟩
    · cases hlit
  have hlen : ((Cat.plusProgram r.program).word q.1).length = 1 := word_letter_len _ hg
  have hpl : (portWordAt (Cat.plusProgram r.program) q).length = 1 := by rw [length_portWordAt]; exact hlen
  obtain ⟨A, hA⟩ : ∃ A, (portWordAt (Cat.plusProgram r.program) q)[0]? = some A :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hgood := bend_letters_good Cat K r hwl hbank hwt hcov he hq A (List.mem_of_getElem? hA)
  obtain ⟨off, o, d⟩ := e
  exact Record.not_colourHead_bend hinj htr hl hcov hq he hA hgood hC

/-- **A table that is a literal token of an ordinary node is a transport of the current of a bank.** -/
theorem lit_table_bank (hcl : Cat.BankClosed) (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {k s' j : ℕ}
    (hspk : Record.specNode r k = false) {l : ℕ} {s t : ℕ × Bool}
    (hlit : litAt (Record.pubTm Cat K r k (r.exprs.getD k (.cup 0))) s' j = some (nodeTok (.table l s t : CExpr P.R.signature))) :
    ∃ q b N, q < Cat.n1 r.program ∧ Cat.bank N ∧ t = (Cat.transAddr r.program q b (N, false) false, false) := by
  obtain ⟨segs, hsegs, L, hL, hτ⟩ := litAt_mem hlit
  have hcovk : ∀ p w inv, r.exprs.getD k (.cup 0) = .transport p w inv → p < r.program.length := by
    intro p w inv he
    have hlt : k < r.exprs.length := by
      by_contra hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at he
      cases he
    have hm : r.exprs.getD k (.cup 0) ∈ r.exprs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have := hcov _ hm
    rw [he] at this
    exact this.1
  have hok := litOK_nodeTemplate (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K hcl
    (r.exprLegs K) (Record.exprLegs_inProgram K r hwt) k _
    (by unfold Record.specNode at hspk; exact hspk) hcovk hsegs L hL
  exact hok _ hτ rfl

/-- **The table of a word node of `D⁺` under the site map is a transport of the current of a bank.** -/
theorem privSiteMap_table_bank (hcl : Cat.BankClosed) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (h : Record.privSiteMap Cat Ev K starts r e = some e')
    {l : ℕ} {s t : ℕ × Bool} (ht : e'.2.2 = .table l s t) :
    ∃ q b N, q < Cat.n1 r.program ∧ Cat.bank N ∧ t = (Cat.transAddr r.program q b (N, false) false, false) := by
  obtain ⟨k, s', j, hspk, hlit⟩ := privSiteMap_lit Cat Ev K starts r hsQ h
  rw [ht] at hlit
  exact lit_table_bank Cat K r hcl hwt hcov hspk hlit

include hbank in
/-- **The new letter of a transport of the current of a bank is that current**, no colour letter. -/
theorem transAddr_letter (hcl : Cat.BankClosed) {q : ℕ} (hq : q < Cat.n1 r.program) (b : Bool) {N : ℕ}
    (hN : Cat.bank N) :
    (portWordAt (Cat.plusProgram r.program) (Cat.transAddr r.program q b (N, false) false, false))[0]? =
      some (N, false) ∧ Cat.isColour (N, false) = false := by
  refine ⟨?_, hbank N hN⟩
  simp only [portWordAt, Bool.false_eq_true, ↓reduceIte]
  rw [Cat.word_transAddr r.program q hq b (N, false) (hcl [] N hN).2 false]
  rfl

include hwl hbank in
/-- **No bend and no table of `D⁺` at a word node with the tag of an ordinary node is a leaf of its own on a colour
run.** -/
theorem not_colourHead_pubTag (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hcl : Cat.BankClosed) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0)
    (htag : ∃ y ∈ Record.pubWordTags Cat K r, y.1 = e.1 ∧ Record.specNode r y.2.2.2.1 = false)
    (hJ : (∃ q, e.2.2 = .cup q ∨ e.2.2 = .cap q) ∨ ∃ l s t, e.2.2 = .table l s t) :
    ¬ Record.ColourHead Cat K r e := by
  rcases hJ with ⟨q, hq⟩ | ⟨l, s, t, ht⟩
  · exact not_colourHead_bendD Cat K r hwl hbank hinj htr hl hwt hcov he hq
  · obtain ⟨y, hym, hy1, hsp⟩ := htag
    obtain ⟨k, s', j, hspk, hlit⟩ := pubWordTag_lit Cat K r hsQ hym hsp he hy1.symm
    rw [ht] at hlit
    obtain ⟨q, b, N, hq, hN, rfl⟩ := lit_table_bank Cat K r hcl hwt hcov hspk hlit
    obtain ⟨hA, hc⟩ := transAddr_letter Cat r hbank hcl hq b hN
    obtain ⟨off, o, d⟩ := e
    simp only at ht
    subst ht
    exact Record.not_colourHead_table hinj htr hl hcov he hA hc

include hbank in
/-- **The new letter of the table of a word node of `D⁺` under the site map is the current of a bank**, no colour
letter. -/
theorem privSiteMap_table_letter (hcl : Cat.BankClosed) (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (h : Record.privSiteMap Cat Ev K starts r e = some e')
    {l : ℕ} {s t : ℕ × Bool} (ht : e'.2.2 = .table l s t) :
    ∃ N, (portWordAt (Cat.plusProgram r.program) t)[0]? = some (N, false) ∧ Cat.isColour (N, false) = false := by
  obtain ⟨q, b, N, hq, hN, rfl⟩ := privSiteMap_table_bank Cat Ev K starts r hcl hwt hcov hsQ h ht
  exact ⟨N, transAddr_letter Cat r hbank hcl hq b hN⟩

include hwl hbank in
/-- **No bend and no table of `D⁺` under the site map is a leaf of its own on a colour run.** -/
theorem not_colourHead_privSiteMap (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hcl : Cat.BankClosed) (hwt : r.WellTyped K) (hcov : r.Covered Cat K) (hst : starts = Record.runStarts Cat K r)
    (hsP : ((evalFrom Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : ((Cat.plusFrom r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr P.R.signature} (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (h : Record.privSiteMap Cat Ev K starts r e = some e')
    (hJ : (∃ q, e'.2.2 = .cup q ∨ e'.2.2 = .cap q) ∨ ∃ l s t, e'.2.2 = .table l s t) :
    ¬ Record.ColourHead Cat K r e' := by
  obtain ⟨he', -⟩ := privSiteMap_spec Cat Ev K starts r hst hsP hsQ he h
  rcases hJ with ⟨q, hq⟩ | ⟨l, s, t, ht⟩
  · exact not_colourHead_bendD Cat K r hwl hbank hinj htr hl hwt hcov he' hq
  · obtain ⟨N, hA, hc⟩ := privSiteMap_table_letter Cat Ev K starts r hbank hcl hwt hcov hsQ h ht
    obtain ⟨off, o, d⟩ := e'
    simp only at ht
    subst ht
    exact Record.not_colourHead_table hinj htr hl hcov he' hA hc

end Plus

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (Ev : EvalData (P := plusDataKit X B V)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (r : Record)

/-- **At the kit, no bend of `D⁺` is a leaf of its own on a colour run.** -/
theorem kit_not_colourHead_bend (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K)
    {e : ℕ × ℕ × CExpr (plusDataKit X B V).R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0) {p : ℕ × Bool}
    (hq : e.2.2 = .cup p ∨ e.2.2 = .cap p) :
    ¬ Record.ColourHead (plusCatalogue X B V) K r e :=
  not_colourHead_bendD (plusCatalogue X B V) K r (plusCatalogue_wl_isColour X B V)
    (fun M hM => isColour_bank X B V hM false) (plusCatalogue_lettersApart X B V) (plusCatalogue_transColour X B V)
    (plusCatalogue_wordsListed X B V r.program) hwt hcov he hq

/-- **At the kit, no bend and no table of `D⁺` with the tag of an ordinary node is a leaf of its own on a colour
run.** -/
theorem kit_not_colourHead_pubTag (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K)
    (hsQ : (((plusCatalogue X B V).plusFrom r.program ((plusCatalogue X B V).stdLegS r.program
      (Record.fwdOut (plusCatalogue X B V) K r) (Record.runStarts (plusCatalogue X B V) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e : ℕ × ℕ × CExpr (plusDataKit X B V).R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD (plusCatalogue X B V) K r) 0 0)
    (htag : ∃ y ∈ Record.pubWordTags (plusCatalogue X B V) K r, y.1 = e.1 ∧ Record.specNode r y.2.2.2.1 = false)
    (hJ : (∃ p, e.2.2 = .cup p ∨ e.2.2 = .cap p) ∨ ∃ l s t, e.2.2 = .table l s t) :
    ¬ Record.ColourHead (plusCatalogue X B V) K r e :=
  not_colourHead_pubTag (plusCatalogue X B V) K r (plusCatalogue_wl_isColour X B V)
    (fun M hM => isColour_bank X B V hM false) (plusCatalogue_lettersApart X B V) (plusCatalogue_transColour X B V)
    (plusCatalogue_wordsListed X B V r.program) (plusCatalogue_bankClosed X B V) hwt hcov hsQ he htag hJ

/-- **At the kit, no bend and no table of `D⁺` under the site map is a leaf of its own on a colour run.** -/
theorem kit_not_colourHead_privSiteMap (hwt : r.WellTyped K) (hcov : r.Covered (plusCatalogue X B V) K)
    (hst : starts = Record.runStarts (plusCatalogue X B V) K r)
    (hsP : ((evalFrom (plusCatalogue X B V) Ev K ((plusCatalogue X B V).stdLegS r.program
      (Record.fwdOut (plusCatalogue X B V) K r) starts) r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((plusCatalogue X B V).plusFrom r.program ((plusCatalogue X B V).stdLegS r.program
      (Record.fwdOut (plusCatalogue X B V) K r) (Record.runStarts (plusCatalogue X B V) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {e e' : ℕ × ℕ × CExpr (plusDataKit X B V).R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith (plusCatalogue X B V) Ev K starts r).2 0 0)
    (h : Record.privSiteMap (plusCatalogue X B V) Ev K starts r e = some e')
    (hJ : (∃ p, e'.2.2 = .cup p ∨ e'.2.2 = .cap p) ∨ ∃ l s t, e'.2.2 = .table l s t) :
    ¬ Record.ColourHead (plusCatalogue X B V) K r e' :=
  not_colourHead_privSiteMap (plusCatalogue X B V) Ev K starts r (plusCatalogue_wl_isColour X B V)
    (fun M hM => isColour_bank X B V hM false) (plusCatalogue_lettersApart X B V) (plusCatalogue_transColour X B V)
    (plusCatalogue_wordsListed X B V r.program) (plusCatalogue_bankClosed X B V) hwt hcov hst hsP hsQ he h hJ

end Kit

end SymPlGH.Paper.Section14Record
