module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingStartsKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMarks
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoMembers

/-!
# The words read by the public table are read alike in the two readings (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

A label `(v, 0)` of a variable `v` of a reader or a selection of `D⁺`, read as the label of the private copy of `v`
(`Record.privVarOf` of the sources of the sites of the comparison), has in the evaluation expression the start datum
of `v` in `D⁺` (`varStart_privVarOf_varLetters`, at the kit `kit_varStart_privVarOf_varLetters`) and, at the
converted tuple, its start in the public reading (`privReading_start_eq`). So a word whose letters carry such labels,
with decorations of equal values, is read alike (`kit_refWordAgrees`). The letters of the spellings and of the leaves
of their own carry the labels of the starts found for them (`label_word_plusP0R_flat`, `label_word_plusP0R_extra`),
which are such labels (`varLabel_plusLab`, `varLabel_wordExtraLab`). The member of a word node of the evaluation
expression is the public member at its image under the site map (`privMembers_getD_site`), so are its values
(`memberVal_privMembers_site`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

/-! ## The start data of the private copies -/

section Start

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (fc : Fin P.R.signature.coupons → Bool) (c₁ : Fin d)

/-- The leg pieces of `D⁺`. -/
local notation "𝐥𝐠" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- **The private copy of a variable of a reader or a selection of `D⁺` has its start datum**: the label of the
private copy has in the evaluation expression the letter and the lift of the public variable in `D⁺`, when the island
sites keep the start data of the readers at every detached tree. -/
theorem varStart_privVarOf_varLetters (more : WordProgram) (L : ℕ → Prop) (hwt : r.WellTyped K)
    (hcov : r.Covered Cat K)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (hfc : ∀ (m : Letter) (k : Fin P.R.signature.coupons), m.2 = false → Cat.inclusion (Cat.side m) m = some k →
      fc k = true)
    (hfcE : ∀ s k, (Cat.eqOne s = some k ∨ Cat.eqDup s = some k ∨ Cat.eqTwo s = some k) → fc k = true)
    (hfcR : ∀ s k kk, Cat.readout s k = some kk → fc kk = false)
    (hwire : ∀ s k, Cat.wl (Cat.readoutWire s k) ≠ [Cat.colourLetter s false, Cat.colourLetter s false])
    (hlen : ∀ (env : ℕ → Option (CExpr P.R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
      (incl rest r₁ tcl core : CExpr P.R.signature), r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some (.comp incl rest) →
      evalIsland Cat Ev K 𝐥𝐠 r i t w =
        some (.tensor (.identity (Cat.emptyAddr r.program, false)) (.comp r₁ (.comp tcl core))) →
      ReadsAlignedLen fc (wrapUnits rest) (decoderUnits core))
    (hdet : ∀ i t w env c c'', r.exprs.getD i (.cup 0) = .detached t w →
      Cat.nodePlus r.program 𝐥𝐠 K (r.exprLegs K) env i (.detached t w) = some c →
      evalIsland Cat Ev K 𝐥𝐠 r i t w = some c'' →
      (CExpr.expandVars P.X (Cat.plusProgram r.program) c).isSome →
      PairLifts T P.X (Cat.plusProgram r.program) (Cat.plusProgram r.program ++ more) c c'' (islandSitesB fc c₁ c c''))
    (hc : ((Cat.plusFrom r.program 𝐥𝐠 K (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom Cat Ev K 𝐥𝐠 r (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars P.X (Cat.plusProgram r.program) (Record.plusD Cat K r)).isSome)
    {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.plusD Cat K r) 0 0) (a₀ : Fin P.R.letters) (k : ℕ) :
    varStart T (outPC T P.X (Cat.plusProgram r.program ++ more)) a₀
        (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2
        (Record.privVarOf (siteFrom P.X (Cat.plusProgram r.program) L (islandSitesB fc c₁) (Record.plusD Cat K r)
          (Record.evalWith Cat Ev K (Record.runStarts Cat K r) r).2).1 v, k) =
      varStart T (outPC T P.X (Cat.plusProgram r.program)) a₀ (Record.plusD Cat K r) (v, k) := by
  have hP := pairLifts_siteFrom Cat Ev K T r 𝐥𝐠 (islandSitesB fc c₁) more L
    (fun i j o a => PlusCatalogue.pb_stdLegS _ _ i j o a) hwt hcov
    (fun i o a ha => ⟨legOne_stdLegS Cat r.program _ _ i 0 o a, outLettersC_stdLegS Cat r.program _ _ i 0 o a ha⟩)
    (fun i t s g _ => flatW_mem_letters Cat (legWord r.program g)) hdet
    (plusFrom_root_of_isSome Cat K r _ hc) (evalFrom_root_of_isSome Cat Ev K r _ hc') hE
  have hkept := some_mem_siteFrom_of_varLetters Cat Ev K r fc c₁ P.X (Cat.plusProgram r.program) L hK hfc hfcE hfcR
    hwire hlen hc hc' hE hx
  have hsrc := privVarOf_spec hkept
  obtain ⟨-, a, ha⟩ := varKinds_of_mem_varLetters _ 0 0 x v hx
  rw [Nat.sub_zero] at ha
  exact varStart_of_pairLifts T P.X _ _ hP a₀ hsrc ha k

end Start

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

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ} (c₁ : Fin d)
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hσ in
/-- **The private copy of a variable of a reader or a selection of `D⁺` has its start datum at the kit.** -/
theorem kit_varStart_privVarOf_varLetters (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome)
    {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.plusD (𝐂) K r) 0 0) (a₀ : Fin 𝐐.R.letters) (k : ℕ) :
    varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program ++ more)) a₀
        (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2
        (Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
          (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v, k) =
      varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) a₀ (Record.plusD (𝐂) K r) (v, k) := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  refine varStart_privVarOf_varLetters (𝐂) 𝐄 K r TL (kitForced X 𝐁 𝐕) c₁ more Lt hwt hcov hK
    (fun m k hm h => kitForced_inclusion_letter X 𝐁 𝐕 m k hm h)
    (fun s k h => by
      rcases h with h | h | h
      · exact kitForced_eqOne X 𝐁 𝐕 s h
      · exact kitForced_eqDup X 𝐁 𝐕 s h
      · exact kitForced_eqTwo X 𝐁 𝐕 s h)
    (fun s k kk h => kit_readout_not_forced X 𝐁 𝐕 s k kk h)
    (fun s k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k)
    (fun env i t w incl rest r₁ tcl core hi hnode heval =>
      kit_readsAligned_detached X K r hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) env i t w incl rest
        r₁ tcl core hi (hmemi i t w hi) hnode heval)
    ?_ hc hc' hE hx a₀ k
  intro i t w env c c'' hi h1 h2 hEc
  obtain ⟨⟨Ec, pc⟩, hEc'⟩ := Option.isSome_iff_exists.mp hEc
  exact kit_island_pairLifts X TL c₁ hσ K hK r hb more hmore env hi (hmemi i t w hi) h1 h2
    (letTyped_of_expandVars 𝐐.X ((𝐂).plusProgram r.program) c hEc')

include hσ in
/-- **Every variable of a reader or a selection of `D⁺` has a private copy at the kit.** -/
theorem kit_some_mem_siteFrom_of_varLetters (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (Lt : ℕ → Prop) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome)
    {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.plusD (𝐂) K r) 0 0) :
    some v ∈ (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
      (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝐂).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact some_mem_siteFrom_of_varLetters (𝐂) 𝐄 K r (kitForced X 𝐁 𝐕) c₁ 𝐐.X ((𝐂).plusProgram r.program) Lt hK
    (fun m k hm h => kitForced_inclusion_letter X 𝐁 𝐕 m k hm h)
    (fun s k h => by
      rcases h with h | h | h
      · exact kitForced_eqOne X 𝐁 𝐕 s h
      · exact kitForced_eqDup X 𝐁 𝐕 s h
      · exact kitForced_eqTwo X 𝐁 𝐕 s h)
    (fun s k kk h => kit_readout_not_forced X 𝐁 𝐕 s k kk h)
    (fun s k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k)
    (fun env i t w incl rest r₁ tcl core hi hnode heval =>
      kit_readsAligned_detached X K r hb (Record.runStarts (𝐂) K r) (startsAux_runStarts (𝐂) K r) env i t w incl rest
        r₁ tcl core hi (hmemi i t w hi) hnode heval)
    hc hc' hE hx

include hσ in
/-- **The label of a variable of a reader or a selection of `D⁺` is read alike at the kit**: its image under
`Record.privVarOf` has in the evaluation expression the start datum of the variable in `D⁺`, and at the converted tuple
the start of the variable in the public reading of the marks. -/
theorem kit_varLabel_agrees (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (hb : Backward r.program) (more : WordProgram)
    (hmore : Record.evalProgram (𝐂) 𝐄 K r = (𝐂).plusProgram r.program ++ more) (Lt : ℕ → Prop)
    (hwt : r.WellTyped K) (hcov : r.Covered (𝐂) K)
    (hc : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝐂) 𝐄 K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars 𝐐.X ((𝐂).plusProgram r.program) (Record.plusD (𝐂) K r)).isSome)
    (a₀ : Fin 𝐐.R.letters) (lo : Letter → Fin 𝐐.R.letters) (slot0 : (a : Fin 𝐐.R.letters) → Fin (𝐐.R.readerCount a))
    {e : ℕ} (dflt : Fin e) (y w : List (Fin e)) (N N₀ : ℕ) (vals vals₀ : ℕ → 𝐐.R.Perms)
    (hN : (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
      (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1.length ≤ N)
    (hy : nVars (Record.plusD (𝐂) K r) ≤ y.length) (hN₀ : nVars (Record.plusD (𝐂) K r) ≤ N₀)
    {x : ℕ × ℕ} {v : ℕ} (hx : (x, v) ∈ varLetters (Record.plusD (𝐂) K r) 0 0) :
    varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program ++ more)) a₀
        (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2
        (Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
          (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v, 0) =
      varStart TL (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) a₀ (Record.plusD (𝐂) K r) (v, 0) ∧
    ∀ a, ((marksReading lo slot0 (varMarks N) (fillTuple dflt (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt
        (islandSitesB (kitForced X 𝐁 𝐕) c₁) (Record.plusD (𝐂) K r)
        (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 y w) vals).start
        (Record.privVarOf (siteFrom 𝐐.X ((𝐂).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
          (Record.plusD (𝐂) K r) (Record.evalWith (𝐂) 𝐄 K (Record.runStarts (𝐂) K r) r).2).1 v, 0) a).val =
      ((marksReading lo slot0 (varMarks N₀) y vals₀).start (v, 0) a).val := by
  have hv := (varLetters_bounds (Record.plusD (𝐂) K r) 0 0 x v hx).2.2.2
  refine ⟨kit_varStart_privVarOf_varLetters X TL c₁ hσ K hK r hb more hmore Lt hwt hcov hc hc' hE hx a₀ 0,
    fun a => ?_⟩
  rw [privReading_start_eq lo slot0 dflt _ y w N N₀ hN vals vals₀
    (kit_some_mem_siteFrom_of_varLetters X TL c₁ hσ K hK r hb Lt hcov hc hc' hE hx) (by omega) (by omega) a]

end Kit

/-! ## Words whose letters carry labels of variables -/

section Labels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {H G : Type}

/-- **A word read at labels of variables read alike is read alike**: every letter of the word carries a label `(v, 0)`
of a variable `v` with `S v`, at which the two readings agree, and decorations of equal values. -/
theorem refWordAgrees_of_varLabels {P₀ : DecoProgram} {varOf : ℕ → ℕ} {st st' : ℕ × ℕ → H × Fin R₀.letters}
    {D₀ D₀' : DecoReading R₀} {pv pv' : ℕ → G} (S : ℕ → Prop)
    (hS : ∀ v, S v → st' (varOf v, 0) = st (v, 0) ∧ ∀ a, (D₀'.start (varOf v, 0) a).val = (D₀.start (v, 0) a).val)
    {j : ℕ} (hlab : ∀ t ∈ P₀.word j, t.2.1.2 = 0 ∧ S t.2.1.1) (hdec : ∀ t ∈ P₀.word j, ∀ h ∈ t.2.2, pv' h = pv h) :
    RefWordAgrees P₀ varOf st st' D₀ D₀' pv pv' j := by
  intro t ht
  obtain ⟨h0, hSv⟩ := hlab t ht
  have e : t.2.1 = (t.2.1.1, 0) := by rw [← h0]
  refine ⟨?_, hdec t ht⟩
  rw [h0, e]
  exact hS _ hSv

end Labels

section Spell

variable (wl : ℕ → Word)

theorem label_of_letter_mem_spellD (Lb : ℕ → ℕ × ℕ) (b : ℕ) :
    ∀ (w : Word) (p : Letter × (ℕ × ℕ)), DecoNode.letter p ∈ spellD Lb b w → ∃ k, p.2 = Lb k
  | [], p, h => by simp [spellD] at h
  | x :: w, p, h => by
      simp only [spellD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact label_of_letter_mem_spellD Lb b w p h
      · cases h; exact ⟨_, rfl⟩
      · cases h
      · cases h

theorem label_of_letter_mem_blockD (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (b i : ℕ) (n : WordNode ℕ ℕ)
    (p : Letter × (ℕ × ℕ)) (h : DecoNode.letter p ∈ blockD wl lab A b i n) : ∃ k, p.2 = lab i k := by
  cases n with
  | empty => simp [blockD] at h
  | letter c o =>
      obtain ⟨k, hk⟩ := label_of_letter_mem_spellD _ b _ p h
      exact ⟨_, hk⟩
  | cat l r => simp [blockD] at h
  | dual j => simp [blockD] at h

theorem label_of_letter_mem_blocksFrom (lab : ℕ → ℕ → ℕ × ℕ) (A : List ℕ) (p : Letter × (ℕ × ℕ)) :
    ∀ (b i : ℕ) (ws : WordProgram), DecoNode.letter p ∈ blocksFrom wl lab A b i ws → ∃ i' k, p.2 = lab i' k
  | _, _, [], h => by simp [blocksFrom] at h
  | b, i, n :: rest, h => by
      simp only [blocksFrom, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨k, hk⟩ := label_of_letter_mem_blockD wl lab A b i n p h
        exact ⟨i, k, hk⟩
      · exact label_of_letter_mem_blocksFrom lab A p _ _ rest h

/-- **The letter nodes of the decorated program of the strings carry the labels `lab`.** -/
theorem label_of_letter_mem_decoFlat (lab : ℕ → ℕ → ℕ × ℕ) (ws : WordProgram) (p : Letter × (ℕ × ℕ))
    (h : DecoNode.letter p ∈ decoFlat wl lab ws) : ∃ i k, p.2 = lab i k := by
  simp only [decoFlat, List.mem_cons] at h
  rcases h with h | h
  · cases h
  · exact label_of_letter_mem_blocksFrom wl lab _ p _ _ ws h

end Spell

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (wl : ℕ → Word) (K : RecordKit) (r : Record)

/-- **The letters of the words of the strings in the decorated program of the walk carry the labels of the starts of
their letters** (`Record.plusLab`). -/
theorem label_word_plusP0R_flat {j : ℕ}
    (hj : j < (decoFlat wl (Record.plusLab Cat wl K r) r.program).length) {t : DecoLetter}
    (ht : t ∈ (Record.plusP0R Cat wl K r).word j) : ∃ i k, t.2.1 = Record.plusLab Cat wl K r i k := by
  unfold Record.plusP0R Record.plusDecoProgram plusDeco at ht
  rw [List.append_assoc, DecoProgram.word_append _ _ hj] at ht
  obtain ⟨p, hp, -, hl⟩ := exists_letterNode_of_mem_word _ j t ht
  rw [hl]
  exact label_of_letter_mem_decoFlat wl _ _ p hp

/-- **The letter of the leaf of its own of a word node carries the label of its start** (`Record.wordExtraLab`). -/
theorem label_word_plusP0R_extra {e : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {t : DecoLetter}
    (ht : t ∈ (Record.plusP0R Cat wl K r).word ((Record.plusDecoProgram Cat wl K r).length + e.1)) :
    t.2.1 = Record.wordExtraLab Cat K r e := by
  obtain ⟨hl, hg⟩ := getElem_wordNodesFrom _ he
  have h : (Record.plusP0R Cat wl K r)[(Record.plusDecoProgram Cat wl K r).length + e.1]? =
      some (.letter (wordExtraLetter (Cat.plusProgram r.program) e.2.2, Record.wordExtraLab Cat K r e)) := by
    unfold Record.plusP0R
    rw [List.getElem?_append_right (by omega),
      show (Record.plusDecoProgram Cat wl K r).length + e.1 - (Record.plusDecoProgram Cat wl K r).length = e.1 by omega]
    unfold wordExtras
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, hg]
    rfl
  rw [word_letter_at _ _ _ h, List.mem_singleton] at ht
  rw [ht]

theorem isVarLetter_of_normStart {w : (ℕ × ℕ) × List StartStep} {x₀ : ℕ × ℕ} {steps : List StartStep}
    (h : Record.normStart Cat K r w = some (x₀, steps)) : Record.isVarLetter Cat K r x₀ = true := by
  unfold Record.normStart at h
  split at h
  · rename_i hv
    cases h
    exact hv
  · obtain ⟨b, hb, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    obtain ⟨h1, -⟩ := Record.bankWalk_sound (show Record.bankWalk Cat K r w.1.1 w.1.2 = some (b.1, b.2) from hb)
    unfold Record.isVarLetter
    exact List.any_eq_true.mpr ⟨_, h1, by simp⟩

/-- **The label of a letter of a spelling whose start is found is the label of a variable of `D⁺`.** -/
theorem varLabel_plusLab (i k : ℕ) (h : (Record.startSeed Cat K r (Record.spellNode wl r i k)).isSome) :
    (Record.plusLab Cat wl K r i k).2 = 0 ∧
      ∃ x, (x, (Record.plusLab Cat wl K r i k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨x₀, hx⟩ := Option.isSome_iff_exists.mp h
  unfold Record.startSeed at hx
  obtain ⟨⟨x₁, steps⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨w, -, hn⟩ := Option.bind_eq_some_iff.mp hw
  refine ⟨x₁, ?_⟩
  have hl : (Record.plusLab Cat wl K r i k).1 = Record.startLabel Cat K r x₁ := by
    unfold Record.plusLab Record.startSeed
    rw [hw]
    rfl
  rw [hl]
  exact Record.isVarLetter_spec (isVarLetter_of_normStart Cat K r hn)

/-- **The label of the leaf of its own of a word node whose start is found is the label of a variable of `D⁺`.** -/
theorem varLabel_wordExtraLab (e : ℕ × ℕ × CExpr P.R.signature) (h : (Record.extraSeed Cat K r e).isSome) :
    (Record.wordExtraLab Cat K r e).2 = 0 ∧
      ∃ x, (x, (Record.wordExtraLab Cat K r e).1) ∈ varLetters (Record.plusD Cat K r) 0 0 := by
  refine ⟨rfl, ?_⟩
  obtain ⟨x₀, hx⟩ := Option.isSome_iff_exists.mp h
  unfold Record.extraSeed at hx
  obtain ⟨⟨x₁, steps⟩, hw, rfl⟩ := Option.map_eq_some_iff.mp hx
  refine ⟨x₁, ?_⟩
  have hl : (Record.wordExtraLab Cat K r e).1 = Record.startLabel Cat K r x₁ := by
    unfold Record.wordExtraLab Record.extraSeed
    rw [hw]
    rfl
  rw [hl]
  exact (Record.extraWalk_sound hw).1

end Plus

/-! ## The members at the site map -/

section Members

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) {V W : Type} (dV : V)

/-- **The member value of a word node of the evaluation expression with a word node of `D⁺` under the site map is
the public member value at that word node**, for values read from the members by any map. -/
theorem memberVal_privMembers_site (f : V → W) (pubTv : List V) (islVal : ℕ × ℕ × CExpr P.R.signature → V)
    (r : Record) {e e' : ℕ × ℕ × CExpr P.R.signature}
    (he : e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0)
    (h : Record.privSiteMap Cat Ev K starts r e = some e') :
    f ((Record.privMembers Cat Ev K starts dV pubTv islVal r).getD e.1 dV) = f (pubTv.getD e'.1 dV) := by
  rw [privMembers_getD_site Cat Ev K starts dV pubTv islVal r he h]

end Members

end SymPlGH.Paper.Section14Record
