module

public import SymPlGH.Paper.Section14RecordZstarGateStarts
public import SymPlGH.Paper.Section14RecordZstarGatePrivBase
public import SymPlGH.Paper.Section14RecordZstarGatePrivTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivRootCarriedKit
public import SymPlGH.Paper.Section14RecordZstarGatePrivSel
public import SymPlGH.Paper.Section14RecordPlusEntryPrivTablePorts

/-!
# The gate of the private expression gives a compatible reading at the kit (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At the kit, at a closed expansion of the evaluation expression of a covered record and a reached turn tuple (read by
a labelling consistent at the lift `1` reading the text tuple), the gate `ZsGateOK src w y` gives the compatibility of
the turn tuple with the text tuple (`privCompatible_of_zsGate`). The node facts are those of the kit: no coupon carries
positions, every occurrence is read at its outputs (`privOccReadS_kit`), the expression is blind to the summed letters
(`privSumBlindC_kit`), its tables pass their letters and have their values (`privTablesPassL_kit`,
`privTablesValL_kit`); the tests of the tables hold on named inputs (`privTable_leafHyps`) at every reached table
(`leafHypsC_of_agrees`); the turn slots are the flow of chains (`turnsNamed_of_flowTurnsS`); and two chains from a
kept reader carry one move, from a letter of a reader layer of a local tensor (`privChainTransportS_eq_sel`) or from a
letter of an occurrence (`privChainTransportS_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X B V))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X B V)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V))
  ((plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐏" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2
set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws
  (d := d)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X B V) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws

/-- **A decoder coupon of the kit reads from the empty word.** -/
theorem kitDecB_input_nil {l : ℕ} {kd : Fin (plusRD X 𝐑 𝐱).signature.coupons} (h : kitDec X B V l = some kd) :
    (plusRD X 𝐑 𝐱).signature.input kd = [] := by
  obtain ⟨v, -, hk⟩ := kitDec_eq_some X B V h
  exact (oldAt_words X (routeTyping X) (kitExtra X B V) hk).1

/-- **The free selections of the evaluation expression of a covered record at the kit read at most one letter.** -/
theorem privFreeSelects_kit (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (sel starts : ℕ → ℕ → ℕ → Bool) :
    ∀ o ls, (o, CExpr.select ls) ∈ freeSelects (𝐜𝐏) 0 → ls.length ≤ 1 :=
  fun o ls hm => freeSelects_small _ (privFreeSelSmall 𝐂𝐚𝐭 𝐄𝐯 K r hcov sel starts
    (fun _ _ _ hd => kitDecB_input_nil X B V hd)) 0 o ls hm

/-- **The gate of the private expression gives a compatible reading at the kit** (Lemmas 14.46 and
14.47; Lemma 14.37): at a closed expansion of the evaluation expression of a covered record on a program
extending its evaluation program, at a labelling consistent at the lift `1` reading the text tuple `y` and the turn
tuple `t` (a reached turn tuple), when the leaf tables of the expression are on the words of the leaves, the turn tuple is the flow `flowTurnsS Ch y` of chains reaching every carrier of a
coordinate with one move, every added reader is
reached from a kept reader by a chain moving the slot of the kept reader to the printed value, no two kept readers are
joined by a chain, and the letter of every kept reader is the letter of a reader layer of a local tensor or is reached
from a letter of an occurrence, the gate `ZsGateOK src w y` makes the turn tuple compatible with the text tuple. -/
theorem privCompatible_of_zsGate (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
    {e : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) ws (𝐜𝐏) = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (plusRD X 𝐑 𝐱).readerCount 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) (𝐜𝐏)) t)
    (hLN : LeafNodesAt (coreLeafL (𝐤)) (plusIslandI_Zs X B) ws (𝐜𝐏))
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCht : t = flowTurnsS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) 1 (𝐜𝐏) Ch y)
    (hk : ∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) (𝐜𝐏) 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) (𝐜𝐏) x →
      k < nTurns (𝐗) ws (𝐜𝐮) (𝐜𝐏))
    (hCh : ∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) (𝐜𝐏) 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) (𝐜𝐏) x →
      ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters (𝐜𝐏) 0 0 ∧
        LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x ∧
        chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y s =
          chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y (Ch k).2)
    (src : List (Option ℕ)) (w : List (Fin d)) (hgate : ZsGateOK src w y)
    (hadd : ∀ j, (∃ x, (x, j) ∈ varLetters (𝐜𝐏) 0 0) → src[j]? = some none →
      ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
      src[j₀]? ≠ some none ∧ (x₀, j₀) ∈ varLetters (𝐜𝐏) 0 0 ∧
      LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x₁ ∧ (x₁, j) ∈ varLetters (𝐜𝐏) 0 0 ∧
      (w[j]?).map Fin.val = some (chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y s (slotVal y j₀)))
    (hone : ∀ (j₀ j₁ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)), src[j₀]? ≠ some none →
      src[j₁]? ≠ some none → (x₀, j₀) ∈ varLetters (𝐜𝐏) 0 0 → (x₁, j₁) ∈ varLetters (𝐜𝐏) 0 0 →
      LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x₁ → j₀ = j₁)
    (hbase : ∀ (j₀ : ℕ) (xs : ℕ × ℕ), src[j₀]? ≠ some none → (xs, j₀) ∈ varLetters (𝐜𝐏) 0 0 →
      (∃ ls, (xs.1, CExpr.select ls) ∈ leavesFrom (𝐜𝐏) 0 ∧ ∀ a, (xs.1, CExpr.select [a]) ∉ freeSelects (𝐜𝐏) 0) ∨
      ∃ (ee : ℕ × ℕ) (k : Fin (plusRD X 𝐑 𝐱).signature.coupons) (s₀ : List (Option FlowStep × Bool)),
        (ee.1, CExpr.occ k) ∈ leavesFrom (𝐜𝐏) 0 ∧
        LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) ee s₀ xs) :
    (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂)
      (𝐓𝐅) 1 (𝐜𝐏) y t [] := by
  have hcupX : ∀ w, (𝐗).cup w = some (readCup (plusLo X 𝐑 𝐱) (𝐜𝐮) w) := fun _ => rfl
  have hcapX : ∀ w, (𝐗).cap w = some (wordCapAt (plusLo X 𝐑 𝐱) (𝐜𝐚) (routeRail X) w) := fun _ => rfl
  have hcapS : ∀ a, readSlots ((𝐜𝐚) a) = [] := fun a =>
    readSlots_letterCapOf (R := plusRD X 𝐑 𝐱) (plusLo X 𝐑 𝐱) ((plusCore X 𝐑 𝐱).lo_dual_datum (f := 𝐟) (conj := 𝐜)) a
  have hrail : ∀ a, routeRail X a = true → plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 a) = true :=
    fun a ha => plusSm_of_routeRail X 𝐑 𝐱 a ha
  have hQ : ∀ x ∈ CExpr.tableNodesT (𝐜𝐏),
      (coreLeafL (𝐤) x.1 = true → ∀ j < (portWordAt ws x.2.2).length,
        tableCont ws x.2.1 (portWordAt ws x.2.1).length j = j + 1) ∧
      ∀ j (hj : j < ((portWordAt ws x.2.2).map (𝐗).letterOf).length),
        plusSm X 𝐑 𝐱 (((portWordAt ws x.2.2).map (𝐗).letterOf)[j]) = false →
        (𝐏𝐒) x.1 x.2.1 x.2.2 j ∨ ∃ p ∈ (𝐓𝐓) x.1 x.2.1 x.2.2, p.1 = j := fun x hx =>
    ⟨kit_privLeafCont X B V K r hcov hold hin sel starts ws hws (routeRail X) h x hx,
      kit_privTableCover X B V K r hcov hold hin sel starts ws hws (routeRail X) h x hx⟩
  have hP := privTablesPassL_kit (routeRail X) ws (d := d) (fun _ => false) (𝐜𝐏) h hLN
  have hV := privTablesValL_kit (routeRail X) ws (d := d) (𝐜𝐏) h hP
  have hinL : inLettersC (𝐗) ws (𝐜𝐏) = [] := (EvenProg.inLettersC_spec (𝐗) ws (𝐜𝐏) h).symm
  have hyR := readsRange_of_agrees code hr (𝐗) ws h ℓ y hy
  have ht : t.length = (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) (𝐜𝐏)).length :=
    (List.Forall₂.length_eq hw).symm
  have hpi : ∀ (j₀ : ℕ) (xs x : ℕ × ℕ) (p q' : List (Option FlowStep × Bool)), src[j₀]? ≠ some none →
      (xs, j₀) ∈ varLetters (𝐜𝐏) 0 0 → LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) xs p x →
      LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) xs q' x →
      chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y p =
        chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y q' := by
    intro j₀ xs x p q' hk₀ hxs hp hq
    rcases hbase j₀ xs hk₀ hxs with ⟨ls, hls, hnf⟩ | ⟨ee, k, s₀, hee, hs₀⟩
    · exact privChainTransportS_eq_sel hrail (𝐜𝐏) h hls hnf (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) 1 y
        (s₀ := []) rfl hp hq
    · exact privChainTransportS_eq hrail (𝐜𝐏) h hee (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) 1 y hs₀ hp hq
  obtain ⟨W, hW, hg, hst, hkept⟩ := exists_readerChains_of_zsGate 1 (𝐜𝐏) src w y hgate hadd hone
  have hU := namesAgree_of_readersNamed W hW hg hst
    (fun v xs x p q' hv hxs hp hq => hpi _ xs x p q' (hkept v hv) hxs hp hq)
  have hO := turnsNamed_of_flowTurnsS (plusTD_readerCount_le X 𝐑 𝐱 hr) 1 (𝐜𝐏) Ch y t hCht hk hCh
  have htl : (t.drop 0).take (nTurns (𝐗) ws (𝐜𝐮) (𝐜𝐏)) = t := by
    rw [List.drop_zero]; exact List.take_of_length_le (le_of_eq ht)
  have hL : LeafHypsC (𝐓𝐋𝐔) (plusSm X 𝐑 𝐱) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐓𝐂) (𝐜𝐏) 1 y t (𝐜𝐏)
      1 0 0 :=
    leafHypsC_of_agrees (fun x => (coreLeafL (𝐤) x.1 = true → ∀ j < (portWordAt ws x.2.2).length,
        tableCont ws x.2.1 (portWordAt ws x.2.1).length j = j + 1) ∧
      ∀ j (hj : j < ((portWordAt ws x.2.2).map (𝐗).letterOf).length),
        plusSm X 𝐑 𝐱 (((portWordAt ws x.2.2).map (𝐗).letterOf)[j]) = false →
        (𝐏𝐒) x.1 x.2.1 x.2.2 j ∨ ∃ p ∈ (𝐓𝐓) x.1 x.2.1 x.2.2, p.1 = j)
      hcupX hcapX hcapS (fun g _ _ hg => outPC_eq_wordPerm (𝐓𝐋𝐔) (𝐗) ws g hg)
      (fun l s t' {_} {_} hq hE ρ ℓ' tb o hc' hw' => privTable_leafHyps hU l s t' hq.1 hq.2 hE ρ ℓ' tb o hc' hw')
      (𝐜𝐏) hQ h 1 ℓ 0 0 hc (by rw [htl]; exact hw)
  exact compatible_of_readersNamed (plusCouponOutLS_letters X 𝐑 𝐱) (fun _ => rfl) (𝐜𝐏)
    (letTyped_of_expandVars (𝐗) ws (𝐜𝐏) h) hV hP (privOccReadS_kit X B V K r hcov sel starts)
    (privSumBlindC_kit X B V K r hcov hold hin sel starts ws hws h) hinL 1 y t hyR ht (privFreeSelects_kit X B V K r hcov sel starts) hL hO W hW hg hst
    (fun v xs x p q' hv hxs hp hq => hpi _ xs x p q' (hkept v hv) hxs hp hq)


end SymPlGH.Paper.Section14Record
