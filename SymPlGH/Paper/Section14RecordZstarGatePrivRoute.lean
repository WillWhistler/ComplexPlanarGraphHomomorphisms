module

public import SymPlGH.Paper.Section14RecordZstarGatePrivKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafNodesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts

/-!
# The gate of the private expression gives a compatible reading at the closed records of the run (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a closed record at the end of the run of Lemma 14.23, at the record kit and the starts of the runs, on a closed
expansion of the evaluation expression over a word program extending the evaluation program, at a labelling
consistent at the lift `1` reading the text tuple `y` and a turn tuple `t` that is the flow of a family of chains
reaching every carrier, the gate `ZsGateOK src w y` makes `t` compatible with `y` (`privCompatible_route`): the record
is well typed, covered and backward, its detached boxes start at the bank wire read forwards, `D⁺` exists and expands
at the root (`kit_plus_root`), the leaf tables are on the words of the leaves (`kit_leafNodesAt`), and every carrier of
a turn coordinate carries a coordinate of the expression (`privCarrier_lt_nTurns`).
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
  (r' : ℕ)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐚𝐜𝐭" => copySlotConj (routeSort X) (slotCount_relabel_of_full (routeSort X) (routeCodes X)
  (routeSort_full X))
set_option hygiene false in
local notation "𝐡𝐫𝐝" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐜𝐚" => letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  ((plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐜𝐏" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 (recordKit X r') ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 (recordKit X r') r) (Record.runStarts 𝐂𝐚𝐭 (recordKit X r') r)) r).2
set_option hygiene false in
local notation "𝐓𝐂" => privTabC X 𝐑 𝐱 (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) (coreLeafL (𝐤)) (coreStripL (𝐤)) ws
  (d := d)
set_option hygiene false in
local notation "𝐓𝐅" => privTabF X 𝐑 𝐱 (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X)) ws (d := d)
set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐈𝐏" => EvenProg.inPC (𝐓𝐋𝐔) (𝐗) ws
set_option hygiene false in
local notation "𝐎𝐏" => EvenProg.outPC (𝐓𝐋𝐔) (𝐗) ws


/-- **The gate of the private expression gives a compatible reading at a closed record of the run** (Lemmas 14.46 and
14.47; Lemma 14.37): at the closed record `r` at the end of the run, at the record kit,
on a closed expansion of the evaluation expression over a word program `ws` extending the evaluation program, at a
labelling consistent at the lift `1` reading the text tuple `y` and the turn tuple `t`, when `t` is the flow of a family
`Ch` of chains reaching every carrier of a coordinate, and every added reader of the sources `src` of the sites of the
comparison with `D⁺` is reached from a kept reader by a chain moving its slot to the printed value, the gate
`ZsGateOK src w y` makes the turn tuple compatible with the text tuple. -/
theorem privCompatible_route {r : Record} {root : ℕ} (hinv : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂𝐚𝐭 (recordKit X r') r) (hcl : r.IsClosed root)
    (ws : WordProgram) (hws : ∃ m, ws = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 (recordKit X r') r ++ m)
    {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
    {e : OExpr (plusRD X 𝐑 𝐱).signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars (𝐗) ws (𝐜𝐏) = some (⟨[], [], e⟩, ps))
    (ℓ : Expr.Labels (plusTDatum X 𝐑 𝐱).Perms (fun a => (plusRD X 𝐑 𝐱).readerCount a) e) (y t : List (Fin d))
    (hc : (plusTDatum X 𝐑 𝐱).LiftConsistentNode (plusTD_laws X 𝐑 𝐱) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X 𝐑 𝐱)) (routeMat (plusCore X 𝐑 𝐱) 𝐟 𝐜) (plusTwist X 𝐑 𝐱) 𝐚𝐜𝐭
      (plusRD X 𝐑 𝐱).readerCount 1 e ℓ)
    (hy : Agrees code hr e ℓ ps y)
    (hw : Agrees code hr e ℓ (wordCoords ws (𝐗) (turnCoords (𝐗) (𝐜𝐮) ws) (𝐜𝐏)) t)
    (Ch : ℕ → ℕ × List (Option FlowStep × Bool))
    (hCht : t = flowTurnsS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) 1 (𝐜𝐏) Ch y)
    (hCh : ∀ x k, k < nTurns (𝐗) ws (𝐜𝐮) (𝐜𝐏) → (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) (𝐜𝐏) 0 0 →
      CarrierAt (𝐗) ws (𝐜𝐮) (𝐜𝐏) x →
      ∃ x₀ s, (x₀, (Ch k).1) ∈ varLetters (𝐜𝐏) 0 0 ∧
        LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x ∧
        chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y s =
          chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y (Ch k).2)
    (L : ℕ → Prop) (c₁ : Fin d) (w : List (Fin d))
    (hgate : ZsGateOK (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
      (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁)
      (Record.plusD 𝐂𝐚𝐭 (recordKit X r') r) (𝐜𝐏)).1 w y)
    (hadd : ∀ j, (∃ x, (x, j) ∈ varLetters (𝐜𝐏) 0 0) →
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁)
        (Record.plusD 𝐂𝐚𝐭 (recordKit X r') r) (𝐜𝐏)).1[j]? = some none →
      ∃ (j₀ : ℕ) (x₀ x₁ : ℕ × ℕ) (s : List (Option FlowStep × Bool)),
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁)
        (Record.plusD 𝐂𝐚𝐭 (recordKit X r') r) (𝐜𝐏)).1[j₀]? ≠ some none ∧
      (x₀, j₀) ∈ varLetters (𝐜𝐏) 0 0 ∧
      LetterChainS (plusSm X 𝐑 𝐱) (𝐗) ws (𝐜𝐮) (𝐏𝐒) (𝐓𝐓) (𝐜𝐏) x₀ s x₁ ∧ (x₁, j) ∈ varLetters (𝐜𝐏) 0 0 ∧
      (w[j]?).map Fin.val = some (chainTransportS (𝐓𝐋𝐔) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws 1 (𝐜𝐏) y s (slotVal y j₀))) :
    (𝐓𝐋𝐔).StrandCompatibleCL (𝐡𝐫𝐝) code 𝐚𝐜𝐭 (𝐈𝐏) (𝐎𝐏) (𝐗) ws (𝐜𝐮) (plusCouponOutLS X 𝐑 𝐱) (fun _ => false) (𝐓𝐂)
      (𝐓𝐅) 1 (𝐜𝐏) y t [] := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂𝐚𝐭 (recordKit X r') hinv hp hcl
  have hold := kit_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hin := Record.exprLegs_inProgram (recordKit X r') r hwt
  have hK := recordKit_detached_src_false X r'
  have hpl := kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂𝐚𝐭 (recordKit X r') r) hwt hcov hroot
  have hLN := kit_leafNodesAt X (routeBlocks X) (routeBanks X) (recordKit X r') r hcov hold hin
    (Record.fwdOut 𝐂𝐚𝐭 (recordKit X r') r) (Record.runStarts 𝐂𝐚𝐭 (recordKit X r') r) ws hws (routeRail X) h
  have hk : ∀ x k, (x, k) ∈ turnLetters (𝐗) ws (𝐜𝐮) (𝐓𝐓) (𝐜𝐏) 0 0 → CarrierAt (𝐗) ws (𝐜𝐮) (𝐜𝐏) x →
      k < nTurns (𝐗) ws (𝐜𝐮) (𝐜𝐏) := fun x k hx hcx =>
    privCarrier_lt_nTurns (routeRail X) ws (𝐜𝐏) h x k hx hcx
  have hkept : ∀ (j : ℕ) (x : ℕ × ℕ),
      (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X ((𝐂𝐚𝐭).plusProgram r.program) L
        (islandSitesB (kitForced X (routeBlocks X) (routeBanks X)) c₁)
        (Record.plusD 𝐂𝐚𝐭 (recordKit X r') r) (𝐜𝐏)).1[j]? ≠ some none →
      (x, j) ∈ varLetters (𝐜𝐏) 0 0 → ∃ e, KKeptAt (routeRail X) ws (𝐜𝐏) e x := by
    obtain ⟨m, rfl⟩ := hws
    obtain ⟨m', hm'⟩ := evalProgram_eq_append 𝐂𝐚𝐭 𝐄𝐯 (recordKit X r') r
    rw [hm', List.append_assoc] at h ⊢
    have e0 : (𝐜𝐏) = ((evalFrom 𝐂𝐚𝐭 𝐄𝐯 (recordKit X r') ((𝐂𝐚𝐭).stdLegS r.program
        (Record.fwdOut 𝐂𝐚𝐭 (recordKit X r') r) (Record.runStarts 𝐂𝐚𝐭 (recordKit X r') r)) r
        (r.exprLegs (recordKit X r')) 0 [] r.exprs).getD r.rootNode none).getD
        (.identity ((𝐂𝐚𝐭).emptyAddr r.program, false)) := rfl
    rw [e0] at h ⊢
    cases hcv : (evalFrom 𝐂𝐚𝐭 𝐄𝐯 (recordKit X r') ((𝐂𝐚𝐭).stdLegS r.program (Record.fwdOut 𝐂𝐚𝐭 (recordKit X r') r)
        (Record.runStarts 𝐂𝐚𝐭 (recordKit X r') r)) r (r.exprLegs (recordKit X r')) 0 [] r.exprs).getD r.rootNode
        none with
    | none =>
        intro j x _ hx
        simp [varLetters] at hx
    | some c' =>
        rw [hcv] at h
        simp only [Option.getD_some] at h ⊢
        exact kit_hkept_root X (recordKit X r') hK r hinv.backward hcov (m' ++ m) L c₁ hpl.1 hcv hpl.2 h
  exact privCompatible_of_zsGate_kept X (routeBlocks X) (routeBanks X) (recordKit X r') r hcov hold hin _ _ ws hws
    code hr h ℓ y t hc hy hw hLN Ch hCht hk (fun x k hx hcx => hCh x k (hk x k hx hcx) hx hcx) _ w hgate hadd hkept

end SymPlGH.Paper.Section14Record
