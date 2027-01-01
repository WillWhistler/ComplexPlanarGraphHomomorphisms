module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxRootKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveShareDegree

/-!
# The context premises of the private root kit on the tables and free selections (Section 14.10; Lemma 14.37)

At a context whose first filling is an expression of `D⁺` with an expansion, the tables of the first filling are
transports (`plusTables_trLabel`): both expressions carry one turn slot at their new current there and the private
tables pass their travelling letters, the private program extending the public one (`crossCorr_append`); a free single
selection of a common subterm stays free when the second sides of the sites are no atoms (`freeSelects_ctx`,
`holesNotAtoms_of_holesOK`). These are the premises `htab`, `hinjL`, `hcrossP` and `hfree` of `privRoot_hO_ctx`
(`privCtx_premises`); the letters of the two expansions agree (`privLetterOf_eq`, the premise `hloP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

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
local notation "𝐑" => routeTyping X


variable (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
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

variable {d : ℕ} (code : (plusTDatum X 𝐑 𝐱).Perms ↪ Fin d) (hr : ∀ a, (plusRD X 𝐑 𝐱).readerCount a ≤ d)
  (ws : WordProgram)


set_option hygiene false in
local notation "𝐏𝐒" => privPasses X 𝐑 (coreLeafL (𝐤)) ws
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X 𝐑) (coreStripL (𝐤)) (coreLeafL (𝐤)) ws


/-- A selection, an identity, an occurrence, or a selection beside an identity. -/
def CExpr.IsAtomLeaf (e : CExpr (plusRD X 𝐑 𝐱).signature) : Prop :=
  (∃ k, e = .occ k) ∨ (∃ ls, e = .select ls) ∨ (∃ w, e = .identity w) ∨ ∃ ls w, e = .tensor (.select ls) (.identity w)

/-- **The second sites of the holes are no atoms** when the sites of the holes have no atom as their second side. -/
theorem holesNotAtoms_of_holesOK {Site : CExpr (plusRD X 𝐑 𝐱).signature → CExpr (plusRD X 𝐑 𝐱).signature → Prop}
    (hS : ∀ d d', Site d d' → ¬ CExpr.IsAtomLeaf X B V d') :
    ∀ {Kc : SiteCtx (plusRD X 𝐑 𝐱).signature}, Kc.HolesOK Site → Kc.HolesNotAtoms
  | .leaf _, _ => trivial
  | .hole d d', h => by
      have hn := hS d d' h
      refine ⟨fun k hk => hn (Or.inl ⟨k, hk⟩), fun ls hk => hn (Or.inr (Or.inl ⟨ls, hk⟩)),
        fun w hk => hn (Or.inr (Or.inr (Or.inl ⟨w, hk⟩))), fun ls w hk => hn (Or.inr (Or.inr (Or.inr ⟨ls, w, hk⟩)))⟩
  | .comp _ _, h => ⟨holesNotAtoms_of_holesOK hS h.1, holesNotAtoms_of_holesOK hS h.2⟩
  | .tensor _ _, h => ⟨holesNotAtoms_of_holesOK hS h.1, holesNotAtoms_of_holesOK hS h.2⟩

/-- **The context premises of `privRoot_hO_ctx` on the tables and free selections** at a context of `D⁺` (Section
14.10; Lemma 14.37): the tables of a public filling with an expansion are transports, which carry one turn slot at
their new current in both expressions and pass their travelling letters as the tables of the private expression at the
transport label do, the private program extending the public one; a free single selection of a common subterm stays
free when the second sides of the sites are no atoms. -/
theorem privCtx_premises (Kc : SiteCtx (plusRD X 𝐑 𝐱).signature) (wsp more : WordProgram) (hws : ws = wsp ++ more)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hEp : CExpr.expandVars (plusX X 𝐑 𝐱) wsp Kc.fillL = some (E, ps)) (hNA : Kc.HolesNotAtoms) :
    (∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom Kc.fillL 0 → (𝐓𝐓) l s t = plusTabTurns l s t) ∧
    (∀ p l s t, (p, CExpr.table l s t) ∈ leavesFrom Kc.fillL 0 →
      ∀ q q', q ∈ plusTabTurns l s t → q' ∈ plusTabTurns l s t → q.2 = q'.2 → q.1 = q'.1) ∧
    (∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom Kc.fillL 0 →
      PortsEq wsp ws (CExpr.table l s t : CExpr (plusRD X 𝐑 𝐱).signature) → plusPasses wsp l s t j →
      (𝐏𝐒) l s t j ∧ tableCont ws s (portWordAt ws s).length j = tableCont wsp s (portWordAt wsp s).length j) ∧
    (∀ (z : ℕ × ℕ) (a : Fin (plusRD X 𝐑 𝐱).letters), Kc.OffAt 0 z.1 →
      (z.1, CExpr.select [a]) ∈ freeSelects Kc.fillL 0 → (Kc.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects Kc.fillR 0) := by
  have htr := plusTables_trLabel X 𝐑 𝐱 wsp Kc.fillL hEp
  subst hws
  refine ⟨fun p l s t hm => ?_, fun p l s t _ q q' hq hq' _ => ?_, ?_, fun z a hz hm => ?_⟩
  · rw [htr p l s t hm]
    simp [privTabTurns, plusTabTurns]
  · simp only [plusTabTurns, List.mem_singleton] at hq hq'
    rw [hq, hq']
  · exact crossCorr_append wsp more (plusTrLabel X 𝐑) htr (fun l s t j hl hp => Or.inl ⟨hl, hp⟩)
  · exact freeSelects_ctx Kc hNA 0 0 z.1 _ hz hm

/-- The letters of the private expansion are those of `D⁺`. -/
theorem privLetterOf_eq : (𝐗).letterOf = (plusX X 𝐑 𝐱).letterOf := rfl

end Kit

end SymPlGH.Paper.Section14Record
