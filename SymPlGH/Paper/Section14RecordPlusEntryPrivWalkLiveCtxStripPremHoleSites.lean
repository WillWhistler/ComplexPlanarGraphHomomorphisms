module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremHoles
public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree
public import SymPlGH.Paper.Section14RecordPlusEntryConversion

/-!
# The tuples at a hole of a detached node (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

At the closed record at the end of the run at the record kit, along a context of `D⁺` and its evaluation expression
whose holes are sites without a private table off the transport label, the sites of the comparison restrict at a hole
whose first site is a composite and whose second is a tensor product (a detached node and its island core) to the
island sites of the hole (`sitesSlice_ctxHole`). So the private tuple filled from a public one along the sources
(`fillTuple`) matches the public one on the island sites of the hole, both tuples hold the variables of the hole, and a
public tuple with the forced values of the comparison has the forced values of the island sites there
(`kit_holeSlices`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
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
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))

/-- The sites of a pair of a composite and a tensor product are its special sites. -/
theorem pairSites_comp_tensor {n : ℕ} {S : CouponSignature n} {d : ℕ} (Xc : CompressedExpansion S)
    (ws : WordProgram) (Lp : ℕ → Prop) (isl : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d)))
    (a b c c' : CExpr S) :
    pairSites Xc ws (SpecL Lp) (chainOrIsland isl) (.comp a b) (.tensor c c') = isl (.comp a b) (.tensor c c') := by
  rw [pairSites.eq_def]
  have hs : ¬ SpecL Lp (CExpr.comp a b) (CExpr.tensor c c') := by
    rintro ⟨l, s, t, e, h, -⟩
    cases h
  simp only [reduceCtorEq, ↓reduceIte, hs]
  rfl

/-- **The tuples at a hole of a detached node** (Lemma 14.47): at the closed record at the end of the run, at
a hole of a context of `D⁺` and its evaluation expression whose first site is a composite and whose second a tensor
product, the public tuple and the private tuple filled from it along the sources of the sites of the comparison hold
the variables of the hole, match on its island sites, and a public tuple with the forced values of the comparison has
the forced values of the island sites at the hole. -/
theorem kit_holeSlices (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root)
    {Site : CExpr (𝐐).R.signature → CExpr (𝐐).R.signature → Prop}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → l = plusTrLabel X (routeTyping X))
    (Kc : SiteCtx (𝐐).R.signature) (hH : Kc.HolesOK Site)
    (hKL : Kc.fillL = (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2)
    (hKR : Kc.fillR = (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2)
    {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    {TL : LiftedLetters RT (𝐐).R.letters H} {Xh : CompressedExpansion (𝐐).R.signature} {wsh : WordProgram}
    {e e' : CExpr (𝐐).R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hHo : CtxHole TL Xh wsh Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (he : ∃ a b, e = .comp a b) (he' : ∃ a b, e' = .tensor a b)
    (dflt : Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))))
    (yP w : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))))))
    (hyl : yP.length = nVars Kc.fillL) :
    vbE + nVars e ≤ yP.length ∧
      vbE' + nVars e' ≤ (fillTuple dflt (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL
        Kc.fillR).1 yP w).length ∧
      SrcMatch (𝐢𝐬𝐥 e e').1 ((yP.drop vbE).take (nVars e))
        (((fillTuple dflt (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1 yP
          w).drop vbE').take (nVars e')) ∧
      (ForcedOK (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).2 yP →
        ForcedOK (𝐢𝐬𝐥 e e').2 ((yP.drop vbE).take (nVars e))) := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot).2
  have hg := lenGood_plusWith_outcome X r' h hp hcl
  have hT := tablesIn_plusD_outcome X r' h hp hcl
  rw [← hKL, ← hKR] at hg
  rw [← hKL] at hE hT
  set srcs := (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR) with hsrcs
  have hS0 : SitesSlice (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 (chainOrIsland 𝐢𝐬𝐥) srcs.1 srcs.2
      Kc.fillL Kc.fillR 0 0 := by
    refine ⟨hg, ⟨_, _, hE⟩, hT, fun j _ => ?_, fun i _ => ?_⟩
    · rw [Nat.zero_add, hsrcs, siteFrom_eq_pairSites]
      cases (pairSites (𝐐).X (Record.tws 𝐂 (recordKit X r') r) (SpecL 𝐋𝐭) (chainOrIsland 𝐢𝐬𝐥) Kc.fillL
          Kc.fillR).1[j]? with
      | none => rfl
      | some o => cases o <;> rfl
    · rw [Nat.zero_add, hsrcs, siteFrom_eq_pairSites]
  obtain ⟨hgE, ⟨Ee, pe, hEe⟩, -, s4, s5⟩ := sitesSlice_ctxHole hSiteT hHo hH hS0
  obtain ⟨a, b, rfl⟩ := he
  obtain ⟨c, c', rfl⟩ := he'
  have hps := pairSites_comp_tensor (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 a b c c'
  rw [hps] at s4 s5
  have hok := pairSites_ok _ _ hgE hEe
  rw [hps] at hok
  obtain ⟨l1, l2, l3⟩ := hok
  obtain ⟨-, r2, -⟩ := pairSites_ok _ _ hg hE
  have hlenS : srcs.1.length = nVars Kc.fillR := r2
  obtain ⟨-, v2, -, v4⟩ := hHo.vars
  simp only [Nat.zero_add] at v2 v4
  have hlenF : (fillTuple dflt srcs.1 yP w).length = nVars Kc.fillR := by
    simp [fillTuple, hlenS]
  refine ⟨by omega, by omega, fun j i hj => ?_, fun hF i cc hi => ?_⟩
  · have hjl : j < nVars (CExpr.tensor c c') := by
      rw [← l2]; exact (List.getElem?_eq_some_iff.mp hj).1
    have hil : i < nVars (CExpr.comp a b) := l3 _ (List.mem_of_getElem? hj) i rfl
    have h4 : srcs.1[vbE' + j]? = some (some (i + vbE)) := by
      rw [s4 j hjl]; erw [hj]; rfl
    rw [List.getElem?_take, if_pos hjl, List.getElem?_drop, List.getElem?_take, if_pos hil, List.getElem?_drop]
    simp only [fillTuple, List.getElem?_mapIdx, h4, Option.map_some]
    rw [if_pos (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega)]
    congr 2
    omega
  · have hil : i < nVars (CExpr.comp a b) := by
      rw [← l1]; exact (List.getElem?_eq_some_iff.mp hi).1
    have h5 := s5 i hil
    have := hF (vbE + i) cc (by rw [h5]; erw [hi])
    exact (List.getElem?_take_of_lt hil).trans (by erw [List.getElem?_drop]; exact this)

end SymPlGH.Paper.Section14Record
