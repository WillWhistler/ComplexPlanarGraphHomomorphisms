module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSources
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts

/-!
# The sources of the sites at the roots of `D⁺` and its evaluation expression (Section 14.10, Lemma 14.47;
proof of Lemma 14.23)

At the closed record at the end of the run at the record kit, along a context of `D⁺` and its evaluation expression
whose holes are sites without a private table off the transport label, every public variable of a common subterm is
the source of its variable in the second filling and of no other private variable of the sites of the comparison
(`siteFrom`), and it is kept there (`privVarOf_root_outcome`): `D⁺` and its evaluation are a good pair, `D⁺` expands
and its tables are transports.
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

/-- **At the closed record at the end of the run, a public variable of a common subterm of a context of `D⁺` and its
evaluation expression is the source of its variable in the second filling, and of no other private variable, in the
sites of the comparison, and it is kept there** (at the record kit, at the starts of the runs), when the holes of the
context are sites without a private table off the transport label. -/
theorem privVarOf_root_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root)
    {Site : CExpr (𝐐).R.signature → CExpr (𝐐).R.signature → Prop}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → l = plusTrLabel X (routeTyping X))
    (Kc : SiteCtx (𝐐).R.signature) (hH : Kc.HolesOK Site)
    (hKL : Kc.fillL = (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2)
    (hKR : Kc.fillR = (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2)
    (x : ℕ × ℕ) (v : ℕ) (hx : Kc.OffAt 0 x.1) (hv : (x, v) ∈ varLetters Kc.fillL 0 0) :
    (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1[Kc.varMap 0 0 0 x.1 v]? =
        some (some v) ∧
      (∀ i, (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1[i]? = some (some v) →
        i = Kc.varMap 0 0 0 x.1 v) ∧
      Record.privVarOf (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1 v =
        Kc.varMap 0 0 0 x.1 v := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot).2
  have hg := lenGood_plusWith_outcome X r' h hp hcl
  have hT := tablesIn_plusD_outcome X r' h hp hcl
  rw [← hKL, ← hKR] at hg
  rw [← hKL] at hE hT
  obtain ⟨h1, h2⟩ := ctxSites_src (special := chainOrIsland 𝐢𝐬𝐥) hSiteT Kc hH hg hE hT x v hx hv
  exact ⟨h1, h2, privVarOf_ctx Kc 0 0 0 x.1 v h1 h2⟩

end SymPlGH.Paper.Section14Record
