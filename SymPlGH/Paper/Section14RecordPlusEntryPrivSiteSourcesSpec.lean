module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivSiteSourcesKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingOccRead
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingAddedReach

/-!
# The sources of the sites at the sites of a record (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

The sites of a record (`Record.SpecSite`: a detached tree or a fixed tensor with its evaluation) have no bare table as
their evaluation (`specSite_not_table`), so the statements along contexts and reached pairs whose holes are sites
without a private table off a class of labels hold at the sites of a record outright: the arms of related composites
keep the variable invariant (`varsInv_comp_spec`), the added readers at the identity legs of a fixed tensor of `D⁺`
are found (`siteA_fixed_plusWith_spec`), and at the closed record at the end of the run every public variable of a
common subterm is kept at its variable in the second filling (`privVarOf_root_outcome_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The variable invariant at the sites of a record -/

section Inv

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The variable invariant passes to the arms of composites related at the sites of a record** (`varsInv_comp`
with the sites of the record). -/
theorem varsInv_comp_spec {d : ℕ} {X : CompressedExpansion P.R.signature} {ws : WordProgram} {L : ℕ → Prop}
    {special : CExpr P.R.signature → CExpr P.R.signature → List (Option ℕ) × List (Option (Fin d))}
    {α : Type} {y y' : List α} {f g f' g' : CExpr P.R.signature}
    (hf : Sited (Record.SpecSite Cat leg K Ev r) f f') {vb vb' : ℕ}
    (h : VarsInv X ws L special y y' (.comp f g) (.comp f' g') vb vb') :
    VarsInv X ws L special y y' f f' vb vb' ∧
      VarsInv X ws L special y y' g g' (vb + nVars f) (vb' + nVars f') :=
  varsInv_comp (specSite_not_table Cat Ev K r leg L) hf h

end Inv

/-! ## The added readers at the sites of a record -/

section Record

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr Q.R.signature)
  {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = Q.R.readerCount a}
  {code : RT.Perms ↪ Fin Q.labels} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin Q.R.signature.coupons → RT.Perms → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {X' : CompressedExpansion Q.R.signature} {ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr Q.R.signature [] [Q.X.letterOf a, Q.X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr Q.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin Q.labels) → TSel Q.R.readerCount → TSel Q.R.readerCount}
  {y y' t : List (Fin Q.labels)}

/-- **The added readers at the identity legs of a fixed tensor of `D⁺`** (`siteA_fixed_plusWith`), along a pair
reached through the sites of the record. -/
theorem siteA_fixed_plusWith_spec (starts : ℕ → ℕ → ℕ → Bool) {Lt : ℕ → Prop}
    {isl : CExpr Q.R.signature → CExpr Q.R.signature → List (Option ℕ) × List (Option (Fin Q.labels))}
    {ρ₀ : H} {σ₀ : TSel Q.R.readerCount}
    (h₀ : VarsInv Q.X (Record.tws Cat K r) Lt (chainOrIsland isl) y y' (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2 0 0)
    (hA₀ : LenGood Q.X (Record.tws Cat K r) (SpecL Lt) (chainOrIsland isl)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 (Record.evalWith Cat Ev K starts r).2)
    (hEA₀ : ∃ E ps, CExpr.expandVars Q.X (Record.tws Cat K r)
      (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 = some (E, ps))
    (lg : ℕ → Letter → CExpr Q.R.signature) (e0 : ℕ × Bool)
    (hlg : ∀ o a, LegShape Q.X (Record.tws Cat K r) (lg o a) a)
    (k : Fin Q.R.signature.coupons) (U V : Word)
    {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel Q.R.readerCount}
    (h : PairReach T hreaders code act couponOutL Q.X X' (Record.tws Cat K r) ws' letterCup letterCup' tabF y t
      (Record.SpecSite Cat leg K Ev r)
      (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2 ρ₀ σ₀
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map Q.X.letterOf))))
      vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ∀ j, (chainSrc (legChain lg (.identity e0) U.length V))[j]? = some none → ∀ p,
      (siteFrom Q.X (Record.tws Cat K r) Lt isl (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2
        (Record.evalWith Cat Ev K starts r).2).1[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + j]? =
        some (some p) →
      ((lo + leafCount (legChain lg (.identity e0) 0 U) + 1 + j, 1), p) ∈
        varLetters (Record.plusWith Cat (Record.addStarts Cat K r starts) K r).2 0 0 :=
  siteA_fixed_plusWith Cat Ev K r starts (specSite_not_table Cat Ev K r leg Lt) h₀ hA₀ hEA₀ lg e0 hlg k U V h

end Record

/-! ## The sources at the roots at the record kit -/

section Kit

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
evaluation expression whose holes are sites of the record is the source of its variable in the second filling, and of
no other private variable, in the sites of the comparison, and it is kept there** (`privVarOf_root_outcome` at the
sites of the record, at the record kit, at the starts of the runs). -/
theorem privVarOf_root_outcome_spec (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (𝐐).R.signature)
    (Kc : SiteCtx (𝐐).R.signature) (hH : Kc.HolesOK (Record.SpecSite 𝐂 leg (recordKit X r') 𝐄 r))
    (hKL : Kc.fillL = (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2)
    (hKR : Kc.fillR = (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2)
    (x : ℕ × ℕ) (v : ℕ) (hx : Kc.OffAt 0 x.1) (hv : (x, v) ∈ varLetters Kc.fillL 0 0) :
    (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1[Kc.varMap 0 0 0 x.1 v]? =
        some (some v) ∧
      (∀ i, (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1[i]? = some (some v) →
        i = Kc.varMap 0 0 0 x.1 v) ∧
      Record.privVarOf (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥 Kc.fillL Kc.fillR).1 v =
        Kc.varMap 0 0 0 x.1 v :=
  privVarOf_root_outcome X r' h hp hcl
    (specSite_not_table 𝐂 𝐄 (recordKit X r') r leg (fun l : ℕ => l = plusTrLabel X (routeTyping X)))
    Kc hH hKL hKR x v hx hv

end Kit

end SymPlGH.Paper.Section14Record
