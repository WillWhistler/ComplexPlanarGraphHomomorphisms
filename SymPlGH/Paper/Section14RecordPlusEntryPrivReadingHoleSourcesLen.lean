module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingHoleSourcesKit
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotFormsLift

/-!
# The added private variables of a hole with the lengths of their sites, and their distinct legs (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

`kit_added_reader` with the lengths of the sites of the comparison of the subterm with readers on the added legs
(`kit_added_reader_len`); the kept private variables of a fixed tensor (`fixed_kept_src`); and distinct added private
variables have distinct legs read backwards of their ranks (`bwdLegLetter_inj`): the markers stand at distinct leaves
and the ranks of the added positions grow.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Ranks

theorem addedRank_mono (src : List (Option ℕ)) {a b : ℕ} (h : a ≤ b) : addedRank src a ≤ addedRank src b := by
  unfold addedRank
  have e : src.take a = (src.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact ((List.take_sublist _ _).filter _).length_le

theorem addedRank_succ_none {src : List (Option ℕ)} {j : ℕ} (h : src[j]? = some none) :
    addedRank src (j + 1) = addedRank src j + 1 := by
  unfold addedRank
  rw [List.take_succ, h]
  simp

/-- **Distinct added positions have distinct ranks.** -/
theorem addedRank_inj {src : List (Option ℕ)} {j j' : ℕ} (hj : src[j]? = some none) (hj' : src[j']? = some none)
    (h : addedRank src j = addedRank src j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have := addedRank_mono src (show j + 1 ≤ j' by omega)
    rw [addedRank_succ_none hj] at this; omega
  · exact hl
  · have := addedRank_mono src (show j' + 1 ≤ j by omega)
    rw [addedRank_succ_none hj'] at this; omega

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **Distinct added positions have distinct legs read backwards of their ranks**, the markers standing at distinct
leaves. -/
theorem bwdLegLetter_inj (src : List (Option ℕ)) {j j' : ℕ} (hj : src[j]? = some none) (hj' : src[j']? = some none)
    (hk : addedRank src j < (Record.bwdLegs Cat K r).length) (hk' : addedRank src j' < (Record.bwdLegs Cat K r).length)
    (h : Record.bwdLegLetter Cat K r (addedRank src j) = Record.bwdLegLetter Cat K r (addedRank src j')) : j = j' := by
  unfold Record.bwdLegLetter at h
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at h
  simp only [Option.map_some, Option.getD_some, Prod.mk.injEq, and_true] at h
  have hnd : ((Record.bwdLegs Cat K r).map Prod.fst).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (markers_fst_nodup _)
  have hr : addedRank src j = addedRank src j' := by
    have h1 : ((Record.bwdLegs Cat K r).map Prod.fst)[addedRank src j]'(by simpa using hk) =
        ((Record.bwdLegs Cat K r).map Prod.fst)[addedRank src j']'(by simpa using hk') := by
      simpa using h
    exact (List.Nodup.getElem_inj_iff hnd).mp h1
  exact addedRank_inj hj hj' hr

end Ranks

section FixedKept

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}

/-- **The kept private variables of a fixed tensor against its evaluation**: the variables of its source legs are
kept from the same variables of the public expression, and the variable of the selection at a target leg carrying a
variable from the variable of that leg. -/
theorem fixed_kept_src {Lt : ℕ → Prop}
    {isl : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (lg : ℕ → Letter → CExpr R₀.signature) (e0 : ℕ × Bool) (k : Fin R₀.signature.coupons) (U V : Word)
    {y y' : List (Fin d)} {vb vb' : ℕ} (src : List (Option ℕ))
    (hV : VarsInv X ws Lt (chainOrIsland isl) y y'
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf)))) vb vb')
    (h : SrcIn src (pairSites X ws (SpecL Lt) (chainOrIsland isl)
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (legChain lg (.identity e0) U.length V)))
      (.comp (legChain lg (.identity e0) 0 U) (.comp (.occ k) (.select (V.map X.letterOf))))).1 vb vb')
    : (∀ w, w < nVars (legChain lg (.identity e0) 0 U) → src[vb' + w]? = some (some (w + vb))) ∧
      ∀ (jl i : ℕ), (chainSrc (legChain lg (.identity e0) U.length V))[jl]? = some (some i) →
        src[vb' + nVars (legChain lg (.identity e0) 0 U) + 1 + jl]? =
          some (some (i + (vb + nVars (legChain lg (.identity e0) 0 U) + 1))) := by
  set R₁ := legChain lg (.identity e0) 0 U with hR₁
  set R₂ := legChain lg (.identity e0) U.length V with hR₂
  have hV' := hV
  obtain ⟨-, ⟨E, ps, hE⟩, -, -⟩ := hV'
  obtain ⟨⟨E₁, p₁, hE₁⟩, ⟨E₂, p₂, hE₂⟩⟩ := expandVars_comp_arms hE
  obtain ⟨⟨Eo, po, hEo⟩, -⟩ := expandVars_comp_arms hE₂
  have hne1 : CExpr.comp R₁ (.comp (.occ k) R₂) ≠ .comp R₁ (.comp (.occ k) (.select (V.map X.letterOf))) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hne2 : CExpr.comp (.occ k) R₂ ≠ .comp (.occ k) (.select (V.map X.letterOf)) := by
    intro h; simp only [CExpr.comp.injEq, true_and] at h; exact legChain_ne_select lg e0 _ V _ h
  have hs1 : ¬ SpecL Lt (CExpr.comp R₁ (.comp (.occ k) R₂)) (.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp only [CExpr.comp.injEq] at hb
    exact legChain_ne_table lg e0 0 U l s t hb.1
  have hs2 : ¬ SpecL Lt (CExpr.comp (.occ k) R₂) (.comp (.occ k) (.select (V.map X.letterOf))) := by
    rintro ⟨l, s, t, e, hb, -⟩
    simp at hb
  rw [pairSites_comp_ne hne1 hs1, pairSites_eq, pairSites_comp_ne hne2 hs2, pairSites_eq,
    pairSites_of_not (legChain_ne_select lg e0 _ V _ ∘ fun h => h) (by rintro ⟨l, s, t, e, hb, -⟩; cases hb)
      (by intro f g f' g' _ h; cases h) (by intro f g f' g' _ h; cases h)] at h
  obtain ⟨h1, h23⟩ := srcIn_cat h
  obtain ⟨h2, h3⟩ := srcIn_cat h23
  have hl1 := length_vars_of_expandVars hE₁
  have hlo' := length_vars_of_expandVars hEo
  simp only [reflForced, reflSrc, List.length_replicate, List.length_map, List.length_range, hl1, hlo'] at h1 h2 h3
  have hno : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have hns : nVars (CExpr.select (S := R₀.signature) (V.map X.letterOf)) = V.length := by
    simp [nVars, CExpr.varKinds]
  have hnc : nVars (CExpr.comp R₁ (.comp (.occ k) (.select (V.map X.letterOf)))) = nVars R₁ + (1 + V.length) := by
    rw [nVars_comp_sites, nVars_comp_sites, hno, hns]
  refine ⟨fun w hw => ?_, fun jl i hji => ?_⟩
  · have := h1 w (some w) (by simp [List.getElem?_range hw])
    simpa using this
  · have := h3 jl (some i) hji
    rw [hno] at this
    simpa [Nat.add_assoc] using this
end FixedKept

section Kit

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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
set_option hygiene false in
local notation "𝐱" => concExtra X
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐊" => recordKit X r'
set_option hygiene false in
local notation "𝐒𝐭" => Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r
set_option hygiene false in
local notation "𝐟𝐜" => kitForced X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))
set_option hygiene false in
local notation "𝐥𝐠" => (plusCatalogue X (routeBlocks X) (routeBanks X)).stdLegS r.program
  (Record.fwdOut (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
  (Record.runStarts (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
set_option hygiene false in
local notation "𝐬𝐫𝐜" => (siteFrom (plusDataKit X (routeBlocks X) (routeBanks X)).X
  (Record.tws (plusCatalogue X (routeBlocks X) (routeBanks X)) (recordKit X r') r)
  (fun l : ℕ => l = plusTrLabel X (routeTyping X)) (islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
    ((plusDataKit X (routeBlocks X) (routeBanks X)).code
      (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))) Kc.fillL Kc.fillR).1
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))

/-- **The leg read backwards of an added private variable at its hole** (Lemmas 14.46 and
14.47; Lemma 14.37): at the closed record at the end of the run at the record kit, along a context `Kc` of
`D⁺` and its evaluation expression whose holes are sites of the record, an added private variable `j` among the
private variables of a hole `e`, `e'` of `Kc` is kept, at the subterm `cA` of `D⁺` with readers on the added legs at
the place of `e`, from a variable `q` of the comparison of `cA` with `e'`; the reader of `q` stands at the leaf `ℓ`,
and the leg of rank `addedRank j` read backwards is the leg at `ℓ`, the sites of the comparison of `cA` with `e'` having
their lengths. -/
theorem kit_added_reader_len (r' : ℕ) {r : Record} {root : ℕ} (hinv : RunInv (𝐊) r) (hp : PlusInv (𝐂) (𝐊) r)
    (hcl : r.IsClosed root) (Kc : SiteCtx (𝐐).R.signature)
    (hKL : Kc.fillL = (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2) (hKR : Kc.fillR = (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2)
    (hHO : Kc.HolesOK (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r))
    (j : ℕ) (hj : (𝐬𝐫𝐜)[j]? = some none)
    {e e' : CExpr (𝐐).R.signature} {vbE vbE' : ℕ} {ρE : Equiv.Perm (𝐕)} {oE oE' : ℕ}
    (hH : CtxHole (concTL X) (𝐐).X (Record.tws (𝐂) (𝐊) r) Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE')
    (h1 : vbE' ≤ j) (h2 : j < vbE' + nVars e') :
    ∃ (cA : CExpr (𝐐).R.signature) (vbA q ℓ : ℕ), LegRel LegUp e cA ∧
      (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').2.length = nVars cA ∧
      (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1.length = nVars e' ∧
      (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1[j - vbE']? =
        some (some q) ∧
      ((ℓ, 1), vbA + q) ∈ varLetters cA vbA oE ∧
      addedRank (𝐬𝐫𝐜) j < (Record.bwdLegs (𝐂) (𝐊) r).length ∧
      Record.bwdLegLetter (𝐂) (𝐊) r (addedRank (𝐬𝐫𝐜) j) = (ℓ, 0) := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts (𝐂) (𝐊) hinv hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp (kit_plus_root X (𝐊) r (𝐒𝐭) hwt hcov hroot).2
  obtain ⟨⟨EA, psA⟩, hEA⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (𝐊) r (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) hwt hcov hroot).2
  have hSiteT : ∀ e e' l s t, Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r e e' → e' = .table l s t →
      l = plusTrLabel X (𝐑) := fun e e' l s t hS he =>
    specSite_not_table (𝐂) (𝐄) (𝐊) r (𝐥𝐠) (fun l : ℕ => l = plusTrLabel X (𝐑)) e e' l s t hS he
  have h₀ : VarsInv (𝐐).X (Record.tws (𝐂) (𝐊) r) (𝐋𝐭) (chainOrIsland (𝐢𝐬𝐥)) ([] : List (Fin (𝐐).labels))
      ([] : List (Fin (𝐐).labels)) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2 0 0 :=
    ⟨lenGood_plusWith_outcome X r' hinv hp hcl, ⟨_, _, hE⟩, tablesIn_plusD_outcome X r' hinv hp hcl,
      fun j i _ => by simp⟩
  have hr₀ : PairReach (concTL X) (concReaders X) (textLabelCode (plusTDatum X (𝐑) (𝐱))) (plusAct X (𝐑) (𝐱))
      (fun _ _ _ s => s) (𝐐).X (𝐐).X (Record.tws (𝐂) (𝐊) r) (Record.tws (𝐂) (𝐊) r) (𝐜𝐮) (𝐜𝐮)
      (fun _ _ _ _ _ s => s) [] [] (Record.SpecSite (𝐂) (𝐥𝐠) (𝐊) (𝐄) r) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2
      (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2 1 [] Kc.fillL Kc.fillR 0 0 0 0 0 0 0 0 1 [] := by
    rw [hKL, hKR]; exact .root
  obtain ⟨tbE, tbE', obE, obE', σE, hrE⟩ := pairReach_ctxHole hH hHO hr₀
  obtain ⟨cA, vbA, hLU, hgA, ⟨EcA, pcA, hEcA⟩, hsA, -, hwA⟩ := addedReach_vars hSiteT h₀
    (plusWith_legUp (𝐂) (𝐊) r (𝐒𝐭)) (lenGood_plusWith_addStarts_outcome X r' hinv hp hcl) ⟨_, _, hEA⟩ hrE
  obtain ⟨l1, l2, l3⟩ := pairSites_ok _ _ hgA hEcA
  have hlt : j - vbE' < (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1.length := by
    rw [l2]; exact Nat.sub_lt_left_of_lt_add h1 h2
  have hj2 : (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥) (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2
      (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1[j]? = some none := by
    rw [← hKL, ← hKR]; exact hj
  obtain ⟨pp, hpp, hk', hmem⟩ := kit_addedReaders_ranks X r' hinv hp hcl (𝐋𝐭)
    ((𝐐).code (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms)) j hj2
  have hg := List.getElem?_eq_getElem hlt
  have hsj := hsA (j - vbE') _ hg
  rw [show vbE' + (j - vbE') = j by omega] at hsj
  have hsj' := hsj.symm.trans hpp
  have hrk' : addedRank (𝐬𝐫𝐜) j = addedRank (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥)
      (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1 j := by
    rw [hKL, hKR]; try rfl
  revert hg hsj'
  generalize (pairSites (𝐐).X (Record.tws (𝐂) (𝐊) r) (SpecL (𝐋𝐭)) (chainOrIsland (𝐢𝐬𝐥)) cA e').1[j - vbE'] = o
  intro hg hsj'
  cases o with
  | none => cases hsj'
  | some qv =>
      simp only [Option.map_some, Option.some.injEq] at hsj'
      have hq : qv < nVars cA := l3 _ (List.mem_of_getElem? hg) qv rfl
      have hl1 : ((((Record.bwdLegs (𝐂) (𝐊) r)[addedRank (siteFrom (𝐐).X ((𝐂).plusProgram r.program) (𝐋𝐭) (𝐢𝐬𝐥)
          (Record.plusWith (𝐂) (𝐒𝐭) (𝐊) r).2 (Record.evalWith (𝐂) (𝐄) (𝐊) (𝐒𝐭) r).2).1 j]).1, 1), vbA + qv) ∈
          varLetters cA vbA oE := by
        apply hwA
        · rw [Nat.add_comm, hsj']; exact hmem
        · omega
        · omega
      obtain ⟨hrk, hbl⟩ := bwdLegLetter_of_rank (𝐂) (𝐊) r
        (Record.plusWith (𝐂) (Record.addStarts (𝐂) (𝐊) r (𝐒𝐭)) (𝐊) r).2 _ _ j _ ⟨pp, hpp, hk', hmem⟩
        (fun p' hp' => by rw [hpp] at hp'; cases hp'; exact hmem)
      exact ⟨cA, vbA, qv, _, hLU, l1, l2, hg, hl1, hrk' ▸ hrk, by rw [hrk', hbl]⟩

end Kit

end SymPlGH.Paper.Section14Record
