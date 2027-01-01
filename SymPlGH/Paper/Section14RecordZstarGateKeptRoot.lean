module

public import SymPlGH.Paper.Section14RecordZstarGateIslandRoot
public import SymPlGH.Paper.Section14RecordZstarGatePrivKept

/-!
# Every kept reader of the private expression has a root, at the kit (Section 14.10,
Lemma 14.46; Lemma 14.37)

At the kit of the route, at the starts of the runs, the evaluation expression of a covered record with backward words
reads and selects well with its kept selections forward for the sites of the comparison with `D⁺` (`nodeInv_root`,
the fixed tensors by `fixed_legs_stdLegS`, the detached trees by `kit_nodeInv_detached`). So every kept reader of the
private expression has a root (`kit_hkept_root`), the hypothesis of `privCompatible_of_zsGate_kept`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)


local notation "𝐁" => routeBlocks X
local notation "𝐕" => routeBanks X
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X 𝐁 𝐕))
  ((plusCore X (routeTyping X) (kitExtra X 𝐁 𝐕)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X 𝐁 𝐕)

/-- **Every kept reader of the private expression has a root** at the kit of the route, at the starts of the runs:
for the sites of the comparison of `D⁺` with the evaluation expression of a covered record with backward words, every
private variable kept at a letter of a reader or a selection is the letter of a kept reader with a root
(`KKeptAt`). -/
theorem kit_hkept_root (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record)
    (hb : Backward r.program) (hcov : r.Covered (𝒞) K) (more : WordProgram) (L : ℕ → Prop) {d : ℕ} (c₁ : Fin d)
    {c c' : CExpr (plusDataKit X 𝐁 𝐕).R.signature}
    (hc : ((𝒞).plusFrom r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some c)
    (hc' : (evalFrom (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none = some c')
    (hE : (CExpr.expandVars (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) c).isSome)
    {E : Σ u v, OExpr (plusRD X (routeTyping X) (kitExtra X 𝐁 𝐕)).signature u v} {ps : List ℕ}
    (hE' : CExpr.expandVars (𝐗) ((𝒞).plusProgram r.program ++ more) c' = some (E, ps)) :
    ∀ (j : ℕ) (x : ℕ × ℕ),
      (siteFrom (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) L (islandSitesB (kitForced X 𝐁 𝐕) c₁) c c').1[j]? ≠
        some none →
      (x, j) ∈ varLetters c' 0 0 → ∃ e, KKeptAt (routeRail X) ((𝒞).plusProgram r.program ++ more) c' e x := by
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r) with hlg
  have hob : ∀ a : Letter, plusOb (X := X) (B := 𝐁) (V := 𝐕) ((plusDataKit X 𝐁 𝐕).X.letterOf a) = a.2 :=
    fun a => plusOb_lo a
  have hinv := nodeInv_root (𝒞) 𝐄 K lg (islandSitesB (kitForced X 𝐁 𝐕) c₁)
    (wsE := (𝒞).plusProgram r.program ++ more) (ob := plusOb (X := X) (B := 𝐁) (V := 𝐕))
    (rootK := KRootKind (X := X) (B := 𝐁) (V := 𝐕)) hob r (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) L
    (r.exprLegs K)
    (fun i t sl gl k he hk => by
      obtain ⟨h1, h2⟩ := fixed_legs_stdLegS (𝒞) K r hob more he hk
      exact ⟨h1, Or.inl ⟨k, rfl⟩, h2⟩)
    (fun i t w env c c'' hi hc hc'' => by
      have hlt : i < r.exprs.length := by
        by_contra h
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
        cases hi
      exact kit_nodeInv_detached X K hK r hb more c₁ env i t w hi (hcov _ (by
        rw [← hi, List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)) hc hc'')
    hc hc' hE
  have hrootK : ∀ d, KRootKind (X := X) (B := 𝐁) (V := 𝐕) d → isAtomL d = true ∧ ∀ a, d ≠ .read a := by
    rintro d (⟨kk, rfl⟩ | ⟨l, s, t, rfl, -⟩) <;> exact ⟨rfl, fun _ h => by cases h⟩
  refine kit_hkept (rail := routeRail X) (fun a ha => plusSm_of_routeRail X _ _ a ha) c' hE' _ ?_ ?_ ?_
  · intro o a hm
    exact rdShapeAt_of_rdGood (X := 𝐗) hrootK hinv.1 (letTyped_of_expandVars (𝐗) _ c' hE') 0 o a hm
  · intro o ls hm a hf
    have := freeSelects_nil_of_selGood hinv.2.1 0 o [a] hf
    cases this
  · intro o ls j' v hm hv' hk'
    obtain ⟨b, hb', hob'⟩ := hinv.2.2.2 0 0 o ls j' v hm hv' (by simpa using hk')
    exact ⟨b, hb', hob'⟩

end Kit

end SymPlGH.Paper.Section14Record
