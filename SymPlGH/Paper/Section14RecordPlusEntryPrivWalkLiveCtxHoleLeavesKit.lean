module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxHoleCoords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsKit
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCoordCarriers

/-!
# The leaves of the holes of the context of the sites at the kit (Section 14.10, Lemma 14.47; Lemma 14.37)

At the kit, a leaf of the second site of a hole of a context of the sites of a record is no cup, a cap on it is on a
rail word of the route, and a table of it is off the transport label (`kit_holeLeaf`): the second site is the island
core of a detached tree read at its bank word, or a fixed tensor read at its outputs. So a turn coordinate of the
second filling with no carrier in a common subterm is carried by a far letter of a strip or a letter of a leaf in a hole
(`kit_holeCoord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open PlanarCounting.Statement (ExactFieldPresentation)

section Kit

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
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X

/-- **A leaf of the second site of a hole of a context of the sites at the kit is no cup, a cap of it is on a rail
word and a table of it is off the transport label.** -/
theorem kit_holeLeaf (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool) (r : Record)
    (hsP : ((evalFrom (𝐂) (𝐄) K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {Kc : SiteCtx (plusDataKit X B V).R.signature} (hC : Record.StripSiteCtx (𝐂) (𝐄) K starts r Kc)
    {RT : RecordDatum (plusDataKit X B V).L} {H : Type} [Group H]
    {TL : LiftedLetters RT (plusDataKit X B V).R.letters H} {Xp : CompressedExpansion (plusDataKit X B V).R.signature}
    {wsp : WordProgram} {ρ : H} {e e' : CExpr (plusDataKit X B V).R.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole TL Xp wsp Kc 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE') {p : ℕ}
    {J : CExpr (plusDataKit X B V).R.signature} (hJ : (p, J) ∈ leavesFrom e' oE') :
    (∀ q, J ≠ .cup q) ∧
      (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (Record.evalProgram (𝐂) (𝐄) K r) q) = true) ∧
      (∀ l s t, J = .table l s t → l ≠ plusTrLabel X 𝐑) := by
  obtain ⟨i, hsi, -, hq, -⟩ := privStripSite_ctxHole (𝐂) (𝐄) K starts slL r hsP hsQ hC hH
  have hleg : ∀ j o a, legPiece ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts i j o a) = true :=
    fun j o a => legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hP : ∀ (q₀ : ℕ × Bool), CExpr.HoleLeaves q₀ (fun l => l ≠ plusTrLabel X 𝐑) e' →
      (∀ q, q = q₀ → railWord (routeRail X) (portWordAt (Record.evalProgram (𝐂) (𝐄) K r) q) = true) →
      (∀ q, J ≠ .cup q) ∧
        (∀ q, J = .cap q → railWord (routeRail X) (portWordAt (Record.evalProgram (𝐂) (𝐄) K r) q) = true) ∧
        (∀ l s t, J = .table l s t → l ≠ plusTrLabel X 𝐑) := by
    intro q₀ hL hR
    have hJL := CExpr.HoleLeaves.leaf hL hJ
    refine ⟨fun q h => ?_, fun q h => ?_, fun l s t h => ?_⟩
    · rw [h] at hJL; exact hJL
    · rw [h] at hJL; exact hR q hJL
    · rw [h] at hJL; exact hJL
  rcases spec_cases (r := r) rfl hsi with ⟨t, w, hx⟩ | ⟨t, s, g, hx⟩ | ⟨t, s, g, hx⟩ <;> rw [hx] at hq
  · simp only [evalNode, evalIsland, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
    obtain ⟨sg, -, c, hc, rfl⟩ := hq
    have hcol : (𝐂).colourLetter sg.1 false = (𝐂).colour sg.1 := by
      simp [PlusCatalogue.colourLetter]
    have hAm : (𝐂).colourLetter sg.1 false ∈ (𝐂).letters := by
      rw [hcol]; exact ((𝐂).colour_mem sg.1).1
    have hAm' := (𝐂).letters_dual _ hAm
    refine hP (((𝐂).leafAddr r.program (((𝐂).colourLetter sg.1 false).1, !((𝐂).colourLetter sg.1 false).2)),
      false) ⟨trivial, readsAt_holeLeaves (𝐂) r.program _ _ _ (hleg 0) 0 _,
        islandCore_holeLeaves _ _ (kitCloseLabel_ne X B V _ _)
          (islandLabel_ne_trLabel X (.cu ((routeTable X 𝐑).L.strand sg.1)))
          (islandLabel_ne_trLabel X (.dp ((routeTable X 𝐑).L.strand sg.1)))
          (fun _ => islandLabel_ne_trLabel X (.sl ((routeTable X 𝐑).L.strand sg.1) []))
          (fun _ => islandLabel_ne_trLabel X (.dl ((routeTable X 𝐑).L.strand sg.1) []))
          hc⟩ ?_
    rintro q rfl
    rw [kit_portWord_pre X B V K r _ ⟨[], (List.append_nil _).symm⟩ _ (leafAddr_lt_len X B V r.program hAm'),
      portWord_leafAddr X B V r.program hAm']
    simp only [railWord, PlusCatalogue.colourLetter, List.isEmpty_cons, Bool.not_false, List.all_cons,
      List.all_nil, Bool.and_true, Bool.true_and]
    exact routeRail_strandLetter X sg.1 _
  · simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨k, -, hk⟩ := hq
    have hL : ∀ q₀ : ℕ × Bool, CExpr.HoleLeaves q₀ (fun l => l ≠ plusTrLabel X 𝐑) e' := fun q₀ => by
      rw [← hk]; exact ⟨readsAt_holeLeaves (𝐂) r.program _ _ _ (hleg 0) 0 _, trivial, trivial⟩
    have h0 := CExpr.HoleLeaves.leaf (hL (0, false)) hJ
    have h1 := CExpr.HoleLeaves.leaf (hL (0, true)) hJ
    refine ⟨fun q h => ?_, fun q h => ?_, fun l s t h => ?_⟩
    · rw [h] at h0; exact h0
    · rw [h] at h0 h1
      exact absurd (h0.symm.trans h1) (by simp)
    · rw [h] at h0; exact h0
  · simp only [evalNode, evalFixed, Option.map_eq_some_iff] at hq
    obtain ⟨k, -, hk⟩ := hq
    have hL : ∀ q₀ : ℕ × Bool, CExpr.HoleLeaves q₀ (fun l => l ≠ plusTrLabel X 𝐑) e' := fun q₀ => by
      rw [← hk]; exact ⟨readsAt_holeLeaves (𝐂) r.program _ _ _ (hleg 0) 0 _, trivial, trivial⟩
    have h0 := CExpr.HoleLeaves.leaf (hL (0, false)) hJ
    have h1 := CExpr.HoleLeaves.leaf (hL (0, true)) hJ
    refine ⟨fun q h => ?_, fun q h => ?_, fun l s t h => ?_⟩
    · rw [h] at h0; exact h0
    · rw [h] at h0 h1
      exact absurd (h0.symm.trans h1) (by simp)
    · rw [h] at h0; exact h0

set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) (routeRail X)
  (plusIslandTableI X B V)
set_option hygiene false in
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
  ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
set_option hygiene false in
local notation "𝐰𝐬" => Record.evalProgram (𝐂) (𝐄) K r
set_option hygiene false in
local notation "𝐓𝐓" => privTabTurns (plusTrLabel X (𝐑)) (coreStripL (𝐤)) (coreLeafL (𝐤)) (𝐰𝐬)

/-- **A turn coordinate of the second filling with no carrier in a common subterm is carried at a strip or a leaf in
a hole** (at the kit): by a far letter `j` of the source side of a strip table, or by a letter `j` of a leaf table of
the second site of a hole of the context of the sites. -/
theorem kit_holeCoord (starts : ℕ → ℕ → ℕ → Bool) (slL : ℕ → Bool) (r : Record)
    (hsP : ((evalFrom (𝐂) (𝐄) K ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome)
    (hsQ : (((𝐂).plusFrom r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    {Kc : SiteCtx (plusDataKit X B V).R.signature} (hC : Record.StripSiteCtx (𝐂) (𝐄) K starts r Kc)
    {RT : RecordDatum (plusDataKit X B V).L} {H : Type} [Group H]
    (TL : LiftedLetters RT (plusDataKit X B V).R.letters H) (Xp : CompressedExpansion (plusDataKit X B V).R.signature)
    (wsp : WordProgram)
    {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) (𝐰𝐬) Kc.fillR = some (E, ps)) {m : ℕ} (hm : m < nTurns (𝐗) (𝐰𝐬) (𝐜𝐮) Kc.fillR)
    (hno : ¬ ∃ x', Kc.OffAtR 0 x'.1 ∧ (x', m) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 ∧
      CarrierAt (𝐗) (𝐰𝐬) (𝐜𝐮) Kc.fillR x') :
    ∃ (e e' : CExpr (plusDataKit X B V).R.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ) (p l : ℕ) (s t : ℕ × Bool),
      CtxHole TL Xp wsp Kc 0 0 1 0 0 e e' vbE vbE' ρE oE oE' ∧ (p, .table l s t) ∈ leavesFrom e' oE' ∧
      (p, .table l s t) ∈ leavesFrom Kc.fillR 0 ∧ l ≠ plusTrLabel X 𝐑 ∧
      ((coreStripL (𝐤) l = true ∧ ∃ j < ((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2,
          ((p, (portWordAt (𝐰𝐬) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0) ∨
        (coreStripL (𝐤) l = false ∧ coreLeafL (𝐤) l = true ∧ ∃ j < (portWordAt (𝐰𝐬) t).length,
          ((p, (portWordAt (𝐰𝐬) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0)) := by
  obtain ⟨x, hxm, hcx⟩ := privCoord_carrier (routeRail X) (𝐰𝐬) Kc.fillR hE m hm
  have hoff : ¬ Kc.OffAtR 0 x.1 := fun h => hno ⟨x, h, hxm, hcx⟩
  obtain ⟨e, e', vbE, vbE', ρE, oE, oE', tbE, hH, hxe, hsubE⟩ :=
    turnLetters_hole TL Xp wsp (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc 0 0 1 0 0 0 x m hxm hoff
  obtain ⟨p, J, tb', hJ, hx, hm', hsub⟩ := mem_turnLetters_leaf (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) e' tbE oE' x m hxe
  obtain ⟨hcup, hcap, htab⟩ := kit_holeLeaf X B V K starts slL r hsP hsQ hC hH hJ
  have hJR := hH.leaf_fillR hJ
  have hin : ∀ y k, (y, k) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) J tb' p →
      (y, k) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 := fun y k hy => hsubE y k (hsub y k hy)
  cases J with
  | cup q => exact absurd rfl (hcup q)
  | cap q =>
      exfalso
      have hw := hcap q rfl
      have hl : ∀ a, readSlots (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
          ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K)
            (conj := starRingEnd (routeLetters X).K.K)) a) = [] := fun a => by
        unfold letterCapOf
        simp [readSlots_castSource, readSlots_castTarget, readSlots]
      have hcp : (𝐗).cap (portWordAt (𝐰𝐬) q) =
          some (wordCap (plusLo X (𝐑) (𝐱)) (letterCapOf (R := plusRD X (𝐑) (𝐱)) (plusLo X (𝐑) (𝐱))
            ((plusCore X (𝐑) (𝐱)).lo_dual_datum (f := rangeSection (routeLetters X).K)
              (conj := starRingEnd (routeLetters X).K.K))) (portWordAt (𝐰𝐬) q)) := by
        show some (wordCapAt _ _ (routeRail X) _) = _
        rw [wordCapAt_of_railWord hw]
      have h0 : turnCoords (𝐗) (𝐜𝐮) (𝐰𝐬) (CExpr.cap (S := (plusRD X (𝐑) (𝐱)).signature) q) = [] := by
        rw [turnCoords_cap_of (letterCup := 𝐜𝐮) hcp]
        exact readSlots_wordCap_of hl (portWordAt (𝐰𝐬) q)
      exact hcx q (by rw [hx]; exact hJR) h0
  | table l s t =>
      have hl := htab l s t rfl
      simp only [turnLetters, List.mem_map] at hm'
      obtain ⟨p', hp', hpx⟩ := hm'
      simp only [Prod.mk.injEq] at hpx
      obtain ⟨-, hmeq⟩ := hpx
      refine ⟨e, e', vbE, vbE', ρE, oE, oE', p, l, s, t, hH, hJ, hJR, hl, ?_⟩
      have hletter : ∀ j, ∀ p'' ∈ (𝐓𝐓) l s t, p''.1 = j → p''.2 = p'.2 →
          ((p, (portWordAt (𝐰𝐬) s).length + j), m) ∈ turnLetters (𝐗) (𝐰𝐬) (𝐜𝐮) (𝐓𝐓) Kc.fillR 0 0 := by
        intro j p'' hp'' h1 h2
        refine hin _ _ ?_
        simp only [turnLetters, List.mem_map]
        exact ⟨p'', hp'', by rw [h1, h2, hmeq]⟩
      unfold privTabTurns at hp' hletter
      rw [if_neg hl] at hp' hletter
      by_cases hs : coreStripL (𝐤) l = true
      · rw [if_pos hs] at hp' hletter
        left
        refine ⟨hs, ?_⟩
        simp only [privStripTurns, List.mem_append, List.mem_map, List.mem_range] at hp' hletter
        generalize hM : ((portWordAt (𝐰𝐬) t).length - (portWordAt (𝐰𝐬) s).length) / 2 = M at hp' hletter ⊢
        rcases hp' with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨i, hi, hletter i (i, i) (Or.inl ⟨i, hi, rfl⟩) rfl rfl⟩
        · refine ⟨M - 1 - j, by omega, hletter (M - 1 - j) (M - 1 - j, 2 * M - 1 - (M - 1 - j))
            (Or.inr (Or.inr (Or.inl ⟨M - 1 - j, by omega, rfl⟩))) rfl (by dsimp only; omega)⟩
        · exact ⟨i, hi, hletter i (i, 2 * M - 1 - i) (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))) rfl rfl⟩
        · refine ⟨M - 1 - j, by omega, hletter (M - 1 - j) (M - 1 - j, M - 1 - j)
            (Or.inl ⟨M - 1 - j, by omega, rfl⟩) rfl (by dsimp only)⟩
      · rw [if_neg hs] at hp' hletter
        by_cases hd : coreLeafL (𝐤) l = true
        · rw [if_pos hd] at hp' hletter
          right
          refine ⟨by simpa using hs, hd, ?_⟩
          simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range] at hp' hletter
          obtain ⟨j, hj, i, hi, rfl⟩ := hp'
          exact ⟨j, hj, hletter j (j, 4 * j + i) ⟨j, hj, i, hi, rfl⟩ rfl rfl⟩
        · rw [if_neg hd] at hp'
          simp at hp'
  | occ _ => simp [turnLetters] at hm'
  | read _ => simp [turnLetters] at hm'
  | select _ => simp [turnLetters] at hm'
  | identity _ => simp [turnLetters] at hm'
  | comp f g => exact absurd rfl ((not_comp_of_mem_leavesFrom e' oE' hJ).1 f g)
  | tensor f g => exact absurd rfl ((not_comp_of_mem_leavesFrom e' oE' hJ).2 f g)

end Kit

end SymPlGH.Paper.Section14Record
