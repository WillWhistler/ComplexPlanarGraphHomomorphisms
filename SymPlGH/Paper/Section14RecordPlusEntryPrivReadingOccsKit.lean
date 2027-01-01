module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingOccs
public import SymPlGH.Paper.Section14RecordZstarGateIslandRoot

/-!
# The sources of the private copies of the occurrences at the kit (Section 14.10; Lemma 14.23, Lemma 14.43)

At the kit of the route, at the starts of the runs, the island sites with the bank start of a covered detached node
send occurrences to occurrences (`kit_island_pairOccs`): the expansion of its tree has its variables in its local
tensors and its island core is built from decoders reading from the empty word. So the sites of the comparison of
`D⁺` with its evaluation do (`kit_pairOccs_siteFrom`), and every reader variable of the evaluation expression is the
private copy of a reader variable of `D⁺` or an added variable (`kit_privVarOf_or_added`).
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

/-- **The island sites of a covered detached node send occurrences to occurrences** at the kit of the route, at the
starts of the runs, for the island sites with the bank start. -/
theorem kit_island_pairOccs (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) {d : ℕ} (c₁ : Fin d) (env : ℕ → Option (CExpr (plusDataKit X 𝐁 𝐕).R.signature)) (i : ℕ) (t : RTree)
    (w : ℕ) (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝒞).NodeCovered r.program K (.detached t w))
    {c c'' : CExpr (plusDataKit X 𝐁 𝐕).R.signature}
    (hc : (𝒞).nodePlus r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K
      (r.exprLegs K) env i (.detached t w) = some c)
    (hc'' : evalIsland (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r i t w =
      some c'') :
    PairOccs c c'' (islandSitesB (kitForced X 𝐁 𝐕) c₁ c c'') := by
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r) with hlg
  have hU := unitsOnly_nodePlus (𝒞) r.program (fun j o a => legOne_stdLegS (𝒞) r.program _ _ i j o a) K
    (r.exprLegs K) env hc
  obtain ⟨m, hm, hinc, -, -, -⟩ := hcov
  obtain ⟨b, mb⟩ := m
  have hmb : mb = false := hK t r.program w (b, mb) hm
  subst hmb
  set s := (𝒞).side (b, false) with hs
  obtain ⟨kincl, hk⟩ := Option.isSome_iff_exists.mp hinc
  have hbank : b ∈ 𝐕.banks s := by
    by_contra hbn
    have h0 : (if b ∈ 𝐕.banks s then keyAt X (routeTyping X) (kitExtra X 𝐁 𝐕) (closureKey X 𝐁 𝐕 s b false)
        (flatLetter 𝐁.wl (b, false)) [colourAt X (routeTyping X) s true, kitColour X s] else none) = some kincl := hk
    rw [if_neg hbn] at h0
    cases h0
  have hwl : (𝒞).wl (b, false) = [((routeExtraction X).vacLetter (𝐕.vacOf b), true)] :=
    𝐕.bankWord s b hbank
  -- the private node
  have hdet : evalDetached (𝒞) 𝐄 K r.program t w = some (s, b, (𝒞).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  have hbw : evalBankWord (𝒞) K r.program t w = (𝒞).wl (b, false) := by simp only [evalBankWord, hm]
  unfold evalIsland at hc''
  rw [hdet, Option.bind_some] at hc''
  obtain ⟨core0, hcore0, rfl⟩ := Option.map_eq_some_iff.mp hc''
  unfold islandCore at hcore0
  obtain ⟨body, hbody, rfl⟩ := Option.map_eq_some_iff.mp hcore0
  rw [hbw]
  -- the public node
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hc
  obtain ⟨incl, ⟨kk, hkk, rfl⟩, one, hone', tm, htm, two, htwo', l, hl, rfl⟩ := hc
  obtain rfl : kincl = kk := Option.some.inj (hk.symm.trans hkk)
  have hsel : Record.fwdOut (𝒞) K r i 0 0 = false := by
    unfold Record.fwdOut
    rw [fwdNode_detached_zero r hi, Bool.false_and]
  have hx : IsBankLeg (lg i 0 0 ((routeExtraction X).vacLetter (𝐕.vacOf b), true)) := by
    unfold IsBankLeg
    simp only [hlg, PlusCatalogue.stdLegS, hsel, Bool.false_eq_true, ↓reduceIte, PlusCatalogue.stdLeg]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hT := stdLegS_detached_colour (𝒞) K r hi hm true
  have hF := stdLegS_detached_colour (𝒞) K r hi hm false
  rw [hwl] at hT hF
  simp only [↓reduceIte, Nat.add_zero, Bool.false_eq_true, List.length_singleton] at hT hF
  have hdecIn : ∀ (l : ℕ) (dk : Fin (plusRD X (routeTyping X) (kitExtra X 𝐁 𝐕)).signature.coupons),
      kitDec X 𝐁 𝐕 l = some dk → (plusRD X (routeTyping X) (kitExtra X 𝐁 𝐕)).signature.input dk = [] := by
    intro l dk h
    obtain ⟨v, -, hk'⟩ := kitDec_eq_some X 𝐁 𝐕 h
    exact (oldAt_words X (routeTyping X) (kitExtra X 𝐁 𝐕) hk').1
  rw [hwl]
  rw [hwl] at hU
  exact occsBack_islandSitesB_detached (𝒞) r.program (kitForced X 𝐁 𝐕) c₁ (lg i 0)
    (legPiece_stdLegS (𝒞) r.program _ _ i 0) kincl (kitForced_inclusion X 𝐁 𝐕 s b hk) _ _ _ hx ⟨_, hT⟩ ⟨_, hF⟩
    _ _ _ _ _ _ _ _ hU
    (DecGood.comp (decGood_table _ _ _) (decGood_islandBody _ (fun l dk h => hdecIn l dk h) _ 0 body hbody)
      (fun _ h => by cases h))

/-- **The sites of the comparison of `D⁺` with its evaluation send occurrences to occurrences at the kit.** -/
theorem kit_pairOccs_siteFrom {d : ℕ} (c₁ : Fin d) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (Lt : ℕ → Prop) (hcov : r.Covered (𝒞) K)
    (hc : (((𝒞).plusFrom r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) (Record.plusD (𝒞) K r)).isSome) :
    PairOccs (Record.plusD (𝒞) K r)
      (Record.evalWith (𝒞) 𝐄 K (Record.runStarts (𝒞) K r) r).2
      (siteFrom (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
        (Record.plusD (𝒞) K r) (Record.evalWith (𝒞) 𝐄 K (Record.runStarts (𝒞) K r) r).2) := by
  have hmemi : ∀ i t w, r.exprs.getD i (.cup 0) = .detached t w → (𝒞).NodeCovered r.program K (.detached t w) := by
    intro i t w hi
    have hlt : i < r.exprs.length := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
      cases hi
    refine hcov _ ?_
    rw [← hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact pairOccs_siteFrom (𝒞) 𝐄 K r _ (islandSitesB (kitForced X 𝐁 𝐕) c₁) (plusDataKit X 𝐁 𝐕).X
    ((𝒞).plusProgram r.program) Lt (r.exprLegs K) (fun i j o a => legOne_stdLegS (𝒞) r.program _ _ i j o a)
    (fun i t w env c c'' hi h1 h2 => kit_island_pairOccs X K hK r c₁ env i t w hi (hmemi i t w hi) h1 h2)
    (plusFrom_root_of_isSome (𝒞) K r _ hc) (evalFrom_root_of_isSome (𝒞) 𝐄 K r _ hc') hE

/-- **A reader variable of the evaluation expression is the private copy of a reader variable of `D⁺` or an added
variable** at the kit, under the sites of the comparison with the bank start. -/
theorem kit_privVarOf_or_added {d : ℕ} (c₁ : Fin d) (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false)
    (r : Record) (Lt : ℕ → Prop) (hcov : r.Covered (𝒞) K)
    (hc : (((𝒞).plusFrom r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hc' : ((evalFrom (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r
      (r.exprLegs K) 0 [] r.exprs).getD r.rootNode none).isSome)
    (hE : (CExpr.expandVars (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) (Record.plusD (𝒞) K r)).isSome)
    {x : ℕ × ℕ} {v : ℕ} (hv : (x, v) ∈ varLetters (Record.evalWith (𝒞) 𝐄 K (Record.runStarts (𝒞) K r) r).2 0 0) :
    (∃ (u : ℕ) (b : Fin (plusDataKit X 𝐁 𝐕).R.letters),
        (CExpr.varKinds (Record.plusD (𝒞) K r))[u]? = some (some b) ∧
        v = Record.privVarOf (siteFrom (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) Lt
          (islandSitesB (kitForced X 𝐁 𝐕) c₁) (Record.plusD (𝒞) K r)
          (Record.evalWith (𝒞) 𝐄 K (Record.runStarts (𝒞) K r) r).2).1 u) ∨
      (siteFrom (plusDataKit X 𝐁 𝐕).X ((𝒞).plusProgram r.program) Lt (islandSitesB (kitForced X 𝐁 𝐕) c₁)
        (Record.plusD (𝒞) K r) (Record.evalWith (𝒞) 𝐄 K (Record.runStarts (𝒞) K r) r).2).1[v]? = some none :=
  privVarOf_or_added_of_occs (kit_pairOccs_siteFrom X c₁ K hK r Lt hcov hc hc' hE)
    (sitesSeparate_siteFrom _ _ Lt (kitForced X 𝐁 𝐕) c₁ _ _) hv

end Kit

end SymPlGH.Paper.Section14Record
