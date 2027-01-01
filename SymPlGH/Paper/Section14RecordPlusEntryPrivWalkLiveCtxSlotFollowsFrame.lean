module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtx
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesPriv
public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds

/-!
# The typed letters of the common subterms of a matched context (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

Along a context matched along the public flow (`CtxMatch`) the sites keep their source and target letters, so a leaf of
a common subterm has the same right lift in both fillings, at its mapped leaf (`leafInfo_ctx`), and agrees off the sites
(`sameOK_of_leafInfo`). A leaf agreeing off the sites reads and writes the same places at any leaf number. So a typed letter of a letter of a common subterm of the first filling is a typed
letter of its mapped letter in the second (`leafEntry_ctx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)}

/-- **The leaves of a subterm agreeing off the sites agree off the sites.** -/
theorem sameOK_of_leafInfo (outP : CExpr R₀.signature → H) : ∀ (c : CExpr R₀.signature),
    SameOK X X' ws ws' letterCup letterCup' tabF tabF' c → ∀ (ρ : H) (o : ℕ) (e : ℕ × CExpr R₀.signature × H),
      e ∈ leafInfo (outP := outP) ρ c o → SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.1
  | .comp f g, hs, ρ, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with he | he
      · exact sameOK_of_leafInfo outP f hs.1 ρ o e he
      · exact sameOK_of_leafInfo outP g hs.2 ρ _ e he
  | .tensor f g, hs, ρ, o, e, he => by
      simp only [leafInfo, List.mem_append] at he
      rcases he with he | he
      · exact sameOK_of_leafInfo outP f hs.1 _ o e he
      · exact sameOK_of_leafInfo outP g hs.2 ρ _ e he
  | .occ _, hs, ρ, o, e, he | .read _, hs, ρ, o, e, he | .select _, hs, ρ, o, e, he
  | .table _ _ _, hs, ρ, o, e, he | .identity _, hs, ρ, o, e, he | .cup _, hs, ρ, o, e, he
  | .cap _, hs, ρ, o, e, he => by
      simp only [leafInfo, List.mem_singleton] at he
      subst he
      exact hs

section Frame

variable (hlo : X'.letterOf = X.letterOf)
include hlo

/-- **A leaf of a common subterm of a matched context has the same right lift in both fillings**, at its mapped leaf,
and agrees off the sites. -/
theorem leafInfo_ctx {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) :
    ∀ (o o' : ℕ) (e : ℕ × CExpr R₀.signature × H), e ∈ leafInfo (outP := outPC T X ws) ρ K.fillL o →
      K.OffAt o e.1 →
      (K.offMap o o' e.1, e.2.1, e.2.2) ∈ leafInfo (outP := outPC T X' ws') ρ K.fillR o' ∧
        SameOK X X' ws ws' letterCup letterCup' tabF tabF' e.2.1 := by
  induction h with
  | @leaf c vb vb' tb tb' ρ σ hs _ _ =>
      intro o o' e he _
      exact ⟨leafInfo_sameOK hlo c hs ρ o o' e he, sameOK_of_leafInfo _ c hs ρ o e he⟩
  | hole _ =>
      intro o o' e _ hoff
      exact hoff.elim
  | @comp f g vb vb' tb tb' ρ σ _ _ _ ihf ihg =>
      intro o o' e he hoff
      simp only [SiteCtx.fillL, SiteCtx.fillR, leafInfo, List.mem_append] at he ⊢
      rcases he with he | he
      · have hr := leafInfo_range ρ _ _ e he
        rcases hoff with hoff | hoff
        · obtain ⟨h1, h2⟩ := ihf o o' e he hoff
          refine ⟨Or.inl ?_, h2⟩
          simp only [SiteCtx.offMap, if_pos hr.2.1]
          exact h1
        · have := hoff.range; omega
      · have hr := leafInfo_range ρ _ _ e he
        rcases hoff with hoff | hoff
        · have := hoff.range; omega
        · obtain ⟨h1, h2⟩ := ihg (o + leafCount f.fillL) (o' + leafCount f.fillR) e he hoff
          refine ⟨Or.inr ?_, h2⟩
          simp only [SiteCtx.offMap, if_neg (show ¬ e.1 < o + leafCount f.fillL by omega)]
          exact h1
  | @tensor f g vb vb' tb tb' ρ σ _ hg ihf ihg =>
      intro o o' e he hoff
      have hog : outPC T X' ws' g.fillR = outPC T X ws g.fillL := by
        simp only [outPC, (letters_frameMatch hlo (flowMatch_of_ctxMatch hg)).2]
      simp only [SiteCtx.fillL, SiteCtx.fillR, leafInfo, List.mem_append] at he ⊢
      rw [hog]
      rcases he with he | he
      · have hr := leafInfo_range _ _ _ e he
        rcases hoff with hoff | hoff
        · obtain ⟨h1, h2⟩ := ihf o o' e he hoff
          refine ⟨Or.inl ?_, h2⟩
          simp only [SiteCtx.offMap, if_pos hr.2.1]
          exact h1
        · have := hoff.range; omega
      · have hr := leafInfo_range ρ _ _ e he
        rcases hoff with hoff | hoff
        · have := hoff.range; omega
        · obtain ⟨h1, h2⟩ := ihg (o + leafCount f.fillL) (o' + leafCount f.fillR) e he hoff
          refine ⟨Or.inr ?_, h2⟩
          simp only [SiteCtx.offMap, if_neg (show ¬ e.1 < o + leafCount f.fillL by omega)]
          exact h1

end Frame

/-- **A typed letter of a letter of a common subterm of the first filling of a matched context is a typed letter of its
mapped letter in the second filling.** -/
theorem leafEntry_ctx (hlo : X'.letterOf = X.letterOf) {K : SiteCtx R₀.signature} {vb vb' tb tb' : ℕ} {ρ : H}
    {σ : TSel R₀.readerCount}
    (h : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
      vb vb' tb tb' ρ σ) {x : ℕ × ℕ} (hx : K.OffAt 0 x.1) {a : Fin RT.letters}
    (ha : LeafEntry T (inPC T X ws) (outPC T X ws) X ws ρ K.fillL 0 x a) :
    LeafEntry T (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR 0 (K.offMap 0 0 x.1, x.2) a := by
  obtain ⟨e, he, k, hk⟩ := ha
  have hx1 : x.1 = e.1 := leafEntry_offset (outP := outPC T X ws) (ws := ws) (a := a) he
    (hk.imp (fun h => h.1) (fun h => h.1))
  rw [hx1] at hx
  obtain ⟨he', hs⟩ := leafInfo_ctx hlo h 0 0 e he hx
  have hc := leafInfo_leaf (outPC T X ws) ρ K.fillL 0 e he
  obtain ⟨hin, hout, -, -⟩ := sameOK_letters hlo e.2.1 hs
  refine ⟨_, he', k, ?_⟩
  simp only
  rw [runSrc_sameOK hlo e.2.1 hs (fun f g => (hc f g).1) (fun f g => (hc f g).2) e.1 (K.offMap 0 0 e.1),
    runTgt_sameOK hlo e.2.1 hs (fun f g => (hc f g).1) (fun f g => (hc f g).2) e.1 (K.offMap 0 0 e.1),
    inPC, outPC, hin, hout, hx1]
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    rw [List.getElem?_map]
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h1
    have hz1 : z.1.1 = e.1 := leafRunSrc_fst ws e.2.1 e.1 hc z (List.mem_of_getElem? hz)
    rw [hz]
    simp only [Option.map_some, hz1, Nat.sub_self, Nat.zero_add]
  · right
    refine ⟨?_, h2⟩
    rw [List.getElem?_map]
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h1
    have hz1 : z.1.1 = e.1 := leafRunTgt_fst ws e.2.1 e.1 hc z (List.mem_of_getElem? hz)
    rw [hz]
    simp only [Option.map_some, hz1, Nat.sub_self, Nat.zero_add]

end SymPlGH.Paper.Section14Record
