module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingVars
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingSitesAdded

/-!
# The reading invariant along the related expressions (Section 14.10; proof of Lemma 14.23)

Two expressions related off their sites (`Sited`) are read from their roots along the public flow: a pair of subterms
is **reached** (`PairReach`) when it is the pair of roots, or an arm of a composite or a tensor product of related arms
that is reached, at the variables, the turn slots, the word nodes, the leaves, the right lift and the input of that arm.

Being reached is a reading invariant (`readInv_reach`) as soon as every reached composite is not a local tensor read at
once, every reached equal subterm agrees off the sites at the same variables and turn slots, and the flows agree on
every reached site. On top of it a leaf carried to the arm that holds it, through no site, is a leaf invariant
(`leafInv_reach`).

Along a reached pair, the variable invariant passes from the roots (`varsInv_reach`), the turn slots of a subterm read
from an oracle are those of its word nodes (`turnSlice_reach`), its word nodes are word nodes of the root at the
offsets of the pair (`wordNodes_reach`), and the public subterm is reached along the public flow (`subFlow_reach`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Reach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

variable (T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site) in
/-- **A pair of subterms reached from the roots `c₀`, `c₀'`** along the public flow from the right lift `ρ₀` and the
input `σ₀`: the roots, or an arm of a reached composite or tensor product of related arms, at the variables `vb`,
`vb'`, the turn slots `tb`, `tb'`, the word nodes `ob`, `ob'` and the leaves `lo`, `lo'` of the arm, its right lift
and its input along the public flow. -/
inductive PairReach (c₀ c₀' : CExpr R₀.signature) (ρ₀ : H) (σ₀ : TSel R₀.readerCount) :
    CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → H → TSel R₀.readerCount → Prop
  | root : PairReach c₀ c₀' ρ₀ σ₀ c₀ c₀' 0 0 0 0 0 0 0 0 ρ₀ σ₀
  | compL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReach c₀ c₀' ρ₀ σ₀ (.comp f g) (.comp f' g') vb vb' tb tb' ob ob' lo lo' ρ σ →
      Sited Site f f' → Sited Site g g' → PairReach c₀ c₀' ρ₀ σ₀ f f' vb vb' tb tb' ob ob' lo lo' ρ σ
  | compR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReach c₀ c₀' ρ₀ σ₀ (.comp f g) (.comp f' g') vb vb' tb tb' ob ob' lo lo' ρ σ →
      Sited Site f f' → Sited Site g g' →
      PairReach c₀ c₀' ρ₀ σ₀ g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') (ob + nWord f) (ob' + nWord f') (lo + leafCount f) (lo' + leafCount f') ρ
        (flowAt T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  | tensorL {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReach c₀ c₀' ρ₀ σ₀ (.tensor f g) (.tensor f' g') vb vb' tb tb' ob ob' lo lo' ρ σ →
      Sited Site f f' → Sited Site g g' →
      PairReach c₀ c₀' ρ₀ σ₀ f f' vb vb' tb tb' ob ob' lo lo' (permLift (outPC T X ws g) ρ)
        (T.moveSel R₀.readerCount hreaders
          (topCL code act (inPC T X ws) (outPC T X ws) g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inPC T X ws f) (permLift (outPC T X ws g) ρ)) (σ.take (inLen ws f)))
  | tensorR {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount} :
      PairReach c₀ c₀' ρ₀ σ₀ (.tensor f g) (.tensor f' g') vb vb' tb tb' ob ob' lo lo' ρ σ →
      Sited Site f f' → Sited Site g g' →
      PairReach c₀ c₀' ρ₀ σ₀ g g' (vb + nVars f) (vb' + nVars f') (tb + nTurns X ws letterCup f)
        (tb' + nTurns X' ws' letterCup' f') (ob + nWord f) (ob' + nWord f') (lo + leafCount f) (lo' + leafCount f') ρ
        (σ.drop (inLen ws f))

variable (T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site) in
/-- **The reached invariant**: the pair is reached from the roots at some word nodes and leaves. -/
def ReachInv (c₀ c₀' : CExpr R₀.signature) (ρ₀ : H) (σ₀ : TSel R₀.readerCount) (c c' : CExpr R₀.signature)
    (vb vb' tb tb' : ℕ) (ρ : H) (σ : TSel R₀.readerCount) : Prop :=
  ∃ ob ob' lo lo', PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
    c c' vb vb' tb tb' ob ob' lo lo' ρ σ

/-- **Being reached is a reading invariant** when every reached composite of related arms is not a local tensor read
at once, every reached equal subterm agrees off the sites at the same variables and turn slots, and the two flows agree
on every reached site. -/
theorem readInv_reach {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hocc : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        (.comp f g) (.comp f' g') vb vb' tb tb' ob ob' lo lo' ρ σ → Sited Site f f' → Sited Site g g' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hrefl : ∀ {c : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        c c vb vb' tb tb' ob ob' lo lo' ρ σ →
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
        (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
        (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
    (hsite : ∀ {e e' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        e e' vb vb' tb tb' ob ob' lo lo' ρ σ → Site e e' →
      SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ) :
    ReadInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (carries := carries) (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup)
      (letterCup' := letterCup') (tabF := tabF) (tabF' := tabF') (y := y) (y' := y') (t := t) (t' := t')
      (Site := Site)
      (ReachInv T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀) where
  comp := fun hf hg ⟨ob, ob', lo, lo', h⟩ =>
    ⟨hocc h hf hg, ⟨_, _, _, _, .compL h hf hg⟩, ⟨_, _, _, _, .compR h hf hg⟩⟩
  tensor := fun hf hg ⟨ob, ob', lo, lo', h⟩ => ⟨⟨_, _, _, _, .tensorL h hf hg⟩, ⟨_, _, _, _, .tensorR h hf hg⟩⟩
  refl := fun ⟨_, _, _, _, h⟩ => hrefl h
  site := fun hs ⟨_, _, _, _, h⟩ => hsite h hs

/-- **Related roots read from the root lift and input are matched along the public flow**, under the hypotheses of
`readInv_reach`. -/
theorem flowMatch_reach {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hocc : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        (.comp f g) (.comp f' g') vb vb' tb tb' ob ob' lo lo' ρ σ → Sited Site f f' → Sited Site g g' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    (hrefl : ∀ {c : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        c c vb vb' tb tb' ob ob' lo lo' ρ σ →
      SameOK X X' ws ws' letterCup letterCup' tabF tabF' c ∧
        (y.drop vb).take (nVars c) = (y'.drop vb').take (nVars c) ∧
        (t.drop tb).take (nTurns X ws letterCup c) = (t'.drop tb').take (nTurns X' ws' letterCup' c))
    (hsite : ∀ {e e' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        e e' vb vb' tb tb' ob ob' lo lo' ρ σ → Site e e' →
      SiteAt T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF tabF' e e'
        ((y.drop vb).take (nVars e)) ((y'.drop vb').take (nVars e'))
        ((t.drop tb).take (nTurns X ws letterCup e)) ((t'.drop tb').take (nTurns X' ws' letterCup' e')) ρ σ)
    (h₀ : Sited Site c₀ c₀') :
    FlowMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' c₀ c₀'
      0 0 0 0 ρ₀ σ₀ :=
  flowMatch_of_sited (readInv_reach (carries := carries) (tabF' := tabF') (y' := y') (t' := t') hocc hrefl hsite) h₀
    ⟨0, 0, 0, 0, .root⟩

/-! ## Leaves carried off the sites -/

variable (Site) in
/-- **A leaf carried through no site**: the leaf `p` of the first expression, numbered from `o`, at the same place of
an equal subterm as the leaf `p'` of the second, numbered from `o'`, through composites and tensor products of related
arms, no pair on the way a site. -/
inductive LeafPath : CExpr R₀.signature → CExpr R₀.signature → ℕ → ℕ → ℕ → ℕ → Prop
  | refl {c : CExpr R₀.signature} {o o' i : ℕ} : (∀ f g, c ≠ .comp f g) → (∀ f g, c ≠ .tensor f g) → ¬ Site c c →
      i < leafCount c → LeafPath c c o o' (o + i) (o' + i)
  | compL {f g f' g' : CExpr R₀.signature} {o o' p p' : ℕ} : ¬ Site (.comp f g) (.comp f' g') →
      LeafPath f f' o o' p p' → LeafPath (.comp f g) (.comp f' g') o o' p p'
  | compR {f g f' g' : CExpr R₀.signature} {o o' p p' : ℕ} : ¬ Site (.comp f g) (.comp f' g') →
      LeafPath g g' (o + leafCount f) (o' + leafCount f') p p' → LeafPath (.comp f g) (.comp f' g') o o' p p'
  | tensorL {f g f' g' : CExpr R₀.signature} {o o' p p' : ℕ} : ¬ Site (.tensor f g) (.tensor f' g') →
      LeafPath f f' o o' p p' → LeafPath (.tensor f g) (.tensor f' g') o o' p p'
  | tensorR {f g f' g' : CExpr R₀.signature} {o o' p p' : ℕ} : ¬ Site (.tensor f g) (.tensor f' g') →
      LeafPath g g' (o + leafCount f) (o' + leafCount f') p p' → LeafPath (.tensor f g) (.tensor f' g') o o' p p'

theorem LeafPath.not_site {c c' : CExpr R₀.signature} {o o' p p' : ℕ} (h : LeafPath Site c c' o o' p p') :
    ¬ Site c c' := by
  cases h <;> assumption

theorem LeafPath.range {c c' : CExpr R₀.signature} {o o' p p' : ℕ} (h : LeafPath Site c c' o o' p p') :
    o ≤ p ∧ p < o + leafCount c := by
  induction h with
  | refl _ _ _ hi => exact ⟨by omega, by omega⟩
  | compL _ _ ih => simp only [leafCount]; omega
  | compR _ _ ih => simp only [leafCount]; omega
  | tensorL _ _ ih => simp only [leafCount]; omega
  | tensorR _ _ ih => simp only [leafCount]; omega

/-- **A leaf carried through an equal subterm is at the same place of both.** -/
theorem LeafPath.same : ∀ {c : CExpr R₀.signature} {o o' p p' : ℕ}, LeafPath Site c c o o' p p' →
    ∃ i, i < leafCount c ∧ p = o + i ∧ p' = o' + i := by
  intro c
  induction c with
  | comp f g ihf ihg =>
      intro o o' p p' h
      cases h with
      | refl h1 _ _ _ => exact absurd rfl (h1 f g)
      | compL _ h =>
          obtain ⟨i, hi, rfl, rfl⟩ := ihf h
          exact ⟨i, by simp only [leafCount]; omega, rfl, rfl⟩
      | compR _ h =>
          obtain ⟨i, hi, rfl, rfl⟩ := ihg h
          exact ⟨leafCount f + i, by simp only [leafCount]; omega, by omega, by omega⟩
  | tensor f g ihf ihg =>
      intro o o' p p' h
      cases h with
      | refl _ h2 _ _ => exact absurd rfl (h2 f g)
      | tensorL _ h =>
          obtain ⟨i, hi, rfl, rfl⟩ := ihf h
          exact ⟨i, by simp only [leafCount]; omega, rfl, rfl⟩
      | tensorR _ h =>
          obtain ⟨i, hi, rfl, rfl⟩ := ihg h
          exact ⟨leafCount f + i, by simp only [leafCount]; omega, by omega, by omega⟩
  | _ =>
      intro o o' p p' h
      cases h with
      | refl _ _ _ hi => exact ⟨_, hi, rfl, rfl⟩

variable (T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site) in
/-- **The reached leaf invariant**: the pair is reached, and the leaf is carried to it through no site. -/
def LeafReachInv (c₀ c₀' : CExpr R₀.signature) (ρ₀ : H) (σ₀ : TSel R₀.readerCount) (c c' : CExpr R₀.signature)
    (vb vb' tb tb' : ℕ) (ρ : H) (σ : TSel R₀.readerCount) (o o' p p' : ℕ) : Prop :=
  ReachInv T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀ c c' vb vb' tb tb'
    ρ σ ∧ LeafPath Site c c' o o' p p'

/-- **A leaf carried through no site to a reached pair is a leaf invariant.** -/
theorem leafInv_reach (c₀ c₀' : CExpr R₀.signature) (ρ₀ : H) (σ₀ : TSel R₀.readerCount) :
    LeafInv (T := T) (hreaders := hreaders) (code := code) (act := act) (couponOutL := couponOutL)
      (X := X) (X' := X') (ws := ws) (ws' := ws') (letterCup := letterCup) (letterCup' := letterCup') (tabF := tabF)
      (y := y) (t := t) (Site := Site)
      (ReachInv T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀)
      (LeafReachInv T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀) where
  inv := fun h => h.1
  comp := fun hf hg ⟨⟨ob, ob', lo, lo', h⟩, hp⟩ => by
    cases hp with
    | refl h1 _ _ _ => exact absurd rfl (h1 _ _)
    | compL _ hp => exact Or.inl ⟨⟨_, _, _, _, .compL h hf hg⟩, hp⟩
    | compR _ hp => exact Or.inr ⟨⟨_, _, _, _, .compR h hf hg⟩, hp⟩
  tensor := fun hf hg ⟨⟨ob, ob', lo, lo', h⟩, hp⟩ => by
    cases hp with
    | refl _ h2 _ _ => exact absurd rfl (h2 _ _)
    | tensorL _ hp => exact Or.inl ⟨⟨_, _, _, _, .tensorL h hf hg⟩, hp⟩
    | tensorR _ hp => exact Or.inr ⟨⟨_, _, _, _, .tensorR h hf hg⟩, hp⟩
  refl := fun h => h.2.same
  site := fun hs h => h.2.not_site hs

/-! ## Along a reached pair -/

/-- **The variable invariant passes from the roots to every reached pair**, when no site has a private table outside
`L`. -/
theorem varsInv_reach {Lt : ℕ → Prop} {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (h₀ : VarsInv X ws Lt special y y' c₀ c₀' 0 0)
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    VarsInv X ws Lt special y y' c c' vb vb' := by
  induction h with
  | root => exact h₀
  | compL _ hf _ ih => exact (varsInv_comp hSiteT hf ih).1
  | compR _ hf _ ih => exact (varsInv_comp hSiteT hf ih).2
  | tensorL _ _ _ ih => exact (varsInv_tensor ih).1
  | tensorR _ _ _ ih => exact (varsInv_tensor ih).2

/-- **The word nodes of a reached pair are word nodes of the roots**, at the word nodes and leaves of the pair. -/
theorem wordNodes_reach {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    (∀ e ∈ wordNodesFrom c ob lo, e ∈ wordNodesFrom c₀ 0 0) ∧
      ∀ e ∈ wordNodesFrom c' ob' lo', e ∈ wordNodesFrom c₀' 0 0 := by
  induction h with
  | root => exact ⟨fun e he => he, fun e he => he⟩
  | compL _ _ _ ih =>
      exact ⟨fun e he => ih.1 e (List.mem_append_left _ he), fun e he => ih.2 e (List.mem_append_left _ he)⟩
  | compR _ _ _ ih =>
      exact ⟨fun e he => ih.1 e (List.mem_append_right _ he), fun e he => ih.2 e (List.mem_append_right _ he)⟩
  | tensorL _ _ _ ih =>
      exact ⟨fun e he => ih.1 e (List.mem_append_left _ he), fun e he => ih.2 e (List.mem_append_left _ he)⟩
  | tensorR _ _ _ ih =>
      exact ⟨fun e he => ih.1 e (List.mem_append_right _ he), fun e he => ih.2 e (List.mem_append_right _ he)⟩

/-- **The turn slots of a reached pair read from two oracles** are the turn tuples of the oracles at the word nodes of
the pair, the oracles fitting there, when the turn tuples are read from the oracles at the roots and the oracles fit
the roots. -/
theorem turnSlice_reach {RA RA' : RecordDatum L} {hr : ∀ a, RA.readerCount a ≤ d} {hr' : ∀ a, RA'.readerCount a ≤ d}
    {A : SelAlg RA} {A' : SelAlg RA'} {O : ℕ → A.Sel} {O' : ℕ → A'.Sel}
    {Q : CExpr R₀.signature → A.Sel → Prop} {Q' : CExpr R₀.signature → A'.Sel → Prop}
    {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (ht : t = oracleTurns hr A O c₀ 0) (ht' : t' = oracleTurns hr' A' O' c₀' 0)
    (hfit : OracleFits (turnCoords X letterCup ws) A O Q c₀ 0)
    (hfit' : OracleFits (turnCoords X' letterCup' ws') A' O' Q' c₀' 0)
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    ((t.drop tb).take (nTurns X ws letterCup c) = oracleTurns hr A O c ob ∧
        OracleFits (turnCoords X letterCup ws) A O Q c ob) ∧
      ((t'.drop tb').take (nTurns X' ws' letterCup' c') = oracleTurns hr' A' O' c' ob' ∧
        OracleFits (turnCoords X' letterCup' ws') A' O' Q' c' ob') := by
  have hlen : ∀ (c : CExpr R₀.signature) (ob : ℕ), OracleFits (turnCoords X letterCup ws) A O Q c ob →
      (oracleTurns hr A O c ob).length = nTurns X ws letterCup c := fun c ob hc => by
    rw [length_oracleTurns hr c ob hc]; exact (length_wordCoords ws c).symm
  have hlen' : ∀ (c : CExpr R₀.signature) (ob : ℕ), OracleFits (turnCoords X' letterCup' ws') A' O' Q' c ob →
      (oracleTurns hr' A' O' c ob).length = nTurns X' ws' letterCup' c := fun c ob hc => by
    rw [length_oracleTurns hr' c ob hc]; exact (length_wordCoords ws' c).symm
  suffices H : (∃ rest, t.drop tb = oracleTurns hr A O c ob ++ rest) ∧
      OracleFits (turnCoords X letterCup ws) A O Q c ob ∧
      (∃ rest, t'.drop tb' = oracleTurns hr' A' O' c' ob' ++ rest) ∧
      OracleFits (turnCoords X' letterCup' ws') A' O' Q' c' ob' by
    obtain ⟨⟨r, hr1⟩, hf, ⟨r', hr1'⟩, hf'⟩ := H
    refine ⟨⟨?_, hf⟩, ⟨?_, hf'⟩⟩
    · rw [hr1, ← hlen c ob hf, List.take_left' rfl]
    · rw [hr1', ← hlen' c' ob' hf', List.take_left' rfl]
  induction h with
  | root => exact ⟨⟨[], by simp [ht]⟩, hfit, ⟨[], by simp [ht']⟩, hfit'⟩
  | @compL f g f' g' vb vb' tb tb' ob ob' lo lo' ρ σ _ _ _ ih =>
      obtain ⟨⟨r, hr1⟩, hf, ⟨r', hr1'⟩, hf'⟩ := ih
      exact ⟨⟨oracleTurns hr A O g (ob + nWord f) ++ r, by rw [hr1]; simp only [oracleTurns, List.append_assoc]⟩,
        hf.1, ⟨oracleTurns hr' A' O' g' (ob' + nWord f') ++ r', by rw [hr1']; simp only [oracleTurns,
          List.append_assoc]⟩, hf'.1⟩
  | @compR f g f' g' vb vb' tb tb' ob ob' lo lo' ρ σ _ _ _ ih =>
      obtain ⟨⟨r, hr1⟩, hf, ⟨r', hr1'⟩, hf'⟩ := ih
      refine ⟨⟨r, ?_⟩, hf.2, ⟨r', ?_⟩, hf'.2⟩
      · rw [← List.drop_drop, hr1]
        simp only [oracleTurns, List.append_assoc]
        rw [← hlen f ob hf.1, List.drop_left]
      · rw [← List.drop_drop, hr1']
        simp only [oracleTurns, List.append_assoc]
        rw [← hlen' f' ob' hf'.1, List.drop_left]
  | @tensorL f g f' g' vb vb' tb tb' ob ob' lo lo' ρ σ _ _ _ ih =>
      obtain ⟨⟨r, hr1⟩, hf, ⟨r', hr1'⟩, hf'⟩ := ih
      exact ⟨⟨oracleTurns hr A O g (ob + nWord f) ++ r, by rw [hr1]; simp only [oracleTurns, List.append_assoc]⟩,
        hf.1, ⟨oracleTurns hr' A' O' g' (ob' + nWord f') ++ r', by rw [hr1']; simp only [oracleTurns,
          List.append_assoc]⟩, hf'.1⟩
  | @tensorR f g f' g' vb vb' tb tb' ob ob' lo lo' ρ σ _ _ _ ih =>
      obtain ⟨⟨r, hr1⟩, hf, ⟨r', hr1'⟩, hf'⟩ := ih
      refine ⟨⟨r, ?_⟩, hf.2, ⟨r', ?_⟩, hf'.2⟩
      · rw [← List.drop_drop, hr1]
        simp only [oracleTurns, List.append_assoc]
        rw [← hlen f ob hf.1, List.drop_left]
      · rw [← List.drop_drop, hr1']
        simp only [oracleTurns, List.append_assoc]
        rw [← hlen' f' ob' hf'.1, List.drop_left]

/-- **A subterm reached along the flow from a subterm reached along the flow is reached.** -/
theorem SubFlow.trans {e₂ e₁ c : CExpr R₀.signature} {vb₂ tb₂ o₂ vb₁ tb₁ o₁ vb tb o : ℕ} {ρ₂ ρ₁ ρ : H}
    {σ₂ σ₁ σ : TSel R₀.readerCount}
    (h₂ : SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t
      e₂ vb₂ tb₂ o₂ ρ₂ σ₂ e₁ vb₁ tb₁ o₁ ρ₁ σ₁)
    (h₁ : SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t
      e₁ vb₁ tb₁ o₁ ρ₁ σ₁ c vb tb o ρ σ) :
    SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t
      e₂ vb₂ tb₂ o₂ ρ₂ σ₂ c vb tb o ρ σ := by
  induction h₁ with
  | here => exact h₂
  | compL hor _ ih => exact .compL hor ih
  | compR hor _ ih => exact .compR hor ih
  | tensorL _ ih => exact .tensorL ih
  | tensorR _ ih => exact .tensorR ih

/-- **The public subterm of a reached pair is reached along the public flow**, every reached composite of related arms
not a local tensor read at once. -/
theorem subFlow_reach {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H} {σ₀ : TSel R₀.readerCount}
    (hocc : ∀ {f g f' g' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount},
      PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
        (.comp f g) (.comp f' g') vb vb' tb tb' ob ob' lo lo' ρ σ → Sited Site f f' → Sited Site g g' →
      (occReadNode carries f g || occReadLeg carries f g) = false)
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    SubFlow T hreaders code act (inPC T X ws) (outPC T X ws) X ws letterCup couponOutL tabF carries y t
      c vb tb lo ρ σ c₀ 0 0 0 ρ₀ σ₀ := by
  induction h with
  | root => exact .here
  | compL hp hf hg ih => exact SubFlow.trans (.compL (hocc hp hf hg) .here) ih
  | compR hp hf hg ih => exact SubFlow.trans (.compR (hocc hp hf hg) .here) ih
  | tensorL _ _ _ ih => exact SubFlow.trans (.tensorL .here) ih
  | tensorR _ _ _ ih => exact SubFlow.trans (.tensorR .here) ih

end Reach


/-! ## The sources along a reached pair -/

section Src

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {X : CompressedExpansion S} {ws : WordProgram}
  {Lt : ℕ → Prop} {special : CExpr S → CExpr S → List (Option ℕ) × List (Option (Fin d))}

/-- **The sources `s` of a pair of subterms stand in the sources `src` of the roots**, the private variables of the
pair from `vb'` and the public ones from `vb`. -/
def SrcIn (src s : List (Option ℕ)) (vb vb' : ℕ) : Prop :=
  ∀ (j : ℕ) (o : Option ℕ), s[j]? = some o → src[vb' + j]? = some (o.map (· + vb))

theorem srcIn_cat {src : List (Option ℕ)} {a b : List (Option ℕ) × List (Option (Fin d))} {vb vb' : ℕ}
    (h : SrcIn src (catSites a b).1 vb vb') :
    SrcIn src a.1 vb vb' ∧ SrcIn src b.1 (vb + a.2.length) (vb' + a.1.length) := by
  refine ⟨fun j o hj => ?_, fun j o hj => ?_⟩
  · have hlt : j < a.1.length := (List.getElem?_eq_some_iff.mp hj).1
    exact h j o (by simp only [catSites]; rw [List.getElem?_append_left hlt]; exact hj)
  · have h1 := h (a.1.length + j) (o.map (· + a.2.length)) (by
      simp only [catSites, shiftSrc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, hj]
      rfl)
    rw [show vb' + a.1.length + j = vb' + (a.1.length + j) by omega, h1]
    cases o <;> simp [Nat.add_comm, Nat.add_left_comm]

theorem srcIn_refl_arms {src : List (Option ℕ)} {f g : CExpr S} (na nb : ℕ)
    (hr : reflSrc X ws f = (List.range na).map some) (hg : reflSrc X ws g = (List.range nb).map some)
    (hc : reflSrc X ws (.comp f g) = (List.range (na + nb)).map some ∨
      reflSrc X ws (.tensor f g) = (List.range (na + nb)).map some)
    {vb vb' : ℕ} (h : SrcIn src ((List.range (na + nb)).map some) vb vb') :
    SrcIn src (reflSrc X ws f) vb vb' ∧ SrcIn src (reflSrc X ws g) (vb + na) (vb' + na) := by
  have hcat := refl_catSites (d := 0) na nb
  have h' : SrcIn src (catSites (((List.range na).map some : List (Option ℕ)),
      (List.replicate na none : List (Option (Fin 0)))) ((List.range nb).map some, List.replicate nb none)).1
      vb vb' := by rw [hcat]; exact h
  obtain ⟨h1, h2⟩ := srcIn_cat h'
  simp only [List.length_replicate, List.length_map, List.length_range] at h2
  exact ⟨hr ▸ h1, hg ▸ h2⟩

theorem reflSrc_eq_range {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) : reflSrc X ws c = (List.range (nVars c)).map some := by
  rw [reflSrc, length_vars_of_expandVars hE]

/-- **The sources pass to the arms of related composites.** -/
theorem srcIn_comp {Site : CExpr S → CExpr S → Prop} (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l)
    {src : List (Option ℕ)} {y y' : List (Fin d)} {f g f' g' : CExpr S}
    (hf : Sited Site f f') {vb vb' : ℕ} (hV : VarsInv X ws Lt special y y' (.comp f g) (.comp f' g') vb vb')
    (h : SrcIn src (pairSites X ws (SpecL Lt) special (.comp f g) (.comp f' g')).1 vb vb') :
    SrcIn src (pairSites X ws (SpecL Lt) special f f').1 vb vb' ∧
      SrcIn src (pairSites X ws (SpecL Lt) special g g').1 (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, -⟩ := hV
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_comp_arms hE
  by_cases he : CExpr.comp f g = .comp f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.comp.inj he
    rw [pairSites_eq] at h ⊢
    rw [pairSites_eq]
    have hn : nVars (CExpr.comp f g) = nVars f + nVars g := nVars_comp_sites f g
    rw [reflSrc_eq_range hE, hn] at h
    exact srcIn_refl_arms (nVars f) (nVars g) (reflSrc_eq_range hEf) (reflSrc_eq_range hEg)
      (Or.inl (by rw [reflSrc_eq_range hE, hn])) h
  have hs : ¬ SpecL Lt (CExpr.comp f g) (.comp f' g') := by
    rintro ⟨l, s, t, e, hb, hl⟩
    obtain ⟨rfl, rfl⟩ := CExpr.comp.inj hb
    cases hf with
    | refl => exact hl hT.1
    | site hS => exact hl (hSiteT _ _ l s t hS rfl)
  obtain ⟨h1, -⟩ := lenGood_comp_ne he hs hg
  rw [pairSites_comp_ne he hs] at h
  obtain ⟨k1, k2⟩ := srcIn_cat h
  obtain ⟨l1, l2, -⟩ := pairSites_ok f f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨k1, k2⟩

/-- **The sources pass to the arms of related tensor products.** -/
theorem srcIn_tensor {src : List (Option ℕ)} {y y' : List (Fin d)} {f g f' g' : CExpr S} {vb vb' : ℕ}
    (hV : VarsInv X ws Lt special y y' (.tensor f g) (.tensor f' g') vb vb')
    (h : SrcIn src (pairSites X ws (SpecL Lt) special (.tensor f g) (.tensor f' g')).1 vb vb') :
    SrcIn src (pairSites X ws (SpecL Lt) special f f').1 vb vb' ∧
      SrcIn src (pairSites X ws (SpecL Lt) special g g').1 (vb + nVars f) (vb' + nVars f') := by
  obtain ⟨hg, ⟨E, ps, hE⟩, hT, -⟩ := hV
  obtain ⟨⟨Ef, pf, hEf⟩, ⟨Eg, pg, hEg⟩⟩ := expandVars_tensor_arms hE
  by_cases he : CExpr.tensor f g = .tensor f' g'
  · obtain ⟨rfl, rfl⟩ := CExpr.tensor.inj he
    rw [pairSites_eq] at h ⊢
    rw [pairSites_eq]
    have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := nVars_tensor_sites f g
    rw [reflSrc_eq_range hE, hn] at h
    exact srcIn_refl_arms (nVars f) (nVars g) (reflSrc_eq_range hEf) (reflSrc_eq_range hEg)
      (Or.inr (by rw [reflSrc_eq_range hE, hn])) h
  have hs : ¬ SpecL Lt (CExpr.tensor f g) (.tensor f' g') := by
    rintro ⟨l, s, t, e, hb, -⟩
    cases hb
  obtain ⟨h1, -⟩ := lenGood_tensor_ne he hs hg
  rw [pairSites_tensor_ne he hs] at h
  obtain ⟨k1, k2⟩ := srcIn_cat h
  obtain ⟨l1, l2, -⟩ := pairSites_ok f f' h1 hEf
  rw [l1, l2] at k2
  exact ⟨k1, k2⟩

end Src

section SrcReach

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t : List (Fin d)} {Site : CExpr R₀.signature → CExpr R₀.signature → Prop}

/-- **The sources of a reached pair stand in the sources of the roots**, at its variables. -/
theorem srcIn_reach {Lt : ℕ → Prop}
    {special : CExpr R₀.signature → CExpr R₀.signature → List (Option ℕ) × List (Option (Fin d))}
    (hSiteT : ∀ e e' l s t, Site e e' → e' = .table l s t → Lt l) {c₀ c₀' : CExpr R₀.signature} {ρ₀ : H}
    {σ₀ : TSel R₀.readerCount} (h₀ : VarsInv X ws Lt special y y' c₀ c₀' 0 0)
    {c c' : CExpr R₀.signature} {vb vb' tb tb' ob ob' lo lo' : ℕ} {ρ : H} {σ : TSel R₀.readerCount}
    (h : PairReach T hreaders code act couponOutL X X' ws ws' letterCup letterCup' tabF y t Site c₀ c₀' ρ₀ σ₀
      c c' vb vb' tb tb' ob ob' lo lo' ρ σ) :
    SrcIn (pairSites X ws (SpecL Lt) special c₀ c₀').1 (pairSites X ws (SpecL Lt) special c c').1 vb vb' := by
  induction h with
  | root => intro j o hj; simpa using hj
  | compL hp hf _ ih => exact (srcIn_comp hSiteT hf (varsInv_reach hSiteT h₀ hp) ih).1
  | compR hp hf _ ih => exact (srcIn_comp hSiteT hf (varsInv_reach hSiteT h₀ hp) ih).2
  | tensorL hp _ _ ih => exact (srcIn_tensor (varsInv_reach hSiteT h₀ hp) ih).1
  | tensorR hp _ _ ih => exact (srcIn_tensor (varsInv_reach hSiteT h₀ hp) ih).2

end SrcReach

end SymPlGH.Paper.Section14Record
