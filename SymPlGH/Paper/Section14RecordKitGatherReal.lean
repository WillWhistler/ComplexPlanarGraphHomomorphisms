module

public import SymPlGH.Paper.Section14RecordKitTransportReal
public import SymPlGH.Paper.Section14RecordKitCorrespondEntrance
public import SymPlGH.Even.Direct.White.WhitePetalFuseTriples
public import SymPlGH.Even.Direct.GatherFuseAddrs
public import SymPlGH.Paper.Section14RecordPlusDatumCatalogue

/-!
# The gather maps are realisable

A recipe on words of letters of the record (old letters and the letters of the strands) whose coupons are realisable
at the words they read is realisable (`Expr.isRealisableMap`): the realisable maps compose in series and in parallel
and contain the identities, cups and caps of such words. Every old coupon of the table is realisable at every pair of
words (at its type, Lemma 14.21; zero elsewhere, `isRealisableMap_oldLabel`), and so is every coupon the fusion writes
(a transport through a string, an adjoint product, a vacuum: `isRealisableMap_fuseAtom`). Hence the gather map of four
optional vacua, the normalization of the four factors, is realisable (`isRealisableMap_gatherExpr`).

Lemma 14.13 (Step 7), the proof of Lemma 14.23 (juxtaposition).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14Record (gatherExpr gatherWords)
open scoped BigOperators

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## Recipes of realisable coupons -/

/-- **Realisable maps compose in series** through a word of letters of the record. -/
theorem IsRealisableMap.seriesRail {U V W : Word} (hV : ∀ a ∈ V, a.1 ∈ railLetters X)
    {M N : List ℕ → List ℕ → (routeLetters X).K.K} (hM : IsRealisableMap X U V M) (hN : IsRealisableMap X V W N) :
    IsRealisableMap X U W fun o i => sumOver (𝕋).alphabet.dim V fun m => N o m * M m i := by
  rcases hM with m | zm
  · rcases hN with n | zn
    · exact Or.inl (RangeMap.series (routeRailCoords X).iso hV m n)
    · refine Or.inr fun o i vo vi => ?_
      show sumOver _ V _ = 0
      rw [sumOver_congr _ V fun m vm => by rw [show N o m = 0 from zn o m vo vm, zero_mul]]
      exact sumOver_zeros _ V
  · refine Or.inr fun o i vo vi => ?_
    show sumOver _ V _ = 0
    rw [sumOver_congr _ V fun m vm => by rw [show M m i = 0 from zm m i vm vi, mul_zero]]
    exact sumOver_zeros _ V

/-- **Realisable maps compose in parallel** on words of letters of the record. -/
theorem IsRealisableMap.parallelRail {U V U' V' : Word} (hU : ∀ a ∈ U, a.1 ∈ railLetters X)
    (hV : ∀ a ∈ V, a.1 ∈ railLetters X) (hU' : ∀ a ∈ U', a.1 ∈ railLetters X)
    (hV' : ∀ a ∈ V', a.1 ∈ railLetters X) {M M' : List ℕ → List ℕ → (routeLetters X).K.K}
    (hM : IsRealisableMap X U V M) (hM' : IsRealisableMap X U' V' M') :
    IsRealisableMap X (U ++ U') (V ++ V')
      fun o i => M (o.take V.length) (i.take U.length) * M' (o.drop V.length) (i.drop U.length) := by
  rcases hM with m | zm
  · rcases hM' with m' | zm'
    · exact Or.inl (RangeMap.parallel (routeRailCoords X).currentLength hU hV hU' hV' m m')
    · exact Or.inr fun o i vo vi => by
        show M _ _ * M' _ _ = 0
        rw [zm' _ _ vo.drop_append vi.drop_append, mul_zero]
  · exact Or.inr fun o i vo vi => by
      show M _ _ * M' _ _ = 0
      rw [zm _ _ vo.take_append vi.take_append, zero_mul]

/-- A recipe reading only words of letters of the record reads words of the letters with coordinates. -/
theorem Expr.onRailLetters_of_addrsIn {ws : WordProgram} :
    ∀ e : Expr, e.AddrsIn ((𝕋).OKAt ws) → e.OnRangeLetters ws (railLetters X)
  | .coupon _ _ _, h => ⟨fun a ha => okRail (h.1 a ha), fun a ha => okRail (h.2 a ha)⟩
  | .identity _, h => fun a ha => okRail (h a ha)
  | .cup _, h => fun a ha => okRail (h a ha)
  | .cap _, h => fun a ha => okRail (h a ha)
  | .comp f g, h => ⟨Expr.onRailLetters_of_addrsIn f h.1, Expr.onRailLetters_of_addrsIn g h.2⟩
  | .tensor f g, h => ⟨Expr.onRailLetters_of_addrsIn f h.1, Expr.onRailLetters_of_addrsIn g h.2⟩
where
  okRail {x : ℕ} (h : (𝕋).RecordLetter x) : x ∈ railLetters X := by
    rcases h with h | rfl | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (by simp)
    · exact List.mem_append_right _ (by simp)

/-- **A recipe of realisable coupons is realisable**: a recipe on words of letters of the record whose coupons are
realisable at the words they read is realisable, with its value (a composite of two terms whose middle words differ
has the value zero). -/
theorem Expr.isRealisableMap (ws : WordProgram) :
    ∀ e : Expr, e.OnRangeLetters ws (railLetters X) →
      e.CouponsAll ws (fun l U V => IsRealisableMap X U V ((𝕋).alphabet.coupon l U V)) →
      IsRealisableMap X (e.src ws) (e.tgt ws) (e.eval (𝕋).alphabet ws)
  | .coupon _ _ _, _, hc => hc
  | .identity w, hl, _ => Or.inl (RangeMap.projector (routeRailCoords X).empty
      (routeRailCoords X).currentLength (routeRailCoords X).projection (ws.word w) hl)
  | .cup w, hl, _ => Or.inl (RangeMap.cup (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (ws.word w) hl)
  | .cap w, hl, _ => Or.inl (RangeMap.cap (routeRailCoords X).empty (routeRailCoords X).currentLength
      (routeRailCoords X).projection (ws.word w) hl)
  | .comp f g, ⟨lf, lg⟩, ⟨cf, cg⟩ => by
      have hf := Expr.isRealisableMap ws f lf cf
      have hg := Expr.isRealisableMap ws g lg cg
      by_cases e : f.tgt ws = g.src ws
      · rw [← e] at hg
        refine (IsRealisableMap.seriesRail lf.ends.2 hf hg).congr_valid fun o i _ _ => ?_
        simp only [Expr.eval, e, ↓reduceIte]
      · exact Or.inr fun o i _ _ => by simp only [Expr.eval, e, ↓reduceIte]
  | .tensor f g, ⟨lf, lg⟩, ⟨cf, cg⟩ =>
      IsRealisableMap.parallelRail lf.ends.1 lf.ends.2 lg.ends.1 lg.ends.2
        (Expr.isRealisableMap ws f lf cf) (Expr.isRealisableMap ws g lg cg)

/-! ## The coupons of the table and of the fusion -/

/-- **Every old coupon of the table is realisable at every pair of words**: at its type (Lemma 14.21), and zero off
its type. -/
theorem isRealisableMap_oldLabel {l : ℕ} (hl : l ∈ (𝕋).oldLabels) (U V : Word) :
    IsRealisableMap X U V ((𝕋).alphabet.coupon l U V) := by
  by_cases h : (U, V) = (routeTableInputs X).couponType l
  · obtain ⟨hU, hV⟩ := Prod.mk.inj h
    rw [hU, hV]
    exact Or.inl (realisable_oldCoupon hl)
  · refine Or.inr fun o i _ _ => ?_
    rw [alphabet_coupon_old hl]
    exact (routeTableInputs X).tableCoupon_offType l hl U V h o i

/-- On the transport label the coupon of the alphabet is the old coupon. -/
theorem alphabet_coupon_transportLabel :
    (𝕋).alphabet.coupon (𝕋).transportLabel = (𝕋).old.coupon (𝕋).transportLabel := by
  obtain ⟨_, hc, hp, hq, hsd⟩ := (𝕋).transportApart
  rw [(𝕋).alphabet_coupon_physical (hsd false).1 (hsd true).1]
  funext U V o i
  simp [physicalAlphabet, hc, hp, hq]

/-- **Every coupon the fusion writes is realisable** at the words it reads: the transport of the current of a vacuum
through a string, the adjoint product of two currents of a bank, the vacuum of a current. -/
theorem isRealisableMap_fuseAtom {ws : WordProgram} {c : ℕ × ℕ × ℕ} (h : (routeExtraction X).FuseAtom ws c) :
    IsRealisableMap X (ws.word c.2.1) (ws.word c.2.2) ((𝕋).alphabet.coupon c.1 (ws.word c.2.1) (ws.word c.2.2)) := by
  rcases h with ⟨s, ω, hω, W, oldW, _, e1, e2, e3, -, -⟩ | ⟨s, ωL, _, ωR, _, e1, -, -⟩ | ⟨s, ω, hω, e1, -, -⟩
  · rw [e1, e2, e3, alphabet_coupon_transportLabel]
    exact isRealisableMap_transportCoupon W _ oldW ((routeExtraction X).letterOld s ω hω)
  · rw [e1]
    exact isRealisableMap_oldLabel ((routeExtraction X).productAdjointOld _ _).1 _ _
  · rw [e1]
    exact isRealisableMap_oldLabel ((𝕋).vacuaOld s ω hω) _ _

/-! ## The gather maps -/

theorem gatherFactorsOK (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    ReplayTable.FoldedExtraction.FactorsOK (𝕋) [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact fun ω e => hR₁ ω (Option.mem_def.mpr e)
  · exact fun ω e => hL₁ ω (Option.mem_def.mpr e)
  · exact fun ω e => hR₂ ω (Option.mem_def.mpr e)
  · exact fun ω e => hL₂ ω (Option.mem_def.mpr e)

variable (X) in
/-- **The gather map of four optional vacua is a recipe on words of old letters and strands.** -/
theorem gatherExpr_onRailLetters (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    (gatherExpr X oR₁ oL₁ oR₂ oL₂).OnRangeLetters (gatherWords X) (railLetters X) :=
  Expr.onRailLetters_of_addrsIn _ ((routeExtraction X).addrsIn_vnormE
    ((routeExtraction X).fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)) _
    (gatherFactorsOK oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂))

variable (X) in
/-- **The gather map of four optional vacua is realisable** (the proof of Lemma 14.23, juxtaposition): the
normalization of the four factors, a recipe of transports, adjoint products and identities. -/
theorem isRealisableMap_gatherExpr (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    IsRealisableMap X ((gatherExpr X oR₁ oL₁ oR₂ oL₂).src (gatherWords X))
      ((gatherExpr X oR₁ oL₁ oR₂ oL₂).tgt (gatherWords X))
      ((gatherExpr X oR₁ oL₁ oR₂ oL₂).eval (𝕋).alphabet (gatherWords X)) := by
  have fits := (routeExtraction X).fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)
  have ok := gatherFactorsOK (X := X) oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂
  have tr := (routeExtraction X).triplesIn_vnormE fits _ ok
  exact Expr.isRealisableMap _ _ (gatherExpr_onRailLetters X oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂)
    (couponsAll_of_triples _ fun c hc => isRealisableMap_fuseAtom (tr c hc))

end Route

end SymPlGH.Paper.Section14RecordKit
