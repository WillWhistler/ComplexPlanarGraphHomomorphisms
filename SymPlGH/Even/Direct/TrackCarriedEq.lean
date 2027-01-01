module

public import SymPlGH.Even.Direct.TrackCarriedNodeP
public import SymPlGH.Even.Direct.DerivedExprTables

/-!
# The forms of the carried positions from the context agree with the decorated replay

See Lemmas 14.34 and 14.36. The forms computed by the programs of the carried positions and their members agree
with the forms of the decorated replay of a recipe datum (`TrackCarriedNodes`, `TrackCarriedLeafK`): at the context of
the runs of a state the ports of a coupon node below the bound on its ports (`couponCarriedT_ctx`,
`couponReadsT_ctx`), the read layers of the strand starts (`startsCarriedT_ctx`, `startReadsT_ctx`), and at an owner
the positions of its leaves with the numbers of variables of their translations at the tables of the expressions
(`ownerCarriedT_eq`, `ownerReadsT_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB tableAddr NodeTablePrograms)
open SymPlGH.Record.Direct.TrackW (ExprTables winAt couponExprW capW spineAt cutsAtT nodeExprCW NodeWindowPrograms
  RecipeTablesOK derivedExprTables)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The context of the runs of a state -/

section Ctx

variable (S : List StrandStart) (p : MacroState)

/-- The coupon carried entries from the context are those of the decorated replay. -/
theorem couponCarriedT_ctx (Bc : ℕ) (row : List (ℕ × Bool)) (hB : ∀ q ∈ row, (ribOccs p q.1).length ≤ Bc) :
    couponCarriedT Bc (runsCtxOf S p) row = couponCarriedW p row := by
  unfold couponCarriedT couponRefsT couponCarriedW
  congr 1
  refine List.flatMap_congr fun q hq => ?_
  rw [occCountT_ctx, rangeBelow, filter_range_lt (hB q hq)]
  exact List.map_congr_left fun j _ => by rw [occT_ctx]

/-- The coupon reads from the context are those of the decorated replay. -/
theorem couponReadsT_ctx (Bc v : ℕ) (hB : ∀ q ∈ (vertexAt p v).2, portLen p q ≤ Bc) :
    couponReadsT Bc (runsCtxOf S p) v (vertexAt p v).2 = couponReadsW p v := by
  unfold couponReadsT couponReadsW
  rw [mapIdx_pair_eq_range _ (0, false), List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  have hsc : (runsCtxOf S p).2.2.1 = sCtxOf p := rfl
  have hmem : (vertexAt p v).2.getD k (0, false) ∈ (vertexAt p v).2 := by
    rw [List.getD_eq_getElem _ _ (List.mem_range.mp hk)]
    exact List.getElem_mem _
  simp only [hsc, portLenT_sCtxOf, rangeBelow, filter_range_lt (hB _ hmem)]
  rfl

/-- The start carried entries from the context are those of the decorated replay. -/
theorem startsCarriedT_ctx (row : List (ℕ × Bool)) (base : ℕ) :
    startsCarriedT (runsCtxOf S p) row base = startsCarriedW p S row base := by
  unfold startsCarriedT startsCarriedW
  have hS : (runsCtxOf S p).2.1 = S := rfl
  rw [hS]
  simp only [startPortT_ctx, occRawT_ctx]
  rfl

/-- The start reads from the context are those of the decorated replay. -/
theorem startReadsT_ctx (v : ℕ) : startReadsT (runsCtxOf S p) v = startReadsW p S v := by
  unfold startReadsT startReadsW
  have hS : (runsCtxOf S p).2.1 = S := rfl
  have hp : (runsCtxOf S p).1 = p := rfl
  rw [hS, hp]
  simp only [startPortT_ctx, startPlaceT_ctx, vertexEndT_ctx]

end Ctx

/-! ## The owners -/

section Owner

/-- **The leaves with their offsets, by their tokens**: the offset of a leaf is the sum over the tokens before it. -/
theorem withOffs_tokens {γ : Type} (nv : Recipe → ℕ) (nvT : Token → ℕ) (F : Recipe → ℕ → List γ)
    (toks : List Token) (h : ∀ t ∈ toks, nvT t = nv (leafExpr t)) :
    (withOffs nv (toks.map leafExpr) 0).flatMap (fun eo => F eo.1 eo.2) =
      (List.range toks.length).flatMap fun k =>
        F (leafExpr (toks.getD k (0, 0, 0, 0))) ((toks.take k).map nvT).sum := by
  rw [withOffs_eq, mapIdx_eq_range _ (leafExpr (0, 0, 0, 0)), List.flatMap_map, List.length_map]
  refine List.flatMap_congr fun k _ => ?_
  rw [List.getD_map, Nat.zero_add, ← List.map_take, List.map_map]
  exact congrArg (F (leafExpr (toks.getD k (0, 0, 0, 0))))
    (congrArg List.sum (List.map_congr_left fun t ht => (h t (List.mem_of_mem_take ht)).symm))

/-- A leaf token of a recipe is the token of a leaf. -/
theorem leafExpr_mem_leavesOf (r : Recipe) {t : Token} (ht : t ∈ leafToks r) : leafExpr t ∈ leavesOf r := by
  rw [leavesOf_eq_toks]
  exact List.mem_map_of_mem ht

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {b : ℕ}
  (P : NodeTablePrograms NT b) (hb : 1 ≤ b)

include P hb in
/-- **The number of variables of a leaf token at the tables is the number of variables of its leaf**, where the tables
agree with the decorated replay at the leaf. -/
theorem nvTokC_eq (Dd : ReplayDeco) (p : MacroState) (c : CarCtx) (hg : c.2.1.Of b Dd p) (r : Recipe)
    (hok : RecipeTablesOK b Dd p c.2.1 r) {t : Token} (ht : t ∈ leafToks r) :
    nvTokC NT b c t = nVars (recipeC NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (leafExpr t)) := by
  unfold nvTokC
  rw [leafToksW_eq P hb hg (serialize_leafExpr r t ht) (recipeTablesOK_leaves hok _ (leafExpr_mem_leavesOf r ht)),
    varCountT_tokens]

include P hb in
/-- **The occurrence of a coupon from the windows of the context is the occurrence of its words**, where the tables
agree with the decorated replay at the coupon: the length of the input word of its coupon and whether it is a decoder
with a leg. -/
theorem occKC_eq_of_agrees (Dd : ReplayDeco) (p : MacroState) (c : CarCtx) (hg : c.2.1.Of b Dd p) {l s t : ℕ}
    (hok : TrackW.CouponAgrees b (Dd.words p) (winAt b c.2.1.wins) (TrackW.nodeAt c.2.1.nodes) (spineAt c.2.1.spines)
      (Dd.raOf p s) (Dd.raOf p t)) :
    occKC NT b c l s t = (NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t))).map fun k =>
      ((R.signature.input k).length, (decoderLeg NT (Dd.words p) l (Dd.raOf p t) k).isSome) := by
  unfold occKC
  rw [hg.ra, TrackW.occPairW_eq P _ _ l _ _ hok.win_s hok.win_t, Option.map_map]
  refine congrArg (fun f => Option.map f _) (funext fun k => ?_)
  simp only [Function.comp_apply]
  rw [TrackW.decLegTN_val, TrackW.decLegT_eq hb _ _ _ _ l _ k hok.node_t hok.win_leg]
  simp [couponInLen]

variable {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  (cw cv : ℕ → List AccTerm) (Pd : DecoProgram) (X : CompressedExpansion R.signature)
  (carries : Fin R.signature.coupons → Bool)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl : ℕ)

/-- **The positions carried by an owner from the context are those of its recipe**, without their members: when the
recipe is typed by segments of one letter each from the empty word, its creators have one member per segment, every
leaf carries its positions from numbers, and the numbers of variables of the leaf tokens are those of the leaves. -/
theorem ownerCarriedT_eq (c : CarCtx) (r : Recipe) (hW : WordsOK NT ws ra cutsAt segs Pd X carries r)
    (hML : MemLens NT ws ra cutsAt segs cw cv r 0 0) (hsrc : r.segSrc segs ra = [])
    (hu : ∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), Pd.len s.1 = 1)
    (hleaf : ∀ e ∈ leavesOf r, ∀ o, passCarriedS NT ws ra cutsAt segs e o =
      leafCarriedK NT.listOne tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c)
        (fun x => lkP.run (c.1.1, x)) b e o)
    (hnv : ∀ t ∈ leafToks r, nvTokC NT b c t = nVars (recipeC NT ws ra cutsAt (leafExpr t))) :
    (passCarried NT ws ra cutsAt segs cw cv Pd r 0 0 []).map Prod.snd = ownerCarriedT NT b lkP heads tl c r := by
  rw [passCarried_snd NT ws ra cutsAt segs cw cv Pd X carries r 0 0 [] hW hML (by rw [hsrc]; rfl) hu,
    passCarriedS_ownerK NT ws ra cutsAt segs tl NT.listOne _ _ _ _ _ b r hleaf 0, leavesOf_eq_toks,
    withOffs_tokens _ (nvTokC NT b c) _ _ hnv]
  rfl

/-- **The members read by the positions carried by an owner from the context are those of its recipe**, when every
leaf reads its members from numbers. -/
theorem ownerReadsT_eq (Dd : ReplayDeco) (p : MacroState) (c : CarCtx) (r : Recipe)
    (hleaf : ∀ e ∈ leavesOf r, passCarriedReads NT Dd p e =
      leafReadsK NT.listOne tl (fun l => decide (l ∈ heads)) (occKC NT b c) (lenC c) (cutsWC c) b e) :
    passCarriedReads NT Dd p r = ownerReadsT NT b heads tl c r := by
  rw [passCarriedReads_ownerK NT tl NT.listOne _ _ _ _ b Dd p r hleaf, leavesOf_eq_toks, List.flatMap_map]
  rfl

end Owner

/-! ## The nodes of the decorated replay -/

section Derived

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) {NT : NodeTables R.signature} (T : ReplayTable K)
  (dd : MacroState → RecipeDatum) (p : MacroState) {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b)
  (Q : NodeWindowPrograms NT b)
  (lkP : Program (MacroState × (ℕ × ℕ)) (ℕ × Bool × Bool) (prodBitEncoding macroStateBits (prodBitEncoding NB NB)) KeyB)
  (heads : List ℕ) (tl Bc : ℕ)

include P hb in
/-- **The positions carried at a node of the decorated replay are those of the program**, without their members: at
the context of the runs at the strand starts of the state, with the tables of the expressions and the cuts of the recipe
datum, when the starts lie inside the words of their ribbons, the rows have distinct ports and one member per segment
whatever the flags of the runs read, the ports of the coupon nodes are below the bound, and every owner carries the
positions of the program. -/
theorem vertexCarriedT_derived (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length)
    (hnd : ∀ v ∈ p.1.2.2, v.2.Nodup)
    (hlen : ∀ v ∈ p.1.2.2, ∀ rd : MacroState → ℕ × Bool → List Bool,
      List.Forall₂ (fun q ms => ms.length = (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).length) v.2
        (nodePortsOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt
          (cwDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
            (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf)
          (cvDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
            (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf) rd p v))
    (hcb : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, (ribOccs p q.1).length ≤ Bc)
    (howner : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      (passCarried NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
        (derivedSegs NT dd p)
        (cwDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf p v)
        (cvDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf p v)
        (compressDeco (derivedProg dd) wrapperAddr p) r 0 0 []).map Prod.snd =
      ownerCarriedT NT b lkP heads tl (runsCtxOf (labelStarts p) p, (derivedExprTables dd b p, (dd p).cuts)) r)
    {v : ℕ} (hv : v < p.1.2.2.length) :
    vertexCarriedT NT b lkP heads tl Bc Q (runsCtxOf (labelStarts p) p, (derivedExprTables dd b p, (dd p).cuts)) v =
      (decoCarriedOf X NT T (derivedDeco NT dd) p (vertexAt p v)).map Prod.snd := by
  have hvm := vertexAt_mem p hv
  unfold decoCarriedOf
  rw [nodeCarried_snd_derived X NT T dd p hst (vertexAt p v) (hnd _ hvm) _ (hlen _ hvm _)]
  unfold vertexCarriedT
  rw [show (runsCtxOf (labelStarts p) p).1 = p from rfl]
  have hex := TrackW.nodeExprCW_eq P hb Q (derivedDeco NT dd) p (derivedExprTables dd b p) T
    (TrackW.derivedExprTables_of NT dd b p) (vertexAt p v) (TrackW.derivedExprTables_vertexOK NT dd b p hvm)
  congr 1
  · have hcb' := hcb _ hvm
    have how := howner _ hvm
    rcases hvx : vertexAt p v with ⟨kind, row⟩
    rw [hvx] at hcb' how
    cases kind with
    | inl l => exact couponCarriedT_ctx (labelStarts p) p Bc row (hcb' l rfl)
    | inr r => exact (how r rfl).symm
  · rw [startsCarriedT_ctx, hex]
    rfl

/-- **The member reads at a node of the decorated replay are those of the program**: as `vertexCarriedT_derived`,
the ports of the coupon nodes below the bound and every owner reading the members of the program. -/
theorem vertexReadsT_derived (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length)
    (hcb : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ∀ q ∈ v.2, portLen p q ≤ Bc)
    (howner : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → passCarriedReads NT (derivedDeco NT dd) p r =
      ownerReadsT NT b heads tl (runsCtxOf (labelStarts p) p, (derivedExprTables dd b p, (dd p).cuts)) r)
    {v : ℕ} (hv : v < p.1.2.2.length) :
    vertexReadsT NT b heads tl Bc (runsCtxOf (labelStarts p) p, (derivedExprTables dd b p, (dd p).cuts)) v =
      nodeCarriedReads NT (derivedDeco NT dd) p v := by
  have hvm := vertexAt_mem p hv
  rw [nodeCarriedReads_derived NT dd p hst v]
  unfold vertexReadsT
  rw [show (runsCtxOf (labelStarts p) p).1 = p from rfl]
  congr 1
  · have hcb' := hcb _ hvm
    have how := howner _ hvm
    have hcr := couponReadsT_ctx (labelStarts p) p Bc v
    rcases hvx : vertexAt p v with ⟨kind, row⟩
    rw [hvx] at hcb' how hcr
    cases kind with
    | inl l => exact hcr (hcb' l rfl)
    | inr r => exact (how r rfl).symm
  · exact startReadsT_ctx (labelStarts p) p v

end Derived

end SymPlGH.Record.Direct.CutGraph
