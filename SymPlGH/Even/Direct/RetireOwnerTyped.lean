module

public import SymPlGH.Even.Direct.RetireStepLabels
public import SymPlGH.Even.Direct.JunctionOwnerLabels
public import SymPlGH.Even.Direct.TerminalStrands
public import SymPlGH.Even.Direct.White.WhitePetalFuseLabels

/-!
# The owner of a retired root tree is typed by the labels of its ports

Lemma 14.34 (an owner recipe has empty source and target equal to the
concatenation of its ordered port words), Lemma 14.37 (the coupons of the enlarged island
recipe), Lemma 14.34 (the strands of a recipe), Lemma 14.22.

A recipe is typed by labels from `S` to `Tg` (`Expr.TypedFrom`) when a labelling of its word occurrences is typed with
source `S` and target `Tg`; an owner is typed by the labels `P` of its ports when its recipe is typed from the empty
word to `P` (`ownerTyped_iff_typedFrom`). Typings compose along composites and tensor products, and identities, caps
and tables give the typings of their words (`Expr.TypedFrom.comp`, `Expr.TypedFrom.tensor`, `typedFrom_identity`,
`typedFrom_cap`, `typedFrom_coupon`).

The owner of a retired root tree is typed by the labels of its contour ports (`RootTree.owner_ownerTyped`): the rails of
the enlarged recipe carry one recipe-internal segment `d` and its dual (a strand meeting no port), the far words of the
strips the labels of their two contour ports, which are duals of each other when the two `Y` ribbons of every strip
carry one replay (`StripLabels`), and the decoders the labels of their inputs. The tables continue these labels by their
sources (`IslandTables`: the unit and the split of the enlarged COPY by `cuSrc` and `dpSrc`, the enlarged strip by the
cup of its far word, `slLetterSrc`, the leaf by its input word; the closure, the decoders and the vacuum start their
letters). So the retirement keeps the owner labels (`ReplayTable.retireState_ownerLabels`). The tables of the route are
such tables (`islandTables_tableSrcAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Typings from a source to a target -/

/-- The dual labels at an index in range are the mirrored dual labels. -/
theorem getElem?_dualLabels (l : List LabelSeg) {i : ℕ} (hi : i < l.length) :
    (dualLabels l)[i]? = (l[l.length - 1 - i]?).map LabelSeg.dual := by
  rw [dualLabels, List.getElem?_reverse (by simpa using hi), List.length_map, List.getElem?_map]

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **A recipe typed by labels from `S` to `Tg`** (Lemma 14.34): a labelling of its word occurrences, typed, with source
`S` and target `Tg`. -/
abbrev TypedFrom := @SymPlGH.Record.Direct.Expr.LabelsTyped

/-- Typed recipes compose. -/
theorem TypedFrom.comp {f g : Expr} {S M Tg : List LabelSeg} (hf : TypedFrom ws listOne tsrc f S M)
    (hg : TypedFrom ws listOne tsrc g M Tg) : TypedFrom ws listOne tsrc (.comp f g) S Tg := by
  obtain ⟨lf, hTf, hSf, hMf⟩ := hf
  obtain ⟨lg, hTg, hMg, hTg'⟩ := hg
  refine ⟨fun π => match π with | false :: π' => lf π' | true :: π' => lg π' | [] => [], ⟨hTf, hTg, ?_⟩, hSf, hTg'⟩
  show f.lblTgtOcc lf = g.lblSrcOcc lg
  rw [hMf, hMg]

/-- Typed recipes tensor. -/
theorem TypedFrom.tensor {f g : Expr} {S₁ T₁ S₂ T₂ : List LabelSeg} (hf : TypedFrom ws listOne tsrc f S₁ T₁)
    (hg : TypedFrom ws listOne tsrc g S₂ T₂) : TypedFrom ws listOne tsrc (.tensor f g) (S₁ ++ S₂) (T₁ ++ T₂) := by
  obtain ⟨lf, hTf, hSf, hMf⟩ := hf
  obtain ⟨lg, hTg, hSg, hMg⟩ := hg
  refine ⟨fun π => match π with | false :: π' => lf π' | true :: π' => lg π' | [] => [], ⟨hTf, hTg⟩, ?_, ?_⟩
  · show f.lblSrcOcc lf ++ g.lblSrcOcc lg = _
    rw [hSf, hSg]
  · show f.lblTgtOcc lf ++ g.lblTgtOcc lg = _
    rw [hMf, hMg]

/-- A typed recipe can be transported along equal labels. -/
theorem TypedFrom.congr {r : Expr} {S Tg S' Tg' : List LabelSeg} (h : TypedFrom ws listOne tsrc r S Tg) (hS : S = S')
    (hT : Tg = Tg') : TypedFrom ws listOne tsrc r S' Tg' :=
  hS ▸ hT ▸ h

/-- An identity is typed by the labels of its word. -/
theorem typedFrom_identity {w : ℕ} {L : List LabelSeg} (hL : L.length = (ws.word w).length) :
    TypedFrom ws listOne tsrc (.identity w) L L :=
  ⟨fun _ => L, hL, rfl, rfl⟩

/-- A cap is typed by the dual labels followed by the labels. -/
theorem typedFrom_cap {w : ℕ} {L : List LabelSeg} (hL : L.length = (ws.word w).length) :
    TypedFrom ws listOne tsrc (.cap w) (dualLabels L ++ L) [] :=
  ⟨fun _ => L, hL, rfl, rfl⟩

/-- **A table typed by labels**: the labels have the lengths of its words, and at a table of list `1` every continued
output segment carries the label of its source. -/
theorem typedFrom_coupon {l s t : ℕ} {S Tg : List LabelSeg} (hS : S.length = (ws.word s).length)
    (hT : Tg.length = (ws.word t).length)
    (hsrc : listOne l = true → ∀ j < Tg.length, ∀ i, tsrc l S.length Tg.length j = some i →
      Tg[j]? = if i < S.length then S[i]? else (Tg[i - S.length]?).map LabelSeg.dual) :
    TypedFrom ws listOne tsrc (.coupon l s t) S Tg :=
  ⟨fun π => if π = [true] then Tg else S, ⟨hS, hT, hsrc⟩, rfl, rfl⟩

/-- A table starting all its letters is typed by any labels of the lengths of its words. -/
theorem typedFrom_coupon_fresh {l s t : ℕ} {S Tg : List LabelSeg} (hS : S.length = (ws.word s).length)
    (hT : Tg.length = (ws.word t).length) (hnone : ∀ j, tsrc l S.length Tg.length j = none) :
    TypedFrom ws listOne tsrc (.coupon l s t) S Tg :=
  typedFrom_coupon hS hT fun _ j _ i hi => by rw [hnone j] at hi; exact absurd hi (by simp)

end Expr

/-- **An owner is typed by the labels of its ports** exactly when its recipe is typed from the empty word to them. -/
theorem ownerTyped_iff_typedFrom (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (recipe : Expr) (P : List LabelSeg) : OwnerTyped ws listOne tsrc recipe P ↔ recipe.TypedFrom ws listOne tsrc [] P :=
  Iff.rfl

/-! ## The tables of the island coupons -/

/-- The labels of an enlarged leg `[Aᵛ, Aᵛ, A]`: the rail segment `d` twice and its dual. -/
def legLabels (d : LabelSeg) : List LabelSeg := [d, d, d.dual]

/-- **The sources of the tables of the island coupons** (Lemmas 14.34 and 14.37): the unit and the split of the
enlarged COPY continue by `cuSrc` and `dpSrc`, the enlarged strip of a far word `Y` by the cup of `Y` (`slLetterSrc`),
the leaf of an input word `Z` by `Z`; the closure starts all its letters. -/
structure IslandTables (lab : IslandShape → ℕ) (A N chartL : ℕ) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) : Prop where
  cl : ∀ j, tsrc (lab (.cl A N chartL)) 1 2 j = none
  cu : ∀ j, tsrc (lab (.cu A)) 2 3 j = cuSrc j
  dp : ∀ j, tsrc (lab (.dp A)) 3 6 j = dpSrc 3 j
  sl : ∀ (Y : Word) (j : ℕ), tsrc (lab (.sl A Y)) 3 (2 * Y.length + 3) j = slLetterSrc 3 (2 * Y.length + 3) j
  dl : ∀ (Z : Word) (j : ℕ), tsrc (lab (.dl A Z)) (Z.length + 2) Z.length j = some (j + 1)

/-- The strip source map sends a far index to the mirrored source. -/
theorem slLetterSrc_far {p j : ℕ} (h : j < p) : slLetterSrc 3 (2 * p + 3) j = some (3 + (2 * p + 2 - j)) := by
  unfold slLetterSrc
  rw [show (2 * p + 3 - 3) / 2 = p by omega]
  simp only [h, ↓reduceIte, Option.some.injEq]
  omega

/-- The strip source map sends a rail index to its rail source. -/
theorem slLetterSrc_rails {p j : ℕ} (h₁ : p ≤ j) (h₂ : j < p + 3) : slLetterSrc 3 (2 * p + 3) j = some (j - p) := by
  unfold slLetterSrc
  rw [show (2 * p + 3 - 3) / 2 = p by omega]
  simp only [show ¬ j < p by omega, h₂, ↓reduceIte]

/-- The strip source map sends a dual index to the mirrored source. -/
theorem slLetterSrc_dual {p j : ℕ} (h₁ : p + 3 ≤ j) (h₂ : j < 2 * p + 3) :
    slLetterSrc 3 (2 * p + 3) j = some (3 + (2 * p + 2 - j)) := by
  unfold slLetterSrc
  rw [show (2 * p + 3 - 3) / 2 = p by omega]
  simp only [show ¬ j < p by omega, show ¬ j < p + 3 by omega, h₂, ↓reduceIte, Option.some.injEq]
  omega

/-- **The enlarged strip carries the cup of its far word**: its target reads the labels `YF`, the rails and the labels
`YL`, the duals of each other. -/
theorem slTable_sources {YF YL leg : List LabelSeg} {p : ℕ} (hYL : YL.length = p) (hleg : leg.length = 3)
    (hdual : YF = dualLabels YL) :
    ∀ j < (YF ++ (leg ++ YL)).length, ∀ i, slLetterSrc 3 (2 * p + 3) j = some i →
      (YF ++ (leg ++ YL))[j]? = if i < leg.length then leg[i]? else ((YF ++ (leg ++ YL))[i - leg.length]?).map
        LabelSeg.dual := by
  have hYF : YF.length = p := by rw [hdual, length_dualLabels, hYL]
  intro j hj i hi
  simp only [List.length_append, hYF, hleg, hYL] at hj
  rw [hleg]
  -- the far letter `k < p` of the target and its mirror `2p + 2 - k`
  have far : ∀ k < p, (YF ++ (leg ++ YL))[k]? = (YL[p - 1 - k]?).map LabelSeg.dual := fun k hk => by
    rw [List.getElem?_append_left (by omega), hdual, getElem?_dualLabels YL (by omega), hYL]
  have mirror : ∀ k < p, (YF ++ (leg ++ YL))[2 * p + 2 - k]? = YL[p - 1 - k]? := fun k hk => by
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hYF, hleg]
    congr 1
    omega
  by_cases h₁ : j < p
  · rw [slLetterSrc_far h₁, Option.some.injEq] at hi
    subst hi
    simp only [show ¬ (3 + (2 * p + 2 - j) < 3) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [far j h₁, mirror j h₁]
  · by_cases h₂ : j < p + 3
    · rw [slLetterSrc_rails (by omega) h₂, Option.some.injEq] at hi
      subst hi
      simp only [show j - p < 3 by omega, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hYF, List.getElem?_append_left (by omega)]
    · rw [slLetterSrc_dual (by omega) (by omega), Option.some.injEq] at hi
      subst hi
      simp only [show ¬ (3 + (2 * p + 2 - j) < 3) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      have hk : 2 * p + 2 - j < p := by omega
      rw [far (2 * p + 2 - j) hk, Option.map_map, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), hYF, hleg]
      rw [show p - 1 - (2 * p + 2 - j) = j - p - 3 by omega]
      have hlt : j - p - 3 < YL.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      simp [LabelSeg.dual_dual]

/-! ## The typing of the enlarged recipe -/

namespace TreeAddrs

variable (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (lab : IslandShape → ℕ) {A N chartL : ℕ}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The decoder step is typed** from the rail segment `d` to the labels `ZL` of its input word: the decoder starts
its letters, its leg is capped with the rail. -/
theorem decoderStep_typedFrom (d : LabelSeg) {word : ℕ → Word} {dec j k input : ℕ} {ZL : List LabelSeg}
    (sf : ta.StrandFits ws A) (fits : ta.ChainFits ws A word j k [] input) (hZ : ZL.length = (word input).length)
    (decFresh : ∀ m i, tsrc dec 0 m i = none) :
    (ta.decoderStep dec j).TypedFrom ws listOne tsrc [d] ZL := by
  obtain ⟨fd, fi⟩ := fits
  have h1 : (Expr.tensor (.coupon dec ta.empty (ta.decWord j)) (.identity ta.dualStrand)).TypedFrom ws listOne tsrc
      ([] ++ [d]) ((ZL ++ [d.dual]) ++ [d]) :=
    Expr.TypedFrom.tensor
      (Expr.typedFrom_coupon_fresh (by rw [sf.empty]; rfl) (by rw [fd]; simp [hZ]) fun i => decFresh _ i)
      (Expr.typedFrom_identity (by rw [sf.dualStrand]; rfl))
  have h2 : (Expr.tensor (.identity (ta.input j)) (.tensor (.cap ta.dualStrand) (.identity ta.empty))).TypedFrom ws
      listOne tsrc (ZL ++ ((dualLabels [d] ++ [d]) ++ [])) (ZL ++ ([] ++ [])) :=
    Expr.TypedFrom.tensor (Expr.typedFrom_identity (by rw [fi]; exact hZ))
      (Expr.TypedFrom.tensor (Expr.typedFrom_cap (by rw [sf.dualStrand]; rfl))
        (Expr.typedFrom_identity (by rw [sf.empty]; rfl)))
  exact (Expr.TypedFrom.comp (h1.congr rfl (by simp [dualLabels])) h2).congr (by simp) (by simp)

/-- **The enlarged leaf is typed** from the labels of the enlarged leg to the labels `ZL` of the input word: the leaf
table continues the input word. -/
theorem enlargedLeaf_typedFrom (d : LabelSeg) {word : ℕ → Word} {dec j k input : ℕ} {ZL : List LabelSeg}
    (tabs : IslandTables lab A N chartL tsrc) (sf : ta.StrandFits ws A) (fits : ta.ChainFits ws A word j k [] input)
    (efits : ea.ChainFits ta ws A j k []) (hZ : ZL.length = (word input).length)
    (decFresh : ∀ m i, tsrc dec 0 m i = none) :
    (ta.enlargedLeaf ea ws lab A dec j).TypedFrom ws listOne tsrc (legLabels d) ZL := by
  have fi : ws.word (ta.input j) = word input := fits.2
  have hstep := ta.decoderStep_typedFrom ws (listOne := listOne) d sf fits hZ decFresh
  have h1 : (Expr.tensor (.identity ta.dualStrand) (.tensor (ta.decoderStep dec j) (.identity ta.strand))).TypedFrom
      ws listOne tsrc ([d] ++ ([d] ++ [d.dual])) ([d] ++ (ZL ++ [d.dual])) :=
    Expr.TypedFrom.tensor (Expr.typedFrom_identity (by rw [sf.dualStrand]; rfl))
      (Expr.TypedFrom.tensor hstep (Expr.typedFrom_identity (by rw [sf.strand]; rfl)))
  have hZw : ZL.length = (ws.word (ta.input j)).length := by rw [fi, hZ]
  have hS : ([d] ++ (ZL ++ [d.dual])).length = (ws.word (ta.input j)).length + 2 := by
    simp only [List.length_append, List.length_singleton, hZw]
    omega
  have h2 : (Expr.coupon (lab (.dl A (ws.word (ta.input j)))) (ea.leafIn j) (ta.input j)).TypedFrom ws listOne tsrc
      ([d] ++ (ZL ++ [d.dual])) ZL := by
    refine Expr.typedFrom_coupon ?_ hZw fun _ j' hj' i hi => ?_
    · rw [show ws.word (ea.leafIn j) = [(A, true)] ++ (ws.word (ta.input j) ++ [(A, false)]) from efits, hS]
      simp
    · rw [hS, hZw, tabs.dl] at hi
      obtain rfl := (Option.some.inj hi).symm
      rw [hS]
      simp only [show j' + 1 < (ws.word (ta.input j)).length + 2 by omega, ↓reduceIte]
      rw [List.singleton_append, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
  exact (Expr.TypedFrom.comp h1 h2).congr (by simp [legLabels]) rfl

/-- **An enlarged strip is typed** around a typed rest of the chain: the strip table carries the labels `YF` of its
far word, the rails and the labels `YL` of the dual word, duals of each other. -/
theorem stripStep_typedFrom (d : LabelSeg) (tabs : IslandTables lab A N chartL tsrc) {j k : ℕ} {rest : Expr}
    {YF YL R : List LabelSeg} (hleg : ws.word ea.leg = enlargedLegWord A)
    (hout : ws.word (ea.stripOut j k) = ws.word (ta.yFirst j k) ++ (enlargedLegWord A ++ ws.word (ta.yLast j k)))
    (hYF : YF.length = (ws.word (ta.yFirst j k)).length) (hYL : YL.length = (ws.word (ta.yFirst j k)).length)
    (hL : (ws.word (ta.yLast j k)).length = (ws.word (ta.yFirst j k)).length) (hdual : YF = dualLabels YL)
    (hrest : rest.TypedFrom ws listOne tsrc (legLabels d) R) :
    (Expr.comp (.coupon (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k))
      (.tensor (.identity (ta.yFirst j k)) (.tensor rest (.identity (ta.yLast j k))))).TypedFrom ws listOne tsrc
      (legLabels d) (YF ++ (R ++ YL)) := by
  set p := (ws.word (ta.yFirst j k)).length with hp
  have hlen : (YF ++ (legLabels d ++ YL)).length = 2 * p + 3 := by
    simp only [List.length_append, hYF, hYL, legLabels, List.length_cons, List.length_nil]
    omega
  have hcoupon : (Expr.coupon (lab (.sl A (ws.word (ta.yFirst j k)))) ea.leg (ea.stripOut j k)).TypedFrom ws listOne
      tsrc (legLabels d) (YF ++ (legLabels d ++ YL)) := by
    refine Expr.typedFrom_coupon (by rw [hleg]; rfl) ?_ fun _ j' hj' i hi => ?_
    · rw [hlen, hout, List.length_append, List.length_append, hL]
      simp only [enlargedLegWord, List.length_cons, List.length_nil]
      omega
    · rw [hlen, show (legLabels d).length = 3 from rfl, tabs.sl] at hi
      exact slTable_sources hYL rfl hdual j' hj' i hi
  have hsecond : (Expr.tensor (.identity (ta.yFirst j k)) (.tensor rest (.identity (ta.yLast j k)))).TypedFrom ws
      listOne tsrc (YF ++ (legLabels d ++ YL)) (YF ++ (R ++ YL)) :=
    Expr.TypedFrom.tensor (Expr.typedFrom_identity hYF)
      (Expr.TypedFrom.tensor hrest (Expr.typedFrom_identity (by rw [hYL, hL])))
  exact Expr.TypedFrom.comp hcoupon hsecond

/-- **An enlarged branch is typed** from the labels of the enlarged leg to the labels of the contour ports of its chain,
when the two `Y` ribbons of every strip carry one labelling. -/
theorem enlargedBranch_typedFrom (d : LabelSeg) {word : ℕ → Word} {dec j input : ℕ}
    (tabs : IslandTables lab A N chartL tsrc) (sf : ta.StrandFits ws A) (hleg : ws.word ea.leg = enlargedLegWord A)
    (decFresh : ∀ m i, tsrc dec 0 m i = none) (PL : ℕ × Bool → List LabelSeg)
    (hflip : ∀ e, PL (e, true) = dualLabels (PL (e, false))) :
    ∀ (k : ℕ) (links : List StripLink), ta.ChainFits ws A word j k links input → ea.ChainFits ta ws A j k links →
      (∀ l ∈ links, word l.2.1 = word l.1) → (∀ l ∈ links, PL (l.1, false) = PL (l.2.1, false)) →
      (∀ q ∈ graftPorts links input, (PL q).length = (word q.1).length) →
      (ta.enlargedBranch ea ws lab A dec j k links).TypedFrom ws listOne tsrc (legLabels d)
        ((graftPorts links input).flatMap PL)
  | k, [], fits, efits, _, _, hlen => by
      have h := ta.enlargedLeaf_typedFrom ea ws lab (listOne := listOne) d tabs sf fits efits
        (hlen _ (List.mem_singleton_self _)) decFresh
      exact h.congr rfl (by simp [graftPorts])
  | k, (y₁, y₂, nx, fr) :: rest, fits, efits, same, strips, hlen => by
      obtain ⟨-, -, hf, hlst, frest⟩ := fits
      obtain ⟨hout, erest⟩ := efits
      have hy : word y₂ = word y₁ := same (y₁, y₂, nx, fr) List.mem_cons_self
      have hst : PL (y₁, false) = PL (y₂, false) := strips (y₁, y₂, nx, fr) List.mem_cons_self
      have hpart : (stripPart word (y₁, y₂, nx, fr)).length = (word y₁).length := by
        unfold stripPart
        split_ifs <;> simp [WordNode.dualWord]
      have hF : (ws.word (ta.yFirst j k)).length = (word y₁).length := by rw [hf, hpart]
      have hL : (ws.word (ta.yLast j k)).length = (ws.word (ta.yFirst j k)).length := by
        rw [hlst, hF]
        simp [WordNode.dualWord, hpart]
      have hrest := enlargedBranch_typedFrom d tabs sf hleg decFresh PL hflip (k + 1) rest frest erest
        (fun l' h => same l' (List.mem_cons_of_mem _ h)) (fun l' h => strips l' (List.mem_cons_of_mem _ h))
        (fun q hq => hlen q (by cases fr <;> simp [graftPorts, hq]))
      have h₁ : (PL (y₁, false)).length = (word y₁).length := hlen _ (by cases fr <;> simp [graftPorts])
      have h₂ : (PL (y₂, true)).length = (word y₁).length := by rw [hlen _ (by cases fr <;> simp [graftPorts]), hy]
      cases fr
      · -- read towards the root: the flagged port first
        have h := ta.stripStep_typedFrom ea ws lab d tabs (YF := PL (y₂, true)) (YL := PL (y₁, false)) hleg hout
          (by rw [h₂, hF]) (by rw [h₁, hF]) hL (by rw [hflip, hst]) hrest
        exact h.congr rfl (by simp [graftPorts])
      · -- read from the root
        have h := ta.stripStep_typedFrom ea ws lab d tabs (YF := PL (y₁, false)) (YL := PL (y₂, true)) hleg hout
          (by rw [h₁, hF]) (by rw [h₂, hF]) hL (by rw [hflip, dualLabels_dualLabels, hst]) hrest
        exact h.congr rfl (by simp [graftPorts])

/-- The split of an enlarged leg is typed from the labels of one enlarged leg to those of two. -/
theorem splitTable_typedFrom (d : LabelSeg) (tabs : IslandTables lab A N chartL tsrc)
    (hleg : ws.word ea.leg = enlargedLegWord A) (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A) :
    (Expr.coupon (lab (.dp A)) ea.leg ea.leg2).TypedFrom ws listOne tsrc (legLabels d)
      (legLabels d ++ legLabels d) := by
  refine Expr.typedFrom_coupon (by rw [hleg]; rfl) (by rw [hleg2]; rfl) fun _ j hj i hi => ?_
  rw [show (legLabels d).length = 3 from rfl, show (legLabels d ++ legLabels d).length = 6 from rfl, tabs.dp] at hi
  rw [show (legLabels d ++ legLabels d).length = 6 from rfl] at hj
  interval_cases j <;> simp [dpSrc] at hi <;> subst hi <;> simp [legLabels, LabelSeg.dual_dual]

/-- **The enlarged COPY of the legs is typed** from the labels of the enlarged leg to the labels of the contour ports
of the grafts. -/
theorem enlargedComb_typedFrom (d : LabelSeg) {word : ℕ → Word} (tabs : IslandTables lab A N chartL tsrc)
    (sf : ta.StrandFits ws A) (hleg : ws.word ea.leg = enlargedLegWord A)
    (hleg2 : ws.word ea.leg2 = enlargedLegWord A ++ enlargedLegWord A) (PL : ℕ × Bool → List LabelSeg)
    (hflip : ∀ e, PL (e, true) = dualLabels (PL (e, false))) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs ≠ [] → ta.GraftsFit ws A word j gs → ea.GraftsFit ta ws A j gs →
      (∀ g ∈ gs, ∀ l ∈ g.links, word l.2.1 = word l.1) →
      (∀ g ∈ gs, ∀ l ∈ g.links, PL (l.1, false) = PL (l.2.1, false)) →
      (∀ g ∈ gs, ∀ m i, tsrc g.decoder 0 m i = none) →
      (∀ q ∈ gs.flatMap (fun g => graftPorts g.links g.input), (PL q).length = (word q.1).length) →
      (ta.enlargedComb ea ws lab A j gs).TypedFrom ws listOne tsrc (legLabels d)
        ((gs.flatMap fun g => graftPorts g.links g.input).flatMap PL)
  | _, [], h, _, _, _, _, _, _ => absurd rfl h
  | j, [g], _, fits, efits, same, strips, decs, hlen => by
      have h := ta.enlargedBranch_typedFrom ea ws lab (listOne := listOne) d tabs sf hleg
        (decs g List.mem_cons_self) PL hflip 0 g.links fits.1 efits.1 (same g List.mem_cons_self)
        (strips g List.mem_cons_self) fun q hq => hlen q (by simpa using hq)
      exact h.congr rfl (by simp)
  | j, g :: g' :: gs, _, fits, efits, same, strips, decs, hlen => by
      have hg := ta.enlargedBranch_typedFrom ea ws lab (listOne := listOne) d tabs sf hleg
        (decs g List.mem_cons_self) PL hflip 0 g.links fits.1 efits.1 (same g List.mem_cons_self)
        (strips g List.mem_cons_self)
        fun q hq => hlen q (by rw [List.flatMap_cons]; exact List.mem_append_left _ hq)
      have hrest := enlargedComb_typedFrom d tabs sf hleg hleg2 PL hflip (j + 1) (g' :: gs) (List.cons_ne_nil _ _)
        fits.2 efits.2 (fun g'' h => same g'' (List.mem_cons_of_mem _ h))
        (fun g'' h => strips g'' (List.mem_cons_of_mem _ h)) (fun g'' h => decs g'' (List.mem_cons_of_mem _ h))
        fun q hq => hlen q (by rw [List.flatMap_cons]; exact List.mem_append_right _ hq)
      exact (Expr.TypedFrom.comp (TreeAddrs.splitTable_typedFrom ea ws lab d tabs hleg hleg2)
        (Expr.TypedFrom.tensor hg hrest)).congr rfl
        (by simp only [List.flatMap_cons, List.flatMap_append])

end TreeAddrs

/-- The vacuum factors of an island owner are typed from the empty word to the labels of the vacuum. -/
theorem islandVacua_typedFrom {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (s : Bool)
    {e : ℕ} {vac : Expr} {L : List LabelSeg} (hvac : vac.TypedFrom ws listOne tsrc [] L)
    (hid : (Expr.identity e).TypedFrom ws listOne tsrc [] []) :
    (islandVacua s e vac).TypedFrom ws listOne tsrc [] L := by
  cases s
  · exact (Expr.TypedFrom.tensor hid hvac).congr rfl (by simp)
  · exact (Expr.TypedFrom.tensor hvac hid).congr rfl (by simp)

section Owner

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The owner of a root tree is typed by the labels of its contour ports** (Lemmas 14.34 and 14.37): the vacuum
and the closure start the rails, the unit, the splits, the strips and the leaves of the enlarged COPY continue them, the
far words of the strips carry the labels of their contour ports, the decoders those of their inputs. -/
theorem RootTree.owner_typedFrom {t : RootTree} {m : Macro} (wf : m.WellFormed) (good : t.Good T (macroWord m))
    (sub : (t.nodes T).Subperm m.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) (d : LabelSeg)
    (tabs : IslandTables lab (T.L.strand t.shore) N chartL tsrc) (vac : ∀ i, tsrc ω 0 1 i = none)
    (decFresh : ∀ g ∈ t.grafts, ∀ m' i, tsrc g.decoder 0 m' i = none) (PL : ℕ × Bool → List LabelSeg)
    (hflip : ∀ e, PL (e, true) = dualLabels (PL (e, false)))
    (strips : ∀ g ∈ t.grafts, ∀ l ∈ g.links, PL (l.1, false) = PL (l.2.1, false))
    (hlen : ∀ q ∈ t.ports, (PL q).length = (macroWord m q.1).length) :
    ∀ recipe, (t.owner T lab m N chartL ω ℓ).1 = .inr recipe →
      recipe.TypedFrom (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc [] (t.ports.flatMap PL) := by
  intro recipe hr
  rw [RootTree.owner_fst, Sum.inr.injEq] at hr
  subst hr
  obtain ⟨af, sf, -, fits, ef⟩ := t.ownerFits T m wf good sub hℓ N
  have same : ∀ g ∈ t.grafts, ∀ l ∈ g.links, macroWord m l.2.1 = macroWord m l.1 :=
    fun g hg l hl => ((good.chains g hg).2 l hl).1
  have hcomb := TreeAddrs.enlargedComb_typedFrom _ _ _ lab (listOne := listOne) d tabs sf ef.leg ef.leg2 PL hflip 0
    t.grafts good.nonempty fits ef.grafts same strips decFresh hlen
  -- the unit of the enlarged COPY
  have hcu : (Expr.coupon (lab (.cu (T.L.strand t.shore))) (enlargedAddrs m.address m.1.length N ℓ t).root
      (enlargedAddrs m.address m.1.length N ℓ t).leg).TypedFrom (m.1 ++ islandProgramE m.address m.1.length N ℓ t)
      listOne tsrc [d, d.dual] (legLabels d) := by
    refine Expr.typedFrom_coupon (by rw [ef.root]; rfl) (by rw [ef.leg]; rfl) fun _ j hj i hi => ?_
    rw [show [d, d.dual].length = 2 from rfl, show (legLabels d).length = 3 from rfl, tabs.cu] at hi
    rw [show (legLabels d).length = 3 from rfl] at hj
    interval_cases j <;> simp [cuSrc] at hi <;> subst hi <;> simp [legLabels]
  -- the closure of the chart
  have hcl : (Expr.coupon (lab (.cl (T.L.strand t.shore) N chartL)) (islandAddrs m.address m.1.length ℓ t).input
      (enlargedAddrs m.address m.1.length N ℓ t).root).TypedFrom (m.1 ++ islandProgramE m.address m.1.length N ℓ t)
      listOne tsrc [d] [d, d.dual] :=
    Expr.typedFrom_coupon_fresh (by rw [af.input]; rfl) (by rw [ef.root]; rfl) tabs.cl
  have hmap := Expr.TypedFrom.comp hcl (Expr.TypedFrom.comp hcu hcomb)
  -- the vacuum
  have hω : (Expr.coupon ω (islandAt m.address m.1.length ℓ t 0) (m.1.length + 1)).TypedFrom
      (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc [] [d] :=
    Expr.typedFrom_coupon_fresh (by rw [show islandAt m.address m.1.length ℓ t 0 =
      (islandAddrs m.address m.1.length ℓ t).empty from rfl, af.empty]; rfl)
      (by rw [show m.1.length + 1 = (islandAddrs m.address m.1.length ℓ t).input from rfl, af.input]; rfl) vac
  have hid : (Expr.identity (islandAt m.address m.1.length ℓ t 0)).TypedFrom
      (m.1 ++ islandProgramE m.address m.1.length N ℓ t) listOne tsrc [] [] :=
    Expr.typedFrom_identity (by rw [show islandAt m.address m.1.length ℓ t 0 =
      (islandAddrs m.address m.1.length ℓ t).empty from rfl, af.empty]; rfl)
  exact Expr.TypedFrom.comp (islandVacua_typedFrom t.shore hω hid) hmap

/-- A strip of a chain on the `Y` ribbons of each of its links. -/
alias exists_stripNode_linkNodes := SymPlGH.Record.Direct.linkNodes_of_link

/-- **The owner of a retired root tree is typed by the labels of its ports** (Lemma 14.34), when the two `Y` ribbons of
every strip carry one replay and the contour ports carry as many labelled segments as letters. -/
theorem RootTree.owner_ownerTyped {t : RootTree} {s : MacroState} (wf : s.1.WellFormed)
    (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ} (hℓ : ℓ ∈ t.legs)
    (N chartL ω : ℕ) (tabs : IslandTables lab (T.L.strand t.shore) N chartL tsrc) (vac : ∀ i, tsrc ω 0 1 i = none)
    (decFresh : ∀ g ∈ t.grafts, ∀ m' i, tsrc g.decoder 0 m' i = none) (strips : StripLabels T s)
    (lens : ∀ q ∈ t.ports,
      (replayRecord (startsLabelled s.strands) s.wiring q.1).length = (macroWord s.1 q.1).length) :
    ∀ recipe, (t.owner T lab s.1 N chartL ω ℓ).1 = .inr recipe →
      OwnerTyped (T.retireState lab s t N chartL ω ℓ).1.1 listOne tsrc recipe
        ((t.owner T lab s.1 N chartL ω ℓ).2.flatMap (portLabels (T.retireState lab s t N chartL ω ℓ))) := by
  intro recipe hr
  have hstrips : ∀ g ∈ t.grafts, ∀ l ∈ g.links, portLabels s (l.1, false) = portLabels s (l.2.1, false) := by
    intro g hg l hl
    obtain ⟨a, b, hv⟩ := exists_stripNode_linkNodes (T.strip g.shore) g.root g.links l hl
    have hvt : stripNode (T.strip g.shore) a l.1 l.2.1 b ∈ t.nodes T :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g, hg, List.mem_append_left _ hv⟩)
    have h := strips _ (sub.subset hvt) g.shore a l.1 l.2.1 b rfl
    simp only [portLabels, Bool.false_eq_true, ↓reduceIte, h]
  have hlen : ∀ q ∈ t.ports, (portLabels s q).length = (macroWord s.1 q.1).length := fun q hq => by
    unfold portLabels
    split_ifs
    · simp [dualLabels, lens q hq]
    · simp [lens q hq]
  exact (ownerTyped_iff_typedFrom _ _ _ _ _).mpr (RootTree.owner_typedFrom T lab wf good sub hℓ N chartL ω
    (none, true, true) tabs vac decFresh (portLabels s) (fun e => portLabels_flip s e false) hstrips hlen recipe hr)

/-- **The retirement keeps the owner labels** (Lemma 14.34): an owner outside the tree reads the same recipe on the same
words and the same labels at its ports, and the owner of the tree is typed by the labels of its ports. -/
theorem ReplayTable.retireState_ownerLabels {s : MacroState} {t : RootTree} (rec : WiringWellFormed s.wiring)
    (wf : s.1.WellFormed) (good : t.Good T (macroWord s.1)) (sub : (t.nodes T).Subperm s.1.2.2) {ℓ : ℕ}
    (hℓ : ℓ ∈ t.legs) (N chartL ω : ℕ) (tabs : IslandTables lab (T.L.strand t.shore) N chartL tsrc)
    (vac : ∀ i, tsrc ω 0 1 i = none) (decFresh : ∀ g ∈ t.grafts, ∀ m' i, tsrc g.decoder 0 m' i = none)
    (strips : StripLabels T s)
    (lens : ∀ q ∈ t.ports,
      (replayRecord (startsLabelled s.strands) s.wiring q.1).length = (macroWord s.1 q.1).length)
    (hs : OwnerLabels listOne tsrc s) : OwnerLabels listOne tsrc (T.retireState lab s t N chartL ω ℓ) := by
  have h := T.retireState_regionStep lab rec wf good sub N chartL ω ℓ
  intro v hv recipe hrec
  have hv' := hv
  rw [h.nodes_eq, List.mem_append] at hv'
  rcases hv' with hvk | hvo
  · have hvS : v ∈ s.1.2.2 := (eraseAll_sublist' _ _).subset hvk
    obtain ⟨hports, hwords⟩ := h.kept_node hvS hv
    obtain ⟨lab', hT, hsrc, htgt⟩ := hs v hvS recipe hrec
    refine ⟨lab', (Expr.labelTypedOcc_congr recipe lab' fun w hw => (hwords recipe hrec w hw).symm).mp hT, hsrc, ?_⟩
    rw [htgt]
    exact List.flatMap_congr fun q hq => ((hports q hq).2).symm
  · obtain rfl := List.mem_singleton.mp hvo
    exact RootTree.owner_ownerTyped T lab wf good sub hℓ N chartL ω tabs vac decFresh strips lens recipe hrec

end Owner

/-! ## The tables of the route -/

section Route

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

/-- **The tables of the route are island tables** at labels of the island shapes that are no transport, with their
core kinds. -/
theorem islandTables_tableSrcAt {lab : IslandShape → ℕ} {A N chartL : ℕ} (hne : ∀ x, lab x ≠ transportLabel)
    (hcl : ∃ b ch, coreOf (lab (.cl A N chartL)) = some (.cl b ch)) (hcu : ∃ b, coreOf (lab (.cu A)) = some (.cu b))
    (hdp : ∃ b, coreOf (lab (.dp A)) = some (.dp b)) (hsl : ∀ Y, ∃ b, coreOf (lab (.sl A Y)) = some (.sl b))
    (hdl : ∀ Z, ∃ b, coreOf (lab (.dl A Z)) = some (.dl b)) :
    IslandTables lab A N chartL (tableSrcAt transportLabel coreOf) where
  cl j := by
    obtain ⟨b, ch, h⟩ := hcl
    simp [tableSrcAt, hne, h]
  cu j := by
    obtain ⟨b, h⟩ := hcu
    simp [tableSrcAt, hne, h]
  dp j := by
    obtain ⟨b, h⟩ := hdp
    simp [tableSrcAt, hne, h]
  sl Y j := by
    obtain ⟨b, h⟩ := hsl Y
    simp [tableSrcAt, hne, h]
  dl Z j := by
    obtain ⟨b, h⟩ := hdl Z
    simp [tableSrcAt, hne, h]

end Route

end SymPlGH.Record.Direct
