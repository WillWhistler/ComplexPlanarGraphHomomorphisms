module

public import SymPlGH.Even.Direct.OwnerStartConn

/-!
# The letters read by the carried variables of a route recipe

Lemma 14.34: every strand τ of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable x_τ. Its position at a piece is x_τ carried along the strand
(Lemma 14.34).

In a route recipe with segments of one letter, the carried position read by the variable of an end of a coupon reads
the decorated letter of the segment of the letter of that end (`entry_segRef_coupon`): at an occurrence of empty input
the segment of its output letter, at a transport the last segment of its source and the first segment of its target.
So every end read by a variable has a carried position reading its segment, a start exactly when the segment leaves
the coupon (`readerEnd_entry_segRef`), and every carried position but at a cut reads the segment of an end of a coupon
read by its variable (`entry_readerEnd_segRef`). A carried position but the readers is the return of a circle, on the
one-letter node of the reader of its cut (`passCarried_return`).

A carried variable of a route owner that is no start reads an end at which its strand arrives; the strand starts at
its other end without a partner (Lemma 14.34), which is a place of the target of the owner or an end read by a start
variable, reading the segment of a letter of the same strand (`carried_start_segRef`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The reference of the segment of a letter**: the node of the segment of the letter `y` of the words at the
addresses `ra`, its first letter, in the orientation of the segment. -/
def segRef (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (ra : ℕ → ℕ) (y : ℕ × ℕ) : ℕ × ℕ × Bool :=
  (((segs (ra y.1)).getD y.2 (0, false, false, 0)).1, 0, ((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.1)

/-- **The readers of the read inputs of a table are below the base and their number.** -/
theorem inCarried_var_lt {n : ℕ} {S : CouponSignature n} {NT : NodeTables S} {ws : WordProgram} {P : DecoProgram}
    {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {l s t base : ℕ} {msS : List AccTerm}
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ inCarried NT ws P segs l s t base msS) :
    e.2.2 < base + (inCarried NT ws P segs l s t base msS).length := by
  cases hi : inReadOf NT ws l s t with
  | none => simp [inCarried, hi] at he
  | some ri =>
      simp only [inCarried, hi] at he ⊢
      exact (freshCarried_var P base (segs s) msS _ e he).2

section Refs

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)

/-- **A carried position of a recipe but its readers is the return of a circle** (Section 12): it reads the
node of the reader of the cut of the circle, a node of one letter, at its first letter. -/
theorem passCarried_return : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms ∨
      ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms,
        e'.2.1.1 = e.2.1.1 ∧ e'.2.1.2.1 = 0 ∧ e.2.1.2.1 = 0 ∧ P.len e.2.1.1 = 1
  | .coupon _ _ _, _, _, _, _, _, he => Or.inl he
  | .identity _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, hci, he⟩ := he
      have hc : ci.1 ∈ cutsAt w := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hci)
      have hreadR : ((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2) ∈ passCarriedR NT ws ra cutsAt segs cw cv P (.cap w) offW offV ms := by
        simp only [passCarriedR, List.mem_map]
        exact ⟨ci, hci, rfl⟩
      rcases he with rfl | rfl
      · exact Or.inl hreadR
      · refine Or.inr ⟨_, hreadR, rfl, rfl, rfl, ?_⟩
        obtain ⟨-, -, hone, -, hlen⟩ := hW.2 ci.1 hc
        have h1 : segDecoWord P [(segs (ra w)).getD ci.1.1 (0, false, false, 0)] =
            decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
              ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 := by
          simp [segDecoWord]
        have h2 := congrArg List.length (h1.symm.trans hone)
        rw [length_decoWordAt, hlen] at h2
        exact h2
  | .comp f g, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases passCarried_return f offW offV ms hW.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inl h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inl he', h⟩
      · rcases passCarried_return g _ _ _ hW.2.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inr h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inr he', h⟩
  | .tensor f g, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases passCarried_return f _ _ _ hW.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inl h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inl he', h⟩
      · rcases passCarried_return g _ _ _ hW.2 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inr h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inr he', h⟩

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws letterCup tabOrig in
/-- **The carried position read by the variable of an end of a coupon of the route reads the segment of its letter**
(Lemma 14.34): at an occurrence of empty input the segment of its output letter, at a transport the last
segment of its source, its current argument, and the first segment of its target, its new current. -/
theorem entry_segRef_coupon {l s t offW vb : ℕ} {ms : List AccTerm}
    (hR : OccInputsEmpty NT ws ra (.coupon l s t)) (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW vb ms)
    (hl : ms.length = (segs (ra s)).length) (hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hLtl : l = transportLabel → NT.listOne l = true)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hsh : NT.listOne l = true → RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL (l, s, t))
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ}
    (he : e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW vb ms)
    {y : ℕ × ℕ} {b : Bool} (hy : ReaderEnd NT rail ws0 transportLabel (l, s, t) y b)
    (hv : e.2.2 = readerVar NT ws ra (l, s, t) vb y b) :
    e.2.1 = segRef segs ra y := by
  have hPT : ∀ σ ∈ segs (ra t), P.len σ.1 = 1 := fun σ h => len_of_segWidth ws P hws (hoT σ h)
  have hhf : headFresh transportLabel coreOf chartL transportLabel = true := by
    simp [headFresh, tableSrcAt, lineOut]
  rcases hy with ⟨hL, hy1, hy2, rfl, -⟩ | ⟨htl, hy1, hy2, ht0, rfl⟩ | ⟨htl, hy1, hy2, rfl⟩
  · -- an output letter of an occurrence of empty input
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2
    subst hy1
    have hv' : e.2.2 = vb + 1 + j := by simpa [readerVar, hL] using hv
    obtain ⟨hs, -, hocc, -⟩ := hW
    obtain ⟨k, hk, hin, -⟩ := hocc hL
    have he0 : ws.word (ra s) = [] := hR (l, s, y1) (by simp [recipeTriples]) hL
    have he' : e ∈ passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s y1) offW vb ms := he
    rw [passCarried_coupon_emptyIn NT ws ra segs P X cw cv hws hL hk hs he0 hin hl] at he'
    cases hd : decoderLeg NT ws l (ra y1) k with
    | none =>
        simp only [hd] at he'
        obtain ⟨j', σ, m, hσ, -, rfl⟩ := mem_carriedAt_one P hPT he'
        have hjj : j' = j := by simp only at hv'; omega
        subst j'
        simp [segRef, List.getD_eq_getElem?_getD, hσ]
    | some rr =>
        simp only [hd] at he'
        obtain ⟨j', σ, m, hσ, -, rfl⟩ := mem_carriedAt_one P (fun σ h => hPT σ (List.dropLast_subset _ h)) he'
        have hjj : j' = j := by simp only at hv'; omega
        subst j'
        have hσ' : (segs (ra y1))[j]? = some σ := by
          rw [List.getElem?_dropLast] at hσ
          by_cases h : j < (segs (ra y1)).length - 1
          · simpa [h] using hσ
          · simp [h] at hσ
        simp [segRef, List.getD_eq_getElem?_getD, hσ']
  · -- the new current of a transport
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2 htl ht0
    subst hy1 hy2
    subst l
    have hL : NT.listOne transportLabel = true := hLtl rfl
    have hv' : e.2.2 = vb + inVars NT ws transportLabel (ra s) (ra y1) := by simpa [readerVar, hL] using hv
    have ht0' : 0 < (segs (ra y1)).length := by omega
    simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he
    rcases he with he | he
    · -- the readers of the read inputs come before
      exfalso
      have hlt := inCarried_var_lt he
      rw [← inVars_eq_length (hW.2.2.2 hL) vb ms hl] at hlt
      omega
    · have hcwl : (cw (offW + inWords NT ws transportLabel (ra s) (ra y1))).length = (segs (ra y1)).length := by
        have := hA
        simp only [AtomsOK, hL, ↓reduceIte] at this
        exact this.1
      obtain ⟨i, j', σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried P hcwl he
      have hi0 : i = 0 := by simp only at hv'; omega
      subst hi0
      have hf0 : segFresh NT segs transportLabel (ra s) (ra y1) 0 = true := by
        simp only [segFresh, segFlags, hNT, routeFreshFlags_eq, hhf]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht0']
        rfl
      have hfirst : ((List.range (segs (ra y1)).length).filter
          (segFresh NT segs transportLabel (ra s) (ra y1)))[0]? = some 0 := by
        rw [filter_range_cons_split _ ht0' hf0]
        rfl
      rw [hfirst] at hij
      cases hij
      simp [segRef, List.getD_eq_getElem?_getD, hσ]
  · -- the current argument of a transport
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2 htl
    subst hy1
    subst l
    have hL : NT.listOne transportLabel = true := hLtl rfl
    have hv' : e.2.2 = vb := by simpa [readerVar, hL] using hv
    have H := hsh hL
    have hhead : ∃ c cs, spinePieces ws (ra t) = c :: cs := by
      obtain ⟨c, cs, hsp, -⟩ := H.head hhf
      exact ⟨c, cs, hsp⟩
    obtain ⟨init, d, hsp, -⟩ := H.last rfl
    obtain ⟨ri, hri⟩ := inReadOf_transport ws X letterCup tabOrig hNT hIn hhead ⟨init, d, hsp⟩
    have hj : j < (segs (ra y1)).length := by omega
    have hflagj : ∀ i < (segs (ra y1)).length,
        segInFresh NT segs transportLabel (ra y1) (ra t) i = decide (i + 1 = (segs (ra y1)).length) := by
      intro i hi
      simp only [segInFresh, segInFlags]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ rfl hi]
    have hflag : segInFresh NT segs transportLabel (ra y1) (ra t) j = true := by
      rw [hflagj j hj]
      simp only [decide_eq_true_eq]
      omega
    have hnone : (List.range j).filter (segInFresh NT segs transportLabel (ra y1) (ra t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [hflagj i (by omega)]
      simp only [decide_eq_true_eq]
      omega
    simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he
    rcases he with he | he
    · simp only [inCarried, hri] at he
      obtain ⟨i, j', σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried P hl he
      have hi0 : i = 0 := by simp only at hv'; omega
      subst hi0
      have hfirst : ((List.range (segs (ra y1)).length).filter
          (segInFresh NT segs transportLabel (ra y1) (ra t)))[0]? = some j := by
        rw [filter_range_cons_split _ hj hflag, hnone]
        rfl
      rw [hfirst] at hij
      cases hij
      simp [segRef, List.getD_eq_getElem?_getD, hσ]
    · -- the readers of the fresh outputs come after the reader of the current argument
      exfalso
      have hge := (freshCarried_var P _ _ _ _ e he).1
      have hmem0 := mem_freshCarried_of_flag P (base := vb) (msT := ms) hj (by omega) hflag
      have hiv : 0 < inVars NT ws transportLabel (ra y1) (ra t) := by
        rw [inVars_eq_length (hW.2.2.2 hL) vb ms hl]
        simp only [inCarried, hri]
        exact List.length_pos_of_mem hmem0
      omega

include hws letterCup tabOrig tabSteps in
/-- **Every end of a route recipe read by a variable has a carried position reading its segment** (Lemma 14.34): a start
exactly when its segment leaves its coupon. -/
theorem readerEnd_entry_segRef (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) :
    ∀ (r : Recipe) (offW vb : ℕ) (ms : List AccTerm),
      r.addresses.Nodup → OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r →
      ∀ c ∈ recipeTriples r, ∀ y b, ReaderEnd NT rail ws0 transportLabel c y b →
        ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
          recipeStartF NT ws ra cutsAt segs r vb e.2.2 =
            (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧ e.2.1 = segRef segs ra y
  | .coupon l s t, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      have hst : s ≠ t := by simp [Expr.addresses] at hnd; exact hnd
      have hmS : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hmT : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hl' : ms.length = (segs (ra s)).length := by simpa [Expr.segSrc] using hl
      obtain ⟨e, he, hv, h1, -⟩ := readerEnd_entry_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps [] tabV rail TableOK ws0 transportLabel coreOf chartL hws hst hR hW hA hl' (H.one s hmS)
        (H.one t hmT) (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT hIn (H.shape _ hc0) (H.dec _ hc0) posCtx_id
        (linksLift_self X ws letterCup carries tabOrig tabSteps [] _ vb 0) hy
      exact ⟨e, he, h1, entry_segRef_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabV rail TableOK
        ws0 transportLabel coreOf chartL hws hR hW hA hl' (H.one t hmT) (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT
        hIn (H.shape _ hc0) he hy hv⟩
  | .identity _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      obtain ⟨Hf, Hg⟩ := readerFacts_comp NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry_segRef hNT hIn f offW vb ms (List.nodup_append.mp hnd).1
          (occInputsEmpty_comp_left hR) hW.1 hA.1 hl Hf c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, h2⟩
        simp only [recipeStartF]
        rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
        exact h1
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry_segRef hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg Hg c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, h2⟩
        simp only [recipeStartF]
        rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
        exact h1
  | .tensor f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, c, hc, y, b, hy => by
      obtain ⟨Hf, Hg⟩ := readerFacts_tensor NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry_segRef hNT hIn f offW vb _ (List.nodup_append.mp hnd).1
          (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf Hf c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, h2⟩
        simp only [recipeStartF]
        rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
        exact h1
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry_segRef hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg Hg c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, h2⟩
        simp only [recipeStartF]
        rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
        exact h1

include hws letterCup tabOrig tabSteps in
/-- **Every carried position of a route recipe but a reader of a cut reads the segment of an end of a coupon read by
its variable** (Lemma 14.34): a start exactly when the segment leaves the coupon. The readers of the cuts are
start variables. -/
theorem entry_readerEnd_segRef (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) :
    ∀ (r : Recipe) (offW vb : ℕ) (ms : List AccTerm),
      r.addresses.Nodup → OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r →
      ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
        recipeStartF NT ws ra cutsAt segs r vb e.2.2 = true ∨
        ∃ c ∈ recipeTriples r, ∃ y b, ReaderEnd NT rail ws0 transportLabel c y b ∧
          recipeStartF NT ws ra cutsAt segs r vb e.2.2 =
            (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧ e.2.1 = segRef segs ra y
  | .coupon l s t, offW, vb, ms, hnd, hR, hW, hA, hl, H, e, he => by
      have hst : s ≠ t := by simp [Expr.addresses] at hnd; exact hnd
      have hmS : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hmT : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hl' : ms.length = (segs (ra s)).length := by simpa [Expr.segSrc] using hl
      have he' : e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW vb ms := he
      obtain ⟨y, b, hy, hv⟩ := entry_readerEnd_coupon NT ws ra cutsAt segs cw cv P X carries tabV rail TableOK ws0
        transportLabel coreOf chartL hws hR hW hA hl' (H.one t hmT) (H.len s hmS) (H.len t hmT) hNT hIn
        (H.chart _ hc0) (H.offOcc _ hc0) e he'
      obtain ⟨e', -, hv', h1, -⟩ := readerEnd_entry_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps [] tabV rail TableOK ws0 transportLabel coreOf chartL hws hst hR hW hA hl' (H.one s hmS)
        (H.one t hmT) (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT hIn (H.shape _ hc0) (H.dec _ hc0) posCtx_id
        (linksLift_self X ws letterCup carries tabOrig tabSteps [] _ vb 0) hy
      refine Or.inr ⟨(l, s, t), hc0, y, b, hy, ?_, entry_segRef_coupon NT ws ra cutsAt segs cw cv P X letterCup
        carries tabOrig tabV rail TableOK ws0 transportLabel coreOf chartL hws hR hW hA hl' (H.one t hmT)
        (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT hIn (H.shape _ hc0) he' hy hv⟩
      rw [hv, ← hv']
      exact h1
  | .identity _, _, _, _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cup _, _, _, _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cap w, _, vb, ms, _, _, _, _, _, _, e, he => by
      left
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      have hk : ci.2 < (cutsAt w).length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hci)).1
      simp only [recipeStartF, decide_eq_true_eq]
      omega
  | .comp f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, e, he => by
      obtain ⟨Hf, Hg⟩ := readerFacts_comp NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.comp f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs f vb e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_left NT ws ra cutsAt segs hb.2
        rcases entry_readerEnd_segRef hNT hIn f offW vb ms (List.nodup_append.mp hnd).1 (occInputsEmpty_comp_left hR)
          hW.1 hA.1 hl Hf e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · exact Or.inr ⟨c, List.mem_append_left _ hc, y, b, hy, hst.trans h1, h2⟩
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.comp f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_right NT ws ra cutsAt segs hb.1
        rcases entry_readerEnd_segRef hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg Hg e he with
          h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · exact Or.inr ⟨c, List.mem_append_right _ hc, y, b, hy, hst.trans h1, h2⟩
  | .tensor f g, offW, vb, ms, hnd, hR, hW, hA, hl, H, e, he => by
      obtain ⟨Hf, Hg⟩ := readerFacts_tensor NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.tensor f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs f vb e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_left NT ws ra cutsAt segs hb.2
        rcases entry_readerEnd_segRef hNT hIn f offW vb _ (List.nodup_append.mp hnd).1
          (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf Hf e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · exact Or.inr ⟨c, List.mem_append_left _ hc, y, b, hy, hst.trans h1, h2⟩
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.tensor f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_right NT ws ra cutsAt segs hb.1
        rcases entry_readerEnd_segRef hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg Hg e he with
          h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · exact Or.inr ⟨c, List.mem_append_right _ hc, y, b, hy, hst.trans h1, h2⟩

variable (listOne : ℕ → Bool) (lab : ℕ → List LabelSeg)

include hws letterCup tabOrig tabSteps in
/-- **A carried variable of a route owner that is no start reads an end at which its strand arrives, and the strand
starts at a place of the target or at an end read by a start variable** (Lemma 14.34: every strand has a chosen start,
with a variable, and its position at a piece is that variable carried along the strand): the variable reads the segment
of the letter of the end; the other end without a partner of the strand is its start (`Expr.otherEnd_out`), a place of
the target or, the strand meeting no place, its preferred end, read by a start variable reading the segment of a letter
of the same strand. -/
theorem carried_start_segRef {r : Recipe} (hnd : r.addresses.Nodup) (hR : OccInputsEmpty NT ws ra r)
    (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r 0 0 [])
    (hsrc : r.segSrc segs ra = []) (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hLL : ∀ c ∈ recipeTriples r, listOne c.1 = NT.listOne c.1)
    (hdir : ∀ a ∈ r.addresses, ∀ i < (ws0.word a).length,
      ((segs (ra a)).getD i (0, false, false, 0)).2.2.1 = (Expr.labOf lab (a, i)).2.2)
    (hF1 : ∀ e, Expr.joinPartner ws0 listOne (letterSrcAt transportLabel coreOf) r e = none →
      e.1 ∈ Expr.positions ws0 r → rail (Expr.letterOf ws0 e.1) = false → Expr.OutEnd r e →
      Expr.OccOut ws0 listOne r e ∨ Expr.TransportOut ws0 transportLabel r e)
    (hArgT : ∀ e, Expr.TransportArg ws0 transportLabel r e →
      Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e)
    (hArgE : ∀ e, Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e →
      Expr.TransportArg ws0 transportLabel r e)
    (hOS : Expr.OutStarts ws0 listOne (letterSrcAt transportLabel coreOf) lab r)
    (hsrc0 : Expr.srcEnds ws0 r = [])
    (hTO : r.TablesOnce ws0 listOne (letterSrcAt transportLabel coreOf))
    (hTC : Expr.TablesContinue ws0 listOne (letterSrcAt transportLabel coreOf) r) (hTy : r.Typed ws0)
    (hlab : r.LabelTyped lab ws0 listOne (letterSrcAt transportLabel coreOf))
    (hraild : ∀ a, rail (dualLetter a) = rail a)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [])
    (hns : recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = false) :
    ∃ y ∈ Expr.positions ws0 r, e.2.1 = segRef segs ra y ∧
      ((∃ (K : ℕ) (x : ℕ × ℕ) (b' : Bool), (Expr.tgtPos ws0 r)[K]? = some (x, b') ∧
          Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r y x) ∨
        ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
          recipeStartF NT ws ra cutsAt segs r 0 e'.2.2 = true ∧
          ∃ x, Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r y x ∧ e'.2.1 = segRef segs ra x) := by
  have hl0 : ([] : List AccTerm).length = (r.segSrc segs ra).length := by rw [hsrc]; rfl
  rcases entry_readerEnd_segRef NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK
      ws0 transportLabel coreOf chartL hws hNT hIn r 0 0 [] hnd hR hW hA hl0 H e he with
    h | ⟨c, hc, y, b, hy, hst, href⟩
  · rw [hns] at h
    cases h
  -- the end read by the variable, at which its strand arrives
  have hfree := readerEnd_free NT ws ra segs rail ws0 listOne transportLabel coreOf chartL hnd hLL H hc hy
  obtain ⟨hc1, hc2⟩ := recipeTriples_addresses r c hc
  have hpos : y ∈ Expr.positions ws0 r := by
    refine List.mem_flatMap.mpr ⟨y.1, ?_, (Expr.mem_posWord ws0).mpr ⟨rfl, ?_⟩⟩
    · rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
    · rcases hy with ⟨-, h, h2, -⟩ | ⟨-, h, h2, h3, -⟩ | ⟨-, h, h2, -⟩
      · rw [h]; exact h2
      · rw [h, h2]; exact h3
      · rw [h]; omega
  have hoff : rail (Expr.letterOf ws0 y) = false := by
    rcases hy with ⟨-, -, -, -, h⟩ | ⟨h0, h1, h2, -⟩ | ⟨h0, h1, h2, -⟩
    · exact h
    · obtain ⟨y1, j⟩ := y
      simp only at h1 h2
      subst h1 h2
      exact (H.offTr c hc h0).1
    · obtain ⟨y1, j⟩ := y
      simp only at h1 h2
      subst h1
      rw [show j = (ws0.word c.2.1).length - 1 by omega]
      exact (H.offTr c hc h0).2
  have hdy : ((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 = (Expr.labOf lab y).2.2 := by
    obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hpos
    obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hya
    exact hdir _ ha _ hlt
  have hendOut : Expr.endOut lab (y, b) = true := by
    rw [hns, hdy] at hst
    simp only [Expr.endOut]
    revert hst
    cases (Expr.labOf lab y).2.2 <;> cases b <;> simp
  -- the other end of the strand without a partner, its start
  obtain ⟨e₁, hne₁, hfree₁, hlink₁, hout₁, -⟩ := Expr.otherEnd_out hnd hTO hTy hlab hTC hfree hpos
  have hpos₁ : e₁.1 ∈ Expr.positions ws0 r := Expr.mem_positions_of_endLinked hlink₁ hpos
  have hoff₁ : rail (Expr.letterOf ws0 e₁.1) = false :=
    Expr.offRails_of_letter (e := (y, b)) hlab hTy hTC hraild hoff e₁ hlink₁
  have hout₁' : Expr.endOut lab e₁ = false := by rw [hout₁, hendOut]; rfl
  have hLy : Expr.Linked ws0 listOne (letterSrcAt transportLabel coreOf) r y e₁.1 := Expr.linked_of_endLinked hlink₁
  refine ⟨y, hpos, href, ?_⟩
  by_cases ht : e₁ ∈ Expr.tgtEnds ws0 r
  · -- a place of the target
    left
    obtain ⟨K, hK⟩ := List.mem_iff_getElem?.mp ht
    unfold Expr.tgtEnds at hK
    rw [List.getElem?_map] at hK
    obtain ⟨⟨x, b'⟩, hxb, hx⟩ := Option.map_eq_some_iff.mp hK
    refine ⟨K, x, b', hxb, ?_⟩
    have hx1 : x = e₁.1 := by rw [← hx]
    rw [hx1]
    exact hLy
  · -- the strand meets no place: its start is an end read by a start variable
    right
    have hread : ∃ c' ∈ recipeTriples r, ReaderEnd NT rail ws0 transportLabel c' e₁.1 e₁.2 := by
      have hins : Expr.InsideEnd c (y, b) := by
        rcases hy with ⟨-, h1, -, h3, -⟩ | ⟨-, h1, -, -, h3⟩ | ⟨-, h1, -, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      have hnb := Expr.insideEnd_not_boundary ws0 r hnd c hc (y, b) hins
      have hpref := hOS.1 e₁ (y, b) hne₁ hfree₁ hfree hpos₁ (Relation.EqvGen.symm _ _ hlink₁)
        (by rw [hsrc0]; simp) ht hnb.1 hnb.2 hout₁'
      have hyk : Expr.OutEnd r (y, b) ∨ Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r (y, b) := by
        rcases hy with ⟨-, h1, -, h3, -⟩ | ⟨-, h1, -, -, h3⟩ | ⟨h0, h1, h2, h3⟩
        · exact Or.inl ⟨c, hc, h1, h3⟩
        · exact Or.inl ⟨c, hc, h1, h3⟩
        · exact Or.inr (hArgT (y, b) ⟨c, hc, h0, h1, h2, h3⟩)
      have hk₁ : Expr.OutEnd r e₁ ∨ Expr.ArgEnd ws0 listOne (letterSrcAt transportLabel coreOf) r e₁ := by
        rcases hpref with ⟨h1, -⟩ | ⟨hi, hrest⟩
        · exact Or.inl h1
        · rcases hyk with h | h
          · exact Or.inl (hi.mpr h)
          · rcases hrest with ⟨ha, -⟩ | ⟨hai, -⟩
            · exact Or.inr ha
            · exact Or.inr (hai.mpr h)
      rcases hk₁ with hO | hA'
      · rcases hF1 e₁ hfree₁ hpos₁ hoff₁ hO with ⟨c', hc', hl, h1, h2, h3⟩ | ⟨c', hc', h0, h1, h2, h3, h4⟩
        · exact ⟨c', hc', Or.inl ⟨(hLL c' hc').symm.trans hl, h1, h2, h3, hoff₁⟩⟩
        · exact ⟨c', hc', Or.inr (Or.inl ⟨h0, h1, h2, h3, h4⟩)⟩
      · obtain ⟨c', hc', h0, h1, h2, h3⟩ := hArgE e₁ hA'
        exact ⟨c', hc', Or.inr (Or.inr ⟨h0, h1, h2, h3⟩)⟩
    obtain ⟨c', hc', hy'⟩ := hread
    obtain ⟨e', he', hst', href'⟩ := readerEnd_entry_segRef NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
      tabSteps tabV rail TableOK ws0 transportLabel coreOf chartL hws hNT hIn r 0 0 [] hnd hR hW hA hl0 H c' hc'
      e₁.1 e₁.2 hy'
    refine ⟨e', he', ?_, e₁.1, hLy, href'⟩
    have hd₁ : ((segs (ra e₁.1.1)).getD e₁.1.2 (0, false, false, 0)).2.2.1 = (Expr.labOf lab e₁.1).2.2 := by
      obtain ⟨a, ha, hya⟩ := List.mem_flatMap.mp hpos₁
      obtain ⟨rfl, hlt⟩ := (Expr.mem_posWord ws0).mp hya
      exact hdir _ ha _ hlt
    rw [hst', hd₁]
    simp only [Expr.endOut] at hout₁'
    revert hout₁'
    cases (Expr.labOf lab e₁.1).2.2 <;> cases e₁.2 <;> simp

end Refs

end SymPlGH.Record.Direct
