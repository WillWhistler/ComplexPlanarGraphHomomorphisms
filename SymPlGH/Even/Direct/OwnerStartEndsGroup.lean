module

public import SymPlGH.Even.Direct.OwnerStartEnds
public import SymPlGH.Even.Direct.TerminalInputs

/-!
# The starts of an owner at the ends its segments leave, in any group

Lemmas 14.34 and 14.36, read at the typed datum (Lemma 14.24).

The members a recipe threads to its atoms are those of their segments at every value of the leaves and the frames in a
group `G` (`DecoThreadInG`); the identities of the terminal flow are identities of the terms (`AccSame`), so they give
this in every group (`decoThreadIn_of_atomsIn_group`). A carried variable of a recipe that is a start variable reads a
segment leaving its coupon or the segment of a cut, so its member is the unit in `G` when the members of the leaving
segments and of the cuts are (`passCarriedR_start_one_group`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The members arriving at the atoms, in a group -/

section Atoms

variable (G : Type) [Group G] (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (cw cv : ℕ → List AccTerm) (rail : Letter → Bool)

/-- **The threaded members at the consumers of a recipe are the decorations, in a group `G`** (as `DecoThreadIn`,
Lemmas 14.34, 14.36 and 14.37): at every value of the leaves and the frames in `G`, the members arriving at every table
are the members of the segments of its input word, and those arriving at a read cap on the word half, at every segment
off the rails, the members of its segments; on the dual half, at every such segment but a cut, the members of the dual
segments. -/
def DecoThreadInG : Recipe → ℕ → ℕ → List AccTerm → Prop
  | .coupon l s _, _, _, ms => NT.listOne l = true → ∀ leaf fr : ℕ → G,
      ms.map (AccTerm.eval leaf fr) = ((segs (ra s)).map mem).map (AccTerm.eval leaf fr)
  | .identity _, _, _, _ => True
  | .cup _, _, _, _ => True
  | .cap w, _, _, ms => ∀ leaf fr : ℕ → G, ∀ i < (segs (ra w)).length,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      (ms.getD ((segs (ra w)).length + i) .one).eval leaf fr =
          (mem ((segs (ra w)).getD i (0, false, false, 0))).eval leaf fr ∧
        (i ∉ (cutsAt w).map Prod.fst → (ms.getD ((segs (ra w)).length - 1 - i) .one).eval leaf fr =
          (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
            !((segs (ra w)).getD i (0, false, false, 0)).2.2.1, ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)).eval
              leaf fr)
  | .comp f g, offW, offV, ms => DecoThreadInG f offW offV ms ∧
      DecoThreadInG g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms => DecoThreadInG f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      DecoThreadInG g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length)

variable (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm)

/-- **The inputs of the atoms read the members of their segments, in every group** (as `decoThreadIn_of_atomsIn`,
Lemma 14.34): when the values of the source ends of every table of list `1` are the members of its source
segments, and those of the letters of every read cap off the rails the members of their segments, the dual ones off the
cuts, the members a recipe threads to its atoms are those members in `G`. -/
theorem decoThreadIn_of_atomsIn_group : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    AtomsIn NT ws ra cutsAt segs cw cv ws0 val r offW offV ms →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → (segs (ra c.2.1)).length = (ws0.word c.2.1).length ∧
      ∀ k < (ws0.word c.2.1).length,
        AccSame (val ((c.2.1, k), false)) (mem ((segs (ra c.2.1)).getD k (0, false, false, 0)))) →
    (∀ w ∈ Expr.capAddrs r, (segs (ra w)).length = (ws0.word w).length ∧ ∀ i < (ws0.word w).length,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      AccSame (val ((w, i), false)) (mem ((segs (ra w)).getD i (0, false, false, 0))) ∧
        (i ∉ (cutsAt w).map Prod.fst → AccSame (val ((w, i), true))
          (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
            !((segs (ra w)).getD i (0, false, false, 0)).2.2.1,
            ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)))) →
    DecoThreadInG G NT ws ra cutsAt segs mem cw cv rail r offW offV ms
  | .coupon l s t, _, _, ms, hA, hc, _ => by
      intro hl leaf fr
      obtain ⟨hlen, hval⟩ := hc (l, s, t) (by simp [recipeTriples]) hl
      simp only at hlen hval
      obtain ⟨hms, hin⟩ := hA
      have hms' : ms.length = (ws0.word s).length := by simpa [Expr.srcPos, Expr.length_posWord] using hms
      refine List.ext_getElem (by simp [hms', hlen]) fun k h₁ h₂ => ?_
      have hk : k < (ws0.word s).length := by simpa [hms'] using h₁
      have h1 := hin k (by simpa [Expr.srcPos, Expr.length_posWord] using hk) _ leaf fr
      have he : (Expr.srcEnds ws0 (.coupon l s t)).getD k ((0, 0), false) = ((s, k), false) := by
        simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, List.getD_eq_getElem?_getD, hk]
      rw [he, List.getD_eq_getElem _ _ (by omega)] at h1
      simp only [List.getElem_map]
      rw [h1, hval k hk _ leaf fr, List.getD_eq_getElem _ _ (by omega)]
  | .identity _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _ => trivial
  | .cap w, _, _, ms, hA, _, hcap => by
      intro leaf fr i hi hrail
      obtain ⟨hlen, hval⟩ := hcap w (by simp [Expr.capAddrs])
      obtain ⟨-, hin⟩ := hA
      have hi' : i < (ws0.word w).length := by omega
      obtain ⟨hv1, hv2⟩ := hval i hi' hrail
      refine ⟨?_, fun hcut => ?_⟩
      · have h1 := hin ((ws0.word w).length + i) (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf fr
        rw [srcEnds_cap_word ws0 hi'] at h1
        rw [hlen, h1]
        exact hv1 _ leaf fr
      · have h1 := hin ((ws0.word w).length - 1 - i) (by simp [Expr.srcPos, Expr.length_posWord]; omega) _ leaf fr
        rw [srcEnds_cap_dual ws0 hi'] at h1
        rw [hlen, h1]
        exact hv2 hcut _ leaf fr
  | .comp f g, offW, offV, ms, hA, hc, hcap =>
      ⟨decoThreadIn_of_atomsIn_group f offW offV ms hA.1 (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hcap w (List.mem_append_left _ h)),
        decoThreadIn_of_atomsIn_group g _ _ _ hA.2 (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hcap w (List.mem_append_right _ h))⟩
  | .tensor f g, offW, offV, ms, hA, hc, hcap =>
      ⟨decoThreadIn_of_atomsIn_group f offW offV _ hA.1 (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hcap w (List.mem_append_left _ h)),
        decoThreadIn_of_atomsIn_group g _ _ _ hA.2 (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hcap w (List.mem_append_right _ h))⟩

end Atoms

/-! ## The start variables at the ends the segments leave, in a group -/

section Starts

variable (G : Type) [Group G] (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  (P : DecoProgram) (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

include hws in
/-- **A start variable of a recipe carries the unit, in a group `G`** (as `passCarriedR_start_one`,
Lemmas 14.34 and 14.36): in a recipe whose occurrences read the empty word, typed by segments of one letter each, its
creators carrying the members of their segments and the members threaded to its tables and caps being those of their
segments in `G`, the member of every carried position at a start variable evaluates to the unit in `G`, when the leaving
output segments of its occurrences, the leaving fresh segments and the leaving read segments of its tables, and the
segments of its cuts, off the rails, have the unit as member in `G`. -/
theorem passCarriedR_start_one_group : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
    AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW offV ms →
    ms.length = (r.segSrc segs ra).length →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    DecoThreadInG G NT ws ra cutsAt segs mem cw cv rail r offW offV ms →
    (∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), P.len σ.1 = 1) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ∀ σ ∈ segs (ra c.2.2), σ.2.2.1 = true →
      ∀ leaf fr : ℕ → G, (mem σ).eval leaf fr = 1) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j σ, (segs (ra c.2.2))[j]? = some σ →
      segFresh NT segs c.1 (ra c.2.1) (ra c.2.2) j = true → σ.2.2.1 = true →
      ∀ leaf fr : ℕ → G, (mem σ).eval leaf fr = 1) →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → ∀ j σ, (segs (ra c.2.1))[j]? = some σ →
      segInFresh NT segs c.1 (ra c.2.1) (ra c.2.2) j = true → σ.2.2.1 = false →
      ∀ leaf fr : ℕ → G, (mem σ).eval leaf fr = 1) →
    (∀ w ∈ r.addresses, ∀ c ∈ cutsAt w,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD c.1 (0, false, false, 0)).1,
        !((segs (ra w)).getD c.1 (0, false, false, 0)).2.1), rail x = false) ∧
      ∀ leaf fr : ℕ → G, (mem ((segs (ra w)).getD c.1 (0, false, false, 0))).eval leaf fr = 1) →
    ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms,
      recipeStartF NT ws ra cutsAt segs r offV e.2.2 = true → ∀ leaf fr : ℕ → G, e.1.eval leaf fr = 1
  | .coupon l s t, offW, offV, ms, hR, hW, hA, hl, hC, hT, hone, hocc1, htab1, hin1, _, e, he, hst, leaf, fr => by
      simp only [Expr.segSrc] at hl
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hone_t : ∀ σ ∈ segs (ra t), P.len σ.1 = 1 := hone t (by simp [Expr.addresses])
      have hws1 : ∀ σ ∈ segs (ra t), (ws.word σ.1).length = 1 := fun σ hσ => by
        rw [← hws σ.1, List.length_map]
        exact hone_t σ hσ
      have he' : e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW offV ms := he
      cases hL : NT.listOne l
      · -- an occurrence of empty input: the readers of its outputs
        obtain ⟨hs, -, hocc, -⟩ := hW
        obtain ⟨k, hk, hin, -⟩ := hocc hL
        have he0 : ws.word (ra s) = [] := hR (l, s, t) hc0 hL
        have hin0 : R.signature.input k = [] := by rw [hin, he0]; rfl
        have he'' : e ∈ passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s t) offW offV ms := he'
        rw [passCarried_coupon_emptyIn NT ws ra segs P X cw cv hws hL hk hs he0 hin hl] at he''
        have hpos : 0 < nVars (recipeC NT ws ra cutsAt (.coupon l s t)) := nVars_coupon_pos NT ws ra hL hk
        have hcv : cv offV = (segs (ra t)).map mem := by
          rw [hC.2 offV le_rfl (by omega)]
          simp [cvAt, hL]
        obtain ⟨j, σ, m, hσ, hm, rfl⟩ : ∃ j σ m, (segs (ra t))[j]? = some σ ∧ (cv offV)[j]? = some m ∧
            e = (m, (σ.1, 0, σ.2.1), offV + 1 + j) := by
          cases hd : decoderLeg NT ws l (ra t) k with
          | none =>
              simp only [hd] at he''
              exact mem_carriedAt_one P hone_t he''
          | some _ =>
              simp only [hd] at he''
              obtain ⟨j, σ, m, hσ, hm, he⟩ := mem_carriedAt_one P
                (fun τ hτ => hone_t τ ((List.dropLast_prefix _).subset hτ)) he''
              exact ⟨j, σ, m, getElem?_of_dropLast hσ, hm, he⟩
        have hdir : σ.2.2.1 = true := by
          simp only [recipeStartF, hL, Bool.false_eq_true, ↓reduceIte, hk, hin0, List.length_nil, Nat.add_zero,
            Bool.and_eq_true, decide_eq_true_eq] at hst
          rw [show offV + 1 + j - (offV + 1) = j by omega, segDirAt_one ws hws1 hσ] at hst
          exact hst.2
        have hmσ : m = mem σ := by
          rw [hcv, List.getElem?_map, hσ] at hm
          exact (Option.some.inj hm).symm
        rw [hmσ]
        exact hocc1 (l, s, t) hc0 hL σ (List.mem_of_getElem? hσ) hdir leaf fr
      · simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he'
        have hfa := hW.2.2.2 hL
        rcases he' with he' | he'
        · -- a reader of a read input
          unfold inCarried at he'
          cases hi : inReadOf NT ws l (ra s) (ra t) with
          | none => simp [hi] at he'
          | some ri =>
              simp only [hi] at he'
              obtain ⟨i, j, σ, m, hij, hσ, hm, rfl⟩ := mem_freshCarried P hl he'
              have hiv : i < inVars NT ws l (ra s) (ra t) := by
                rw [inVars_eq_length hfa offV ms hl]
                simp only [inCarried, hi, length_freshCarried, hl, Nat.min_self]
                exact lt_length_of_getElem? hij
              have hdir : σ.2.2.1 = false := by
                simp only [recipeStartF, hL, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
                  decide_eq_true_eq] at hst
                rcases hst with ⟨-, hst⟩ | ⟨⟨h1, -⟩, -⟩
                · rw [show offV + i - offV = i by omega] at hst
                  simp only [inStartAt, hij, List.getD_eq_getElem?_getD, hσ, Option.getD_some,
                    Bool.not_eq_true'] at hst
                  exact hst
                · omega
              have hflag := (flag_of_getElem?_filter hij).1
              have hth := congrArg (fun L => L[j]?) (hT hL leaf fr)
              simp only [List.getElem?_map, hm, hσ, Option.map_some, Option.some.injEq] at hth
              rw [hth]
              exact hin1 (l, s, t) hc0 hL j σ hσ hflag hdir leaf fr
        · -- a reader of a fresh output
          have hlenT : (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length := by
            have := hA
            simp only [AtomsOK, hL, ↓reduceIte] at this
            exact this.1
          obtain ⟨i, j, σ, m, hij, hσ, hm, rfl⟩ := mem_freshCarried P hlenT he'
          have hdir : σ.2.2.1 = true := by
            simp only [recipeStartF, hL, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
              decide_eq_true_eq] at hst
            rcases hst with ⟨⟨-, h2⟩, -⟩ | ⟨-, hst⟩
            · omega
            · rw [show offV + inVars NT ws l (ra s) (ra t) + i - (offV + inVars NT ws l (ra s) (ra t)) = i by
                omega] at hst
              simp only [freshStartAt, hij, List.getD_eq_getElem?_getD, hσ, Option.getD_some] at hst
              exact hst
          have hflag := (flag_of_getElem?_filter hij).1
          have hcw : cw (offW + inWords NT ws l (ra s) (ra t)) = (segs (ra t)).map mem := by
            have hwc : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
                inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
              wordCount_couponExpr_listOne hL
            have h1 := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
            rw [hC.1 _ (by omega) (by omega)]
            simp [cwAt, hL]
          have hmσ : m = mem σ := by
            rw [hcw, List.getElem?_map, hσ] at hm
            exact (Option.some.inj hm).symm
          rw [hmσ]
          exact htab1 (l, s, t) hc0 hL j σ hσ hflag hdir leaf fr
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, he, _, _, _ => by simp [passCarriedR] at he
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, he, _, _, _ => by simp [passCarriedR] at he
  | .cap w, offW, offV, ms, _, hW, _, _, _, hT, _, _, _, _, hcut1, e, he, _, leaf, fr => by
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      have hcw : (cutsAt w)[ci.2]? = some ci.1 := List.mem_zipIdx_iff_getElem?.mp hci
      have hc : ci.1 ∈ cutsAt w := List.mem_of_getElem? hcw
      obtain ⟨hoff, hone⟩ := hcut1 w (by simp [Expr.addresses]) ci.1 hc
      have hlt : ci.1.1 < (segs (ra w)).length := (hW.2 ci.1 hc).1
      have h := (hT leaf fr ci.1.1 hlt hoff).1
      simp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, h]
      exact hone leaf fr
  | .comp f g, offW, offV, ms, hR, hW, hA, hl, hC, hT, hone, hocc1, htab1, hin1, hcut1, e, he, hst, leaf, fr => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW offV ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW offV ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.mem_append] at he
      simp only [recipeStartF, Bool.or_eq_true] at hst
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV ms e he)
        rcases hst with hst | hst
        · exact passCarriedR_start_one_group f offW offV ms (occInputsEmpty_comp_left hR) hW.1 hA.1 hl hCf hT.1
            (fun a ha => hone a (List.mem_append_left _ ha)) (fun c hc => hocc1 c (List.mem_append_left _ hc))
            (fun c hc => htab1 c (List.mem_append_left _ hc)) (fun c hc => hin1 c (List.mem_append_left _ hc))
            (fun w hw => hcut1 w (List.mem_append_left _ hw)) e he hst leaf fr
        · have := recipeStartF_range NT ws ra cutsAt segs g _ _ hst
          omega
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        rcases hst with hst | hst
        · have := recipeStartF_range NT ws ra cutsAt segs f _ _ hst
          omega
        · exact passCarriedR_start_one_group g _ _ _ (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg hCg hT.2
            (fun a ha => hone a (List.mem_append_right _ ha)) (fun c hc => hocc1 c (List.mem_append_right _ hc))
            (fun c hc => htab1 c (List.mem_append_right _ hc)) (fun c hc => hin1 c (List.mem_append_right _ hc))
            (fun w hw => hcut1 w (List.mem_append_right _ hw)) e he hst leaf fr
  | .tensor f g, offW, offV, ms, hR, hW, hA, hl, hC, hT, hone, hocc1, htab1, hin1, hcut1, e, he, hst, leaf, fr => by
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g offV ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      simp only [passCarriedR, List.mem_append] at he
      simp only [recipeStartF, Bool.or_eq_true] at hst
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW offV _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW offV _ e he)
        rcases hst with hst | hst
        · exact passCarriedR_start_one_group f offW offV _ (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf hCf hT.1
            (fun a ha => hone a (List.mem_append_left _ ha)) (fun c hc => hocc1 c (List.mem_append_left _ hc))
            (fun c hc => htab1 c (List.mem_append_left _ hc)) (fun c hc => hin1 c (List.mem_append_left _ hc))
            (fun w hw => hcut1 w (List.mem_append_left _ hw)) e he hst leaf fr
        · have := recipeStartF_range NT ws ra cutsAt segs g _ _ hst
          omega
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        rcases hst with hst | hst
        · have := recipeStartF_range NT ws ra cutsAt segs f _ _ hst
          omega
        · exact passCarriedR_start_one_group g _ _ _ (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg hCg hT.2
            (fun a ha => hone a (List.mem_append_right _ ha)) (fun c hc => hocc1 c (List.mem_append_right _ hc))
            (fun c hc => htab1 c (List.mem_append_right _ hc)) (fun c hc => hin1 c (List.mem_append_right _ hc))
            (fun w hw => hcut1 w (List.mem_append_right _ hw)) e he hst leaf fr

end Starts

end SymPlGH.Record.Direct
