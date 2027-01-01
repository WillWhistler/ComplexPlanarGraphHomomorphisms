module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTables

/-!
# The conditions of the oracle values of an owner from its flow

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37).

The members of an owner recipe flow from its creators to its target (`memOut_flow`). When the values of the ends are
carried by the flow (`FlowLaws`) and the creators are those of the recipe (`CreatorsAt`), the members of the creator of
every read cup are the values of the ends of the letters of its word, and the members arriving at every read cap are
the values of the ends of its source; with the cup words and the read cap words off the rails (`TurnsOffRails`) and
every table value typed when the ends of its coupon are, these are the conditions of the oracle values
(`turnVals_of_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Flow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (ws0 : WordProgram) (valT : (ℕ × ℕ) × Bool → AccTerm) (leaf fr : ℕ → H)

/-- **The cup words and the read cap words of a recipe are off the rails**: every cup has no rail letter, every cap
word with a letter off the rails has none on them. -/
def TurnsOffRails : Recipe → Prop
  | .cup w => ∀ x ∈ ws.word (ra w), rail x = false
  | .cap w => railWord rail (portWordAt ws (ra w, false)) = false → ∀ x ∈ ws.word (ra w), rail x = false
  | .comp f g => TurnsOffRails f ∧ TurnsOffRails g
  | .tensor f g => TurnsOffRails f ∧ TurnsOffRails g
  | _ => True

/-- **The tables of a recipe are typed when their coupons are** at the right lift `ρ` and the members `ms`: every table
value is typed at the lifts of its turn coordinates when the members of the target segments of its coupon are the values
of its target ends and the ends of its coupon off the rails are typed by their values. -/
def TableTyped (l s t : ℕ) : Prop :=
  ∀ (ρ : H) (ms : List AccTerm),
    (∀ k < (segs (ra t)).length,
      (mem ((segs (ra t)).getD k (0, false, false, 0))).eval leaf fr = (valT ((t, k), true)).eval leaf fr) →
    (∀ e, e.1 ∈ Expr.positions ws0 (.coupon l s t) → rail ((ws.word (ra e.1.1)).getD e.1.2 (0, false)) = false →
      EndTyped T X ws NT ra cutsAt st tw P segs (.coupon l s t) ρ ((valT e).eval leaf fr) e) →
    ∀ V, tabV l (ra s) (ra t) ms ((segs (ra t)).map mem) = some V →
      TypedSelLH T X.letterOf st tw P (V.map (AccTerm.eval leaf fr))
        ((slotLiftsC T X ws wp (outPC T X ws) ρ (couponExpr NT ws l (ra s) (ra t))).getD
          (inWords NT ws l (ra s) (ra t)) [])

/-- **The conditions of the oracle values of a recipe from its flow** (Lemma 14.34): when the creators are
those of the recipe, the values of the ends are carried by its flow and the members at its source are the values of its
source ends brought back by the multipliers, with the cup words and the read cap words off the rails and every table
typed when its coupon is. -/
theorem turnVals_of_flow : ∀ (r : Recipe) (ρ : H) (offW offV : ℕ) (ms : List AccTerm), r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    FlowLaws NT ws ra cutsAt segs mem ws0 valT r offV →
    ms.length = (r.srcPos ws0).length →
    (∀ i < (r.srcPos ws0).length, AccSame (ms.getD i .one)
      (.mul (.inv (srcMult NT ws ra cutsAt segs r offV i)) (valT ((Expr.srcEnds ws0 r).getD i ((0, 0), false))))) →
    TurnsOffRails ws ra rail r →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
      TableTyped T X ws NT ra cutsAt segs mem tabV rail wp st tw P ws0 valT leaf fr c.1 c.2.1 c.2.2) →
    TurnVals T X ws NT ra cutsAt segs cw cv tabV rail wp st tw P ws0 (fun e => (valT e).eval leaf fr) leaf fr ρ r
      offW offV ms
  | .coupon l s t, ρ, offW, offV, ms, _, hlen, hC, hF, _, _, _, htab => by
      intro hL hT V hV
      obtain ⟨-, hcr⟩ := hF
      have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
      have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
          inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
        wordCount_couponExpr_listOne hL
      have e := hC.1 (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
      simp only [cwAt, hL, and_self, ite_true] at e
      rw [e] at hV
      exact htab (l, s, t) (by simp [recipeTriples]) hL ρ ms
        (fun k hk => hcr k hk _ leaf fr) hT V hV
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cup w, ρ, offW, offV, ms, _, hlen, hC, hF, _, _, hrail, _ => by
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      refine ⟨hrail, by rw [e, List.length_map], fun i hi => ?_⟩
      rw [e, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      have h := hF i hi
      rw [List.getD_eq_getElem _ _ hi] at h
      exact ⟨h.1 _ leaf fr, h.2 _ leaf fr⟩
  | .cap w, ρ, offW, offV, ms, _, hlen, _, _, hms, hin, hrail, _ => by
      intro hr
      have hw : (segs (ra w)).length = (ws0.word w).length := hlen w (by simp [Expr.addresses])
      have hsl : ((Expr.cap w).srcPos ws0).length = 2 * (segs (ra w)).length := by
        simp only [Expr.srcPos, List.length_append, List.length_reverse, List.length_map, Expr.length_posWord, hw]
        omega
      refine ⟨hrail hr, by rw [hms, hsl], fun i hi => ?_⟩
      have h := hin i (by rw [hsl]; exact hi) _ leaf fr
      simp only [srcMult, AccTerm.eval, inv_one, one_mul] at h
      exact h
  | .comp f g, ρ, offW, offV, ms, hT, hlen, hC, hF, hms, hin, hrail, htab => by
      obtain ⟨hTf, hTg, hfg⟩ := hT
      obtain ⟨hFf, hFg, hmid⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
        have := congrArg List.length hfg
        rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlg : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      obtain ⟨hl1, h1⟩ := memOut_flow NT ws ra cutsAt segs mem cw cv ws0 valT f offW offV ms hTf hlf hCf hFf hms hin
      refine ⟨turnVals_of_flow f ρ offW offV ms hTf hlf hCf hFf hms hin hrail.1
          (fun c hc => htab c (by simp [recipeTriples, hc])),
        turnVals_of_flow g ρ _ _ _ hTg hlg hCg hFg (hl1.trans hlenfg) (fun i hi => ?_) hrail.2
          (fun c hc => htab c (by simp [recipeTriples, hc]))⟩
      have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
      intro _ _ leaf' fr'
      rw [h1 i hi' _ leaf' fr']
      have hm := hmid i hi' _ leaf' fr'
      simp only [AccTerm.eval] at hm ⊢
      rw [hm, ← mul_assoc, inv_mul_cancel, one_mul]
  | .tensor f g, ρ, offW, offV, ms, hT, hlen, hC, hF, hms, hin, hrail, htab => by
      obtain ⟨hTf, hTg⟩ := hT
      obtain ⟨hFf, hFg⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlg : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      have hsf : (f.segSrc segs ra).length = (f.srcPos ws0).length := length_segSrc ra segs ws0 f hlf
      have hms' : ms.length = (f.srcPos ws0).length + (g.srcPos ws0).length := by
        simpa [Expr.srcPos] using hms
      set R₂ := rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f)) with hR₂
      have hpf : ∀ i < (f.srcPos ws0).length, AccSame ((armIn NT ws ra cutsAt segs f g offV ms).getD i .one)
          (.mul (.inv (srcMult NT ws ra cutsAt segs f offV i))
            (valT ((Expr.srcEnds ws0 f).getD i ((0, 0), false)))) := by
        intro i hi _ _ leaf' fr'
        have hi2 : i < (f.segSrc segs ra).length := hsf ▸ hi
        have ha : (armIn NT ws ra cutsAt segs f g offV ms).getD i .one = .mul R₂ (ms.getD i .one) := by
          unfold armIn
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
        have hm : srcMult NT ws ra cutsAt segs (.tensor f g) offV i =
            .mul (srcMult NT ws ra cutsAt segs f offV i) R₂ := by
          simp only [srcMult, hi2, ↓reduceIte, hR₂]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD i ((0, 0), false) =
            (Expr.srcEnds ws0 f).getD i ((0, 0), false) :=
          List.getD_append _ _ _ _ (by simpa [Expr.srcEnds] using hi)
        have h := hin i (by simp [Expr.srcPos]; omega) _ leaf' fr'
        rw [hm, he] at h
        rw [ha]
        simp only [AccTerm.eval] at h ⊢
        rw [h, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      have hpg : ∀ i < (g.srcPos ws0).length, AccSame ((ms.drop (f.segSrc segs ra).length).getD i .one)
          (.mul (.inv (srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) i))
            (valT ((Expr.srcEnds ws0 g).getD i ((0, 0), false)))) := by
        intro i hi _ _ leaf' fr'
        have hd : (ms.drop (f.segSrc segs ra).length).getD i .one = ms.getD ((f.segSrc segs ra).length + i) .one := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        have hm : srcMult NT ws ra cutsAt segs (.tensor f g) offV ((f.segSrc segs ra).length + i) =
            srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) i := by
          simp only [srcMult, show ¬ ((f.segSrc segs ra).length + i < (f.segSrc segs ra).length) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD ((f.segSrc segs ra).length + i) ((0, 0), false) =
            (Expr.srcEnds ws0 g).getD i ((0, 0), false) := by
          rw [show Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g from rfl,
            List.getD_append_right _ _ _ _ (by simp [Expr.srcEnds]; omega)]
          congr 1
          simp [Expr.srcEnds]
          omega
        have h := hin ((f.segSrc segs ra).length + i) (by simp [Expr.srcPos]; omega) _ leaf' fr'
        rw [hm, he] at h
        rw [hd]
        exact h
      exact ⟨turnVals_of_flow f _ offW offV _ hTf hlf hCf hFf (by simp [armIn, hsf]; omega) hpf hrail.1
          (fun c hc => htab c (by simp [recipeTriples, hc])),
        turnVals_of_flow g ρ _ _ _ hTg hlg hCg hFg (by simp [hsf]; omega) hpg hrail.2
          (fun c hc => htab c (by simp [recipeTriples, hc]))⟩

end Flow

end SymPlGH.Record.Direct
