module

public import SymPlGH.Even.Direct.TerminalPassages

/-!
# The frames the owners thread at a terminal state contain the frames of their anchors

Lemma 14.34 and Section 14 (an entering end reads the frame of its run and the leaving end reads the
group term computed by that node; the rank counts passages of the strand through owners and increases on the
ribbons).

A value along a walk carries the frames of its first value (`frames_walkVal_sup`), so the value of an end carries the
frames of the anchor value of its cut strand (`frames_ownerVal_sup`). The members a recipe threads to its target carry
the frames required at its target ends, when its creators carry those required at their letters and the required frames
agree across the joins and the letters off the cap words (`memOut_frames_sup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Walk

variable {α : Type} {P : Bool → α → Option α} (fac : Bool → α → AccTerm)

/-- **A value along a walk carries the frames of its first value.** -/
theorem frames_walkVal_sup (s : α × Bool) (v₀ : AccTerm) :
    ∀ k, ∀ j ∈ v₀.frames, j ∈ (walkVal fac P s v₀ k).frames
  | 0, j, hj => hj
  | k + 1, j, hj => by
      cases h : pairSeq P k s with
      | some t =>
          rw [walkVal_succ fac h]
          simp only [AccTerm.frames]
          exact List.mem_append_right _ (frames_walkVal_sup s v₀ k j hj)
      | none =>
          simp only [walkVal, h]
          exact frames_walkVal_sup s v₀ k j hj

end Walk

section Owner

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {p : MacroState}

/-- **The value of an end carries the frames of the anchor value of its cut strand.** -/
theorem frames_ownerVal_sup (anchorVal : (ℕ × ℕ) × Bool → AccTerm) (v : MacroVertex) (r : Recipe)
    (e : (ℕ × ℕ) × Bool) :
    ∀ j ∈ (anchorVal (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
        (ownerLab listOne tsrc p v) r e)).frames,
      j ∈ (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e).frames := by
  intro j hj
  unfold ownerVal Expr.endVal
  exact frames_walkVal_sup _ _ _ _ j hj

end Owner

/-! ## The frames threaded through a recipe -/

section FramesFlow

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (A : (ℕ × ℕ) × Bool → List ℕ)

/-- **The frames a recipe threads to its target contain those required at its target ends** (Lemma 14.34), when the
creators carry the frames required at their letters, the members at its source those required at its source ends, and
the required frames agree across the joins and the letters off the cap words. -/
theorem memOut_frames_sup : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.addresses.Nodup → r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true ∨
      ∃ k, NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k) →
    (∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' → A e' = A e) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r → A (x, true) = A (x, false)) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r →
      ∀ j ∈ A (x, true), j ∈ (mem ((segs (ra x.1)).getD x.2 (0, false, false, 0))).frames) →
    ms.length = (r.srcPos ws0).length →
    (∀ i < (r.srcPos ws0).length, ∀ j ∈ A ((Expr.srcEnds ws0 r).getD i ((0, 0), false)),
      j ∈ (ms.getD i .one).frames) →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.tgtPos ws0).length ∧
      ∀ k < (r.tgtPos ws0).length, ∀ j ∈ A ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)),
        j ∈ ((memOut NT ws ra cutsAt segs cw cv r offW offV ms).getD k .one).frames
  | .coupon l s t, offW, offV, ms, _, _, hlen, hC, hkind, _, _, hcr, _, _ => by
      have ht : (segs (ra t)).length = (ws0.word t).length := hlen t (by simp [Expr.addresses])
      have hpos : ∀ k < (ws0.word t).length, (t, k) ∈ Expr.positions ws0 (.coupon l s t) := fun k hk =>
        List.mem_flatMap.mpr ⟨t, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hk⟩⟩
      have hout : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms = (segs (ra t)).map mem := by
        cases hL : NT.listOne l
        · obtain ⟨k, hk⟩ := (hkind (l, s, t) (by simp [recipeTriples])).resolve_left (by simp [hL])
          have hn : 0 < nVars (recipeC NT ws ra cutsAt (.coupon l s t)) := by
            cases hd : decoderLeg NT ws l (ra t) k with
            | none =>
                have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                  List.length_nil]
                omega
            | some r =>
                have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                  List.length_nil]
                omega
          have e := hC.2 offV le_rfl (by omega)
          simp only [cvAt, hL, and_self, ite_true] at e
          simp [memOut, hL, hk, e]
        · have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
          have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
              inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
            wordCount_couponExpr_listOne hL
          have e := hC.1 (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
          simp only [cwAt, hL, and_self, ite_true] at e
          simp [memOut, hL, e]
      rw [hout]
      refine ⟨by simp [Expr.tgtPos, Expr.length_posWord, ht], fun k hk j hj => ?_⟩
      have hk' : k < (segs (ra t)).length := by simpa [Expr.tgtPos, Expr.length_posWord, ht] using hk
      rw [tgtEnds_coupon_getD ws0 l s t k (ht ▸ hk')] at hj
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
      have h := hcr (t, k) (hpos k (ht ▸ hk')) (by simp [Expr.capAddrs])
      rw [List.getD_eq_getElem _ _ hk'] at h
      exact h j hj
  | .identity w, _, _, ms, _, _, _, _, _, _, hlet, _, hms, hin => by
      refine ⟨by simpa [memOut, Expr.srcPos, Expr.tgtPos] using hms, fun k hk j hj => ?_⟩
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have hs : (Expr.srcEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), false) := by
        simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, hk']
      have htg : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, hk']
      rw [htg, hlet (w, k) (List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr
        ⟨rfl, hk'⟩⟩) (by simp [Expr.capAddrs])] at hj
      have h1 := hin k (by simpa [Expr.srcPos, Expr.length_posWord] using hk') j (by rw [hs]; exact hj)
      simpa [memOut] using h1
  | .cup w, offW, offV, ms, _, _, hlen, hC, _, _, hlet, hcr, _, _ => by
      have hw : (segs (ra w)).length = (ws0.word w).length := hlen w (by simp [Expr.addresses])
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      have hout : memOut NT ws ra cutsAt segs cw cv (.cup w) offW offV ms =
          (segs (ra w)).map mem ++ ((segs (ra w)).map mem).reverse := by
        simp [memOut, e]
      rw [hout]
      have htl : ((Expr.cup w).tgtPos ws0).length = 2 * (ws0.word w).length := by
        simp [Expr.tgtPos, Expr.length_posWord]
        omega
      have hpos : ∀ i < (ws0.word w).length, (w, i) ∈ Expr.positions ws0 (.cup w) := fun i hi =>
        List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hi⟩⟩
      have hnc : ∀ i : ℕ, (w, i).1 ∉ Expr.capAddrs (.cup w) := fun _ => by simp [Expr.capAddrs]
      refine ⟨by simp [htl, hw]; omega, fun k hk j hj => ?_⟩
      rw [htl] at hk
      rw [tgtEnds_cup_getD ws0 hk] at hj
      by_cases hkn : k < (ws0.word w).length
      · simp only [hkn, ↓reduceIte] at hj
        have hk1 : k < (segs (ra w)).length := hw ▸ hkn
        rw [List.getD_append _ _ _ _ (by simpa using hk1), List.getD_eq_getElem _ _ (by simpa using hk1),
          List.getElem_map]
        have h := hcr (w, k) (hpos k hkn) (hnc k)
        rw [List.getD_eq_getElem _ _ hk1] at h
        exact h j hj
      · simp only [hkn, ↓reduceIte] at hj
        have hk1 : 2 * (ws0.word w).length - 1 - k < (segs (ra w)).length := by omega
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.getD_reverse _ (by simp; omega),
          List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        have hidx : (segs (ra w)).length - 1 - (k - (segs (ra w)).length) = 2 * (ws0.word w).length - 1 - k := by
          omega
        simp only [hidx]
        have hj' : 2 * (ws0.word w).length - 1 - k < (ws0.word w).length := by omega
        have h := hcr (w, 2 * (ws0.word w).length - 1 - k) (hpos _ hj') (hnc _)
        rw [List.getD_eq_getElem _ _ hk1] at h
        rw [← hlet (w, 2 * (ws0.word w).length - 1 - k) (hpos _ hj') (hnc _)] at hj
        exact h j hj
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨by simp [memOut, Expr.tgtPos], fun k hk => by simp [Expr.tgtPos] at hk⟩
  | .comp f g, offW, offV, ms, hnd, hT, hlen, hC, hkind, hjoin, hlet, hcr, hms, hin => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg, hfg⟩ := hT
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
        have := congrArg List.length hfg
        rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hxa⟩
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hxa⟩
      have hjf : ∀ e e', Expr.joinPartner ws0 listOne tsrc f e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        rw [Expr.joinPartner_comp, h]
        rfl
      have hjg : ∀ e e', Expr.joinPartner ws0 listOne tsrc g e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc fun hpf =>
            List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hpf)
              (Expr.addr_of_mem_positions ws0 hpg)
        rw [Expr.joinPartner_comp, hfe, h]
        rfl
      obtain ⟨hl1, h1⟩ := memOut_frames_sup f offW offV ms hf hTf (fun a ha => hlen a (List.mem_append_left _ ha))
        hCf (fun c hc => hkind c (List.mem_append_left _ hc)) hjf
        (fun x hx hc => hlet x (hposf x hx) (hnf x hx hc)) (fun x hx hc => hcr x (hposf x hx) (hnf x hx hc)) hms
        hin
      exact memOut_frames_sup g _ _ _ hg hTg (fun a ha => hlen a (List.mem_append_right _ ha)) hCg
        (fun c hc => hkind c (List.mem_append_right _ hc)) hjg
        (fun x hx hc => hlet x (hposg x hx) (hng x hx hc)) (fun x hx hc => hcr x (hposg x hx) (hng x hx hc))
        (hl1.trans hlenfg) fun i hi j hj => by
          have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
          have hmid := (joinPartner_comp_mid NT ws ra cutsAt segs ws0 listOne tsrc hnd (offV := offV) (k := i)
            (by simpa [Expr.tgtEnds] using hi') (by simp [Expr.tgtEnds, Expr.srcEnds, hlenfg])).1
          rw [hjoin _ _ hmid] at hj
          exact h1 i hi' j hj
  | .tensor f g, offW, offV, ms, hnd, hT, hlen, hC, hkind, hjoin, hlet, hcr, hms, hin => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg⟩ := hT
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlg : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      have hsf : (f.segSrc segs ra).length = (f.srcPos ws0).length := length_segSrc ra segs ws0 f hlf
      have hms' : ms.length = (f.srcPos ws0).length + (g.srcPos ws0).length := by
        simpa [Expr.srcPos] using hms
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hxa⟩
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hxa⟩
      have hjf : ∀ e e', Expr.joinPartner ws0 listOne tsrc f e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        rw [Expr.joinPartner_tensor, h]
        rfl
      have hjg : ∀ e e', Expr.joinPartner ws0 listOne tsrc g e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc fun hpf =>
            List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hpf)
              (Expr.addr_of_mem_positions ws0 hpg)
        rw [Expr.joinPartner_tensor, hfe, h]
        rfl
      -- the first arm reads the members of its source, multiplied by a term without frames
      have hpf : ∀ i < (f.srcPos ws0).length, ∀ j ∈ A ((Expr.srcEnds ws0 f).getD i ((0, 0), false)),
          j ∈ ((armIn NT ws ra cutsAt segs f g offV ms).getD i .one).frames := by
        intro i hi j hj
        have hi2 : i < (f.segSrc segs ra).length := hsf ▸ hi
        have ha : (armIn NT ws ra cutsAt segs f g offV ms).getD i .one =
            .mul (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f)))
              (ms.getD i .one) := by
          unfold armIn
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
        rw [ha]
        simp only [AccTerm.frames, frames_rootTerm, List.nil_append]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD i ((0, 0), false) =
            (Expr.srcEnds ws0 f).getD i ((0, 0), false) :=
          List.getD_append _ _ _ _ (by simpa [Expr.srcEnds] using hi)
        exact hin i (by simp [Expr.srcPos]; omega) j (by rw [he]; exact hj)
      -- the second arm reads the rest of the source
      have hpg : ∀ i < (g.srcPos ws0).length, ∀ j ∈ A ((Expr.srcEnds ws0 g).getD i ((0, 0), false)),
          j ∈ ((ms.drop (f.segSrc segs ra).length).getD i .one).frames := by
        intro i hi j hj
        have hd : (ms.drop (f.segSrc segs ra).length).getD i .one = ms.getD ((f.segSrc segs ra).length + i) .one := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD ((f.segSrc segs ra).length + i) ((0, 0), false) =
            (Expr.srcEnds ws0 g).getD i ((0, 0), false) := by
          rw [show Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g from rfl,
            List.getD_append_right _ _ _ _ (by simp [Expr.srcEnds]; omega)]
          congr 1
          simp [Expr.srcEnds]
          omega
        rw [hd]
        exact hin ((f.segSrc segs ra).length + i) (by simp [Expr.srcPos]; omega) j (by rw [he]; exact hj)
      obtain ⟨hl1, h1⟩ := memOut_frames_sup f offW offV (armIn NT ws ra cutsAt segs f g offV ms) hf hTf hlf hCf
        (fun c hc => hkind c (List.mem_append_left _ hc)) hjf
        (fun x hx hc => hlet x (hposf x hx) (hnf x hx hc)) (fun x hx hc => hcr x (hposf x hx) (hnf x hx hc))
        (by simp [armIn, hsf]; omega) hpf
      obtain ⟨hl2, h2⟩ := memOut_frames_sup g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) hg hTg hlg hCg (fun c hc => hkind c (List.mem_append_right _ hc)) hjg
        (fun x hx hc => hlet x (hposg x hx) (hng x hx hc)) (fun x hx hc => hcr x (hposg x hx) (hng x hx hc))
        (by simp [hsf]; omega) hpg
      have hte : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      refine ⟨by simp [memOut, hl1, hl2, Expr.tgtPos], fun k hk j hj => ?_⟩
      change j ∈ ((memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        memOut NT ws ra cutsAt segs cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)).getD k .one).frames
      rw [hte] at hj
      by_cases hkf : k < (f.tgtPos ws0).length
      · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hkf)]
        rw [List.getD_append _ _ _ _ (by simpa [Expr.tgtEnds] using hkf)] at hj
        exact h1 k hkf j hj
      · rw [List.getD_append_right _ _ _ _ (by rw [hl1]; omega), hl1]
        rw [List.getD_append_right _ _ _ _ (by simp [Expr.tgtEnds]; omega)] at hj
        have hlt : (Expr.tgtEnds ws0 f).length = (f.tgtPos ws0).length := by simp [Expr.tgtEnds]
        rw [hlt] at hj
        exact h2 _ (by simp [Expr.tgtPos] at hk; omega) j hj

end FramesFlow

end SymPlGH.Record.Direct
