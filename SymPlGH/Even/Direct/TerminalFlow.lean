module

public import SymPlGH.Even.Direct.TerminalEnds
public import SymPlGH.Even.Direct.NodeDecoMembers
public import SymPlGH.Even.Direct.Replay.ReplayTransportStart

/-!
# The members a recipe threads, read on the ends of its letters

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`).

The members of an owner recipe flow from its creators (the read cups, the tables and the outputs of the occurrences) to
its target (`memOut`): unchanged through identities and composites, multiplied on the left by the list of the second
arm at the input of the first arm of a tensor product. A member entering the source place `k` of a recipe is multiplied
by `srcMult` on its way to the atom it reaches. Given values on the ends of the letters (`val`) that agree with the
members of the creators and are carried across every composite by these multipliers (`FlowLaws`), the members the recipe
threads to its target are the values of its target ends (`memOut_flow`), whenever the members at its source are the
values of its source ends brought back by the multipliers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **Two terms of one value** at every value of the variables and the frames, in every group. -/
def AccSame (a b : AccTerm) : Prop := ∀ (G : Type) [Group G] (leaf fr : ℕ → G), a.eval leaf fr = b.eval leaf fr

section Flow

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm)
  (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm)

/-- **The multiplier of a member entering the source place `k` of a recipe** (the variable offset `offV`): the lists of
the second arms of the tensor products whose first arm it enters on its way to the atom it reaches. -/
def srcMult : Recipe → ℕ → ℕ → AccTerm
  | .comp f _, offV, k => srcMult f offV k
  | .tensor f g, offV, k =>
      if k < (f.segSrc segs ra).length then
        .mul (srcMult f offV k) (rootTerm (recipeC NT ws ra cutsAt g)
          (offV + nVars (recipeC NT ws ra cutsAt f)))
      else srcMult g (offV + nVars (recipeC NT ws ra cutsAt f)) (k - (f.segSrc segs ra).length)
  | _, _, _ => .one

/-- **The values of the ends carried by the flow of a recipe** (Lemma 14.34): every coupon is a table or an
occurrence whose output segments have the values of the outer ends of their letters as members; the two ends of a letter
of an identity have one value; a read cup gives the member of each segment of its word to both ends of its letter; and
across the middle word of every composite the value of the end of the second arm is that of the end of the first arm
multiplied as it enters the second arm. -/
def FlowLaws : Recipe → ℕ → Prop
  | .coupon l s t, _ => (NT.listOne l = true ∨ ∃ k, NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k) ∧
      ∀ k < (segs (ra t)).length, AccSame (mem ((segs (ra t)).getD k (0, false, false, 0))) (val ((t, k), true))
  | .identity w, _ => ∀ i < (ws0.word w).length, AccSame (val ((w, i), false)) (val ((w, i), true))
  | .cup w, _ => ∀ i < (segs (ra w)).length,
      AccSame (mem ((segs (ra w)).getD i (0, false, false, 0))) (val ((w, i), true)) ∧
        AccSame (mem ((segs (ra w)).getD i (0, false, false, 0))) (val ((w, i), false))
  | .cap _, _ => True
  | .comp f g, offV => FlowLaws f offV ∧ FlowLaws g (offV + nVars (recipeC NT ws ra cutsAt f)) ∧
      ∀ k < (f.tgtPos ws0).length, AccSame (val ((Expr.srcEnds ws0 g).getD k ((0, 0), false)))
        (.mul (srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) k)
          (val ((Expr.tgtEnds ws0 f).getD k ((0, 0), false))))
  | .tensor f g, offV => FlowLaws f offV ∧ FlowLaws g (offV + nVars (recipeC NT ws ra cutsAt f))

/-- The source segments of a recipe are as many as the letters of its source, when every word has as many segments as
letters. -/
theorem length_segSrc : ∀ r : Recipe, (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    (r.segSrc segs ra).length = (r.srcPos ws0).length
  | .coupon _ s _, h => by
      simp [Expr.segSrc, Expr.srcPos, Expr.length_posWord, h s (by simp [Expr.addresses])]
  | .identity w, h => by
      simp [Expr.segSrc, Expr.srcPos, Expr.length_posWord, h w (by simp [Expr.addresses])]
  | .cup _, _ => rfl
  | .cap w, h => by
      simp [Expr.segSrc, Expr.srcPos, Expr.length_posWord, dualSegs, h w (by simp [Expr.addresses])]
  | .comp f _, h => length_segSrc f fun a ha => h a (List.mem_append_left _ ha)
  | .tensor f g, h => by
      simp only [Expr.segSrc, Expr.srcPos, List.length_append]
      rw [length_segSrc f fun a ha => h a (List.mem_append_left _ ha),
        length_segSrc g fun a ha => h a (List.mem_append_right _ ha)]

/-- The target end of a coupon at an index `k` below the length of its target word is the end of
    the target word at `k` with the flag `true`. -/
theorem tgtEnds_coupon_getD (l s t k : ℕ) (hk : k < (ws0.word t).length) :
    (Expr.tgtEnds ws0 (.coupon l s t)).getD k ((0, 0), false) = ((t, k), true) := by
  simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, hk]

/-- The target end of a cup at an index `k` below twice the word length is the end of the word at
    `k` with the flag `true` when `k` is below the length, and at `2 * len - 1 - k` with the flag
    `false` otherwise. -/
theorem tgtEnds_cup_getD {w k : ℕ} (hk : k < 2 * (ws0.word w).length) :
    (Expr.tgtEnds ws0 (.cup w)).getD k ((0, 0), false) =
      if k < (ws0.word w).length then ((w, k), true) else ((w, 2 * (ws0.word w).length - 1 - k), false) := by
  unfold Expr.tgtEnds
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  simp only [Expr.tgtPos]
  by_cases h : k < (ws0.word w).length
  · rw [List.getElem?_append_left (by simpa [Expr.length_posWord] using h)]
    simp [List.getElem?_map, Expr.getElem?_posWord ws0 h, h]
  · rw [List.getElem?_append_right (by simp [Expr.length_posWord]; omega),
      List.getElem?_reverse (by simp [Expr.length_posWord]; omega)]
    simp only [List.length_map, Expr.length_posWord, List.getElem?_map]
    rw [Expr.getElem?_posWord ws0 (by omega)]
    have e : (ws0.word w).length - 1 - (k - (ws0.word w).length) = 2 * (ws0.word w).length - 1 - k := by omega
    simp [h, e]

/-- **The members a recipe threads to its target are the values of its target ends** (Lemma 14.34), when the
members at its source are the values of its source ends brought back by the multipliers and the values are carried by
its flow. -/
theorem memOut_flow : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    FlowLaws NT ws ra cutsAt segs mem ws0 val r offV →
    ms.length = (r.srcPos ws0).length →
    (∀ i < (r.srcPos ws0).length, AccSame (ms.getD i .one)
      (.mul (.inv (srcMult NT ws ra cutsAt segs r offV i))
        (val ((Expr.srcEnds ws0 r).getD i ((0, 0), false))))) →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.tgtPos ws0).length ∧
      ∀ k < (r.tgtPos ws0).length, AccSame ((memOut NT ws ra cutsAt segs cw cv r offW offV ms).getD k .one)
        (val ((Expr.tgtEnds ws0 r).getD k ((0, 0), false)))
  | .coupon l s t, offW, offV, ms, _, hlen, hC, hF, _, _ => by
      obtain ⟨hkind, hcr⟩ := hF
      have ht : (segs (ra t)).length = (ws0.word t).length := hlen t (by simp [Expr.addresses])
      have hout : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms = (segs (ra t)).map mem := by
        cases hL : NT.listOne l
        · obtain ⟨k, hk⟩ := hkind.resolve_left (by simp [hL])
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
      refine ⟨by simp [Expr.tgtPos, Expr.length_posWord, ht], fun k hk => ?_⟩
      have hk' : k < (segs (ra t)).length := by simpa [Expr.tgtPos, Expr.length_posWord, ht] using hk
      rw [tgtEnds_coupon_getD ws0 l s t k (ht ▸ hk'), List.getD_eq_getElem _ _ (by simpa using hk'),
        List.getElem_map]
      have := hcr k hk'
      rwa [List.getD_eq_getElem _ _ hk'] at this
  | .identity w, _, _, ms, _, _, _, hF, hms, hin => by
      refine ⟨by simpa [memOut, Expr.srcPos, Expr.tgtPos] using hms, fun k hk => ?_⟩
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      intro _ _ leaf fr
      have h1 := hin k (by simpa [Expr.srcPos, Expr.length_posWord] using hk') _ leaf fr
      show (ms.getD k .one).eval leaf fr = _
      rw [h1]
      have hs : (Expr.srcEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), false) := by
        simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, hk']
      have htg : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, hk']
      rw [hs, htg]
      simp only [srcMult, AccTerm.eval, inv_one, one_mul]
      exact hF k hk' _ leaf fr
  | .cup w, offW, offV, ms, _, hlen, hC, hF, _, _ => by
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
      refine ⟨by simp [htl, hw]; omega, fun k hk => ?_⟩
      rw [htl] at hk
      rw [tgtEnds_cup_getD ws0 hk]
      by_cases hkn : k < (ws0.word w).length
      · simp only [hkn, ↓reduceIte]
        have hk1 : k < (segs (ra w)).length := hw ▸ hkn
        rw [List.getD_append _ _ _ _ (by simpa using hk1), List.getD_eq_getElem _ _ (by simpa using hk1),
          List.getElem_map]
        have := (hF k hk1).1
        rwa [List.getD_eq_getElem _ _ hk1] at this
      · simp only [hkn, ↓reduceIte]
        have hk1 : 2 * (ws0.word w).length - 1 - k < (segs (ra w)).length := by omega
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.getD_reverse _ (by simp; omega),
          List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
        have hidx : (segs (ra w)).length - 1 - (k - (segs (ra w)).length) = 2 * (ws0.word w).length - 1 - k := by
          omega
        have := (hF _ hk1).2
        rw [List.getD_eq_getElem _ _ hk1] at this
        simp only [hidx]
        exact this
  | .cap _, _, _, _, _, _, _, _, _, _ => ⟨by simp [memOut, Expr.tgtPos], fun k hk => by simp [Expr.tgtPos] at hk⟩
  | .comp f g, offW, offV, ms, hT, hlen, hC, hF, hms, hin => by
      obtain ⟨hTf, hTg, hfg⟩ := hT
      obtain ⟨hFf, hFg, hmid⟩ := hF
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
        have := congrArg List.length hfg
        rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
      obtain ⟨hl1, h1⟩ := memOut_flow f offW offV ms hTf (fun a ha => hlen a (List.mem_append_left _ ha)) hCf hFf
        hms hin
      obtain ⟨hl2, h2⟩ := memOut_flow g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) hTg
        (fun a ha => hlen a (List.mem_append_right _ ha)) hCg hFg
        (hl1.trans hlenfg) fun i hi => by
          have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
          intro _ _ leaf fr
          rw [h1 i hi' _ leaf fr]
          have hm := hmid i hi' _ leaf fr
          simp only [AccTerm.eval] at hm ⊢
          rw [hm, ← mul_assoc, inv_mul_cancel, one_mul]
      exact ⟨hl2, h2⟩
  | .tensor f g, offW, offV, ms, hT, hlen, hC, hF, hms, hin => by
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
      -- the first arm reads the members of its source multiplied by the list of the second
      have hpf : ∀ i < (f.srcPos ws0).length, AccSame ((armIn NT ws ra cutsAt segs f g offV ms).getD i .one)
          (.mul (.inv (srcMult NT ws ra cutsAt segs f offV i))
            (val ((Expr.srcEnds ws0 f).getD i ((0, 0), false)))) := by
        intro i hi _ _ leaf fr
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
        have h := hin i (by simp [Expr.srcPos]; omega) _ leaf fr
        rw [hm, he] at h
        rw [ha]
        simp only [AccTerm.eval] at h ⊢
        rw [h, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      -- the second arm reads the rest of the source
      have hpg : ∀ i < (g.srcPos ws0).length, AccSame ((ms.drop (f.segSrc segs ra).length).getD i .one)
          (.mul (.inv (srcMult NT ws ra cutsAt segs g (offV + nVars (recipeC NT ws ra cutsAt f)) i))
            (val ((Expr.srcEnds ws0 g).getD i ((0, 0), false)))) := by
        intro i hi _ _ leaf fr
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
        have h := hin ((f.segSrc segs ra).length + i) (by simp [Expr.srcPos]; omega) _ leaf fr
        rw [hm, he] at h
        rw [hd]
        exact h
      obtain ⟨hl1, h1⟩ := memOut_flow f offW offV (armIn NT ws ra cutsAt segs f g offV ms) hTf hlf hCf hFf
        (by simp [armIn, hsf]; omega) hpf
      obtain ⟨hl2, h2⟩ := memOut_flow g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) hTg hlg hCg hFg
        (by simp [hsf]; omega) hpg
      have hte : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      refine ⟨by simp [memOut, hl1, hl2, Expr.tgtPos], fun k hk => ?_⟩
      show AccSame ((memOut NT ws ra cutsAt segs cw cv f offW offV
        (armIn NT ws ra cutsAt segs f g offV ms) ++
        memOut NT ws ra cutsAt segs cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)).getD k .one) _
      rw [hte]
      by_cases hkf : k < (f.tgtPos ws0).length
      · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hkf),
          List.getD_append _ _ _ _ (by simpa [Expr.tgtEnds] using hkf)]
        exact h1 k hkf
      · rw [List.getD_append_right _ _ _ _ (by rw [hl1]; omega),
          List.getD_append_right _ _ _ _ (by simp [Expr.tgtEnds]; omega), hl1]
        have hlt : (Expr.tgtEnds ws0 f).length = (f.tgtPos ws0).length := by simp [Expr.tgtEnds]
        rw [hlt]
        exact h2 _ (by simp [Expr.tgtPos] at hk; omega)

end Flow

end SymPlGH.Record.Direct
