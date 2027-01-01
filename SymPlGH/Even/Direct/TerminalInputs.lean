module

public import SymPlGH.Even.Direct.TerminalFlow

/-!
# The members arriving at the atoms of a recipe

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`).

The members a recipe threads to its atoms carry the values of their source ends (`AtomsIn`, `atomsIn_flow`), when the
members at the source of the recipe are the values of its source ends brought back by the multipliers and the values
are carried by its flow: at a composite the second arm receives the members of the target of the first, and at a
tensor product the first arm receives the members of its source multiplied by the list of the second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Inputs

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm)

/-- **The members arriving at every atom of a recipe are the values of its source ends**: one member for every letter
of its source, each of the value of the end at which the letter is read. -/
def AtomsIn : Recipe → ℕ → ℕ → List AccTerm → Prop
  | .comp f g, offW, offV, ms => AtomsIn f offW offV ms ∧
      AtomsIn g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms)
  | .tensor f g, offW, offV, ms => AtomsIn f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      AtomsIn g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length)
  | r, _, _, ms => ms.length = (r.srcPos ws0).length ∧
      ∀ k < (r.srcPos ws0).length, AccSame (ms.getD k .one) (val ((Expr.srcEnds ws0 r).getD k ((0, 0), false)))

/-- **The members a recipe threads to its atoms are the values of their source ends** (Lemma 14.34), when
the members at its source are the values of its source ends brought back by the multipliers and the values are
carried by its flow. -/
theorem atomsIn_flow : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV → FlowLaws NT ws ra cutsAt segs mem ws0 val r offV →
    ms.length = (r.srcPos ws0).length →
    (∀ i < (r.srcPos ws0).length, AccSame (ms.getD i .one)
      (.mul (.inv (srcMult NT ws ra cutsAt segs r offV i)) (val ((Expr.srcEnds ws0 r).getD i ((0, 0), false))))) →
    AtomsIn NT ws ra cutsAt segs cw cv ws0 val r offW offV ms
  | .coupon _ _ _, _, _, _, _, _, _, _, hms, hin => ⟨hms, fun k hk _ _ leaf fr => by
      have h := hin k hk _ leaf fr
      simp only [srcMult, AccTerm.eval, inv_one, one_mul] at h
      exact h⟩
  | .identity _, _, _, _, _, _, _, _, hms, hin => ⟨hms, fun k hk _ _ leaf fr => by
      have h := hin k hk _ leaf fr
      simp only [srcMult, AccTerm.eval, inv_one, one_mul] at h
      exact h⟩
  | .cup _, _, _, _, _, _, _, _, hms, hin => ⟨hms, fun k hk _ _ leaf fr => by
      have h := hin k hk _ leaf fr
      simp only [srcMult, AccTerm.eval, inv_one, one_mul] at h
      exact h⟩
  | .cap _, _, _, _, _, _, _, _, hms, hin => ⟨hms, fun k hk _ _ leaf fr => by
      have h := hin k hk _ leaf fr
      simp only [srcMult, AccTerm.eval, inv_one, one_mul] at h
      exact h⟩
  | .comp f g, offW, offV, ms, hT, hlen, hC, hF, hms, hin => by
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
      obtain ⟨hl1, h1⟩ := memOut_flow NT ws ra cutsAt segs mem cw cv ws0 val f offW offV ms hTf hlf hCf hFf hms hin
      refine ⟨atomsIn_flow f offW offV ms hTf hlf hCf hFf hms hin,
        atomsIn_flow g _ _ _ hTg hlg hCg hFg (hl1.trans hlenfg) fun i hi => ?_⟩
      have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
      intro _ _ leaf fr
      rw [h1 i hi' _ leaf fr]
      have hm := hmid i hi' _ leaf fr
      simp only [AccTerm.eval] at hm ⊢
      rw [hm, ← mul_assoc, inv_mul_cancel, one_mul]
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
      exact ⟨atomsIn_flow f offW offV _ hTf hlf hCf hFf (by simp [armIn, hsf]; omega) hpf,
        atomsIn_flow g _ _ _ hTg hlg hCg hFg (by simp [hsf]; omega) hpg⟩

end Inputs

end SymPlGH.Record.Direct
