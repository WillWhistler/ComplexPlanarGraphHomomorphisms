module

public import SymPlGH.Even.Direct.Cut.CutGraphReadWords

/-!
# The members entering the arms of a recipe

Lemmas 14.23 and 14.34 (the position of a strand at a piece is its start variable carried along
the strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference).

When the members at the source of a recipe are the values of its source ends brought back by the multipliers
(`FlowIn`), so are those at the sources of its arms: of the first arm of a composite at its source, of the second at the
members the first threads (`flowIn_comp`); of the first arm of a tensor product at its source multiplied by the list of
the second arm, of the second at the rest of the source (`flowIn_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section FlowIn

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm)

/-- **The members at the source of a recipe are the values of its source ends brought back by the multipliers.** -/
def FlowIn (r : Recipe) (offV : ℕ) (ms : List AccTerm) : Prop :=
  ms.length = (r.srcPos ws0).length ∧
    ∀ i < (r.srcPos ws0).length, AccSame (ms.getD i .one)
      (.mul (.inv (srcMult NT ws ra cutsAt segs r offV i)) (val ((Expr.srcEnds ws0 r).getD i ((0, 0), false))))

/-- **The members entering the arms of a composite** are the values of their source ends brought back. -/
theorem flowIn_comp {f g : Recipe} {offW offV : ℕ} {ms : List AccTerm} (hT : (Expr.comp f g).Typed ws0)
    (hlen : ∀ a ∈ (Expr.comp f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (hC : CreatorsAt NT ws ra cutsAt segs mem cw cv (.comp f g) offW offV)
    (hF : FlowLaws NT ws ra cutsAt segs mem ws0 val (.comp f g) offV)
    (h : FlowIn NT ws ra cutsAt segs ws0 val (.comp f g) offV ms) :
    FlowIn NT ws ra cutsAt segs ws0 val f offV ms ∧
      FlowIn NT ws ra cutsAt segs ws0 val g (offV + nVars (recipeC NT ws ra cutsAt f))
        (memOut NT ws ra cutsAt segs cw cv f offW offV ms) := by
  obtain ⟨hTf, hTg, hfg⟩ := hT
  obtain ⟨hFf, hFg, hmid⟩ := hF
  obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
  have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
    have := congrArg List.length hfg
    rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
  obtain ⟨hl1, h1⟩ := memOut_flow NT ws ra cutsAt segs mem cw cv ws0 val f offW offV ms hTf
    (fun a ha => hlen a (List.mem_append_left _ ha)) hCf hFf h.1 h.2
  refine ⟨h, hl1.trans hlenfg, fun i hi => ?_⟩
  have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
  intro _ _ leaf fr
  rw [h1 i hi' _ leaf fr]
  have hm := hmid i hi' _ leaf fr
  simp only [AccTerm.eval] at hm ⊢
  rw [hm, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **The members entering the arms of a tensor product** are the values of their source ends brought back. -/
theorem flowIn_tensor {f g : Recipe} {offV : ℕ} {ms : List AccTerm}
    (hlen : ∀ a ∈ (Expr.tensor f g).addresses, (segs (ra a)).length = (ws0.word a).length)
    (h : FlowIn NT ws ra cutsAt segs ws0 val (.tensor f g) offV ms) :
    FlowIn NT ws ra cutsAt segs ws0 val f offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
      FlowIn NT ws ra cutsAt segs ws0 val g (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) := by
  obtain ⟨hms, hin⟩ := h
  have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
    fun a ha => hlen a (List.mem_append_left _ ha)
  have hsf : (f.segSrc segs ra).length = (f.srcPos ws0).length := length_segSrc ra segs ws0 f hlf
  have hms' : ms.length = (f.srcPos ws0).length + (g.srcPos ws0).length := by
    simpa [Expr.srcPos] using hms
  set R₂ := rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f)) with hR₂
  refine ⟨⟨by simp [armIn, hsf]; omega, fun i hi _ _ leaf fr => ?_⟩, ⟨by simp [hsf]; omega, fun i hi _ _ leaf fr => ?_⟩⟩
  · have hi2 : i < (f.segSrc segs ra).length := hsf ▸ hi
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
  · have hd : (ms.drop (f.segSrc segs ra).length).getD i .one = ms.getD ((f.segSrc segs ra).length + i) .one := by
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

end FlowIn

end CutGraph

end SymPlGH.Record.Direct
