module

public import SymPlGH.Even.Direct.RetireOwnerTyped
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace

/-!
# The direction of a strand through a recipe typed by labels

Lemmas 14.23 and 14.37 (Lemma 14.23: a strand is a path through the nodes with one start;
every owner recipe is typed by the labelled segments of its ports, each segment with its direction).

A labelled segment at a place of the boundary of a recipe (`Expr.segAt`) says in which direction its strand runs; the
strand leaves the recipe there when it runs forward at the target or backward at the source (`Expr.flowOut`). The strand
from a place of the boundary reaches another place with the same label at which it runs the other way
(`Expr.traceStrand_flow`): an identity, a genuine cup or cap and a continued letter of a table carry the label, with a
dual at a turn; a tensor product carries the strands of its arms; through a composite the walk alternating between the
arms keeps the difference between its direction of travel and the direction of the segment. So two places of the
ports of an owner joined by a strand of its recipe carry one label, in opposite directions, when its tables continue
every letter at most once (`Expr.ownerTyped_conn_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A list of labelled segments equal to its genuine dual** carries at every position the dual of the segment at the
mirror position. -/
theorem getElem?_of_selfDual {M : List LabelSeg} (hM : dualLabels M = M) {k : ℕ} (hk : k < M.length) :
    M[k]? = (M[M.length - 1 - k]?).map LabelSeg.dual := by
  conv_lhs => rw [← hM]
  exact getElem?_dualLabels M hk

/-- The labels of a cup are self dual. -/
theorem selfDual_cup (L : List LabelSeg) : dualLabels (L ++ dualLabels L) = L ++ dualLabels L := by
  rw [dualLabels_append, dualLabels_dualLabels]

/-- The labels of a cap are self dual. -/
theorem selfDual_cap (L : List LabelSeg) : dualLabels (dualLabels L ++ L) = dualLabels L ++ L := by
  rw [dualLabels_append, dualLabels_dualLabels]

/-! ## Walks keeping a quantity -/

section Walk

variable {α : Type} {P : Bool → α → Option α}

/-- **A run keeps every property kept by its steps.** -/
theorem pairRun_inv {Inv : α × Bool → Prop} (hstep : ∀ s s', Inv s → pairStep P s = some s' → Inv s') :
    ∀ (n : ℕ) (s t : α × Bool), pairRun P n s = some t → Inv s → Inv t
  | 0, _, _, h, _ => by simp [pairRun] at h
  | n + 1, s, t, h, hs => by
      simp only [pairRun] at h
      split at h
      · rename_i s' hs'
        exact pairRun_inv hstep n s' t h (hstep s s' hs hs')
      · obtain rfl := Option.some.inj h
        exact hs

end Walk

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A recipe typed by labels has as many segments at its source and target as letters.** -/
theorem length_lblOcc : ∀ (r : SymPlGH.Record.Direct.Expr) (lab : List Bool → List LabelSeg),
    r.LabelTypedOcc lab ws listOne tsrc →
      (r.lblSrcOcc lab).length = r.srcLen ws ∧ (r.lblTgtOcc lab).length = r.tgtLen ws
  | .coupon l s t, lab, h => ⟨h.1, h.2.1⟩
  | .identity w, lab, h => ⟨h, h⟩
  | .cup w, lab, h => by
      refine ⟨rfl, ?_⟩
      simp only [lblTgtOcc, tgtLen, List.length_append, length_dualLabels]
      have : (lab []).length = (ws.word w).length := h
      omega
  | .cap w, lab, h => by
      refine ⟨?_, rfl⟩
      simp only [lblSrcOcc, srcLen, List.length_append, length_dualLabels]
      have : (lab []).length = (ws.word w).length := h
      omega
  | .comp f g, lab, h => ⟨(length_lblOcc f _ h.1).1, (length_lblOcc g _ h.2.1).2⟩
  | .tensor f g, lab, h => by
      refine ⟨?_, ?_⟩
      · simp only [lblSrcOcc, srcLen, List.length_append, (length_lblOcc f _ h.1).1, (length_lblOcc g _ h.2).1]
      · simp only [lblTgtOcc, tgtLen, List.length_append, (length_lblOcc f _ h.1).2, (length_lblOcc g _ h.2).2]

/-- **The labelled segment at a place of the boundary of a recipe**: at its target (`true`) or its source. -/
def segAt (lab : List Bool → List LabelSeg) (r : SymPlGH.Record.Direct.Expr) (a : Bool × ℕ) : Option LabelSeg :=
  if a.1 then (r.lblTgtOcc lab)[a.2]? else (r.lblSrcOcc lab)[a.2]?

/-- **The strand leaves the recipe at a place** when its segment runs forward at the target or backward at the
source. -/
def flowOut (a : Bool × ℕ) (z : LabelSeg) : Bool := if a.1 then z.2.2 else !z.2.2

/-- **Two places carrying one label in opposite directions of flow.** -/
def FlowPair (lab : List Bool → List LabelSeg) (r : SymPlGH.Record.Direct.Expr) (a b : Bool × ℕ) : Prop :=
  ∃ z z', segAt lab r a = some z ∧ segAt lab r b = some z' ∧ z'.1 = z.1 ∧ flowOut b z' = !flowOut a z

/-- The difference between the direction of travel of a walk through a composite and the direction of a segment: the
walk at `(x, u)` moves up from the source or the middle into the arm `u`, down otherwise. -/
def compMove (s : (ℕ × ℕ) × Bool) : Bool := if s.2 then decide (s.1.1 ≠ 1) else decide (s.1.1 = 1)

/-- The labelled segment at a place of a composite (`(0, i)` its source, `(1, j)` its middle word, `(2, k)` its
target). -/
def segComp (lf lg : List Bool → List LabelSeg) (f g : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Option LabelSeg :=
  if x.1 = 0 then (f.lblSrcOcc lf)[x.2]? else if x.1 = 1 then (f.lblTgtOcc lf)[x.2]? else
    if x.1 = 2 then (g.lblTgtOcc lg)[x.2]? else none

/-- The segment of a composite at a first place is the segment of the left factor. -/
theorem segComp_first {lf lg : List Bool → List LabelSeg} {f g : SymPlGH.Record.Direct.Expr} (d : Bool × ℕ) :
    segComp lf lg f g (compFirst d) = segAt lf f d := by
  obtain ⟨_ | _, d₂⟩ := d <;> simp [segComp, segAt, compFirst]

/-- The segment of a composite at a second place is the segment of the right factor. -/
theorem segComp_second {lf lg : List Bool → List LabelSeg} {f g : SymPlGH.Record.Direct.Expr}
    (mid : f.lblTgtOcc lf = g.lblSrcOcc lg) (d : Bool × ℕ) : segComp lf lg f g (compSecond d) = segAt lg g d := by
  obtain ⟨_ | _, d₂⟩ := d <;> simp [segComp, segAt, compSecond, mid]

/-- The segment of the left factor at the first place of a composite place is the segment of the
composite. -/
theorem segComp_firstPlace {lf lg : List Bool → List LabelSeg} {f g : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ}
    (hx : x.1 ≤ 1) : segAt lf f (firstPlace x) = segComp lf lg f g x := by
  rw [← segComp_first, compFirst_firstPlace hx]

/-- The segment of the right factor at the second place of a composite place is the segment of the
composite. -/
theorem segComp_secondPlace {lf lg : List Bool → List LabelSeg} {f g : SymPlGH.Record.Direct.Expr}
    (mid : f.lblTgtOcc lf = g.lblSrcOcc lg) {x : ℕ × ℕ} (hx : x.1 = 1 ∨ x.1 = 2) :
    segAt lg g (secondPlace x) = segComp lf lg f g x := by
  rw [← segComp_second mid, compSecond_secondPlace hx]

/-- **A step of the walk through a composite keeps the label and the difference between the direction of travel and
the direction of the segment.** -/
theorem compStep_flow {lf lg : List Bool → List LabelSeg} {f g : SymPlGH.Record.Direct.Expr}
    (mid : f.lblTgtOcc lf = g.lblSrcOcc lg)
    (hf : ∀ a b, traceStrand ws listOne tsrc f a = some b → FlowPair lf f a b)
    (hg : ∀ a b, traceStrand ws listOne tsrc g a = some b → FlowPair lg g a b)
    {s s' : (ℕ × ℕ) × Bool}
    (h : pairStep (compPartner (traceStrand ws listOne tsrc f) (traceStrand ws listOne tsrc g)) s = some s') :
    ∃ z z', segComp lf lg f g s.1 = some z ∧ segComp lf lg f g s'.1 = some z' ∧ z'.1 = z.1 ∧
      (compMove s' != z'.2.2) = (compMove s != z.2.2) := by
  obtain ⟨x, u⟩ := s
  simp only [pairStep, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  cases u with
  | true =>
      simp only [compPartner] at hy
      split_ifs at hy with hx
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ := hf _ _ hd
      refine ⟨z, z', by rw [← segComp_firstPlace hx]; exact h₁, by rw [segComp_first]; exact h₂, h₃, ?_⟩
      obtain ⟨d₁, d₂⟩ := d
      obtain ⟨x₁, x₂⟩ := x
      simp only [firstPlace, flowOut] at h₄
      simp only [compMove, compFirst, Bool.not_true]
      by_cases hx1 : x₁ = 1 <;> cases d₁ <;> cases hz : z.2.2 <;> cases hz' : z'.2.2 <;>
        simp_all
  | false =>
      simp only [compPartner] at hy
      split_ifs at hy with hx
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hy
      obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ := hg _ _ hd
      refine ⟨z, z', by rw [← segComp_secondPlace mid hx]; exact h₁, by rw [segComp_second mid]; exact h₂, h₃, ?_⟩
      obtain ⟨d₁, d₂⟩ := d
      obtain ⟨x₁, x₂⟩ := x
      simp only [secondPlace, flowOut] at h₄
      simp only at hx
      simp only [compMove, compSecond, Bool.not_false]
      rcases hx with rfl | rfl <;> cases d₁ <;> cases hz : z.2.2 <;> cases hz' : z'.2.2 <;> simp_all

/-- **The strand from a place of the boundary of a recipe typed by labels reaches a place with the same label at which
it flows the other way** (Section 14). -/
theorem traceStrand_flow : ∀ (r : SymPlGH.Record.Direct.Expr) (lab : List Bool → List LabelSeg),
    r.LabelTypedOcc lab ws listOne tsrc → ∀ a b, traceStrand ws listOne tsrc r a = some b → FlowPair lab r a b
  | .coupon l s t, lab, h, a, b, hab => by
      simp only [traceStrand] at hab
      split_ifs at hab with hl
      obtain ⟨hs, ht, hT⟩ := h
      have hT' := hT hl
      rw [hs, ht] at hT'
      have segT : ∀ j, segAt lab (.coupon l s t) (true, j) = (lab [true])[j]? := fun j => rfl
      have segS : ∀ i, segAt lab (.coupon l s t) (false, i) = (lab [false])[i]? := fun i => rfl
      obtain ⟨a₁, a₂⟩ := a
      unfold tableStep at hab
      cases a₁ with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hab
          split_ifs at hab with ha
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hab
          have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
          have hj'' := List.find?_some hj
          have hj' : tsrc l (ws.word s).length (ws.word t).length j = some a₂ := of_decide_eq_true hj''
          have e := hT' j hjm a₂ hj'
          simp only [ha, ↓reduceIte] at e
          obtain ⟨z, hz⟩ : ∃ z, (lab [false])[a₂]? = some z :=
            ⟨_, List.getElem?_eq_getElem (by rw [hs]; exact ha)⟩
          exact ⟨z, z, by rw [segS]; exact hz, by rw [segT, e, hz], rfl, by simp [flowOut]⟩
      | true =>
          simp only [↓reduceIte] at hab
          split_ifs at hab with ham
          split at hab
          · rename_i i hi
            have e := hT' a₂ ham i hi
            by_cases hin : i < (ws.word s).length + (ws.word t).length
            · simp only [hin, ↓reduceIte] at hab
              by_cases hin' : i < (ws.word s).length
              · simp only [hin', ↓reduceIte, Option.some.injEq] at hab e
                subst hab
                obtain ⟨z, hz⟩ : ∃ z, (lab [false])[i]? = some z :=
                  ⟨_, List.getElem?_eq_getElem (by rw [hs]; exact hin')⟩
                exact ⟨z, z, by rw [segT, e, hz], by rw [segS]; exact hz, rfl, by simp [flowOut]⟩
              · simp only [hin', ↓reduceIte, Option.some.injEq] at hab e
                subst hab
                obtain ⟨z', hz'⟩ : ∃ z', (lab [true])[i - (ws.word s).length]? = some z' :=
                  ⟨_, List.getElem?_eq_getElem (by rw [ht]; omega)⟩
                rw [hz', Option.map_some] at e
                exact ⟨LabelSeg.dual z', z', by rw [segT]; exact e, by rw [segT]; exact hz',
                  by simp [LabelSeg.dual], by simp [flowOut, LabelSeg.dual]⟩
            · simp [hin] at hab
          · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hab
            have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
            have hj'' := List.find?_some hj
            have hj' : tsrc l (ws.word s).length (ws.word t).length j = some ((ws.word s).length + a₂) :=
              of_decide_eq_true hj''
            have e := hT' j hjm _ hj'
            simp only [show ¬ (ws.word s).length + a₂ < (ws.word s).length by omega, ↓reduceIte,
              Nat.add_sub_cancel_left] at e
            obtain ⟨z, hz⟩ : ∃ z, (lab [true])[a₂]? = some z :=
              ⟨_, List.getElem?_eq_getElem (by rw [ht]; exact ham)⟩
            rw [hz, Option.map_some] at e
            exact ⟨z, LabelSeg.dual z, by rw [segT]; exact hz, by rw [segT]; exact e, by simp [LabelSeg.dual],
              by simp [flowOut, LabelSeg.dual]⟩
  | .identity w, lab, h, a, b, hab => by
      simp only [traceStrand] at hab
      split_ifs at hab with ha
      obtain rfl := Option.some.inj hab
      obtain ⟨a₁, a₂⟩ := a
      have hlen : a₂ < (lab []).length := by
        have : (lab []).length = (ws.word w).length := h
        rw [this]
        exact ha
      refine ⟨(lab [])[a₂], (lab [])[a₂], ?_, ?_, rfl, ?_⟩ <;> cases a₁ <;>
        simp [segAt, lblTgtOcc, lblSrcOcc, flowOut, hlen]
  | .cup w, lab, h, a, b, hab => by
      simp only [traceStrand] at hab
      split_ifs at hab with ha
      obtain rfl := Option.some.inj hab
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨rfl, ha₂⟩ := ha
      have hlen : (lab [] ++ dualLabels (lab [])).length = 2 * (ws.word w).length := by
        have : (lab []).length = (ws.word w).length := h
        simp only [List.length_append, length_dualLabels]
        omega
      obtain ⟨z, hz⟩ : ∃ z, (lab [] ++ dualLabels (lab []))[a₂]? = some z :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact ha₂)⟩
      have hm := getElem?_of_selfDual (selfDual_cup (lab [])) (k := 2 * (ws.word w).length - 1 - a₂)
        (by rw [hlen]; omega)
      rw [hlen, show 2 * (ws.word w).length - 1 - (2 * (ws.word w).length - 1 - a₂) = a₂ by omega, hz,
        Option.map_some] at hm
      refine ⟨z, LabelSeg.dual z, by simpa [segAt, lblTgtOcc] using hz, by simpa [segAt, lblTgtOcc] using hm,
        by simp [LabelSeg.dual], by simp [flowOut, LabelSeg.dual]⟩
  | .cap w, lab, h, a, b, hab => by
      simp only [traceStrand] at hab
      split_ifs at hab with ha
      obtain rfl := Option.some.inj hab
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨rfl, ha₂⟩ := ha
      have hlen : (dualLabels (lab []) ++ lab []).length = 2 * (ws.word w).length := by
        have : (lab []).length = (ws.word w).length := h
        simp only [List.length_append, length_dualLabels]
        omega
      obtain ⟨z, hz⟩ : ∃ z, (dualLabels (lab []) ++ lab [])[a₂]? = some z :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact ha₂)⟩
      have hm := getElem?_of_selfDual (selfDual_cap (lab [])) (k := 2 * (ws.word w).length - 1 - a₂)
        (by rw [hlen]; omega)
      rw [hlen, show 2 * (ws.word w).length - 1 - (2 * (ws.word w).length - 1 - a₂) = a₂ by omega, hz,
        Option.map_some] at hm
      refine ⟨z, LabelSeg.dual z, by simpa [segAt, lblSrcOcc] using hz, by simpa [segAt, lblSrcOcc] using hm,
        by simp [LabelSeg.dual], by simp [flowOut, LabelSeg.dual]⟩
  | .comp f g, lab, h, a, b, hab => by
      obtain ⟨hLf, hLg, mid⟩ := h
      have hf := traceStrand_flow f _ hLf
      have hg := traceStrand_flow g _ hLg
      simp only [traceStrand] at hab
      obtain ⟨t, ht, hb⟩ := Option.bind_eq_some_iff.mp hab
      set P := compPartner (traceStrand ws listOne tsrc f) (traceStrand ws listOne tsrc g) with hP
      set s₀ : (ℕ × ℕ) × Bool := (compOuter a, !a.1) with hs₀
      set n := 6 * (srcLen ws f + tgtLen ws f + srcLen ws g + tgtLen ws g) + 1 with hn
      -- the walk moves: a first step exists
      obtain ⟨s₁, hs₁⟩ : ∃ s₁, pairStep P s₀ = some s₁ := by
        cases hstep : pairStep P s₀ with
        | some s₁ => exact ⟨s₁, rfl⟩
        | none =>
            exfalso
            have e : t = s₀ := by
              simp only [hn, pairRun, hstep] at ht
              exact (Option.some.inj ht).symm
            subst e
            obtain ⟨a₁, a₂⟩ := a
            cases a₁ <;> simp [hs₀, compOuter, compExit] at hb
      obtain ⟨z₀, -, hz₀, -, -, -⟩ := compStep_flow ws listOne tsrc mid hf hg hs₁
      -- the invariant along the run
      have inv := pairRun_inv (P := P) (Inv := fun s => ∃ z, segComp (fun π => lab (false :: π))
          (fun π => lab (true :: π)) f g s.1 = some z ∧ z.1 = z₀.1 ∧
          (compMove s != z.2.2) = (compMove s₀ != z₀.2.2))
        (fun s s' ⟨z, hz, hz1, hz2⟩ hss' => by
          obtain ⟨w₁, w₂, h₁, h₂, h₃, h₄⟩ := compStep_flow ws listOne tsrc mid hf hg hss'
          rw [hz] at h₁
          obtain rfl := Option.some.inj h₁
          exact ⟨w₂, h₂, h₃.trans hz1, h₄.trans hz2⟩) n s₀ t ht ⟨z₀, hz₀, rfl, rfl⟩
      obtain ⟨z', hz', hz'1, hz'2⟩ := inv
      have hseg₀ : segAt lab (.comp f g) a = some z₀ := by
        obtain ⟨a₁, a₂⟩ := a
        cases a₁ <;> simpa [segAt, segComp, compOuter, lblSrcOcc, lblTgtOcc, hs₀] using hz₀
      obtain ⟨⟨t₁, t₂⟩, u⟩ := t
      unfold compExit at hb
      split_ifs at hb with he₁ he₂
      · obtain rfl := Option.some.inj hb
        simp only at he₁
        obtain ⟨rfl, rfl⟩ := he₁
        refine ⟨z₀, z', hseg₀, by simpa [segAt, segComp, lblSrcOcc] using hz', hz'1, ?_⟩
        obtain ⟨a₁, a₂⟩ := a
        simp only [compMove, hs₀, compOuter] at hz'2
        cases a₁ <;> cases hz : z₀.2.2 <;> cases hz' : z'.2.2 <;> simp_all [flowOut]
      · obtain rfl := Option.some.inj hb
        simp only at he₂
        obtain ⟨rfl, rfl⟩ := he₂
        refine ⟨z₀, z', hseg₀, by simpa [segAt, segComp, lblTgtOcc] using hz', hz'1, ?_⟩
        obtain ⟨a₁, a₂⟩ := a
        simp only [compMove, hs₀, compOuter] at hz'2
        cases a₁ <;> cases hz : z₀.2.2 <;> cases hz' : z'.2.2 <;> simp_all [flowOut]
  | .tensor f g, lab, h, a, b, hab => by
      obtain ⟨hLf, hLg⟩ := h
      obtain ⟨lsf, ltf⟩ := length_lblOcc ws listOne tsrc f _ hLf
      have segL : ∀ c : Bool × ℕ, c.2 < (if c.1 then tgtLen ws f else srcLen ws f) →
          segAt lab (.tensor f g) c = segAt (fun π => lab (false :: π)) f c := by
        rintro ⟨_ | _, c₂⟩ hc <;>
          simp only [segAt, lblSrcOcc, lblTgtOcc, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        · exact List.getElem?_append_left (by omega)
        · exact List.getElem?_append_left (by omega)
      have segR : ∀ c : Bool × ℕ, segAt lab (.tensor f g) (shiftPlace (srcLen ws f) (tgtLen ws f) c) =
          segAt (fun π => lab (true :: π)) g c := by
        rintro ⟨_ | _, c₂⟩ <;>
          simp only [segAt, lblSrcOcc, lblTgtOcc, shiftPlace, Bool.false_eq_true, ↓reduceIte]
        · rw [List.getElem?_append_right (by omega), lsf, Nat.add_sub_cancel]
        · rw [List.getElem?_append_right (by omega), ltf, Nat.add_sub_cancel]
      simp only [traceStrand] at hab
      by_cases hlt : a.2 < (if a.1 then tgtLen ws f else srcLen ws f)
      · simp only [hlt, ↓reduceIte] at hab
        obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ := traceStrand_flow f _ hLf _ _ hab
        have hin := inPlace_of_traceStrand ws listOne tsrc f hab
        exact ⟨z, z', by rw [segL a hlt]; exact h₁, by rw [segL b hin]; exact h₂, h₃, h₄⟩
      · simp only [hlt, ↓reduceIte] at hab
        obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hab
        obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ := traceStrand_flow g _ hLg _ _ hc
        have ea : a = shiftPlace (srcLen ws f) (tgtLen ws f) (a.1, a.2 - if a.1 then tgtLen ws f else srcLen ws f) := by
          obtain ⟨_ | _, a₂⟩ := a <;> simp only [shiftPlace, Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;>
            congr 1 <;> omega
        exact ⟨z, z', by rw [ea, segR]; exact h₁, by rw [segR]; exact h₂, h₃, h₄⟩

/-- **Two places of the ports of an owner joined by a strand of its recipe carry one label in opposite directions**
(Lemmas 14.23 and 14.37), when the recipe is typed by the labels of its ports and its tables continue every letter at
most once. -/
theorem ownerTyped_conn_flow {r : SymPlGH.Record.Direct.Expr} {P : List LabelSeg}
    (hT : OwnerTyped ws listOne tsrc r P) (hO : r.TablesOnce ws listOne tsrc) {j j' : ℕ}
    (hc : r.Conn ws listOne tsrc (true, j) (true, j')) (hne : j ≠ j') :
    ∃ z z', P[j]? = some z ∧ P[j']? = some z' ∧ z'.1 = z.1 ∧ z'.2.2 = !z.2.2 := by
  obtain ⟨lab, hL, -, ht⟩ := hT
  have htr := traceStrand_of_conn ws listOne tsrc r hO hc (fun e => hne (congrArg Prod.snd e).symm)
  obtain ⟨z, z', h₁, h₂, h₃, h₄⟩ := traceStrand_flow ws listOne tsrc r lab hL _ _ htr
  simp only [segAt, ↓reduceIte, ht] at h₁ h₂
  exact ⟨z, z', h₁, h₂, h₃, by simpa [flowOut] using h₄⟩

end Expr

end SymPlGH.Record.Direct
