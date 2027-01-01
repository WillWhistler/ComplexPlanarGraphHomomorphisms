module

public import SymPlGH.Even.Direct.ConsistentCompletion

/-!
# The labels of a disc subterm read off the labels of the text (proof of Lemma 14.36, the values of the keys)

At a closed text, the labels of the expansion are the consistent completion (`fillL`) of the prescription that reads
the labels of the variables at their coordinates and the turn tuple at the turn slots (`presOf`,
`exists_consistent_agrees`). The labels of a disc subterm, whose labels sit at the coordinates from `off` on, are the
completion of the prescription shifted by `off`.

* `fillL_congr`: **the completion reads the prescription only at the coordinates of the labels of the expression**;
* `discVarIdx`: **the variables of the text whose coordinates are labels of the subterm** (the labels the value of the
  disc reads);
* `subLabels`, `subLabels_congr`: the labels of the subterm at the labels of the text, and **their locality**: two
  families of labels of the text that agree at the variables of the subterm give the same labels of the subterm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

section Locality

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Group G] {d : ℕ}
  (code : G ↪ Fin d) {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → G → G)

/-- **The completion reads the prescription only at the coordinates of the labels of the expression.** -/
theorem fillL_congr : ∀ (pres pres' : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    (∀ i < Expr.arity e, pres i = pres' i) →
      (fillL σ code hpos act pres ρ e : Expr.Labels G readers e) = fillL σ code hpos act pres' ρ e
  | pres, pres', _, _, _, .coupon _, h => by
      simp only [fillL, h 0 (by simp [Expr.arity])]
  | _, _, _, _, _, .id _, _ => rfl
  | pres, pres', _, _, _, .read a, h => by
      simp only [fillL, h 1 (by simp [Expr.arity])]
  | pres, pres', ρ, _, _, .comp f g, h => by
      have hf := fillL_congr (fun i => pres (i + 1)) (fun i => pres' (i + 1)) ρ f
        (fun i hi => h _ (by simp only [Expr.arity]; omega))
      have hg := fillL_congr (fun i => pres (i + (1 + Expr.arity f))) (fun i => pres' (i + (1 + Expr.arity f))) ρ g
        (fun i hi => h _ (by simp only [Expr.arity]; omega))
      simp only [fillL, hf, hg]
  | pres, pres', ρ, _, _, .tensor (v' := v') f g, h => by
      have hf := fillL_congr (fun i => pres (i + 1)) (fun i => pres' (i + 1)) (leftLift σ v' ρ) f
        (fun i hi => h _ (by simp only [Expr.arity]; omega))
      have hg := fillL_congr (fun i => pres (i + (1 + Expr.arity f))) (fun i => pres' (i + (1 + Expr.arity f))) ρ g
        (fun i hi => h _ (by simp only [Expr.arity]; omega))
      simp only [fillL, hf, hg]

/-- **The variables of the text whose coordinates are labels of a subterm** whose labels sit at the coordinates
`off, …, off + len - 1`. -/
def discVarIdx (ps : List ℕ) (off len : ℕ) : List (Fin ps.length) :=
  (List.finRange ps.length).filter fun j => decide (off ≤ ps[j] ∧ ps[j] < off + len)

theorem mem_discVarIdx {ps : List ℕ} {off len : ℕ} {j : Fin ps.length} :
    j ∈ discVarIdx ps off len ↔ off ≤ ps[j] ∧ ps[j] < off + len := by
  simp [discVarIdx]

/-- **The labels of a subterm at the labels of the text**: the completion, at the lift `ρ` of the subterm, of the
prescription of the labels `y` of the variables at their coordinates `ps` and of the turn tuple `τ` at the turn slots
`wc`, shifted to the coordinate `off` of the first label of the subterm. -/
def subLabels (ps wc : List ℕ) (τ : List (Fin d)) (off : ℕ) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (y : Fin ps.length → Fin d) : Expr.Labels G readers e :=
  fillL σ code hpos act (fun i => presOf ps wc (List.ofFn y) τ (off + i)) ρ e

/-- **The labels of a subterm are local**: two families of labels of the variables that agree at the variables of
the subterm give the same labels of the subterm. -/
theorem subLabels_congr (ps wc : List ℕ) (τ : List (Fin d)) (off : ℕ) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) (y y' : Fin ps.length → Fin d)
    (h : ∀ j ∈ discVarIdx ps off (Expr.arity e), y j = y' j) :
    (subLabels σ code hpos act ps wc τ off ρ e y : Expr.Labels G readers e) =
      subLabels σ code hpos act ps wc τ off ρ e y' := by
  refine fillL_congr σ code hpos act _ _ ρ e fun i hi => ?_
  unfold presOf
  by_cases hm : off + i ∈ ps
  · simp only [hm, ↓reduceIte]
    have hlt : ps.idxOf (off + i) < ps.length := List.idxOf_lt_length_iff.mpr hm
    have hget : ps[ps.idxOf (off + i)] = off + i := List.getElem_idxOf hlt
    rw [List.getElem?_ofFn, List.getElem?_ofFn]
    simp only [hlt, dite_true, Option.some.injEq]
    exact h ⟨_, hlt⟩ (mem_discVarIdx.mpr ⟨by simp only [Fin.getElem_fin, hget]; omega,
      by simp only [Fin.getElem_fin, hget]; omega⟩)
  · simp only [hm, ↓reduceIte]

end Locality

end SymPlGH.Paper.Section14Record
