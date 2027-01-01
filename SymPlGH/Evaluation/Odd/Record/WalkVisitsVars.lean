module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFold
public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The occurrence variables of a reached visit at their place in the root

Lemma 14.36 and Section 14 (the top labels of the visits read on their part of the codes of the tuple), in
the labelled frame of Section 14.

A node reached from a root sits in the root at the first token of its subterm (`SubAt`), with an offset `vb` of its
variables; its list of variables agrees with the list of the root from `vb` on the variables of the node
(`VarsAlign`): the first arm of a composite or a tensor product keeps the first variables, the second arm drops the
variables of the first. This holds along the walks of the visits (`walkVisits_subAt_vars`) and of the rows
(`RowVisitsAt.subAt_vars`), so the top label of a reached node is the top label read on the list of the root from its
offset (`VarsAlign.topCL_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt)

section Align

variable {n : ℕ} {S : CouponSignature n} {Z α : Type}

/-- **The variables of a node agree with those of a root from an offset**: on the variables of the node, the list of
the node at a tuple is the list of the root from the offset `vb`. -/
def VarsAlign (Y : Z → List α) (s : CExpr S) (y : Z → List α) (vb : ℕ) : Prop :=
  ∀ z j, j < nVars s → (y z)[j]? = (Y z)[vb + j]?

/-- Variables are aligned with themselves at offset zero. -/
theorem VarsAlign.refl (Y : Z → List α) (s : CExpr S) : VarsAlign Y s Y 0 := by
  intro z j _
  rw [Nat.zero_add]

/-- The agreement holds at the tuples pulled back along a map. -/
theorem VarsAlign.comap {Z' : Type} {Y : Z → List α} {s : CExpr S} {y : Z → List α} {vb : ℕ}
    (h : VarsAlign Y s y vb) (φ : Z' → Z) : VarsAlign (fun a => Y (φ a)) s (fun a => y (φ a)) vb :=
  fun a => h (φ a)

/-- The first arm of a composite keeps the first variables. -/
theorem VarsAlign.compL {Y : Z → List α} {f g : CExpr S} {y : Z → List α} {vb : ℕ}
    (h : VarsAlign Y (.comp f g) y vb) : VarsAlign Y f (fun z => (y z).take (nVars f)) vb := by
  intro z j hj
  rw [List.getElem?_take_of_lt hj]
  exact h z j (by rw [EvenProg.nVars_comp]; omega)

/-- The second arm of a composite drops the variables of the first. -/
theorem VarsAlign.compR {Y : Z → List α} {f g : CExpr S} {y : Z → List α} {vb : ℕ}
    (h : VarsAlign Y (.comp f g) y vb) : VarsAlign Y g (fun z => (y z).drop (nVars f)) (vb + nVars f) := by
  intro z j hj
  rw [List.getElem?_drop, h z (nVars f + j) (by rw [EvenProg.nVars_comp]; omega), Nat.add_assoc]

/-- The first arm of a tensor product keeps the first variables. -/
theorem VarsAlign.tens_l {Y : Z → List α} {f g : CExpr S} {y : Z → List α} {vb : ℕ}
    (h : VarsAlign Y (.tensor f g) y vb) : VarsAlign Y f (fun z => (y z).take (nVars f)) vb := by
  intro z j hj
  rw [List.getElem?_take_of_lt hj]
  exact h z j (by rw [EvenProg.nVars_tensor]; omega)

/-- The second arm of a tensor product drops the variables of the first. -/
theorem VarsAlign.tens_r {Y : Z → List α} {f g : CExpr S} {y : Z → List α} {vb : ℕ}
    (h : VarsAlign Y (.tensor f g) y vb) : VarsAlign Y g (fun z => (y z).drop (nVars f)) (vb + nVars f) := by
  intro z j hj
  rw [List.getElem?_drop, h z (nVars f + j) (by rw [EvenProg.nVars_tensor]; omega), Nat.add_assoc]

/-- On the variables of the node, the list of the node is the list of the root from the offset. -/
theorem VarsAlign.take_eq {Y : Z → List α} {s : CExpr S} {y : Z → List α} {vb : ℕ} (h : VarsAlign Y s y vb)
    (z : Z) : (y z).take (nVars s) = ((Y z).drop vb).take (nVars s) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < nVars s
  · rw [List.getElem?_take_of_lt hj, List.getElem?_take_of_lt hj, List.getElem?_drop]
    exact h z j hj
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end Align

section Top

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)

/-- **The top label of a node is read on the list of the root from its offset**, when the variables agree. -/
theorem VarsAlign.topCL_eq {Z : Type} {Y : Z → List (Fin d)} {s : CExpr S} {y : Z → List (Fin d)} {vb : ℕ}
    (h : VarsAlign Y s y vb) (z : Z) (ρ : H) :
    topCL code act inProgram outP s (y z) ρ = topCL code act inProgram outP s ((Y z).drop vb) ρ := by
  rw [← EvenProg.topCL_take code act inProgram outP s (y z) (nVars s) ρ le_rfl, h.take_eq z,
    EvenProg.topCL_take code act inProgram outP s _ (nVars s) ρ le_rfl]

end Top

section Walk

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V Z α : Type}
  (node : V → CExpr S) (tok : V → ℕ) (y : V → Z → List α) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The node of a reached visit sits at its first token with the offset of its variables**, its variables agreeing
with those of a list `Y` from that offset, when the root does: the first arms keep the first variables, the second arms
drop the variables of the first. -/
theorem walkVisits_subAt_vars
    (hCL : ∀ v f g, node (armCL v f g) = f ∧ tok (armCL v f g) = tok v ∧
      y (armCL v f g) = fun z => (y v z).take (nVars f))
    (hCR : ∀ v f g, node (armCR v f g) = g ∧ tok (armCR v f g) = tok v + f.tokens.length ∧
      y (armCR v f g) = fun z => (y v z).drop (nVars f))
    (hTL : ∀ v f g, node (armTL v f g) = f ∧ tok (armTL v f g) = tok v ∧
      y (armTL v f g) = fun z => (y v z).take (nVars f))
    (hTR : ∀ v f g, node (armTR v f g) = g ∧ tok (armTR v f g) = tok v + f.tokens.length ∧
      y (armTR v f g) = fun z => (y v z).drop (nVars f))
    {c : CExpr S} {q₀ w₀ : ℕ} {Y : Z → List α} {v₀ v : V}
    (h₀ : ∃ vv, SubAt c q₀ w₀ (node v₀) (tok v₀) vv ∧ VarsAlign Y (node v₀) (y v₀) vv)
    (hv : WalkVisits carries island node armCL armCR armTL armTR v₀ v) :
    ∃ vv, SubAt c q₀ w₀ (node v) (tok v) vv ∧ VarsAlign Y (node v) (y v) vv := by
  induction hv with
  | root => exact h₀
  | @compL v f g _ hn _ ih =>
      obtain ⟨vv, h, ha⟩ := ih
      rw [hn] at h ha
      obtain ⟨e1, e2, e3⟩ := hCL v f g
      rw [e1, e2, e3]
      exact ⟨vv, SubAt.compL h, ha.compL⟩
  | @compR v f g _ hn _ ih =>
      obtain ⟨vv, h, ha⟩ := ih
      rw [hn] at h ha
      obtain ⟨e1, e2, e3⟩ := hCR v f g
      rw [e1, e2, e3]
      exact ⟨_, SubAt.compR h, ha.compR⟩
  | @tensorL v f g _ hn ih =>
      obtain ⟨vv, h, ha⟩ := ih
      rw [hn] at h ha
      obtain ⟨e1, e2, e3⟩ := hTL v f g
      rw [e1, e2, e3]
      exact ⟨vv, SubAt.tens_l h, ha.tens_l⟩
  | @tensorR v f g _ hn ih =>
      obtain ⟨vv, h, ha⟩ := ih
      rw [hn] at h ha
      obtain ⟨e1, e2, e3⟩ := hTR v f g
      rw [e1, e2, e3]
      exact ⟨_, SubAt.tens_r h, ha.tens_r⟩

end Walk

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  {AL : Z → LiftSelAlg n readers R.Perms H mv}
  {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A node reached with its first token sits there with the offset of its variables**, its variables agreeing with
those of the root from that offset. -/
theorem RowVisitsAt.subAt_vars {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d} {q : ℕ}
    (h : RowVisitsAt code act inProgram outP ws AL HoutL carries island v₀ v q) :
    ∃ vb, SubAt v₀.node 0 0 v.node q vb ∧ VarsAlign v₀.y v.node v.y vb := by
  induction h with
  | root => exact ⟨0, SubAt.refl, VarsAlign.refl _ _⟩
  | compL _ hn _ ih =>
      obtain ⟨vb, hs, ha⟩ := ih
      rw [hn] at hs ha
      exact ⟨vb, SubAt.compL hs, ha.compL⟩
  | compR _ hn _ ih =>
      obtain ⟨vb, hs, ha⟩ := ih
      rw [hn] at hs ha
      exact ⟨_, SubAt.compR hs, ha.compR⟩
  | tensorL _ hn ih =>
      obtain ⟨vb, hs, ha⟩ := ih
      rw [hn] at hs ha
      exact ⟨vb, SubAt.tens_l hs, ha.tens_l⟩
  | tensorR _ hn ih =>
      obtain ⟨vb, hs, ha⟩ := ih
      rw [hn] at hs ha
      exact ⟨_, SubAt.tens_r hs, ha.tens_r⟩

end Rows

end SymPlGH.Evaluation.Odd.Record
