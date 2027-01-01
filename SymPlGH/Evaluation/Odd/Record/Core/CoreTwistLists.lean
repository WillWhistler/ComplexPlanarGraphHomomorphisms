module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.Row.RowPositions
public import SymPlGH.Evaluation.Odd.Record.LiftedTopWords
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeOut

/-!
# The twists of the visits of a core are values of free words at the stored lists

Lemma 14.36 (the same holds for the value `h(z)` in `G` of a group word, read
coordinatewise; the twist of a direction label), Section 14, with the quotient lemma of
Lemma 12.4.

At a visit of the walk of a core the twist is a product, along the path from the root, of the top labels of the right
arms of the tensor products passed, each at its twist (`CoreVisit.armTL`), reset to `1` at the second arm of a composite
(`CoreVisit.armCR`). The stored list of the top label of a node with its twist is the root word of the stored lists of
its occurrences (`twSlotList_topCL_eq_rootListAt`), and stored lists compose (`twSlotList_mul`). So, when the variables
from a base carry the stored lists of the occurrences of the node of a visit (`LeavesAt`), the stored list of the twist
of the visit with its twist `s` is the value of a fixed free word at the stored lists (`CoreTwistLists`), and this is
kept along the walk (`CoreTwistLists.reached`). A slot permutation whose stored list at a fixed twist is a value of
free words whose slot codes carry the combination of three points to the combination of their codes is a label
congruence (`labelCongruence_of_twSlotList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open SymPlGH.Record.Direct.CExpr (rootListAt rootListAt_eq_lift)
open EvenProg (expandVars_comp_some expandVars_tensor_some)

section Lists

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) (T : LiftedLetters R n H) (τ : H → Equiv.Perm (Σ s, Fin (R.slots s)))
  (leafV : Z → ℕ → R.Perms × H) (D : Z → Prop) (X : CompressedExpansion S)

/-- **The twist of a visit is the value of a free word at the stored lists** (for Theorem 11.1): the node of
the visit expands, the variables from a base carry the stored lists of its occurrences, and on the domain the stored
list of the twist of the visit with its twist `s` is the value of a fixed free word at the stored lists. -/
def CoreTwistLists (w : CoreVisit.Of Wk) : Prop :=
  ∃ (vb : ℕ) (W : FreeGroup ℕ), (∃ (E : Σ u v, OExpr S u v) (ps : List ℕ),
      CExpr.expandVars X Wk.ws w.row.node = some (E, ps)) ∧
    LeavesAt T Wk.code Wk.outP leafV D w.row.node w.row.ρ w.row.y vb ∧
    ∀ z, D z → twSlotList τ (w.tw z) w.s = listValue τ leafV z W

variable {Wk T τ leafV D X}

/-- The first arm of a composite keeps the twist of the composite. -/
theorem CoreTwistLists.armCL {v : CoreVisit.Of Wk} {f g : CExpr S} (hv : CoreTwistLists Wk T τ leafV D X v)
    (hn : v.row.node = .comp f g) : CoreTwistLists Wk T τ leafV D X (CoreVisit.armCL Wk v f g) := by
  obtain ⟨vb, W, ⟨E, ps, hE⟩, hL, hW⟩ := hv
  rw [hn] at hE hL
  obtain ⟨Ef, pf, -, -, hf, -, -⟩ := expandVars_comp_some hE
  exact ⟨vb, W, ⟨Ef, pf, hf⟩, hL.comp.1, hW⟩

/-- The right arm of a tensor product keeps the twist of the tensor product. -/
theorem CoreTwistLists.armTR {v : CoreVisit.Of Wk} {f g : CExpr S} (hv : CoreTwistLists Wk T τ leafV D X v)
    (hn : v.row.node = .tensor f g) : CoreTwistLists Wk T τ leafV D X (CoreVisit.armTR Wk v f g) := by
  obtain ⟨vb, W, ⟨E, ps, hE⟩, hL, hW⟩ := hv
  rw [hn] at hE hL
  obtain ⟨-, -, Eg, pg, -, hg⟩ := expandVars_tensor_some hE
  exact ⟨vb + nVars f, W, ⟨Eg, pg, hg⟩, hL.tensor.2, hW⟩

/-- **The nodes reached by a walk carry the stored lists of their occurrences from a base** when its root does:
`LeavesAt.comp` and `LeavesAt.tensor` along the arms. -/
theorem RowVisits.leavesAt {code : R.Perms ↪ Fin d} {outP : CExpr S → H} {act : H → R.Perms → R.Perms}
    {inProgram : CExpr S → H} {ws : WordProgram}
    {AL : Z → LiftSelAlg n readers R.Perms H mv}
    {HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel} {carries : Fin S.coupons → Bool}
    {island : CExpr S → Bool} {v₀ v : RowVisit S H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries island v₀ v) {vb₀ : ℕ}
    (h₀ : LeavesAt T code outP leafV D v₀.node v₀.ρ v₀.y vb₀) :
    ∃ vb, LeavesAt T code outP leafV D v.node v.ρ v.y vb := by
  induction hv with
  | root => exact ⟨vb₀, h₀⟩
  | compL _ hn _ ih =>
      obtain ⟨vb, h⟩ := ih
      rw [hn] at h
      exact ⟨vb, h.comp.1⟩
  | compR _ hn _ ih =>
      obtain ⟨vb, h⟩ := ih
      rw [hn] at h
      exact ⟨_, h.comp.2⟩
  | tensorL _ hn ih =>
      obtain ⟨vb, h⟩ := ih
      rw [hn] at h
      exact ⟨vb, h.tensor.1⟩
  | tensorR _ hn ih =>
      obtain ⟨vb, h⟩ := ih
      rw [hn] at h
      exact ⟨_, h.tensor.2⟩

variable (hmul : ∀ t u, τ (t * u) = τ t * τ u)

include hmul in
/-- The second arm of a composite has the twist `1`, the value of the free word `1`, when the node of the composite
expands and carries the stored lists of its occurrences from a base. -/
theorem CoreTwistLists.armCR_of {v : CoreVisit.Of Wk} {f g : CExpr S}
    (hE : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X Wk.ws v.row.node = some (E, ps))
    (hL : ∃ vb, LeavesAt T Wk.code Wk.outP leafV D v.row.node v.row.ρ v.row.y vb) (hn : v.row.node = .comp f g) :
    CoreTwistLists Wk T τ leafV D X (CoreVisit.armCR Wk v f g) := by
  obtain ⟨E, ps, hE⟩ := hE
  obtain ⟨vb, hL⟩ := hL
  rw [hn] at hE hL
  obtain ⟨-, -, Eg, pg, -, hg, -⟩ := expandVars_comp_some hE
  refine ⟨vb + nVars f, 1, ⟨Eg, pg, hg⟩, hL.comp.2, fun z _ => ?_⟩
  change twSlotList τ 1 1 = listValue τ leafV z 1
  rw [twSlotList_one, twist_one_of_mul τ hmul, map_one]

variable (hact : ∀ t g, τ t * R.slotSigma g = R.slotSigma (Wk.act t g) * τ t)
  (hinP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.inProgram c = wordPerm T.σ E.1)
  (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X Wk.ws c = some (E, ps) →
    Wk.outP c = wordPerm T.σ E.2.1)
  (hleafU : ∀ c : CExpr S, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
    CExpr.expandVars X Wk.ws c = some (E, ps) → wordPerm T.σ E.1 = wordPerm T.σ E.2.1)

include hmul hact hinP houtP hleafU in
/-- **The left arm of a tensor product multiplies the twist by the top label of the right arm** (for Theorem 11.1): the
stored list of the top label of the right arm at its twist is the root word of the stored lists of its occurrences
(`twSlotList_topCL_eq_rootListAt`), and stored lists compose (`twSlotList_mul`). -/
theorem CoreTwistLists.armTL {v : CoreVisit.Of Wk} {f g : CExpr S} (hv : CoreTwistLists Wk T τ leafV D X v)
    (hn : v.row.node = .tensor f g) : CoreTwistLists Wk T τ leafV D X (CoreVisit.armTL Wk v f g) := by
  obtain ⟨vb, W, ⟨E, ps, hE⟩, hL, hW⟩ := hv
  rw [hn] at hE hL
  obtain ⟨Ef, pf, Eg, pg, hf, hg⟩ := expandVars_tensor_some hE
  refine ⟨vb, rootListAt g FreeGroup.of (vb + nVars f) * W, ⟨Ef, pf, hf⟩, hL.tensor.1, fun z hz => ?_⟩
  change twSlotList τ (topCL Wk.code Wk.act Wk.inProgram Wk.outP g ((v.row.y z).drop (nVars f)) v.row.ρ *
      Wk.act (permTwist (Wk.inProgram g) (Wk.outP g) v.row.ρ) (v.tw z)) (permTwist (Wk.inProgram g) (Wk.outP g) v.row.ρ * v.s) = _
  rw [twSlotList_mul τ Wk.act hact hmul, hW z hz, map_mul]
  congr 1
  rw [twSlotList_topCL_eq_rootListAt Wk.code Wk.act Wk.inProgram Wk.outP τ hact hmul hinP houtP hleafU (leafV z) g hg
    v.row.ρ ((v.row.y z).drop (nVars f)) (vb + nVars f) (fun i k ρ' h => hL.tensor.2 z hz i k ρ' h),
    rootListAt_eq_lift]

include hmul hact hinP houtP hleafU in
/-- **The twists of the visits reached from a root are values of free words at the stored lists**
(for Theorem 11.1): `CoreTwistLists` is kept by the arms of the composites and of the tensor products. -/
theorem CoreTwistLists.reached {leafL : ℕ → Bool} {carries : Fin S.coupons → Bool} {u₀ w : CoreVisit.Of Wk}
    (h₀ : CoreTwistLists Wk T τ leafV D X u₀)
    (hw : WalkVisits carries (isLeafC leafL) (fun v : CoreVisit.Of Wk => v.row.node) (CoreVisit.armCL Wk)
      (CoreVisit.armCR Wk) (CoreVisit.armTL Wk) (CoreVisit.armTR Wk) u₀ w) :
    CoreTwistLists Wk T τ leafV D X w := by
  induction hw with
  | root => exact h₀
  | compL _ hn _ ih => exact ih.armCL hn
  | compR _ hn _ ih =>
      obtain ⟨vb, -, hE, hL, -⟩ := ih
      exact CoreTwistLists.armCR_of hmul hE ⟨vb, hL⟩ hn
  | tensorL _ hn ih => exact ih.armTL hmul hact hinP houtP hleafU hn
  | tensorR _ hn ih => exact ih.armTR hn

end Lists

/-! ## A slot permutation read through the stored lists is a label congruence -/

section Congruence

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {H : Type}
  (τ : H → Equiv.Perm (Σ s, Fin (R.slots s))) {N q : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
  {D : (Fin N → Fin q) → Prop}

/-- **A slot permutation read through stored lists that combine is a label congruence** (Lemma 14.36: the value of a
group word read coordinatewise; Section 12): when on a preserved domain the stored list of `g z` at a fixed twist `t`
is `V z`, and the code `lab` of the image of every slot under `V` carries the combination of three points to the
combination of their codes, the code being injective. -/
theorem labelCongruence_of_twSlotList (hD : PreservesRelation op D) (g : (Fin N → Fin q) → R.Perms) (t : H)
    (V : (Fin N → Fin q) → Equiv.Perm (Σ s, Fin (R.slots s))) (hV : ∀ z, D z → twSlotList τ (g z) t = V z)
    (lab : (Σ s, Fin (R.slots s)) → Fin q) (hlab : Function.Injective lab)
    (hcomb : ∀ y z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
      lab (V (fun x => op (z₁ x) (z₂ x) (z₃ x)) y) = op (lab (V z₁ y)) (lab (V z₂ y)) (lab (V z₃ y))) :
    SymPlGH.Core.LabelCongruence op D g := by
  have hVg : ∀ z z', D z → D z' → g z = g z' → V z = V z' := fun z z' hz hz' e => by
    rw [← hV z hz, ← hV z' hz', e]
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hV₁ : V (SymPlGH.Core.tupleTernaryOperation op a b c) =
      V (SymPlGH.Core.tupleTernaryOperation op a' b' c') := by
    apply Equiv.ext
    intro y
    apply hlab
    change lab (V (fun x => op (a x) (b x) (c x)) y) = lab (V (fun x => op (a' x) (b' x) (c' x)) y)
    rw [hcomb y a b c ha hb hc, hcomb y a' b' c' ha' hb' hc', hVg a a' ha ha' e₁, hVg b b' hb hb' e₂,
      hVg c c' hc hc' e₃]
  have hσ : R.slotSigma (g (SymPlGH.Core.tupleTernaryOperation op a b c)) =
      R.slotSigma (g (SymPlGH.Core.tupleTernaryOperation op a' b' c')) := by
    have h := (hV _ (hD a b c ha hb hc)).trans (hV₁.trans (hV _ (hD a' b' c' ha' hb' hc')).symm)
    rw [twSlotList_eq, twSlotList_eq] at h
    exact mul_right_cancel h
  funext s
  apply Equiv.ext
  intro i
  have h := congrArg (fun e : Equiv.Perm (Σ s, Fin (R.slots s)) => e ⟨s, i⟩) hσ
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

end Congruence

end SymPlGH.Evaluation.Odd.Record
