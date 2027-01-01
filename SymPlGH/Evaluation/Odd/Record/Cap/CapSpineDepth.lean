module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTreeRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalNorm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapPrefixNZ
public import SymPlGH.Evaluation.Odd.Record.Cap.CapDoubled

/-!
# The state of the spine at every depth as the value of the prefix

Lemma 15.23 (`t_j(z)`, the bimodule map from the unit into the remaining perimeter word, starting with `h` and `σ`
at the root, after the first `j` arcs are capped by the genuine dualities).

The matrix of the spine at a depth is the value at the unit of the prefix of that depth when the label of the node
there (the comp label, or at the end of the chain the label of its final map, `depthLab`) is `1`
(`spineMat_heq_termX`, at every depth up to the number of layers). The spine test at a depth is the nonvanishing of
its state (`spineNZ_iff_spineState`), so at a column of the root it is the nonvanishing of the prefix there
(`exists_spineNZ_iff_termX`). Along a natural cap system, a nonzero state before a cap whose comp label is `1` has
the codes of all the earlier nodes `1` (`nodeOnes_of_spineNZ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The label of the node at a depth of a chain of layers**: the comp label of the node there, or, at the end of
the chain, the label of its final map. -/
def depthLab : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v), Expr.Labels R.Perms R.readerCount c → ℕ →
    R.Perms
  | _, _, .comp _ rest, ℓ, k + 1 => depthLab rest ℓ.2.2 k
  | _, _, c, ℓ, _ => R.topLabel c ℓ

/-- The labels at depth `0` are the top label. -/
theorem depthLab_zero {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) : R.depthLab c ℓ 0 = R.topLabel c ℓ := by
  cases c <;> rfl

/-- The final label of a layer is `1` when the label of the node at the depth is. -/
theorem restCond_of_depthLab {u v : List (Fin R.letters)} (rest : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount rest) (k : ℕ) (hk : k ≤ R.capCount rest) (h : R.depthLab rest ℓ k = 1) :
    R.restCond rest ℓ := by
  cases rest with
  | comp _ _ => trivial
  | coupon _ => trivial
  | id _ =>
    have hk0 : k = 0 := by simpa [capCount] using hk
    subst hk0
    exact h.symm
  | read _ => trivial
  | tensor _ _ => trivial

open Classical in
/-- **The matrix of the spine is the value at the unit of the prefix** when the label of the node at the depth is
`1`, at every depth of the chain. -/
theorem spineMat_heq_termX : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (k : ℕ), k ≤ R.capCount c → R.depthLab c ℓ k = 1 →
      HEq (R.spineMat laws c ℓ k).2 (R.termX laws (R.spinePrefix c k).2 (R.spinePrefixLabels c ℓ k))
  | u, _, c, ℓ, 0, _, hℓ => by
    have h1 : R.termX laws (Expr.id (S := R.signature) u) (R.topLabel c ℓ) = 1 := by
      rw [R.atUnit_term_id laws, ← R.depthLab_zero c ℓ, hℓ]
      simp
    cases c <;> exact heq_of_eq h1.symm
  | _, _, .comp m rest, ℓ, k + 1, hk, hℓ => by
    have hk' : k ≤ R.capCount rest := by simpa [capCount] using hk
    have hℓ' : R.depthLab rest ℓ.2.2 k = 1 := hℓ
    have ih := spineMat_heq_termX rest ℓ.2.2 k hk' hℓ'
    have hrest : R.restCond rest ℓ.2.2 := R.restCond_of_depthLab rest ℓ.2.2 k hk' hℓ'
    change HEq ((R.spineMat laws rest ℓ.2.2 k).2 * (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0))
      (R.termX laws (Expr.comp m (R.spinePrefix rest k).2) (ℓ.1, ℓ.2.1, R.spinePrefixLabels rest ℓ.2.2 k))
    rw [R.atUnit_term_comp laws, R.topLabel_spinePrefix]
    have e : (if R.topLabel rest ℓ.2.2 * R.topLabel m ℓ.2.1 = ℓ.1 then
        R.termX laws (R.spinePrefix rest k).2 (R.spinePrefixLabels rest ℓ.2.2 k) * R.termX laws m ℓ.2.1 else 0) =
        R.termX laws (R.spinePrefix rest k).2 (R.spinePrefixLabels rest ℓ.2.2 k) *
          (if R.LayerCond m rest ℓ then R.termX laws m ℓ.2.1 else 0) := by
      simp only [LayerCond, hrest, and_true]
      split_ifs <;> simp
    rw [e]
    exact R.heq_mul_right ((R.spinePrefix_fst laws rest ℓ.2.2 k).symm) ih _
  | _, _, .coupon _, _, _ + 1, hk, _ => by simp [capCount] at hk
  | _, _, .id _, _, _ + 1, hk, _ => by simp [capCount] at hk
  | _, _, .read _, _, _ + 1, hk, _ => by simp [capCount] at hk
  | _, _, .tensor _ _, _, _ + 1, hk, _ => by simp [capCount] at hk

/-- **The spine test at a depth of the chain is the nonvanishing of the state there.** -/
theorem spineNZ_iff_spineState : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (k : ℕ),
    k ≤ R.capCount c → (R.spineNZ laws c ℓ x k ↔ (R.spineState laws c ℓ x k).2 ≠ 0)
  | _, _, .comp _ _, _, _, 0, _ => Iff.rfl
  | _, _, .coupon _, _, _, 0, _ => Iff.rfl
  | _, _, .id _, _, _, 0, _ => Iff.rfl
  | _, _, .read _, _, _, 0, _ => Iff.rfl
  | _, _, .tensor _ _, _, _, 0, _ => Iff.rfl
  | _, _, .comp _ rest, ℓ, _, k + 1, hk =>
    spineNZ_iff_spineState rest ℓ.2.2 _ k (by simpa [capCount] using hk)
  | _, _, .coupon _, _, _, _ + 1, hk => by simp [capCount] at hk
  | _, _, .id _, _, _, _ + 1, hk => by simp [capCount] at hk
  | _, _, .read _, _, _, _ + 1, hk => by simp [capCount] at hk
  | _, _, .tensor _ _, _, _, _ + 1, hk => by simp [capCount] at hk

omit laws in
/-- Nonvanishing is invariant under transport along an equality of words. -/
theorem ne_zero_iff_of_heq {w w' : List (Fin R.letters)} (h : w = w') {a : R.Reg × WordIdx R.letterDim w → L.K}
    {a' : R.Reg × WordIdx R.letterDim w' → L.K} (hh : HEq a a') : a ≠ 0 ↔ a' ≠ 0 := by
  subst h
  rw [eq_of_heq hh]

/-- **The spine test at a depth is the nonvanishing of the value of the prefix** there, when the label of the node at
the depth is `1`. -/
theorem spineNZ_iff_termX {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (x : R.Reg × WordIdx R.letterDim u → L.K) (k : ℕ)
    (hk : k ≤ R.capCount c) (hℓ : R.depthLab c ℓ k = 1) :
    R.spineNZ laws c ℓ x k ↔ R.termX laws (R.spinePrefix c k).2 (R.spinePrefixLabels c ℓ k) *ᵥ x ≠ 0 := by
  rw [R.spineNZ_iff_spineState laws c ℓ x k hk]
  obtain ⟨h1, h2⟩ := R.spineState_eq_mulVec laws c ℓ x k
  exact R.ne_zero_iff_of_heq (h1.trans (R.spinePrefix_fst laws c ℓ k).symm)
    (h2.trans (R.mulVec_heq (R.spinePrefix_fst laws c ℓ k).symm (R.spineMat_heq_termX laws c ℓ k hk hℓ) x))

/-- Before the last layer the label of the node at a depth is the comp label there. -/
theorem depthLab_eq_lastLab : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (k : ℕ), k < R.capCount c → R.depthLab c ℓ k = R.lastLab c ℓ k
  | _, _, .comp _ _, _, 0, _ => rfl
  | _, _, .comp _ rest, ℓ, k + 1, hk => depthLab_eq_lastLab rest ℓ.2.2 k (by simpa [capCount] using hk)
  | _, _, .coupon _, _, _, hk => by simp [capCount] at hk
  | _, _, .id _, _, _, hk => by simp [capCount] at hk
  | _, _, .read _, _, _, hk => by simp [capCount] at hk
  | _, _, .tensor _ _, _, _, hk => by simp [capCount] at hk

/-- The next comp label after a layer is the label of the node at the next depth. -/
theorem nextTopOne_iff_depthLab : ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ), j < R.capCount c →
      (R.nextTopOne c ℓ j ↔ R.depthLab c ℓ (j + 1) = 1)
  | _, _, .comp _ rest, ℓ, 0, _ => by
    change R.topLabel rest ℓ.2.2 = 1 ↔ R.depthLab rest ℓ.2.2 0 = 1
    rw [R.depthLab_zero]
  | _, _, .comp _ rest, ℓ, j + 1, hj => nextTopOne_iff_depthLab rest ℓ.2.2 j (by simpa [capCount] using hj)
  | _, _, .coupon _, _, _, hj => by simp [capCount] at hj
  | _, _, .id _, _, _, hj => by simp [capCount] at hj
  | _, _, .read _, _, _, hj => by simp [capCount] at hj
  | _, _, .tensor _ _, _, _, hj => by simp [capCount] at hj

open Classical in
/-- **A nonzero state at the end of a layer before a cap system has the final label `1`.** -/
theorem depthLab_end_of_spineNZ {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ {u : List (Fin R.letters)} (m : Expr R.signature u w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c))
      (y : R.Reg × WordIdx R.letterDim u → L.K), R.spineNZ laws (Expr.comp m c) ℓ y (R.capCount c + 1) →
        R.depthLab (Expr.comp m c) ℓ (R.capCount c + 1) = 1 := by
  induction hc with
  | done =>
    intro u m ℓ y h
    have h' : R.spineNext laws m (Expr.id []) ℓ y ≠ 0 := h
    unfold spineNext at h'
    split_ifs at h' with hcond
    · exact hcond.2.symm
    · exact absurd rfl h'
  | @cap l r k hk rest _ ih =>
    intro u m ℓ y h
    exact ih _ ℓ.2.2 _ h

section Codes

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **A node of a natural cap system whose codes are `1` has the next comp label `1`.** -/
theorem nextTopOne_of_nodeOnes {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (hnat : R.CapsNatural laws c) :
    ∀ j < R.capCount c, ∀ ℓ : Expr.Labels R.Perms R.readerCount c, R.nodeOnes code hr c ℓ j → R.nextTopOne c ℓ j := by
  induction hc with
  | done => intro j hj; simp [capCount] at hj
  | @cap l r k hk rest _ ih =>
    obtain ⟨⟨hX1, _⟩, hnr⟩ := hnat
    intro j hj ℓ h
    cases j with
    | zero => exact (R.labels_of_nodeOnes code hr _ hX1 rest ℓ h).2.2.2.2.2.2
    | succ j => exact ih hnr j (by simpa [capCount] using hj) ℓ.2.2 h

end Codes

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
