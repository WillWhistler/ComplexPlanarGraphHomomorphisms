module

public import SymPlGH.Paper.Section15WindowMove
public import SymPlGH.Paper.Section15TwistTable
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSpineDepth

/-!
# The prefix test at a moved cut

Moving the labels of a record expression by a slot permutation conjugates the comp labels, so the
conditions "the comp label before the node is `1`" and "the label of the node at a depth is `1`"
are kept (`lastLab_movedLabels_eq_one_iff`, `depthLab_movedLabels_eq_one_iff`). The value of the
prefix of a labelling is the twist by `α_g` of the value of the prefix of the labelling moved by
`g⁻¹` (`termX_spinePrefix_slot`), and the cut `L_{α_g z}` is the twist of `L_z`; so the state
before a node survives on a column of `L_{α_g z}` exactly when the state of the moved labelling
survives on a column of `L_z` (`exists_spineNZ_cutStart_slot`). This decides the liveness of a
prefix at any cut below `h` from the test at the cut of the base point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open VerificationInput (movedLabels)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

theorem conj_eq_one_iff (x h : R.Perms) : x * h * x⁻¹ = 1 ↔ h = 1 := by
  constructor
  · intro e
    have : h = x⁻¹ * (x * h * x⁻¹) * x := by group
    rw [this, e]; group
  · rintro rfl; group

/-- **The comp label before a node of moved labels is `1` exactly when that of the labels is.** -/
theorem lastLab_movedLabels_eq_one_iff (x : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ),
      R.lastLab c (movedLabels x c ℓ) j = 1 ↔ R.lastLab c ℓ j = 1
  | _, _, .comp _ _, ℓ, 0 => conj_eq_one_iff x ℓ.1
  | _, _, .comp _ rest, ℓ, j + 1 => lastLab_movedLabels_eq_one_iff x rest ℓ.2.2 j
  | _, _, .coupon _, _, _ => Iff.rfl
  | _, _, .id _, _, _ => Iff.rfl
  | _, _, .read _, _, _ => Iff.rfl
  | _, _, .tensor _ _, _, _ => Iff.rfl

/-- **The label of the node at a depth of moved labels is `1` exactly when that of the labels is.** -/
theorem depthLab_movedLabels_eq_one_iff (x : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount c) (k : ℕ),
      R.depthLab c (movedLabels x c ℓ) k = 1 ↔ R.depthLab c ℓ k = 1
  | _, _, .comp _ rest, ℓ, k + 1 => depthLab_movedLabels_eq_one_iff x rest ℓ.2.2 k
  | _, _, .comp _ _, ℓ, 0 => conj_eq_one_iff x ℓ.1
  | _, _, .coupon _, ℓ, _ => conj_eq_one_iff x ℓ
  | _, _, .id _, ℓ, _ => conj_eq_one_iff x ℓ
  | _, _, .read _, ℓ, _ => conj_eq_one_iff x ℓ.1
  | _, _, .tensor _ _, ℓ, _ => conj_eq_one_iff x ℓ.1

/-- **The top label of moved labels is `1` exactly when that of the labels is.** -/
theorem topLabel_movedLabels_eq_one_iff (x : R.Perms) {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) : R.topLabel c (movedLabels x c ℓ) = 1 ↔ R.topLabel c ℓ = 1 := by
  rw [VerificationInput.topLabel_movedLabels]
  exact conj_eq_one_iff x _

/-- **The value of a prefix is the twist of the value of the prefix of the moved labels.** -/
theorem termX_spinePrefix_slot (g : R.Perms) {u v : List (Fin R.letters)} (c : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount c) (k : ℕ) :
    R.termX laws (R.spinePrefix c k).2 (R.spinePrefixLabels c ℓ k) =
      slotTwist g (R.termX laws (R.spinePrefix c k).2 (R.spinePrefixLabels c (movedLabels g⁻¹ c ℓ) k)) := by
  rw [spinePrefixLabels_moved, termX_moved, slotTwist_slotTwist_inv laws]

include laws in
theorem slotTwist_eq_zero_iff (g : R.Perms) {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : slotTwist g X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have e := slotTwist_slotTwist_inv laws g⁻¹ X
    rw [inv_inv, h] at e
    rw [← e]
    simp [slotTwist]
  · rintro rfl
    simp [slotTwist]

/-- **The prefix test at a moved cut**: at a depth of the spine with the label of the node `1`, the
state survives on a column of `L_{α_g z}` exactly when the state of the labels moved by `g⁻¹`
survives on a column of `L_z`. -/
theorem exists_spineNZ_cutStart_slot (g : R.Perms) (z : R.Reg → L.K) {u : List (Fin R.letters)}
    (c : Expr R.signature [] u) (ℓ : Expr.Labels R.Perms R.readerCount c) (k : ℕ) (hk : k ≤ R.capCount c)
    (hℓ : R.depthLab c ℓ k = 1) :
    (∃ s, R.spineNZ laws c ℓ (R.cutStart (R.slotAction g *ᵥ z) s) k) ↔
      ∃ s, R.spineNZ laws c (movedLabels g⁻¹ c ℓ) (R.cutStart z s) k := by
  have hℓ' : R.depthLab c (movedLabels g⁻¹ c ℓ) k = 1 := (depthLab_movedLabels_eq_one_iff g⁻¹ c ℓ k).mpr hℓ
  simp only [R.spineNZ_iff_termX laws c ℓ _ k hk hℓ, R.spineNZ_iff_termX laws c _ _ k hk hℓ']
  have key : ∀ (T : Matrix (R.Reg × WordIdx R.letterDim (R.spinePrefix c k).1) (R.Reg × WordIdx R.letterDim []) L.K)
      (x : R.Reg → L.K), (∃ s, T *ᵥ R.cutStart x s ≠ 0) ↔ T * R.cutMat x ≠ 0 := by
    intro T x
    rw [Ne, mul_cutMat_eq_zero_iff]
    push Not
    rfl
  rw [key, key, termX_spinePrefix_slot laws g c ℓ k, cutMat_slot laws, ← slotTwist_mul laws, Ne, Ne,
    slotTwist_eq_zero_iff laws]

/-- **The prefix test at a moved cut, before every node of a record expression and at its end**: for a
tree state followed by a cap system, at every depth up to the last, with the comp label before the
node `1`. At the end the state survives only when the final label is `1`, for the labels and for the
moved labels alike. -/
theorem exists_spineNZ_cutStart_slot_comp (g : R.Perms) (z : R.Reg → L.K) {w : List (Fin R.letters)}
    (m : Expr R.signature [] w) {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) (n : ℕ) (hn : n ≤ R.capCount c)
    (hl : R.lastLab (Expr.comp m c) ℓ (n + 1) = 1) :
    (∃ s, R.spineNZ laws (Expr.comp m c) ℓ (R.cutStart (R.slotAction g *ᵥ z) s) (n + 1)) ↔
      ∃ s, R.spineNZ laws (Expr.comp m c) (movedLabels g⁻¹ _ ℓ) (R.cutStart z s) (n + 1) := by
  have hk : n + 1 ≤ R.capCount (Expr.comp m c) := by simp only [RecordDatum.capCount]; omega
  by_cases hd : R.depthLab (Expr.comp m c) ℓ (n + 1) = 1
  · exact exists_spineNZ_cutStart_slot laws g z _ ℓ (n + 1) hk hd
  · have hend : n = R.capCount c := by
      by_contra hne
      apply hd
      have hlt : n + 1 < R.capCount (Expr.comp m c) := by simp only [RecordDatum.capCount]; omega
      exact (R.depthLab_eq_lastLab _ ℓ (n + 1) hlt).trans hl
    subst hend
    have hd' : ¬ R.depthLab (Expr.comp m c) (movedLabels g⁻¹ _ ℓ) (R.capCount c + 1) = 1 := fun h =>
      hd ((depthLab_movedLabels_eq_one_iff g⁻¹ _ ℓ _).mp h)
    constructor
    · rintro ⟨s, hs⟩
      exact absurd (R.depthLab_end_of_spineNZ laws hc m ℓ _ hs) hd
    · rintro ⟨s, hs⟩
      exact absurd (R.depthLab_end_of_spineNZ laws hc m _ _ hs) hd'

end SymPlGH.Paper.SupportTest
