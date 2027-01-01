module

public import SymPlGH.Paper.IsingTestAdjoinable
public import SymPlGH.Hardness.Ordinary.ClassLevel
public import PlanarHom.MainStructuralSupportTransport

/-!
# The Ising test on one component (Lemma 31.2(b))

At a sheet that is not hard, let `Λ` be an exactly adjoinable class matrix
that is nonnegative and positive semidefinite, and let `c₀` be a colour with
`Λ c₀ c₀ ≠ 0`. On the indices `a` with `Λ c₀ a ≠ 0` (the component of `c₀`),
`Λ` is a strict Ising cube `c ∏_k (1 or ρ_k)` with `ρ ∈ (0, 1)^e`, every
point of the cube has `t > 0` preimages, and no entry joins the component to
an index outside it (`componentForm_of_exactAdjoinable`).

The proof restricts `Λ` to its nonzero diagonal entries: a positive
semidefinite matrix has a zero row at each zero diagonal entry, the blocks of
the nonnegative class meeting the nonzero diagonal are positive blocks
(`allowedBlock_diag_ne_zero`, `nonnegativeClass_diagSupport`), the diagonal is
constant there by the unary test, and the even row moments are equal there
(`rowMoments_eq_of_diag_ne_zero`). So the restriction is a nonnegative
endpoint (Lemma 31.2), read on the component of `c₀`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.CrossingTestPrinted

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators Matrix

open Classical in
/-- The form of one component of a nonnegative matrix: on the indices `a` with `Λ c₀ a ≠ 0`. -/
structure ComponentForm {ι : Type} [Fintype ι] (Λ : Matrix ι ι ℝ) (c₀ : ι) where
  c : ℝ
  c_pos : 0 < c
  e : ℕ
  t : ℕ
  t_pos : 0 < t
  ρ : Fin e → ℝ
  ρ_pos : ∀ k, 0 < ρ k
  ρ_lt_one : ∀ k, ρ k < 1
  φ : ι → PlanarHom.Boolean.Cube e
  form : ∀ a b, Λ c₀ a ≠ 0 → Λ c₀ b ≠ 0 → Λ a b = c * PlanarHom.Boolean.tensor ρ (φ a) (φ b)
  out : ∀ a b, Λ c₀ a ≠ 0 → Λ c₀ b = 0 → Λ a b = 0
  fibre : ∀ z, Fintype.card {a // Λ c₀ a ≠ 0 ∧ φ a = z} = t

section Generic

/-- An allowed block (Theorem 1.1 of Liu–Meng) with one nonzero diagonal
entry has no zero diagonal entry: it is a positive block. -/
theorem allowedBlock_diag_ne_zero {C : Type} {M : Matrix C C ℝ}
    (h : PlanarHom.Structures.AllowedBlock M) {i : C} (hi : M i i ≠ 0) (j : C) : M j j ≠ 0 := by
  cases h with
  | zero e hM => exact absurd (hM i i) hi
  | positive k d hk a ρ ha hρ e hM =>
    rw [hM, PlanarHom.Boolean.tensor_diag, mul_one]
    exact (mul_pos (ha _) (ha _)).ne'
  | bipartite k l d hk hl a b ρ ha hb hρ e hM =>
    exfalso
    apply hi
    rw [hM]
    generalize (e i).1 = x
    cases x <;> simp [PlanarHom.Structures.bipartiteAmplitude]

/-- **The nonnegative class on the nonzero diagonal**: the principal
submatrix of a matrix in the nonnegative class on its nonzero diagonal
entries is in the nonnegative class. -/
theorem nonnegativeClass_diagSupport {ι : Type} {Λ : Matrix ι ι ℝ}
    (h : PlanarHom.Structures.NonnegativeClass Λ) :
    PlanarHom.Structures.NonnegativeClass
      (Λ.submatrix (Subtype.val : {a // Λ a a ≠ 0} → ι) Subtype.val) := by
  classical
  obtain ⟨t, block, -, across, blocks⟩ := h
  let S := {a // Λ a a ≠ 0}
  let R := {r : Fin t // ∃ a : S, block a.1 = r}
  let eR := Fintype.equivFin R
  let block' : S → Fin (Fintype.card R) := fun a => eR ⟨block a.1, a, rfl⟩
  have hblock : ∀ (a : S) r', block' a = r' ↔ block a.1 = (eR.symm r').1 := by
    intro a r'
    constructor
    · intro h
      rw [← h]
      simp only [block', Equiv.symm_apply_apply]
    · intro h
      simp only [block']
      rw [show (⟨block a.1, a, rfl⟩ : R) = eR.symm r' from Subtype.ext h,
        Equiv.apply_symm_apply]
  refine ⟨Fintype.card R, block', ?_, ?_, ?_⟩
  · intro r'
    obtain ⟨a, ha⟩ := (eR.symm r').2
    exact ⟨a, (hblock a r').mpr ha⟩
  · intro a b hab
    apply across
    intro h
    exact hab (congrArg eR (Subtype.ext h))
  · intro r'
    obtain ⟨a0, ha0⟩ := (eR.symm r').2
    have hB := blocks (eR.symm r').1
    have hall : ∀ c, block c = (eR.symm r').1 → Λ c c ≠ 0 := fun c hc =>
      allowedBlock_diag_ne_zero hB (i := ⟨a0.1, ha0⟩) a0.2 ⟨c, hc⟩
    let E : {a : S // block' a = r'} ≃ {c // block c = (eR.symm r').1} :=
      { toFun := fun a => ⟨a.1.1, (hblock a.1 r').mp a.2⟩
        invFun := fun c => ⟨⟨c.1, hall c.1 c.2⟩, (hblock ⟨c.1, hall c.1 c.2⟩ r').mpr c.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact hB.equiv E

end Generic

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- **Equal even row moments on the nonzero diagonal**: for a nonnegative
real adjoinable class matrix at a sheet that is not hard, the sums
`∑_j (X(a, j)²)^k`, `k > 0`, agree on any two rows with nonzero diagonal. -/
theorem rowMoments_eq_of_diag_ne_zero (nh : ¬ IsTuringHard P)
    {X : Matrix (Fin L.order) (Fin L.order) ℝ} (hX : RealAdjoinable L X)
    (nn : ∀ a b, 0 ≤ X a b) (k : ℕ) (hk : 0 < k) {a b : Fin L.order} (ha : X a a ≠ 0)
    (hb : X b b ≠ 0) :
    ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k := by
  let Y : Matrix (Fin L.order) (Fin L.order) ℝ := fun a b => X a b ^ k
  have hY : RealAdjoinable L Y := IsingTest.realAdjoinable_hadamardPow hX k hk
  have hW : RealAdjoinable L (Y * Y.transpose) := hY.mul hY.transpose
  have hdiag : ∀ e, (Y * Y.transpose) e e = ∑ j, (X e j ^ 2) ^ k := by
    intro e
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
    change X e j ^ k * X e j ^ k = _
    ring
  have hposW : ∀ e, X e e ≠ 0 → 0 < ∑ j, (X e j ^ 2) ^ k := fun e he =>
    lt_of_lt_of_le (pow_pos (pow_pos (lt_of_le_of_ne (nn e e) (Ne.symm he)) 2) k)
      (Finset.single_le_sum (f := fun j => (X e j ^ 2) ^ k) (fun j _ => by positivity)
        (Finset.mem_univ e))
  have := IsingTest.realAdjoinable_diag_eq nh hW
    (fun e => by rw [hdiag]; exact Finset.sum_nonneg fun j _ => by positivity)
    (by rw [hdiag]; exact (hposW a ha).ne') (by rw [hdiag]; exact (hposW b hb).ne')
  rwa [hdiag, hdiag] at this

/-- **The Ising test on one component** (Lemma 31.2(b)): at a sheet
that is not hard, an exactly adjoinable class matrix with nonnegative entries
that is positive semidefinite is, on the component of any colour `c₀` with
`Λ c₀ c₀ ≠ 0`, a strict Ising cube with couplings in `(0, 1)` and fibres of
one positive size, and has no entry leaving that component. -/
theorem componentForm_of_exactAdjoinable (nh : ¬ SymPlGH.GHStatement.IsTuringHard P)
    {Λ : Matrix (Fin L.order) (Fin L.order) ℝ} (hΛ : ExactAdjoinable L Λ)
    (nn : ∀ a b, 0 ≤ Λ a b) (psd : Λ.PosSemidef) (c₀ : Fin L.order) (h0 : Λ c₀ c₀ ≠ 0) :
    Nonempty (ComponentForm Λ c₀) := by
  classical
  have hR := hΛ.real_adjoinable
  have zero_col : ∀ a b, Λ b b = 0 → Λ a b = 0 := fun a b h => by
    rw [psd_symm psd b a]; exact psd_eq_zero_of_diag psd h a
  let S := {a : Fin L.order // Λ a a ≠ 0}
  let X : Matrix S S ℝ := Λ.submatrix Subtype.val Subtype.val
  have : Nonempty S := ⟨⟨c₀, h0⟩⟩
  have hXpsd : X.PosSemidef := psd.submatrix Subtype.val
  have c_pos : 0 < Λ c₀ c₀ := lt_of_le_of_ne (nn _ _) (Ne.symm h0)
  have diag : ∀ a : S, X a a = Λ c₀ c₀ := fun a =>
    IsingTest.realAdjoinable_diag_eq nh hR (fun e => nn e e) a.2 h0
  have hclass : PlanarHom.Structures.NonnegativeClass X :=
    nonnegativeClass_diagSupport
      (nonnegativeClass_of_realAdjoinable nh hR (fun a b => (psd_symm psd a b).symm) nn)
  have hsum : ∀ (a : S) (k : ℕ), 0 < k → ∑ j : S, (X a j ^ 2) ^ k = ∑ j, (Λ a.1 j ^ 2) ^ k := by
    intro a k hk
    rw [← Finset.sum_filter_of_ne (p := fun j => Λ j j ≠ 0) (s := Finset.univ)]
    · exact (Finset.sum_subtype _ (fun j => by simp) (fun j => (Λ a.1 j ^ 2) ^ k)).symm
    · intro j _ hj hjj
      apply hj
      rw [zero_col a.1 j hjj]
      simp [hk.ne']
  have moments : ∀ (a b : S) (k : ℕ), 0 < k → ∑ j, (X a j ^ 2) ^ k = ∑ j, (X b j ^ 2) ^ k := by
    intro a b k hk
    rw [hsum a k hk, hsum b k hk]
    exact rowMoments_eq_of_diag_ne_zero nh hR nn k hk a.2 b.2
  obtain ⟨E⟩ := nonnegEndpoint_of_moments X (fun a b => nn _ _) hXpsd c_pos diag hclass moments
  let s₀ : S := ⟨c₀, h0⟩
  have inS : ∀ a, Λ c₀ a ≠ 0 → Λ a a ≠ 0 := fun a h ha => h (zero_col c₀ a ha)
  have inComp : ∀ a (h : Λ c₀ a ≠ 0), E.supp.r s₀ ⟨a, inS a h⟩ := fun a h =>
    (E.supp_iff _ _).mp h
  let ofZ : SymPlGH.Hardness.Ordinary.Cube E.e → PlanarHom.Boolean.Cube E.e :=
    fun z k => zBit (z k)
  let φ : Fin L.order → PlanarHom.Boolean.Cube E.e := fun a =>
    if h : Λ a a ≠ 0 then ofZ (E.φ ⟨a, h⟩) else fun _ => false
  have φ_eq : ∀ a (h : Λ a a ≠ 0), φ a = ofZ (E.φ ⟨a, h⟩) := fun a h => by simp [φ, h]
  have zBit_inj : Function.Injective zBit := fun x y h => by
    rw [← bitZ_zBit x, ← bitZ_zBit y, h]
  have ofZ_inj : Function.Injective ofZ := fun x y h =>
    funext fun k => zBit_inj (congrFun h k)
  have ising : ∀ (r : Fin E.e → ℝ) x y,
      isingEntry r x y = PlanarHom.Boolean.tensor r (ofZ x) (ofZ y) := by
    intro r x y
    unfold isingEntry PlanarHom.Boolean.tensor PlanarHom.Boolean.W
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [ofZ, zBit_inj.eq_iff]
  refine ⟨{
    c := Λ c₀ c₀, c_pos := c_pos, e := E.e, t := E.t, t_pos := E.t_pos
    ρ := E.ρ s₀, ρ_pos := E.ρ_pos s₀, ρ_lt_one := E.ρ_lt_one s₀, φ := φ
    form := ?_, out := ?_, fibre := ?_ }⟩
  · intro a b ha hb
    have hab : E.supp.r ⟨a, inS a ha⟩ ⟨b, inS b hb⟩ :=
      E.supp.iseqv.trans (E.supp.iseqv.symm (inComp a ha)) (inComp b hb)
    have hform := E.form _ _ hab
    rw [E.ρ_const _ _ (E.supp.iseqv.symm (inComp a ha)), ising,
      show E.c = Λ c₀ c₀ from (E.diag s₀).symm.trans (diag s₀)] at hform
    rw [φ_eq a (inS a ha), φ_eq b (inS b hb)]
    exact hform
  · intro a b ha hb
    by_cases hbb : Λ b b = 0
    · exact zero_col a b hbb
    · by_contra hab
      have h1 : E.supp.r ⟨a, inS a ha⟩ ⟨b, hbb⟩ := (E.supp_iff _ _).mp hab
      exact ((E.supp_iff s₀ ⟨b, hbb⟩).mpr (E.supp.iseqv.trans (inComp a ha) h1)) hb
  · intro z
    let z' : SymPlGH.Hardness.Ordinary.Cube E.e := fun k => bitZ (z k)
    have hz : ofZ z' = z := by
      funext k
      simp only [ofZ, z']
      cases z k <;> rfl
    obtain ⟨b, hb0, hbz⟩ := E.φ_onto s₀ z'
    have key : ∀ a : S, (Λ c₀ a.1 ≠ 0 ∧ φ a.1 = z) ↔ X b = X a := by
      intro a
      have hcomp : Λ c₀ a.1 ≠ 0 ↔ E.supp.r b a :=
        (E.supp_iff s₀ a).trans
          ⟨fun h => E.supp.iseqv.trans (E.supp.iseqv.symm hb0) h,
            fun h => E.supp.iseqv.trans hb0 h⟩
      rw [E.twin_iff, φ_eq a.1 a.2, ← hz, ofZ_inj.eq_iff, ← hbz, hcomp, eq_comm]
    rw [Fintype.card_eq_nat_card, ← E.twin_width b]
    exact Nat.card_congr
      { toFun := fun a => ⟨⟨a.1, inS a.1 a.2.1⟩, (key ⟨a.1, inS a.1 a.2.1⟩).mp a.2⟩
        invFun := fun a => ⟨a.1.1, (key a.1).mpr a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

end SymPlGH.Paper.CrossingTestPrinted
