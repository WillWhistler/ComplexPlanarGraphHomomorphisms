module

public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# A pin block of the matching cut lies under one orbit of the blocks (Lemma 15.17)

Lemma 15.17 (`p_i C_g p_j = 0` unless `i = σ_g j`, with `D_i` the stabilizer; `n = |H|`; the pieces read at the
pin).

For a family of block units `Z : CentralBlocks A` of a matching cut, with its moves `σ_g` (`CentralBlocks.move`), and
a matrix `B` commuting with every grade (a pin block of the strand):

* `CentralBlocks.mul_p`: `c p_a = p_(σ_g a) c` for `c ∈ C_g`;
* `CentralBlocks.pin_mul_move_eq_zero_iff`: `B` kills a block exactly when it kills every block of its orbit;
* `CentralBlocks.pinSupport_eq_orbit`: when every idempotent of `C_0` commuting with all grades multiplies `B` to `B`
  or `0` (a minimal central projection of the strand; the cut need not be one common unit component), the blocks met by
  `B` are one orbit;
* `CentralBlocks.card_pinSupport_mul_card_stab`: **their number times the order of the stabilizer of one of them is
  the number of grades**, `|S_o| |D_i| = |G|`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- A matrix killing every element of one grade on the right is zero (the split of the unit). -/
theorem eq_zero_of_mul_part {g : A.G} {w : Matrix A.ι A.ι ℂ} (hw : ∀ c ∈ A.part g, w * c = 0) : w = 0 := by
  calc w = w * ∑ k, (A.split g).x k * (A.split g).y k := by rw [(A.split g).sum, mul_one]
    _ = ∑ k, w * (A.split g).x k * (A.split g).y k := by rw [Finset.mul_sum]; simp only [mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hw _ ((A.split g).x_mem k), zero_mul]

/-- **The grades move the blocks** (Lemma 15.17): `c p_a = p_(σ_g a) c` for `c ∈ C_g`. -/
theorem mul_p {g : A.G} {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part g) (a : Fin Z.r) :
    c * Z.p a = Z.p (Z.move g a) * c := by
  rw [(A.split g).mul_eq_theta_mul (Z.central a) hc, Z.theta_eq]

variable {B : Matrix A.ι A.ι ℂ}

/-- A matrix commuting with every grade kills a moved block if it kills the block. -/
theorem pin_mul_move_eq_zero (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B) {a : Fin Z.r} (h : B * Z.p a = 0)
    (g : A.G) : B * Z.p (Z.move g a) = 0 :=
  eq_zero_of_mul_part (g := g) fun c hc => by
    rw [mul_assoc, ← Z.mul_p hc, ← mul_assoc, hB g c hc, mul_assoc, h, mul_zero]

/-- **A matrix commuting with the grades kills a block exactly when it kills every block of its orbit.** -/
theorem pin_mul_move_eq_zero_iff (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B) (a : Fin Z.r) (g : A.G) :
    B * Z.p (Z.move g a) = 0 ↔ B * Z.p a = 0 := by
  refine ⟨fun h => ?_, fun h => Z.pin_mul_move_eq_zero hB h g⟩
  have e := Z.pin_mul_move_eq_zero hB h (-g)
  rwa [Z.move_add, neg_add_cancel, Z.move_zero] at e

/-- The blocks met by `B`. -/
def pinSupport (B : Matrix A.ι A.ι ℂ) : Finset (Fin Z.r) := Finset.univ.filter fun a => B * Z.p a ≠ 0

open Classical in
/-- The orbit of a block. -/
def orbitSet (a₀ : Fin Z.r) : Finset (Fin Z.r) := Finset.univ.filter fun b => ∃ g : A.G, Z.move g a₀ = b

/-- A block lies in the orbit of `a₀` exactly when some grade moves `a₀` to it. -/
theorem mem_orbitSet_iff (a₀ b : Fin Z.r) : b ∈ Z.orbitSet a₀ ↔ ∃ g : A.G, Z.move g a₀ = b := by
  unfold orbitSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Each block lies in its own orbit. -/
theorem mem_orbitSet_self (a₀ : Fin Z.r) : a₀ ∈ Z.orbitSet a₀ :=
  (Z.mem_orbitSet_iff a₀ a₀).mpr ⟨0, Z.move_zero a₀⟩

/-- Moving a block keeps it in the same orbit. -/
theorem move_mem_orbitSet_iff (a₀ : Fin Z.r) (g : A.G) (b : Fin Z.r) :
    Z.move g b ∈ Z.orbitSet a₀ ↔ b ∈ Z.orbitSet a₀ := by
  rw [Z.mem_orbitSet_iff, Z.mem_orbitSet_iff]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨-g + h, ?_⟩
    rw [← Z.move_add, hh, Z.move_add, neg_add_cancel, Z.move_zero]
  · rintro ⟨h, hh⟩
    exact ⟨g + h, by rw [← Z.move_add, hh]⟩

/-- The sum of the blocks of an orbit. -/
def orbitUnit (a₀ : Fin Z.r) : Matrix A.ι A.ι ℂ := ∑ b, if b ∈ Z.orbitSet a₀ then Z.p b else 0

/-- The orbit unit cuts a block unit to itself on the orbit and to zero off it. -/
theorem orbitUnit_mul_p (a₀ b : Fin Z.r) :
    Z.orbitUnit a₀ * Z.p b = if b ∈ Z.orbitSet a₀ then Z.p b else 0 := by
  unfold orbitUnit
  rw [Finset.sum_mul, Finset.sum_eq_single b]
  · split_ifs
    · exact Z.idem b
    · exact zero_mul _
  · intro k _ hk
    split_ifs
    · exact Z.orth hk
    · exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The orbit unit is idempotent. -/
theorem orbitUnit_idem (a₀ : Fin Z.r) : Z.orbitUnit a₀ * Z.orbitUnit a₀ = Z.orbitUnit a₀ := by
  conv_lhs => rw [orbitUnit, Finset.mul_sum]
  unfold orbitUnit
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [← orbitUnit, Z.orbitUnit_mul_p, ite_eq_left h]
  · rw [mul_zero]

/-- The orbit unit has grade zero. -/
theorem orbitUnit_mem (a₀ : Fin Z.r) : Z.orbitUnit a₀ ∈ A.part 0 :=
  Submodule.sum_mem _ fun b _ => by
    split_ifs
    · exact (Z.central b).1
    · exact Submodule.zero_mem _

/-- Each grade permutes the blocks. -/
theorem move_bijective (g : A.G) : Function.Bijective (Z.move g) := by
  refine ⟨fun a b hab => ?_, fun b => ⟨Z.move (-g) b, by rw [Z.move_add, add_neg_cancel, Z.move_zero]⟩⟩
  have e := congrArg (Z.move (-g)) hab
  rwa [Z.move_add, Z.move_add, neg_add_cancel, Z.move_zero, Z.move_zero] at e

/-- **The sum of the blocks of an orbit commutes with every grade.** -/
theorem orbitUnit_comm (a₀ : Fin Z.r) (g : A.G) {c : Matrix A.ι A.ι ℂ} (hc : c ∈ A.part g) :
    Z.orbitUnit a₀ * c = c * Z.orbitUnit a₀ := by
  unfold orbitUnit
  rw [Finset.sum_mul, Finset.mul_sum]
  have e : ∀ b, c * (if b ∈ Z.orbitSet a₀ then Z.p b else 0) =
      (if Z.move g b ∈ Z.orbitSet a₀ then Z.p (Z.move g b) else 0) * c := by
    intro b
    by_cases h : b ∈ Z.orbitSet a₀
    · rw [ite_eq_left h, ite_eq_left ((Z.move_mem_orbitSet_iff a₀ g b).mpr h)]
      exact Z.mul_p hc b
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((Z.move_mem_orbitSet_iff a₀ g b).mp h'), mul_zero,
        zero_mul]
  rw [Finset.sum_congr rfl fun b _ => e b]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (Z.move_bijective g))
    fun b => (if b ∈ Z.orbitSet a₀ then Z.p b else 0) * c).symm

/-- **A minimal central projection of the strand meets exactly one orbit of blocks** (Lemma 15.17). -/
theorem pinSupport_eq_orbit (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B)
    (hmin : ∀ z ∈ A.part 0, (∀ g, ∀ c ∈ A.part g, z * c = c * z) → z * z = z → B * z = B ∨ B * z = 0)
    {a₀ : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport B) : Z.pinSupport B = Z.orbitSet a₀ := by
  have hne : B * Z.p a₀ ≠ 0 := (Finset.mem_filter.mp ha₀).2
  have hz : B * Z.orbitUnit a₀ = B := by
    refine (hmin _ (Z.orbitUnit_mem a₀) (fun g c hc => Z.orbitUnit_comm a₀ g hc)
      (Z.orbitUnit_idem a₀)).resolve_right fun h0 => hne ?_
    have e : B * Z.orbitUnit a₀ * Z.p a₀ = 0 := by rw [h0, zero_mul]
    rwa [mul_assoc, Z.orbitUnit_mul_p, ite_eq_left (Z.mem_orbitSet_self a₀)] at e
  ext b
  constructor
  · intro hb
    by_contra hno
    have e : B * Z.p b = 0 := by
      rw [← hz, mul_assoc, Z.orbitUnit_mul_p, ite_eq_right hno, mul_zero]
    exact (Finset.mem_filter.mp hb).2 e
  · intro hb
    obtain ⟨g, hg⟩ := (Z.mem_orbitSet_iff a₀ b).mp hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne ?_⟩
    rw [← hg] at h0
    exact (Z.pin_mul_move_eq_zero_iff hB a₀ g).mp h0

/-- The grades carrying `a₀` to `b` are in bijection with the stabilizer of `a₀`. -/
def fibreEquivStabAt {a₀ b : Fin Z.r} {c : A.G} (hc : Z.move c a₀ = b) :
    {g : A.G // Z.move g a₀ = a₀} ≃ {g : A.G // Z.move g a₀ = b} where
  toFun h := ⟨c + h.1, by rw [← Z.move_add, h.2, hc]⟩
  invFun g := ⟨-c + g.1, by rw [← Z.move_add, g.2, ← hc, Z.move_add, neg_add_cancel, Z.move_zero]⟩
  left_inv h := Subtype.ext (neg_add_cancel_left c h.1)
  right_inv g := Subtype.ext (add_neg_cancel_left c g.1)

/-- **Orbit and stabilizer for the blocks met by a minimal central projection of the strand**
(Lemma 15.17): their number times the order of the stabilizer of one of them is the number of grades,
`|S_o| |D_(a₀)| = |G|`. -/
theorem card_pinSupport_mul_card_stab (hB : ∀ g, ∀ c ∈ A.part g, B * c = c * B)
    (hmin : ∀ z ∈ A.part 0, (∀ g, ∀ c ∈ A.part g, z * c = c * z) → z * z = z → B * z = B ∨ B * z = 0)
    {a₀ : Fin Z.r} (ha₀ : a₀ ∈ Z.pinSupport B) :
    (Z.pinSupport B).card * Fintype.card {g : A.G // Z.move g a₀ = a₀} = Fintype.card A.G := by
  rw [Z.pinSupport_eq_orbit hB hmin ha₀]
  have e : Fintype.card A.G = Fintype.card (Σ b : Z.orbitSet a₀, {g : A.G // Z.move g a₀ = b.1}) := by
    refine Fintype.card_congr
      { toFun := fun g => ⟨⟨Z.move g a₀, (Z.mem_orbitSet_iff a₀ _).mpr ⟨g, rfl⟩⟩, g, rfl⟩
        invFun := fun x => x.2.1
        left_inv := fun _ => rfl
        right_inv := fun x => ?_ }
    obtain ⟨⟨b, hb⟩, g, hg⟩ := x
    dsimp only at hg
    cases hg
    rfl
  rw [e, Fintype.card_sigma]
  have h : ∀ b : Z.orbitSet a₀, Fintype.card {g : A.G // Z.move g a₀ = b.1} =
      Fintype.card {g : A.G // Z.move g a₀ = a₀} := fun b =>
    (Fintype.card_congr (Z.fibreEquivStabAt (Classical.choose_spec ((Z.mem_orbitSet_iff a₀ b.1).mp b.2)))).symm
  rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe]

/-- A nonzero matrix meets some block. -/
theorem pinSupport_nonempty (hB0 : B ≠ 0) : (Z.pinSupport B).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hB0
  calc B = B * ∑ a, Z.p a := by rw [Z.sum, mul_one]
    _ = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_contra ha
        have hm : a ∈ Z.pinSupport B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        rw [h] at hm
        exact absurd hm (Finset.notMem_empty _)

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection
