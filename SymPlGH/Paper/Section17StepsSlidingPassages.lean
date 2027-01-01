module

public import SymPlGH.Paper.Section17StepsSliding
/-!
# Lemma 17.13: the passages of the algebra of numberings in coordinates

The setting of Section 13.5 (`StepsNumbering`): the list wire of the code `s` with `n + 2` slots, the
algebra of numberings `𝒩` (the range of `O`), and the wires of the family (carriers). A colour wire is
a code `c` of the family; it passes every wire of the family.

For a wire `Y` (a carrier `P`) and a colour code `c`:

* `passVec P a b w` (Section 13.5): the passage of `w ∈ 𝒩` back through `Y`,
  `P_{𝒩Y}⁻¹ (e_b ⊗ w) = ∑_a passVec a b w ⊗ e_a`;
* `col_pass c u' u x`: the passage of `x ∈ 𝒩` through the colour wire,
  `P_{𝒩C} (x ⊗ e_u) = ∑_{u'} e_{u'} ⊗ col_pass c u' u x`;
* `wirePass P c`: the passage of `Y` through the colour wire, `Y ⊗ C → C ⊗ Y`, the inverse of the passage of
  `c` through `Y`.

The laws: the passage through the colour wire is multiplicative and keeps the unit (`colPass_mul`,
`colPass_unit`), the passage back through `Y` is multiplicative (`passVec_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

section Passing

/-! ### The passage of `𝒩` through a wire `K` passed by the label wire -/

variable {YK : Type} [Fintype YK] [DecidableEq YK] (K : F.Carrier YK)

/-- The passage of the algebra of numberings through a wire `K`, restricted to `𝒩`. -/
abbrev numK : Matrix (YK × H) (H × YK) ℂ := numPass F s n (K.pass s)

/-- **The passage of `x ∈ 𝒩` through the wire** `K`: `P_{𝒩K}(x ⊗ e_u) = ∑_{u'} e_{u'} ⊗ x_{u'u}`. -/
def colPassK (u' u : YK) (x : H → ℂ) : H → ℂ :=
  fun k => ∑ h, numK F s n K (u', k) (h, u) * x h

/-- **The passage of a wire `Y` through the wire `K`**, `Y ⊗ K → K ⊗ Y`, read off the passage `S` of `K`
through `Y`: the inverse of `S`. -/
abbrev passK {Y : Type} (S : Matrix (Y × YK) (YK × Y) ℂ) (u' : YK) (y' y : Y) (u : YK) : ℂ := Sᴴ (u', y') (y, u)

theorem colPassK_add (u' u : YK) (x z : H → ℂ) :
    colPassK F s n K u' u (x + z) = colPassK F s n K u' u x + colPassK F s n K u' u z := by
  funext k
  simp only [colPassK, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem colPassK_smul (u' u : YK) (r : ℂ) (x : H → ℂ) :
    colPassK F s n K u' u (r • x) = r • colPassK F s n K u' u x := by
  funext k
  simp only [colPassK, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem colPassK_sum (u' u : YK) {ι : Type} (S : Finset ι) (x : ι → H → ℂ) :
    colPassK F s n K u' u (∑ i ∈ S, x i) = ∑ i ∈ S, colPassK F s n K u' u (x i) := by
  funext k
  simp only [colPassK, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The passage through `K` is multiplicative**: `(x z)_{u'u} = ∑_v x_{u'v} z_{vu}`. -/
theorem colPassK_mul (u' u : YK) (x z : H → ℂ) :
    colPassK F s n K u' u (prod F s n x z) =
      ∑ v, prod F s n (colPassK F s n K u' v x) (colPassK F s n K v u z) := by
  have nat := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n K).2.2.2.2
  have ek : ∀ (k a b : H), ∑ h, numK F s n K (u', k) (h, u) * m h (a, b) =
      ∑ q₁, ∑ q₂, m k (q₁, q₂) * ∑ v, numK F s n K (u', q₁) (a, v) * numK F s n K (v, q₂) (b, u) := by
    intro k a b
    have h := congrFun (congrFun nat (u', k)) ((a, b), u)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at h
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Finset.sum_eq_single u' (fun x _ hx => by simp [Ne.symm hx]) (by simp)] at h
    simp only [ite_true] at h
    refine h.trans (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_)
    simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
    rfl
  funext k
  simp only [colPassK, prod, Finset.sum_apply]
  calc ∑ h, numK F s n K (u', k) (h, u) * ∑ a, ∑ b, m h (a, b) * x a * z b
      = ∑ a, ∑ b, x a * z b * ∑ h, numK F s n K (u', k) (h, u) * m h (a, b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ a, ∑ b, x a * z b * ∑ q₁, ∑ q₂, m k (q₁, q₂) *
          ∑ v, numK F s n K (u', q₁) (a, v) * numK F s n K (v, q₂) (b, u) := by
        simp only [ek k]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1, p.1),
            fun r => (r.2.2.2.2, r.2.2.2.1, r.2.1, r.2.2.1, r.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun p => by simp only [Equiv.coe_fn_mk]; ring)

end Passing

/-! ### The colour wire of a code -/

/-- The passage of the algebra of numberings through the colour wire `c`, restricted to `𝒩`. -/
abbrev colNum (c : σ) : Matrix (F.X c × H) (H × F.X c) ℂ := numK F s n (F.lineCarrier c)

/-- **The passage of `x ∈ 𝒩` through the colour wire** `c`: `P_{𝒩C}(x ⊗ e_u) = ∑_{u'} e_{u'} ⊗ x_{u'u}`. -/
abbrev col_pass (c : σ) (u' u : F.X c) (x : H → ℂ) : H → ℂ := colPassK F s n (F.lineCarrier c) u' u x

/-- **The passage of a wire `Y` through the colour wire** `c`, `Y ⊗ C → C ⊗ Y`: the inverse of the passage of
`c` through `Y`. -/
abbrev wirePass {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (c : σ) :
    Matrix (F.X c × Y) (Y × F.X c) ℂ := (P.pass c)ᴴ

theorem colPass_add (c : σ) (u' u : F.X c) (x z : H → ℂ) :
    col_pass F s n c u' u (x + z) = col_pass F s n c u' u x + col_pass F s n c u' u z :=
  colPassK_add F s n (F.lineCarrier c) u' u x z

theorem colPass_smul (c : σ) (u' u : F.X c) (r : ℂ) (x : H → ℂ) :
    col_pass F s n c u' u (r • x) = r • col_pass F s n c u' u x :=
  colPassK_smul F s n (F.lineCarrier c) u' u r x

theorem colPass_sum (c : σ) (u' u : F.X c) {ι : Type} (S : Finset ι) (x : ι → H → ℂ) :
    col_pass F s n c u' u (∑ i ∈ S, x i) = ∑ i ∈ S, col_pass F s n c u' u (x i) :=
  colPassK_sum F s n (F.lineCarrier c) u' u S x

/-- **The passage through the colour wire is multiplicative**:
`(x z)_{u'u} = ∑_v x_{u'v} z_{vu}`. -/
theorem colPass_mul (c : σ) (u' u : F.X c) (x z : H → ℂ) :
    col_pass F s n c u' u (prod F s n x z) =
      ∑ v, prod F s n (col_pass F s n c u' v x) (col_pass F s n c v u z) :=
  colPassK_mul F s n (F.lineCarrier c) u' u x z

section Laws

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The restricted passage in entries: `P_{𝒩Y} = (1 ⊗ O) c`. -/
theorem numPass_apply (pass : Matrix (Y × F.X s) (F.X s × Y) ℂ) (y' : Y) (v t : H) (y : Y) :
    numPass F s n pass (y', v) (t, y) = ∑ v₁, O v v₁ * orderedCablePassage pass (n + 2) (y', v₁) (t, y) := by
  simp only [numPass, projectedMatrixPassage, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single y']
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- **The product law of the restricted passage**, in entries: passing a product through `Y` is passing the
two factors one after the other and multiplying (Lemma 13.19(a)). -/
theorem numPass_mul_apply (P : F.Carrier Y) (y' : Y) (k a b : H) (y : Y) :
    ∑ h, numPass F s n (P.pass s) (y', k) (h, y) * m h (a, b) =
      ∑ q₁, ∑ q₂, m k (q₁, q₂) * ∑ j, numPass F s n (P.pass s) (y', q₁) (a, j) *
        numPass F s n (P.pass s) (j, q₂) (b, y) := by
  have nat := (SymPlGH.Paper.AdjoiningNumbering.numbering_passage F s n P).2.2.2.2
  have h := congrFun (congrFun nat (y', k)) ((a, b), y)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_eq_single y' (fun x _ hx => by simp [Ne.symm hx]) (by simp)] at h
  simp only [ite_true] at h
  refine h.trans (Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_)
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply]
  rfl

theorem mul_projections_apply (v : H) (g : H → H → ℂ) :
    ∑ q₁, ∑ q₂, m v (q₁, q₂) * ∑ q₁', ∑ q₂', O q₁ q₁' * O q₂ q₂' * g q₁' q₂' =
      ∑ q₁', ∑ q₂', m v (q₁', q₂') * g q₁' q₂' := by
  simp only [Finset.mul_sum]
  rw [sum_comm4]
  refine Finset.sum_congr rfl fun q₁' _ => Finset.sum_congr rfl fun q₂' _ => ?_
  calc ∑ q₂, ∑ q₁, m v (q₁, q₂) * (O q₁ q₁' * O q₂ q₂' * g q₁' q₂')
      = (∑ q₂, (∑ q₁, m v (q₁, q₂) * O q₁ q₁') * O q₂ q₂') * g q₁' q₂' := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = m v (q₁', q₂') * g q₁' q₂' := by
        simp only [regularMul_left_apply, regularMul_right_apply]

/-- **The product law of the cable passage**, in the form of the inverse product law
(`inverse_productLaw`): `c (m ⊗ 1) = (1 ⊗ m)(c ⊗ 1)(1 ⊗ c)`. -/
theorem cable_mul_apply (P : F.Carrier Y) (y' : Y) (v x y'' : H) (y : Y) :
    ∑ t, orderedCablePassage (P.pass s) (n + 2) (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s', ∑ t, orderedCablePassage (P.pass s) (n + 2) (y₁, s') (y'', y) *
        orderedCablePassage (P.pass s) (n + 2) (y', t) (x, y₁) * m v (t, s') := by
  set c := orderedCablePassage (P.pass s) (n + 2) with hc
  have reg := regPass_carrier F s n P
  have regE : ∀ (v j : H), ∑ t, c (y', v) (t, y) * O t j = numPass F s n (P.pass s) (y', v) (j, y) := by
    intro v j
    have e := congrFun (congrFun reg (y', v)) (j, y)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply] at e
    rw [numPass_apply]
    have l : ∑ t, c (y', v) (t, y) * O t j =
        ∑ x, ∑ x_1, c (y', v) (x, x_1) * (O x j * if x_1 = y then 1 else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have r : ∑ v₁, O v v₁ * c (y', v₁) (j, y) =
        ∑ x, ∑ x_1, (if y' = x then 1 else 0) * O v x_1 * c (x, x_1) (j, y) := by
      rw [Finset.sum_eq_single y']
      · simp
      · intro b _ hb; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ne.symm hb]
      · simp
    rw [l, r]
    exact e
  have out : ∀ t, m t (x, y'') = ∑ j, O t j * m j (x, y'') := fun t => by
    have h := congrFun (congrFun (regularMul_output F s n) t) (x, y'')
    rw [Matrix.mul_apply] at h
    exact h.symm
  have np : ∀ (q₁ q₂ : H), ∑ j, numPass F s n (P.pass s) (y', q₁) (x, j) *
      numPass F s n (P.pass s) (j, q₂) (y'', y) =
      ∑ q₁', ∑ q₂', O q₁ q₁' * O q₂ q₂' * ∑ j, c (y', q₁') (x, j) * c (j, q₂') (y'', y) := by
    intro q₁ q₂
    conv_rhs => rw [Finset.sum_comm]
    simp only [numPass_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂' _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc ∑ t, c (y', v) (t, y) * m t (x, y'')
      = ∑ t, ∑ j, c (y', v) (t, y) * O t j * m j (x, y'') := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [out t, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, (∑ t, c (y', v) (t, y) * O t j) * m j (x, y'') := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ j, numPass F s n (P.pass s) (y', v) (j, y) * m j (x, y'') := by simp only [regE]
    _ = ∑ q₁, ∑ q₂, m v (q₁, q₂) * ∑ j, numPass F s n (P.pass s) (y', q₁) (x, j) *
          numPass F s n (P.pass s) (j, q₂) (y'', y) := numPass_mul_apply F s n P y' v x y'' y
    _ = ∑ q₁', ∑ q₂', m v (q₁', q₂') * ∑ j, c (y', q₁') (x, j) * c (j, q₂') (y'', y) := by
        simp only [np]
        exact mul_projections_apply F s n v _
    _ = ∑ q₂', ∑ j, ∑ q₁', c (j, q₂') (y'', y) * c (y', q₁') (x, j) * m v (q₁', q₂') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₂' _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_comm]

/-- **The passage back through `Y` is multiplicative** (the right action is an action):
`P⁻¹(b ⊗ x z) = ∑_c ...`, `passVec a b (x z) = ∑_c passVec c b x · passVec a c z` for `x, z ∈ 𝒩`. -/
theorem passVec_mul (P : F.Carrier Y) (a b : Y) {x z : H → ℂ} (hx : InN F s n x) (hz : InN F s n z) :
    passVec F s n (P.pass s) a b (prod F s n x z) =
      ∑ c, prod F s n (passVec F s n (P.pass s) c b x) (passVec F s n (P.pass s) a c z) := by
  set c := orderedCablePassage (P.pass s) (n + 2) with hc
  have un := orderedCablePassage_unitary (P.pass s) (P.unitary s).1 (P.unitary s).2 (n + 2)
  have law := inverse_productLaw m c cᴴ un.1 un.2 (fun y' v x y'' y => cable_mul_apply F s n P y' v x y'' y)
  rw [passVec_eq_cable F s n _ _ _ (prod_inN F s n x z)]
  have ex : ∀ d, passVec F s n (P.pass s) d b x = fun t => ∑ h, cᴴ (t, d) (b, h) * x h :=
    fun d => passVec_eq_cable F s n _ _ _ hx
  have ez : ∀ d, passVec F s n (P.pass s) a d z = fun t => ∑ h, cᴴ (t, a) (d, h) * z h :=
    fun d => passVec_eq_cable F s n _ _ _ hz
  simp only [ex, ez]
  funext t
  simp only [prod, Finset.sum_apply]
  calc ∑ u, cᴴ (t, a) (b, u) * ∑ p, ∑ q, m u (p, q) * x p * z q
      = ∑ p, ∑ q, x p * z q * ∑ u, cᴴ (t, a) (b, u) * m u (p, q) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ p, ∑ q, x p * z q * ∑ s₁, ∑ s₂, ∑ y', m t (s₁, s₂) * cᴴ (s₁, y') (b, p) * cᴴ (s₂, a) (y', q) := by
        simp only [law]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          ⟨fun p => (p.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.1, p.1),
            fun r => (r.2.2.2.2, r.2.2.2.1, r.2.1, r.2.2.1, r.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun p => by simp only [Equiv.coe_fn_mk]; ring)

end Laws

end SymPlGH.Paper.Section17Steps
