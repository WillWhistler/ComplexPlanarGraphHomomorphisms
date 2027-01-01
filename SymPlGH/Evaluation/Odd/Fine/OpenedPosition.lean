module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor
public import SymPlGH.Evaluation.Odd.Structure.FrobeniusFullness

/-!
# The trace of a passing position on an opened carrier (Lemma 15.17; the proof of Lemma 15.16)

Lemma 15.17 (every `z_c` is a full projection of `E_s` of rank
`m d_α` in the block over `M_(d_α)`), the proof of Lemma 15.16 (the right
`K`-multiplicity at a block of size `d_α` is `a d_α`, the rank of `p` being
`q d_α / h_R` there), Lemma 13.19 (opened points).

Coordinates: a special dagger Frobenius reference `m` with unit `η` on `X` with the standard form,
and a unitary passage `c : K ⊗ Y → Y ⊗ K` natural for the product. Let `z` be an element of the
reference whose passage through `Y` is read from blocks: `c (z ⊗ e) = ∑_b B_b e ⊗ z_b` for every
vector `e` of `Y` (for a compressed slot image this is `SlotResolution.compPass_compSlotImage`).

* `pass_leftAction`: `c (L_z ⊗ 1) = (∑_b B_b ⊗ L_{z_b}) c`, from the product law of `c`;
* `trace_leftAction_openedRight`: `Tr((L_z ⊗ 1) r(T)) = ∑_b Tr B_b · Tr(L_{z_b} R_{T η})` for the
  right action `r(T) = cᴴ (1 ⊗ R_{T η}) c` of the opening;
* `trace_leftAction_openedRight_eq`: when every block has the trace `a` and the `z_b` sum to the
  unit, `Tr((L_z ⊗ 1) r(T)) = a Tr T` for every `T` of the reference;
* `OpenedCarrierData.trace_left_right`: at a component `p = V Vᴴ` passing the carrier, the opened
  carrier `W` satisfies `Tr_W(l(x) r(k)) = a τ(k)` for the corner image `x` of `L_z`: the
  hypothesis `htr` of `BimCat.cutEnd_laws` (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y] {c : Matrix (Y × X) (X × Y) ℂ}
  {ι : Type} [Fintype ι]

section Matrix

variable (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
  {z : Matrix X Unit ℂ} {B : ι → Matrix Y Y ℂ} {zb : ι → Matrix X Unit ℂ}
  (hz : ∀ e : Matrix Y Unit ℂ, c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)

include hz in
/-- The passage of `z` in coordinates. -/
theorem pass_point_apply (y' : Y) (t : X) (y₁ : Y) :
    ∑ x, c (y', t) (x, y₁) * z x () = ∑ b, B b y' y₁ * zb b t () := by
  have h := congrFun (congrFun (hz (Matrix.of fun y (_ : Unit) => if y = y₁ then (1 : ℂ) else 0))
    (y', t)) ((), ())
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]

include passMul hz in
/-- **The passage carries left multiplication by `z`**: `c (L_z ⊗ 1) = (∑_b B_b ⊗ L_{z_b}) c`. -/
theorem pass_leftAction :
    c * (frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (∑ b, B b ⊗ₖ frobeniusLeftAction m (zb b)) * c := by
  have hp := pass_point_apply hz
  ext ⟨y', v⟩ ⟨x', y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    frobeniusLeftAction_apply, Matrix.sum_apply]
  calc ∑ t, c (y', v) (t, y) * ∑ a, m t (a, x') * z a ()
      = ∑ a, z a () * ∑ t, c (y', v) (t, y) * m t (a, x') := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, z a () * ∑ y₁, ∑ s, ∑ t, c (y₁, s) (x', y) * c (y', t) (a, y₁) * m v (t, s) := by
        simp_rw [passMul]
    _ = ∑ y₁, ∑ s, ∑ t, c (y₁, s) (x', y) * m v (t, s) * ∑ a, c (y', t) (a, y₁) * z a () := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁, ∑ s, (∑ b, B b y' y₁ * ∑ t, m v (t, s) * zb b t ()) * c (y₁, s) (x', y) := by
        simp_rw [hp]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include passMul hz in
/-- **The trace of a passing point on the opening**:
`Tr((L_z ⊗ 1) cᴴ (1 ⊗ R) c) = ∑_b Tr B_b · Tr(L_{z_b} R)`. -/
theorem trace_leftAction_conj (cu' : c * cᴴ = 1) (R : Matrix X X ℂ) :
    ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * (cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ R) * c)).trace =
      ∑ b, (B b).trace * (frobeniusLeftAction m (zb b) * R).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc c, pass_leftAction passMul hz, Matrix.mul_assoc _ c cᴴ, cu', Matrix.mul_one,
    Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)

/-- Right Frobenius multiplication is the Frobenius right action. -/
theorem frobRight_eq_rightAction (b : Matrix X Unit ℂ) : frobRight m b = frobeniusRightAction m b := by
  ext i j
  rw [frobeniusRightAction_apply]
  rfl

include passMul hz laws in
/-- **The rank fraction of a passing point on the opening**: if every block has the trace `a` and
the `z_b` sum to the unit, then `Tr((L_z ⊗ 1) r(T)) = a Tr T` for `T` in the reference. -/
theorem trace_leftAction_openedRight_eq (cu' : c * cᴴ = 1) {a : ℂ} (hB : ∀ b, (B b).trace = a)
    (hsum : ∑ b, zb b = η) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ((frobeniusLeftAction m z ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T).trace = a * T.trace := by
  unfold openedRight
  rw [trace_leftAction_conj passMul hz cu']
  simp_rw [hB]
  rw [← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← frobeniusLeftAction_sum m Finset.univ, hsum,
    show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.one_mul, frobRight_eq_rightAction,
    trace_rightAction laws, ← IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one T) hT]

include passMul hz in
/-- **The rank fraction at a passing component**, in the coordinates `V` of the component:
`Tr(((Vᴴ L_z V) ⊗ 1)(Vᴴ ⊗ 1) r(T) (V ⊗ 1)) = a Tr(Vᴴ T V)`. -/
theorem trace_corner_openedRight {r : ℕ} {V : Matrix X (Fin r) ℂ} (hV : CornerData (regularAlg m laws) V)
    (hp : V * Vᴴ ∈ regularAlg m laws) (cu' : c * cᴴ = 1) (pass : PassesCarrier m η c (V * Vᴴ)) {a : ℂ} (hB : ∀ b, (B b).trace = a)
    (hsum : ∑ b, zb b = η) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    (((Vᴴ * frobeniusLeftAction m z * V) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T * (V ⊗ₖ (1 : Matrix Y Y ℂ)))).trace =
      a * (Vᴴ * T * V).trace := by
  have hZ : frobeniusLeftAction m z ∈ regularAlg m laws :=
    frobeniusLeftAction_intertwines m z laws.assoc
  have hpp : V * Vᴴ * (V * Vᴴ) = V * Vᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV.iso, Matrix.one_mul]
  have hVx : V * (Vᴴ * frobeniusLeftAction m z * V) * Vᴴ =
      frobeniusLeftAction m z * (V * Vᴴ) := by
    calc V * (Vᴴ * frobeniusLeftAction m z * V) * Vᴴ =
          V * Vᴴ * frobeniusLeftAction m z * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = frobeniusLeftAction m z * (V * Vᴴ) * (V * Vᴴ) := by rw [hV.central _ hZ]
      _ = frobeniusLeftAction m z * (V * Vᴴ) := by rw [Matrix.mul_assoc, hpp]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← mul_kron_one, ← mul_kron_one, hVx, mul_kron_one, ← pass, Matrix.mul_assoc,
    ← openedRight_mul laws cu' hT,
    trace_leftAction_openedRight_eq passMul hz laws cu' hB hsum ((regularAlg m laws).mul_mem hT hp),
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm]

end Matrix

section Corner

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable (D : OpenedCarrierData laws std hV hp)

/-- The left action on the opened letter is `x ⊗ₖ 1`. -/
theorem letter_left_val (x : cornerAlg hV) :
    D.letter.bim.left x = (x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) := by
  rw [letter_left, ← cornerHom_apply hV, Supported.pre_spec]

/-- **Lemma 15.17 on an opened carrier**: the corner image `x` of a point `z` of the reference
passing the carrier through blocks of trace `a`, with images summing to the unit, has
`Tr_W(l(x) r(k)) = a τ(k)` for every `k` of the corner. -/
theorem trace_left_right {z : Matrix X Unit ℂ} {B : ι → Matrix D.Y D.Y ℂ} {zb : ι → Matrix X Unit ℂ}
    (hz : ∀ e : Matrix D.Y Unit ℂ, D.c * (z ⊗ₖ e) = ∑ b, (B b * e) ⊗ₖ zb b)
    {a : ℂ} (hB : ∀ b, (B b).trace = a) (hsum : ∑ b, zb b = η)
    (x : cornerAlg hV) (hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction m z * V)
    (k : cornerAlg hV) :
    (D.letter.bim.left x * D.letter.bim.right (op k)).trace = a * (cornerRefFrobenius hV).τ k := by
  have hk : (k : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (Supported.pre k : Matrix X X ℂ) * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  rw [letter_left_val, letter_right, unop_op, cornerTau_eq_trace (laws := laws) (hp := hp), hk, hx,
    rightW, W_adj]
  exact trace_corner_openedRight D.passMul hz laws hV hp D.cu' D.pass hB hsum (Supported.pre k).2

end OpenedCarrierData

end Corner

end SymPlGH.Evaluation.Odd.Fine
