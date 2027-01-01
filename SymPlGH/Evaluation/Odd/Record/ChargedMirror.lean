module

public import SymPlGH.Evaluation.Odd.Record.Mirror
public import SymPlGH.Evaluation.Odd.Record.ChargedFrame

/-!
# The charged datum is closed under the planar reflection

Lemma 15.23 (a state with its mirror), Lemmas 13.27, 15.7 and 15.17.

The reflection of a coupon of the charged datum (letter order reversed, letters dualized, entries conjugated) is a
coupon of the datum (`mirrorKind`): the dual of `l(s, d)` is `l(s, −d)`, and the negative of one end of the window
of a charge is the other end of the window of the negative charge (`Degree.neg_canonOf`), so the unit state at one
end reflects to the unit state at the other end; the counit at `k` reflects to the counit at `−k`, and the
coproduct and the product at `(a, b)` to those at `(−b, −a)`, at the other end; the field effect and the conjugate
field effect of a label, the edge map and the conjugate edge map, the edge cap and the reflected edge cap, the leg
expansion and the reflected leg expansion, and their adjoints, are exchanged. So the charged datum carries a
mirror (`chargedMirror`) for every period, with no hypothesis on its fields, block, root or seeds.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)

namespace ChargedFrame

/-- **The reflection of a coupon kind.** -/
def mirrorKind : ChargedCoupon N Pr → ChargedCoupon N Pr
  | ⟨s, .inl f⟩ =>
    ⟨s, .inl (!f)⟩
  | ⟨s, .inr (.inl (k, f))⟩ =>
    ⟨s, .inr (.inl (-k, !f))⟩
  | ⟨s, .inr (.inr (.inl (a, b, f)))⟩ =>
    ⟨s, .inr (.inr (.inl (-b, -a, !f)))⟩
  | ⟨s, .inr (.inr (.inr (.inl (a, b, f))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inl (-b, -a, !f))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inl i))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inl ())))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))⟩
  | ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))))))⟩ =>
    ⟨s, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))⟩

/-- Mirroring a coupon kind twice gives it back. -/
theorem mirrorKind_mirrorKind (c : ChargedCoupon N Pr) : mirrorKind N Pr (mirrorKind N Pr c) = c := by
  rcases c with ⟨s, (f | ⟨k, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    simp [mirrorKind, Degree.neg_neg]

/-- The input word of the mirror is the reversed dual of the output word. -/
theorem inWord_mirrorKind (c : ChargedCoupon N Pr) :
    inWord N Pr Res (mirrorKind N Pr c) = (inWord N Pr Res c).reverse.map (Charged.ddual N) := by
  rcases c with ⟨s, (f | ⟨k, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    simp [mirrorKind, inWord, dual_letter, Degree.neg_canonOf, Degree.charge_neg, Degree.neg_neg, Degree.neg_one_eq,
      Degree.neg_negOne_eq, neg_add_rev, mul_neg]

/-- The output word of the mirror is the reversed dual of the input word. -/
theorem outWord_mirrorKind (c : ChargedCoupon N Pr) :
    outWord N Pr (mirrorKind N Pr c) = (outWord N Pr c).reverse.map (Charged.ddual N) := by
  rcases c with ⟨s, (f | ⟨k, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩ <;>
    simp [mirrorKind, outWord, dual_letter, Degree.neg_canonOf, Degree.charge_neg, Degree.neg_one_eq,
      Degree.neg_negOne_eq, neg_add_rev, neg_zero]

variable (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ)

/-- **The matrix of the reflected kind at the reversed tuples is the conjugate.** -/
theorem couponMat_mirrorKind (c d : ChargedCoupon N Pr) (hd : d = mirrorKind N Pr c)
    (hin : inWord N Pr Res d = (inWord N Pr Res c).reverse.map (Charged.ddual N))
    (hout : outWord N Pr d = (outWord N Pr c).reverse.map (Charged.ddual N))
    (y : WordIdx (fun _ : Fin (Charged.dLetters N) => q) (outWord N Pr c))
    (x : WordIdx (fun _ : Fin (Charged.dLetters N) => q) (inWord N Pr Res c)) :
    couponMat N Pr Res fields block invRoot seed d
        (cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters N) => q)) hout.symm)
          (revIdx (fun _ : Fin (Charged.dLetters N) => q) (Charged.ddual N) (fun _ => rfl) _ y))
        (cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters N) => q)) hin.symm)
          (revIdx (fun _ : Fin (Charged.dLetters N) => q) (Charged.ddual N) (fun _ => rfl) _ x)) =
      starRingEnd ℂ (couponMat N Pr Res fields block invRoot seed c y x) := by
  subst hd
  rcases c with ⟨s, (f | ⟨k, f⟩ | ⟨a, b, f⟩ | ⟨a, b, f⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩ | i | ⟨⟩ | ⟨⟩ | ⟨⟩ | ⟨⟩)⟩
  · -- unit state
    show (1 : ℂ) = starRingEnd ℂ 1
    simp
  · -- counit
    show (1 : ℂ) = starRingEnd ℂ 1
    simp
  · -- coproduct
    obtain ⟨y₁, y₂, ⟨⟩⟩ := y
    obtain ⟨x₁, ⟨⟩⟩ := x
    show (if y₂ = x₁ ∧ y₁ = x₁ then (1 : ℂ) else 0) = starRingEnd ℂ (if y₁ = x₁ ∧ y₂ = x₁ then 1 else 0)
    by_cases h₁ : y₁ = x₁ <;> by_cases h₂ : y₂ = x₁ <;> simp [h₁, h₂]
  · -- product
    obtain ⟨y₁, ⟨⟩⟩ := y
    obtain ⟨x₁, x₂, ⟨⟩⟩ := x
    show (if x₂ = y₁ ∧ x₁ = y₁ then (1 : ℂ) else 0) = starRingEnd ℂ (if x₁ = y₁ ∧ x₂ = y₁ then 1 else 0)
    by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₁ <;> simp [h₁, h₂]
  · -- field effect
    obtain ⟨x₁, ⟨⟩⟩ := x
    rfl
  · -- edge map
    obtain ⟨y₁, ⟨⟩⟩ := y
    obtain ⟨x₁, ⟨⟩⟩ := x
    show star invRoot * star (block s x₁ y₁) = starRingEnd ℂ (invRoot * block s x₁ y₁)
    rw [map_mul]
    rfl
  · -- edge cap
    obtain ⟨x₁, x₂, ⟨⟩⟩ := x
    rfl
  · -- leg expansion
    obtain ⟨y₁, y₂, ⟨⟩⟩ := y
    obtain ⟨x₁, ⟨⟩⟩ := x
    show star (seed s y₁) * (if y₂ = x₁ then 1 else 0) =
      starRingEnd ℂ (seed s y₁ * if y₂ = x₁ then 1 else 0)
    rw [map_mul]
    split_ifs <;> simp
  · -- its adjoint
    obtain ⟨y₁, ⟨⟩⟩ := y
    obtain ⟨x₁, x₂, ⟨⟩⟩ := x
    show seed s x₁ * (if x₂ = y₁ then 1 else 0) =
      starRingEnd ℂ (star (seed s x₁ * if x₂ = y₁ then 1 else 0))
    split_ifs <;> simp
  · -- conjugate field effect
    obtain ⟨x₁, ⟨⟩⟩ := x
    show fields s i x₁ = starRingEnd ℂ (star (fields s i x₁))
    simp
  · -- conjugate edge map
    obtain ⟨y₁, ⟨⟩⟩ := y
    obtain ⟨x₁, ⟨⟩⟩ := x
    show invRoot * block s x₁ y₁ = starRingEnd ℂ (star invRoot * star (block s x₁ y₁))
    simp
  · -- reflected edge cap
    obtain ⟨x₁, x₂, ⟨⟩⟩ := x
    show invRoot * block s x₂ x₁ = starRingEnd ℂ (star (invRoot * block s x₂ x₁))
    simp
  · -- reflected leg expansion
    obtain ⟨y₁, y₂, ⟨⟩⟩ := y
    obtain ⟨x₁, ⟨⟩⟩ := x
    show seed s y₂ * (if y₁ = x₁ then 1 else 0) =
      starRingEnd ℂ (star (seed s y₂) * if y₁ = x₁ then 1 else 0)
    split_ifs <;> simp
  · -- its adjoint
    obtain ⟨y₁, ⟨⟩⟩ := y
    obtain ⟨x₁, x₂, ⟨⟩⟩ := x
    show star (seed s x₂ * if x₁ = y₁ then 1 else 0) =
      starRingEnd ℂ (seed s x₂ * if x₁ = y₁ then 1 else 0)
    rfl

end ChargedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)

/-- The indicator of equality is symmetric and real. -/
theorem ite_eq_swap_star {m : ℕ} (y₁ y₂ : Fin m) :
    @ite ℂ (y₂ = y₁) (Classical.propDecidable _) 1 0 =
      starRingEnd ℂ (@ite ℂ (y₁ = y₂) (Classical.propDecidable _) 1 0) := by
  by_cases h : y₁ = y₂ <;> simp [h, eq_comm]

/-- The genuine cup is its own reflection. -/
theorem cupMat_mirror (a : Fin (Charged.dLetters N))
    (y : WordIdx (fun _ : Fin (Charged.dLetters N) => q) [a, Charged.ddual N a]) :
    (Matrix.of fun yy (_ : Unit) => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0 :
        Matrix (WordIdx (fun _ : Fin (Charged.dLetters N) => q) [a, Charged.ddual N a]) Unit ℂ)
        (cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters N) => q))
            (reverse_map_pair (Charged.ddual N) (Charged.ddual_ddual N) a))
          (revIdx (fun _ : Fin (Charged.dLetters N) => q) (Charged.ddual N) (fun _ => rfl) _ y)) () =
      starRingEnd ℂ ((Matrix.of fun yy (_ : Unit) => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0 :
        Matrix (WordIdx (fun _ : Fin (Charged.dLetters N) => q) [a, Charged.ddual N a]) Unit ℂ) y ()) := by
  obtain ⟨y₁, y₂, ⟨⟩⟩ := y
  exact ite_eq_swap_star y₁ y₂

/-- The genuine cap is its own reflection. -/
theorem capMat_mirror (a : Fin (Charged.dLetters N))
    (x : WordIdx (fun _ : Fin (Charged.dLetters N) => q) [Charged.ddual N a, a]) :
    (Matrix.of fun (_ : Unit) yy => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0 :
        Matrix Unit (WordIdx (fun _ : Fin (Charged.dLetters N) => q) [Charged.ddual N a, a]) ℂ) ()
        (cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters N) => q))
            (reverse_map_pair' (Charged.ddual N) (Charged.ddual_ddual N) a))
          (revIdx (fun _ : Fin (Charged.dLetters N) => q) (Charged.ddual N) (fun _ => rfl) _ x)) =
      starRingEnd ℂ ((Matrix.of fun (_ : Unit) yy => @ite ℂ (yy.1 = yy.2.1) (Classical.propDecidable _) 1 0 :
        Matrix Unit (WordIdx (fun _ : Fin (Charged.dLetters N) => q) [Charged.ddual N a, a]) ℂ) () x) := by
  obtain ⟨x₁, x₂, ⟨⟩⟩ := x
  exact ite_eq_swap_star x₁ x₂

/-- The reflection of a numbered coupon. -/
def chargedMirrorIndex (k' : Fin (chargedCoupons N Pr)) : Fin (chargedCoupons N Pr) :=
  chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm k'))

/-- **The charged datum is closed under the planar reflection** (for Lemma 15.17). -/
def chargedMirror :
    (chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).Mirror where
  mirror := chargedMirrorIndex N Pr
  dual_dim _ := rfl
  dual_dual := Charged.ddual_ddual N
  mirror_mirror k' := by
    show chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm
      (chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm k'))))) = k'
    rw [Equiv.symm_apply_apply, mirrorKind_mirrorKind]
    exact Equiv.apply_symm_apply _ _
  mirror_in k' := by
    show inWord N Pr Res ((chargedCouponEquiv N Pr).symm
      (chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm k')))) = _
    rw [Equiv.symm_apply_apply, inWord_mirrorKind]
    rfl
  mirror_out k' := by
    show outWord N Pr ((chargedCouponEquiv N Pr).symm
      (chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm k')))) = _
    rw [Equiv.symm_apply_apply, outWord_mirrorKind]
    rfl
  coupon_mirror k' y x :=
    couponMat_mirrorKind N Pr Res fields block invRoot seed ((chargedCouponEquiv N Pr).symm k')
      ((chargedCouponEquiv N Pr).symm (chargedCouponEquiv N Pr (mirrorKind N Pr ((chargedCouponEquiv N Pr).symm k'))))
      (Equiv.symm_apply_apply _ _)
      (by rw [Equiv.symm_apply_apply]; exact inWord_mirrorKind N Pr Res _)
      (by rw [Equiv.symm_apply_apply]; exact outWord_mirrorKind N Pr _) y x
  cup_mirror a y := cupMat_mirror N a y
  cap_mirror a x := capMat_mirror N a x

end SymPlGH.Evaluation.Odd.Record
