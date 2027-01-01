module

public import SymPlGH.Problem.Paid.PaidNumberedDiamondSamples
public import SymPlGH.Problem.Native.NativeQuotientReturnCompletion
public import SymPlGH.Problem.Native.NativeDoubleDiamondIterate

/-!
# Exact class values of the paid numbered annuli

Both annuli preserve the original physical twin phases at the
retained chord. Each half-step cancels those phases through its
common degree, with one fixed fibre factor for each of the two
summed physical centres.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.EdgeSubstitution PlanarHom.PrescribedDomains
open SymPlGH.TypedPendant Matrix
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "FinColours" => Fin (l+r)

set_option backward.isDefEq.respectTransparency false in
/-- The physical sampled chord is the real normalized quotient
iterate times one fixed and nonzero field scalar per doubled
annulus. Its coefficient is read on the same class of each original
physical terminal, in either initial orientation. -/
theorem paidDiamondSample_classValue (Q : D.PaidQuotientPump tag)
    (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) :
    let common := D.period * period
    let sideScale (s : Fin 2) := (((scalar : F.K)^common)^2) * (width s : F.K)^2
    let H := F.complexEmbedding.mapMatrix (Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K))
    ∃ scale : F.Kˣ, (scale : F.K) = sideScale tag.rev * sideScale tag ∧
      ∀ n (i j : Dom tag), F.complexEmbedding (templateInteraction (paidDiamondSample common tag n)
        ![D.nativeTable,Q.ambientTable] (extendedUnaries (Fin.elim0 : Fin 0 → FinColours → F.K) Dom)
        i.val j.val) = (F.complexEmbedding (scale : F.K))^n *
          (realDoubleDiamondIterate H Q.real_table n (D.quotientClass i.val) (D.quotientClass j.val) : ℂ) := by
  let common := D.period * period
  have common_pos : 0 < common := Nat.mul_pos D.period_pos period_pos
  let sideScale (s : Fin 2) := (((scalar : F.K)^common)^2) * (width s : F.K)^2
  let T (s : Fin 2) : Matrix (Fin q) (Fin q) F.K := Matrix.of fun i j => D.orientedCore s i j / (scalar : F.K)
  let H (s : Fin 2) := F.complexEmbedding.mapMatrix (T s)
  have transpose (s : Fin 2) : H s.rev = (H s)ᵀ := by
    fin_cases s <;> rfl
  have unitary (s : Fin 2) : (H s).IsHadamard := by
    fin_cases s
    · exact hadamard
    · exact hadamard.transpose
  have rev (s : Fin 2) : Fin.rev s = 1-s := by fin_cases s <;> decide
  have phase (a : FinColours) : D.phaseAt a ^ common = 1 := by
    rw [show common = D.period * period from rfl,pow_mul,D.phaseAt_pow,one_pow]
  have crossTorsion (s : Fin 2) (i j : Fin q) : H s i j ^ common = 1 := by
    have original : T s i j ^ period = 1 := by
      fin_cases s
      · exact torsion i j
      · exact torsion j i
    change (F.complexEmbedding (T s i j)) ^ common = 1
    rw [show common = period * D.period from Nat.mul_comm _ _,← map_pow,pow_mul,original,one_pow,map_one]
  have crossRead (s : Fin 2) (i : Dom s) (j : Dom s.rev) : D.nativeTable i.val j.val =
      (scalar : F.K) * (D.phaseAt i.val * T s (D.quotientClass i.val) (D.quotientClass j.val) *
        D.phaseAt j.val) := by
    let selected : Dom (1-s) := ⟨j.val,by rw [← rev s]; exact j.property⟩
    have read := D.nativeTable_eq_class_mul_phases s i selected
    change D.nativeTable i.val j.val = D.phaseAt i.val *
      D.orientedCore s (D.quotientClass i.val) (D.quotientClass j.val) * D.phaseAt j.val at read
    rw [read]
    change _ = (scalar : F.K) * (D.phaseAt i.val *
      (D.orientedCore s (D.quotientClass i.val) (D.quotientClass j.val) / (scalar : F.K)) * D.phaseAt j.val)
    field_simp [scalar.ne_zero]
  let M : Fin 2 → Matrix FinColours FinColours F.K := ![D.nativeTable,Q.ambientTable]
  let U := extendedUnaries (Fin.elim0 : Fin 0 → FinColours → F.K) Dom
  let W (n : ℕ) := templateInteraction (paidDiamondSample common tag n) M U
  let C : ℕ → Matrix (Fin q) (Fin q) F.K := fun n =>
    ((fun X => oppositeDiamondFieldKernel common (T tag.rev)ᵀ
      (oppositeDiamondFieldKernel common (T tag)ᵀ X))^[n]) Q.table
  let scale := sideScale tag.rev * sideScale tag
  let _ : CharZero F.K := Algebra.charZero_of_charZero ℚ F.K
  have sideScaleLive (s : Fin 2) : sideScale s ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ scalar.ne_zero))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (positiveWidth s).ne'))
  let unit := Units.mk0 scale (mul_ne_zero (sideScaleLive _) (sideScaleLive _))
  have fieldHalf (s : Fin 2) (X : Matrix FinColours FinColours F.K) (A : Matrix (Fin q) (Fin q) F.K)
      (c : F.K) (placed : ∀ i j : Dom s, X i.val j.val = c * A (D.quotientClass i.val) (D.quotientClass j.val))
      (i j : Dom s.rev) :
      paidDiamondTable D.nativeTable X (Dom s) common i.val j.val =
        (sideScale s * c) * oppositeDiamondFieldKernel common (T s)ᵀ A
          (D.quotientClass i.val) (D.quotientClass j.val) := by
    rw [paidDiamondTable_eq_uniformClassDiamond D.nativeTable X (Dom s) (Dom s.rev)
      (fun a => D.quotientClass a.val) (fun b => D.quotientClass b.val)
      (fun a => D.phaseAt a.val) (fun b => D.phaseAt b.val) (width s) (fibres s) (T s) A
      common common_pos (scalar : F.K) c (fun a => phase a.val) (fun b => phase b.val)
      (crossRead s) placed i j]
    unfold sideScale
    ring
  have next (n : ℕ) : C (n+1) = oppositeDiamondFieldKernel common (T tag.rev)ᵀ
      (oppositeDiamondFieldKernel common (T tag)ᵀ (C n)) := by
    exact Function.iterate_succ_apply' _ _ _
  have physical (n : ℕ) (i j : Dom tag) :
      W n i.val j.val = scale^n * C n (D.quotientClass i.val) (D.quotientClass j.val) := by
    induction n generalizing i j with
    | zero =>
      change templateInteraction (paidDiamondSample common tag 0) M U i.val j.val = scale^0 * Q.table _ _
      rw [paidDiamondSample_zero_value,pow_zero,one_mul]
      exact Q.pullback i j
    | succ n ih =>
      let X := paidDiamondTable D.nativeTable (W n) (Dom tag) common
      have inner := fieldHalf tag (W n) (C n) (scale^n) ih
      let i' : Dom tag.rev.rev := ⟨i.val,by rw [Fin.rev_rev]; exact i.property⟩
      let j' : Dom tag.rev.rev := ⟨j.val,by rw [Fin.rev_rev]; exact j.property⟩
      have outer := fieldHalf tag.rev X (oppositeDiamondFieldKernel common (T tag)ᵀ (C n))
        (sideScale tag * scale^n) inner i' j'
      change paidDiamondTable D.nativeTable X (Dom tag.rev) common i.val j.val = _ at outer
      change templateInteraction (paidDiamondSample common tag (n+1)) M U i.val j.val = _
      rw [paidDiamondSample_succ_value, next, pow_succ']
      change paidDiamondTable D.nativeTable X (Dom tag.rev) common i.val j.val = _
      rw [outer]
      unfold scale
      ring
  have real (n : ℕ) (i j : Fin q) : F.complexEmbedding (C n i j) =
      (realDoubleDiamondIterate (H tag) Q.real_table n i j : ℂ) := by
    induction n generalizing i j with
    | zero => exact Q.read i j
    | succ n ih =>
      let S := realDoubleDiamondIterate (H tag) Q.real_table n
      obtain ⟨pos,nn⟩ := realDoubleDiamondIterate_positive (H tag) Q.real_table Q.psd Q.nonnegative n
      have inside := oppositeDiamondFieldKernel_embed_realOppositeDiamond F.complexEmbedding common common_pos
        (T tag)ᵀ (C n) (H tag) (unitary tag) S pos (fun _ _ => rfl) ih (crossTorsion tag)
      have outside := oppositeDiamondFieldKernel_embed_realOppositeDiamond F.complexEmbedding common common_pos
        (T tag.rev)ᵀ (oppositeDiamondFieldKernel common (T tag)ᵀ (C n)) (H tag.rev) (unitary tag.rev)
        (realOppositeDiamond (H tag) S) (realOppositeDiamond_posSemidef _ _ pos nn)
        (fun _ _ => rfl) inside (crossTorsion tag.rev) i j
      rw [next,outside,transpose]
      rfl
  refine ⟨unit,rfl,?_⟩
  intro n i j
  change F.complexEmbedding (W n i.val j.val) = (F.complexEmbedding scale)^n *
    (realDoubleDiamondIterate (H tag) Q.real_table n (D.quotientClass i.val) (D.quotientClass j.val) : ℂ)
  rw [physical n i j,map_mul,map_pow,real]

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
