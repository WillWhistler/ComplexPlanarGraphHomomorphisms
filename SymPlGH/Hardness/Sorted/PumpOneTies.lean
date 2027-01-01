module

public import SymPlGH.Hardness.Sorted.PumpOnePaid
public import SymPlGH.Hardness.Sorted.PumpOneClassTie
public import SymPlGH.Hardness.Sorted.PumpTies
public import SymPlGH.Problem.Paid.PaidQuotientDiamond

@[expose] public section

attribute [local simp] Function.swap

/-!
# One paid language for the Theorem 28.6 palette

See Section 28. The paid fixed pump `S` of the actual pump
(`exists_paidFixedCube_of_actualPump`) is extended, keeping every label,
by the block tie and the label tie `P₀ = I_k ⊗ I ⊗ J_a` on the pump's
shore (`exists_paidPumpTies`), and then by the column tie of
Section 28 on the other shore: the opposite diamond of the native table with
`P₀` as its chord (`oppositeDiamondPayment`). Through the
phases the diamond reads, on the column classes, the four-cycle of Section 28,
`∑_{r,r'} P₀(r,r') w_cd(r) conj w_cd(r') = a q [c ∼ d]` (`colTie`), times
a nonzero constant; with `RatioCube.cls_eq_iff_equivalent` this is the class
tie of the ratio cube (`colTie_read`). The resulting language
(`exists_pumpLanguage_of_actualPump`) contains the pump `R` (the bit edge
of Theorem 28.6), the native table at `original`, the block tie, the label tie
and the column class tie.
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData Channel SymPlGH.Assembly SymPlGH.FiniteType
open scoped BigOperators Classical ComplexConjugate

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}

local notation "Dom" => crossDomains l r

/-- **The column tie reads the class tie** (for Theorem 28.1). -/
theorem colTie_read {k e a : ℕ} (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ)
    (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hK : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (R : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (tors : ∀ i j, D.core i j ^ D.period = 1)
    (width : ℕ) (fibres : ∀ c, Nat.card {i : Dom 0 // D.quotientClass i.val = c} = width)
    (L : Matrix (Fin (l + r)) (Fin (l + r)) F.K)
    (hL : ∀ x y : Dom 0, L x.val y.val =
      if (lab (D.quotientClass x.val)).1 = (lab (D.quotientClass y.val)).1 then 1 else 0)
    (x y : Dom 1) :
    F.complexEmbedding (paidDiamondTable D.nativeTable L (Dom 0) D.period x.val y.val) =
      ((width : ℂ) ^ 2 * a * q) *
        (if R.cls (D.quotientClass x.val) = R.cls (D.quotientClass y.val) then 1 else 0) := by
  have hper := D.period_pos
  let B : Matrix (Fin q) (Fin q) F.K := fun c d => if (lab c).1 = (lab d).1 then 1 else 0
  have read := paidDiamondTable_eq_uniformClassDiamond D.nativeTable L (Dom 0) (Dom 1)
    (fun i => D.quotientClass i.val) (fun j => D.quotientClass j.val)
    (fun i => D.phaseAt i.val) (fun j => D.phaseAt j.val) width fibres
    (D.orientedCore 0) B D.period hper 1 1 (fun i => D.phaseAt_pow i.val) (fun j => D.phaseAt_pow j.val)
    (fun i j => by rw [one_mul]; exact D.nativeTable_eq_class_mul_phases 0 i j)
    (fun i j => by rw [one_mul, hL]) x y
  rw [read]
  simp only [one_pow, one_mul, map_mul, map_pow, map_natCast]
  let K : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => F.complexEmbedding (D.core i j)
  have hconj : ∀ i j, F.complexEmbedding (D.core i j) ^ (D.period - 1) = conj (K i j) := by
    intro i j
    have h1 : (F.complexEmbedding (D.core i j)) ^ D.period = 1 := by rw [← map_pow, tors, map_one]
    exact (star_eq_pow_pred_of_torsion hper h1).symm
  have hker : F.complexEmbedding (oppositeDiamondFieldKernel D.period (Matrix.transpose (D.orientedCore 0)) B
      (D.quotientClass x.val) (D.quotientClass y.val)) =
      ∑ r', ∑ r'', (if (lab r').1 = (lab r'').1 then (1 : ℂ) else 0) *
        w K (D.quotientClass x.val) (D.quotientClass y.val) r' *
          conj (w K (D.quotientClass x.val) (D.quotientClass y.val) r'') := by
    simp only [oppositeDiamondFieldKernel, map_sum, map_mul, map_pow, Matrix.transpose_apply,
      TwinPhaseCompletionData.orientedCore, ↓reduceIte, B, apply_ite F.complexEmbedding, map_one,
      map_zero, hconj, w, K, Matrix.of_apply, map_mul, Complex.conj_conj]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r'' _ => ?_
    ring
  rw [hker, colTie hK hρ hfix, ← R.cls_eq_iff_equivalent hK hρ hfix]
  simp only [Fintype.card_fin]
  split_ifs <;> ring

end SymPlGH.Hardness.Sorted.PumpOne

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData Channel
open scoped BigOperators Classical

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}

/-- **One paid language with the pump, the ties and the column tie**
(for Theorem 28.1): the pump's language extended by the block tie and the label
tie on the pump's shore and by the column class tie on the other shore,
every earlier label retained. -/
theorem exists_pumpLanguage (S : D.PaidQuotientPump 0) {k e a : ℕ}
    (lab : Fin q ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (i₀ : Fin q)
    (positive : 0 < S.real_table i₀ i₀)
    (cube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (hK : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (R : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    (tors : ∀ i j, D.core i j ^ D.period = 1)
    (width : ℕ) (fibres : ∀ c, Nat.card {i : crossDomains l r 0 // D.quotientClass i.val = c} = width) :
    ∃ (A : Matrix (Fin (l + r)) (Fin (l + r)) F.K) (Q : D.PaidNativeSchurBinary 1 1 A)
      (pump blockTie labelTie colTie : Fin Q.count),
      (∀ i, ∃ j, Q.tables j = S.payment.tables i ∧ Q.policy j = S.payment.policy i) ∧
      Q.tables pump = S.ambientTable ∧ Q.policy pump 0 0 ∧
      Q.policy blockTie 0 0 ∧ Q.policy labelTie 0 0 ∧
      (∀ x y : crossDomains l r 0, Q.tables blockTie x.val y.val =
        if (lab (D.quotientClass x.val)).1.1 = (lab (D.quotientClass y.val)).1.1 then 1 else 0) ∧
      (∀ x y : crossDomains l r 0, Q.tables labelTie x.val y.val =
        if (lab (D.quotientClass x.val)).1 = (lab (D.quotientClass y.val)).1 then 1 else 0) ∧
      Q.policy colTie 1 1 ∧
      ∀ x y : crossDomains l r 1, F.complexEmbedding (Q.tables colTie x.val y.val) =
        ((width : ℂ) ^ 2 * a * q) *
          (if R.cls (D.quotientClass x.val) = R.cls (D.quotientClass y.val) then 1 else 0) := by
  obtain ⟨A₀, Q₀, pump, blockTie, labelTie, retain, hpump, ppump, pblock, plabel, rblock, rlabel⟩ :=
    Pump.exists_paidPumpTies S lab ρ hρ i₀ positive cube
  let Q₁ := PaidNativeSchurBinary.oppositeDiamondPayment (Pump.reselect Q₀ labelTie plabel) (by decide : (0 : Fin 2) ≠ 1)
    D.period
  refine ⟨_, Q₁, Fin.castAdd 1 pump, Fin.castAdd 1 blockTie, Fin.castAdd 1 labelTie,
    Fin.last _, fun i => ?_, ?_, ?_, ?_, ?_, fun x y => ?_, fun x y => ?_, ?_, fun x y => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := retain i
    exact ⟨Fin.castAdd 1 j, by simp [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect, hj1],
      by simp [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect, hj2]⟩
  · simp [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect, hpump]
  · simpa [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect] using ppump
  · simpa [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect] using pblock
  · simpa [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect] using plabel
  · simpa [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect] using rblock x y
  · simpa [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment, Pump.reselect] using rlabel x y
  · simp [Q₁, PaidNativeSchurBinary.oppositeDiamondPayment]
  · have hsel := Q₁.selectedTable
    have : Q₁.tables (Fin.last _) = paidDiamondTable D.nativeTable (Q₀.tables labelTie)
        (crossDomains l r 0) D.period := hsel
    rw [this]
    exact colTie_read lab ρ hρ hK hfix R tors width fibres _ rlabel x y

end SymPlGH.Hardness.Sorted.PumpOne
