module

public import SymPlGH.Problem.Paid.PaidDiamondSampleClassRead
public import SymPlGH.Problem.DoubleDiamondTableModes
public import SymPlGH.Problem.DoubleDiamondRangeLimit
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Core.TopSpectralProductCompatibility

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exact spectral modes of the paid numbered samples

The frequency includes the actual annulus scalar. At the stationary
mode, the original-field class mean is recovered on the same
physical quotient coordinates. The extension is fixed before the
sample graph and query depth are supplied.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement PlanarHom.EdgeSubstitution PlanarHom.PrescribedDomains
open PlanarHom.ProductCompatibility SymPlGH.TypedPendant SymPlGH SymPlGH.Bridge
open Filter
open scoped Classical Matrix BigOperators Topology

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r

set_option backward.isDefEq.respectTransparency false in
/-- A single finite exact coefficient field contains the modes used
at every positive numbered sampling depth and the stationary read
lies in the original field. The sample labels are exactly the
original interaction and the already paid chord. -/
theorem exists_paidDiamondSampleModes_withLimit (Q : D.PaidQuotientPump tag) (positive : 0 < q)
    (width : Fin 2 → ℕ) (positiveWidth : ∀ s, 0 < width s)
    (fibres : ∀ s a, Nat.card {i : Dom s // D.quotientClass i.val = a} = width s)
    (scalar : F.Kˣ) (period : ℕ) (period_pos : 0 < period)
    (hadamard : (Matrix.of fun i j => F.complexEmbedding (D.core i j / (scalar : F.K))).IsHadamard)
    (torsion : ∀ i j, (D.core i j / (scalar : F.K)) ^ period = 1) :
    ∃ (E : ExactFieldPresentation) (toField : F.K →+* E.K) (classes : Setoid (Fin q × Fin q))
        (k : ℕ) (freq keep : Fin k → E.K) (table : Fin k → Matrix (Fin q) (Fin q) E.K),
      (∀ z, E.intoQbar (toField z) = F.intoQbar z) ∧
      (∀ m, freq m = 0 → keep m = 0) ∧ Compatible freq keep ∧
      Tendsto (fun n : ℕ => ((doubleDiamondStep
        (F.complexEmbedding.mapMatrix (Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K))))^[n]) Q.real_table)
        atTop (𝓝 (entryClassMean classes Q.real_table)) ∧
      (∀ n (i j : Dom tag), (∑ m, freq m^n * table m (D.quotientClass i.val) (D.quotientClass j.val)) =
        toField (templateInteraction (paidDiamondSample (D.period*period) tag n) ![D.nativeTable,Q.ambientTable]
          (extendedUnaries (Fin.elim0 : Fin 0 → Fin (l+r) → F.K) Dom) i.val j.val)) ∧
      (∀ i j, (∑ m, keep m * table m i j) = toField (entryClassMean classes Q.table i j)) := by
  let A : Matrix (Fin q) (Fin q) F.K := Matrix.of fun i j => D.orientedCore tag i j / (scalar : F.K)
  let H := F.complexEmbedding.mapMatrix A
  have hHad : H.IsHadamard := by
    fin_cases tag
    · exact hadamard
    · exact hadamard.transpose
  have cross : (A.map F.intoQbar).map qbarComplexEmbedding = H := by
    ext i j
    rfl
  obtain ⟨scale,_,physical⟩ := Q.paidDiamondSample_classValue width positiveWidth fibres scalar period period_pos
    hadamard torsion
  obtain ⟨classes,k,mode,rho,coef,modeRead,nn,upper,converges,samples,mean⟩ :=
    exists_doubleDiamondTableModesAndLimit (A.map F.intoQbar) (Q.table.map F.intoQbar)
      (cross.symm ▸ hHad) positive Q.real_table Q.psd Q.nonnegative Q.read
  let constants : Finset Qbar := Finset.univ.image mode ∪
    Finset.univ.image (fun p : Fin k × Fin q × Fin q => coef p.1 p.2.1 p.2.2)
  let E := F.extendFiniteQbarConstants constants
  let toField : F.K →+* E.K := (F.intoExtendedQbarField constants).toRingHom
  let liftMode (m : Fin k) : E.K :=
    ⟨mode m,F.constant_mem_extendedQbarField constants _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ m)))⟩
  let table (m : Fin k) (i j : Fin q) : E.K :=
    ⟨coef m i j,F.constant_mem_extendedQbarField constants _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun p : Fin k × Fin q × Fin q => coef p.1 p.2.1 p.2.2)
        (Finset.mem_univ (m,i,j))))⟩
  have liftBase (z : F.K) : E.intoQbar (toField z) = F.intoQbar z := rfl
  have liftModeRead (m : Fin k) : E.intoQbar (liftMode m) = mode m := rfl
  have liftTable (m : Fin k) (i j : Fin q) : E.intoQbar (table m i j) = coef m i j := rfl
  have select (m : Fin k) : liftMode m = 1 ↔ mode m = 1 := by
    rw [← E.intoQbar.injective.eq_iff,map_one,liftModeRead]
  let _ : CharZero E.K := Algebra.charZero_of_charZero ℚ E.K
  let common : E.K := toField (scale : F.K) * (q : E.K)^3
  have live : common ≠ 0 :=
    mul_ne_zero (map_ne_zero toField |>.mpr scale.ne_zero)
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))
  let freq (m : Fin k) := common * liftMode m
  let keep (m : Fin k) : E.K := if liftMode m = 1 then 1 else 0
  have compatibility := scaledModes_keepOne_compatible E.complexEmbedding liftMode rho modeRead nn upper common live
  rw [cross] at converges
  refine ⟨E,toField,classes,k,freq,keep,table,liftBase,compatibility.1,compatibility.2,
    tendsto_doubleDiamondStep_of_normalized H positive Q.real_table _ Q.psd Q.nonnegative converges,?_,?_⟩
  · intro n i j
    let a := D.quotientClass i.val
    let b := D.quotientClass j.val
    have aligned : (∑ m, freq m^n * table m a b) =
        toField (scale : F.K)^n * ∑ m, (((q : E.K)^3) * liftMode m)^n * table m a b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => by simp only [freq,common,mul_assoc,mul_pow])
    change (∑ m, freq m^n * table m a b) = _
    rw [aligned]
    apply E.intoQbar.injective
    simp only [map_mul,map_pow,map_sum,map_natCast,liftBase,liftModeRead,liftTable]
    apply qbarComplexEmbedding.injective
    simp only [map_mul,map_pow]
    have modes := samples n a b
    rw [cross] at modes
    change (F.complexEmbedding (scale : F.K))^n *
      qbarComplexEmbedding (∑ m, (((q : Qbar)^3) * mode m)^n * coef m a b) = F.complexEmbedding _
    rw [modes,physical n i j]
  · intro i j
    apply E.intoQbar.injective
    simp only [keep,map_sum,map_mul,apply_ite,map_one,map_zero,select,liftTable,liftBase]
    exact (mean i j).trans (entryClassMean_map F.intoQbar classes Q.table i j).symm

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
