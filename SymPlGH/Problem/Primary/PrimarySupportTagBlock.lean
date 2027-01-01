module

public import SymPlGH.Problem.Primary.PrimarySupportTagMoment
public import SymPlGH.Problem.Primary.PrimaryBundlePublicReduction
public import SymPlGH.Problem.GridCoreInvertibility
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeMomentQuery

/-!
# A physical primary block with support tags

Both shore colour sets carry uniformly sized fibres. The tags
keep the powered phases and the same primary quotient. A degree
determines whether a tag inserts its fixed parent support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped Classical BigOperators

/-- A fixed support and a phase fibre in the original field. -/
structure PrimarySupportTag (K : Type) [Field K] (q : ℕ) where
  order : ℕ
  positive : 0 < order
  root : K
  primitive : IsPrimitiveRoot root order
  supported : Fin q → Prop

namespace PrimarySupportTag

variable {K : Type} [Field K] {q m n u : ℕ}

/-- An unaltered shore can be given a singleton fibre. -/
def trivial : PrimarySupportTag K q := ⟨1,Nat.one_pos,1,IsPrimitiveRoot.one,fun _ => True⟩

end PrimarySupportTag

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (C : Fin n → Fin n → F.K) (row column : Fin q ≃ Fin m × Fin n)
  (copies coupon : ℕ) (L R : PrimarySupportTag F.K q)

local notation "doubled" => D.period * (L.order * R.order)

theorem primarySupportTagPhase_fullPeriod {u : ℕ}
    (T : PrimarySupportTag F.K q) (classes : Fin u → Fin q)
    (phase : Fin u → F.K) (periodic : ∀ x, phase x ^ D.period = 1)
    (period : ℕ) (old : D.period ∣ period) (tag : T.order ∣ period)
    (x : Fin u) (b : Fin T.order) :
    (phase x ^ copies * supportTagPhase T.supported T.root (classes x) b) ^ period = 1 := by
  have base : (phase x ^ copies) ^ period = 1 := by
    obtain ⟨k,hk⟩ := old
    calc
      _ = (phase x ^ D.period) ^ (copies * k) := by
        rw [hk,← pow_mul,← pow_mul]
        congr 1
        ac_rfl
      _ = 1 := by rw [periodic,one_pow]
  have fibre : supportTagPhase T.supported T.root (classes x) b ^ period = 1 := by
    obtain ⟨k,hk⟩ := tag
    rw [hk,pow_mul,supportTagPhase_pow_period T.supported T.root T.primitive,one_pow]
  rw [mul_pow,base,fibre,mul_one]

/-- Add the support-tag fibres to the two projected physical colour
sets. The retained interaction is the same primary Hadamard factor. -/
def primarySupportTagData : TwinPhaseCompletionData F (l * L.order) (r * R.order) n n where
  leftClass y := (row (D.leftClass (finProdFinEquiv.symm y).1)).2
  rightClass y := (column (D.rightClass (finProdFinEquiv.symm y).1)).2
  core := C
  leftPhase y := D.leftPhase (finProdFinEquiv.symm y).1 ^ copies *
    supportTagPhase L.supported L.root (D.leftClass (finProdFinEquiv.symm y).1) (finProdFinEquiv.symm y).2
  rightPhase y := D.rightPhase (finProdFinEquiv.symm y).1 ^ copies *
    supportTagPhase R.supported R.root (D.rightClass (finProdFinEquiv.symm y).1) (finProdFinEquiv.symm y).2
  period := doubled
  period_pos := Nat.mul_pos D.period_pos (Nat.mul_pos L.positive R.positive)
  leftPhase_pow _y := D.primarySupportTagPhase_fullPeriod copies L _ _ D.leftPhase_pow doubled
    (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _ _
  rightPhase_pow _y := D.primarySupportTagPhase_fullPeriod copies R _ _ D.rightPhase_pow doubled
    (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _ _
  couponExponent := coupon

local notation "S" => D.primarySupportTagData C row column copies coupon L R

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
