module

public import SymPlGH.Problem.Odd.OddBlockJointSquare
public import SymPlGH.Problem.ClassDiamondFactorsFromRawType
public import SymPlGH.Problem.Local.LocalOddPrimaryCharacter
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# No normalized even odd-field block at finite native raw type

The powered odd character, the actual class diamond and the
two-primary powered table give the joint row coordinates. The
physical degree may contain more primes or larger powers than
the entry period of the normalized block.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

set_option Elab.async false in
/-- The whole finite raw frame on the normalized even block
forbids the odd-prime square covariance of the selected field. -/
theorem false_of_finiteRawType_oddFieldBlock
    (F : ExactFieldPresentation) {q t p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin q) (Fin q) F.K) (qPositive : 0 < q) (even : Even q) (odd : Odd p)
    (degree : ℕ) (degreePositive : 0 < degree)
    (roots : ∀ i j, A i j ^ (2 ^ t * p : ℕ) = 1)
    (diag : ∀ i, A i i = 1)
    (hadamard : (A.map F.complexEmbedding).IsHadamard)
    (actions : OddFieldBlockActions (A.map F.complexEmbedding) (2 ^ t) p)
    (frame : ∀ word : Fin 2 → Bool, (projectiveRay F.K '' anchoredLocalBlockTensors A degree word).Finite) : False := by
  let d := 2 ^ t
  let M := A.map F.complexEmbedding
  have prime : p.Prime := Fact.out
  have co : d.Coprime p := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left t
  obtain ⟨k,f,free,degreeRead⟩ := Nat.exists_eq_pow_mul_and_not_dvd degreePositive.ne' p prime.ne_one
  have fPositive : 0 < f := Nat.pos_of_ne_zero (fun zero => free (zero ▸ dvd_zero p))
  let complement := d*f
  have cp : complement.Coprime p := co.mul_left (prime.coprime_iff_not_dvd.mpr free).symm
  let exponent := Nat.chineseRemainder cp 0 d
  have exponentDiv : complement ∣ exponent.val := Nat.modEq_zero_iff_dvd.mp exponent.property.1
  have exponentRead : exponent.val ≡ d [MOD d*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨
      (exponent.property.1.of_dvd (dvd_mul_right d f)).trans (dvd_refl d).modEq_zero_nat.symm,
      exponent.property.2⟩
  let period := p ^ (k+1) * complement
  have compatible : degree ∣ period := by
    refine ⟨p*d,?_⟩
    change p ^ (k+1) * (d*f) = degree * (p*d)
    rw [degreeRead,pow_succ]
    ac_rfl
  have larger : d*p ∣ period := by
    refine ⟨p^k*f,?_⟩
    change p ^ (k+1) * (d*f) = (d*p) * (p^k*f)
    rw [pow_succ]
    ac_rfl
  have large : 2 ≤ period := by
    change 2 ≤ p ^ (k+1) * (d*f)
    rw [pow_succ,mul_comm (p^k) p,mul_assoc]
    exact prime.two_le.trans (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (pow_pos prime.pos _) (Nat.mul_pos (by positivity) fPositive)))
  have periodPositive : 0 < period := by omega
  have fullRoots (i j : Fin q) : A i j ^ period = 1 := by
    rw [pow_eq_pow_of_modEq larger.modEq_zero_nat (roots i j),pow_zero]
  have char := exists_oddPrimaryCharacter_of_finite_anchoredLocalBlock (k := k) F A (Equiv.refl _)
    qPositive degree degreePositive complement exponent.val (Nat.mul_pos (by positivity) fPositive) odd
    compatible exponentDiv fullRoots frame
  have powerRead : (fun i j => F.complexEmbedding (A i j ^ exponent.val)) = (fun i j => M i j ^ d) := by
    funext i j
    rw [pow_eq_pow_of_modEq exponentRead (roots i j),map_pow]
    rfl
  have charts : ∃ B : HadamardBlowup (fun i j => F.complexEmbedding (A i j ^ exponent.val)),
      Function.Surjective B.rowClass ∧ Odd B.order := by
    obtain ⟨B,_,row,_,_,_,onto,⟨power,card⟩,_⟩ := char
    refine ⟨B,onto,?_⟩
    rw [← Nat.card_fin B.order,Nat.card_congr row,card]
    exact odd.pow
  have exactChart : ∃ B : HadamardBlowup (fun i j => M i j ^ d),
      Function.Surjective B.rowClass ∧ Odd B.order := powerRead ▸ charts
  obtain ⟨B,onto,orderOdd⟩ := exactChart
  let R := unmarkedResiduePalette F A degree degree degreePositive degreePositive
  have finite (side : Bool) : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite :=
    finite_unmarkedResidueRays_of_finite_localBlockRays F A degree degreePositive
      (finite_localBlockRays_of_finite_anchored A degree _ (frame _))
  have mirror (side : Bool) : (ResidueBoundaryGadget.rays R.transpose (fun _ : Fin 2 => side)).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R _ _ (fun _ => (Bool.not_not side).symm) (finite (!side))
  have mirrorPowered := exists_poweredHadamardBlowup_of_finiteRawType R.transpose F.complexEmbedding qPositive
    period d large compatible compatible (fun i j => fullRoots j i) mirror
  have flipRead : (fun i j => F.complexEmbedding (A j i ^ d)) = (fun i j => M j i ^ d) :=
    funext fun _ => funext fun _ => map_pow _ _ _
  have exactMirror : ∃ Bt : HadamardBlowup (fun i j => M j i ^ d), Function.Surjective Bt.rowClass :=
    flipRead ▸ mirrorPowered
  obtain ⟨Bt,_⟩ := exactMirror
  have complexRoots (i j : Fin q) : M i j ^ period = 1 := by
    change F.complexEmbedding (A i j) ^ period = 1
    rw [← map_pow,fullRoots,map_one]
  have read (i j : Fin q) : F.complexEmbedding ((unmarkedPresentation F A).transpose.block j i) = M i j := rfl
  obtain ⟨D,outerPeriod⟩ := exists_classDiamondFactorization_of_finiteRawType_withOuterPeriod R.transpose
    M hadamard qPositive read d period periodPositive complexRoots compatible compatible B Bt onto (mirror true)
  have rootM (i j : Fin q) : M i j ^ (d*p) = 1 := by
    change F.complexEmbedding (A i j) ^ (d*p) = 1
    rw [← map_pow,roots,map_one]
  have diagM (i : Fin q) : M i i = 1 := by
    change F.complexEmbedding (A i i) = 1
    rw [diag,map_one]
  let e := Nat.chineseRemainder co 1 0
  have eDiv : p ∣ e.val := Nat.modEq_zero_iff_dvd.mp e.property.2
  have evenPowered := exists_poweredHadamardBlowup_of_finiteRawType R F.complexEmbedding qPositive
    period e.val large compatible compatible fullRoots finite
  have evenRead : (fun i j => F.complexEmbedding (A i j ^ e.val)) = (fun i j => M i j ^ e.val) :=
    funext fun _ => funext fun _ => map_pow _ _ _
  have exactEven : ∃ E : HadamardBlowup (fun i j => M i j ^ e.val), Function.Surjective E.rowClass :=
    evenRead ▸ evenPowered
  obtain ⟨E,_⟩ := exactEven
  let rowSetoid := rectRowSetoid (fun i j => A i j ^ d)
  let index : Quotient rowSetoid → Fin B.order := Quotient.lift B.rowClass fun i j same =>
    (B.rowClass_eq_iff_proportional i j).mpr ((D.rowProportional_power_embedding_iff F.complexEmbedding A d i j).mp
        same)
  have bijective : Function.Bijective index := by
    constructor
    · intro i j
      refine Quotient.inductionOn₂ i j (fun i j h => Quotient.sound ?_)
      exact (D.rowProportional_power_embedding_iff F.complexEmbedding A d i j).mpr
          ((B.rowClass_eq_iff_proportional i j).mp h)
    · intro a
      obtain ⟨i,rfl⟩ := onto a
      exact ⟨Quotient.mk rowSetoid i,rfl⟩
  have count : Nat.card (Quotient rowSetoid) = B.order :=
    (Nat.card_congr (Equiv.ofBijective index bijective)).trans (Nat.card_fin _)
  obtain ⟨coords,oddCoord,evenCoord⟩ := D.exists_jointRowCoordinates F.complexEmbedding A orderOdd
    e.property.1 eDiv (outerPeriod (d*p) rootM) E count
  let o := Nat.chineseRemainder co 0 1
  have oDiv : d ∣ o.val := Nat.modEq_zero_iff_dvd.mp o.property.1
  have recovers : o.val + e.val ≡ 1 [MOD d*p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨by simpa only [Nat.zero_add] using o.property.1.add e.property.1,
      by simpa only [Nat.add_zero] using o.property.2.add e.property.2⟩
  apply actions.false_of_jointPrimaryCoordinates hadamard qPositive even orderOdd odd (by positivity) co
    diagM rootM coords oDiv eDiv recovers
  · intro i j same
    obtain ⟨c,live,h⟩ := (D.rowProportional_power_embedding_iff F.complexEmbedding A d i j).mp ((oddCoord i j).mp same)
    obtain ⟨l,hl⟩ := oDiv
    refine ⟨c^l,pow_ne_zero l live,?_⟩
    intro k
    have cell : M i k ^ d = c * M j k ^ d := h k
    change M i k ^ o.val = c^l * M j k ^ o.val
    rw [hl,pow_mul,pow_mul,cell,mul_pow]
  · intro i j same
    exact (D.rowProportional_power_embedding_iff F.complexEmbedding A e.val i j).mp ((evenCoord i j).mp same)

end SymPlGH.TwoSorted
