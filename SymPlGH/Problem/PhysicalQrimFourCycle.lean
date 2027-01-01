module

public import SymPlGH.Problem.SaturatedDiamondFourCycle
public import SymPlGH.Problem.Native.NativeQuotientClasses
public import SymPlGH.Problem.Native.NativeMarkedFourCycleGram
public import SymPlGH.Problem.RestrictedStationaryHadamard

/-!
# The four paid masks on the original physical Q-rim cycle

Each complementary side is a bundle of the literal native cross edge.
The original twin phases cancel on the four actual pins. The four
physical sums include the original twin multiplicities before using
the quotient four-cycle value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TypedPendant PlanarHom.HomogeneousSourceOrientation
open Matrix SymPlGH.Core
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

/-- The exact alternating physical expression with two complementary
bundles and the four literal paid mask entries in cyclic order. -/
def physicalQrimFourCycle (tag : Fin 2) (P Q : Matrix Colour Colour F.K) (h : ℕ)
    (a : Dom tag) (i : Dom (1-tag)) (b : Dom tag) (j : Dom (1-tag)) : F.K :=
  ∑ x : Dom (1-tag), ∑ y : Dom (1-tag), ∑ u : Dom tag, ∑ v : Dom tag,
    (Q i.val x.val * Q j.val y.val * P a.val u.val * P b.val v.val) *
      (D.nativeTable u.val x.val * D.nativeTable v.val x.val ^ (h-1) *
        D.nativeTable v.val y.val * D.nativeTable u.val y.val ^ (h-1))

private theorem phaseAt_pow_of_dvd (h : ℕ) (divides : D.period ∣ h) (a : Colour) : D.phaseAt a ^ h = 1 := by
  obtain ⟨k,rfl⟩ := divides
  rw [pow_mul,D.phaseAt_pow,one_pow]

private theorem nativeTable_div_pow (tag : Fin 2) (κ : F.Kˣ) (h : ℕ) (phaseDivides : D.period ∣ h)
    (root : ∀ i j, (D.orientedCore tag i j / (κ : F.K)) ^ h = 1) (x : Dom tag) (y : Dom (1-tag)) :
    (D.nativeTable x.val y.val / (κ : F.K)) ^ h = 1 := by
  rw [D.nativeTable_eq_class_mul_phases tag x y,
    show D.phaseAt x.val * D.orientedCore tag (D.quotientClass x.val) (D.quotientClass y.val) *
        D.phaseAt y.val / (κ : F.K) =
      D.phaseAt x.val * (D.orientedCore tag (D.quotientClass x.val) (D.quotientClass y.val) / (κ : F.K)) *
        D.phaseAt y.val by simp only [div_eq_mul_inv]; ac_rfl,
    mul_pow,mul_pow,D.phaseAt_pow_of_dvd h phaseDivides,D.phaseAt_pow_of_dvd h phaseDivides,root]
  simp

/-- The same literal cross label yields the known charged bridge after a
full parallel bundle, with the physical phases included. -/
theorem nativeTable_fullBundle (tag : Fin 2) (κ : F.Kˣ) (h : ℕ) (phaseDivides : D.period ∣ h)
    (root : ∀ i j, (D.orientedCore tag i j / (κ : F.K)) ^ h = 1) (x : Dom tag) (y : Dom (1-tag)) :
    D.nativeTable x.val y.val ^ h = (κ : F.K) ^ h := by
  have raised := D.nativeTable_div_pow tag κ h phaseDivides root x y
  rw [div_pow, div_eq_iff (pow_ne_zero _ κ.ne_zero), one_mul] at raised
  exact raised

private theorem complexPhaseAt_unit (h : ℕ) (positive : 0 < h) (phaseDivides : D.period ∣ h) (a : Colour) :
    F.complexEmbedding (D.phaseAt a) * star (F.complexEmbedding (D.phaseAt a)) = 1 := by
  have root : F.complexEmbedding (D.phaseAt a) ^ h = 1 := by
    rw [← map_pow,D.phaseAt_pow_of_dvd h phaseDivides,map_one]
  simp [Complex.mul_conj',Complex.norm_eq_one_of_pow_eq_one root positive.ne']

private theorem alternatingPhysical_embed (tag : Fin 2) (κ : F.Kˣ) (h : ℕ) (positive : 0 < h)
    (phaseDivides : D.period ∣ h) (root : ∀ a i, (D.orientedCore tag a i / (κ : F.K)) ^ h = 1)
    (H : Matrix (Fin q) (Fin q) ℂ)
    (normal : ∀ a i, H a i = F.complexEmbedding (D.orientedCore tag a i / (κ : F.K)))
    (x y : Dom (1-tag)) (u v : Dom tag) :
    F.complexEmbedding (D.nativeTable u.val x.val * D.nativeTable v.val x.val ^ (h-1) *
      D.nativeTable v.val y.val * D.nativeTable u.val y.val ^ (h-1)) =
      F.complexEmbedding ((κ : F.K) ^ (2*h)) *
        (diamondColumnPhase H (D.quotientClass x.val) (D.quotientClass y.val) (D.quotientClass u.val) *
          star (diamondColumnPhase H (D.quotientClass x.val) (D.quotientClass y.val) (D.quotientClass v.val))) := by
  let scale := F.complexEmbedding (κ : F.K)
  let φ (a : Colour) := F.complexEmbedding (D.phaseAt a)
  let N (s : Dom tag) (t : Dom (1-tag)) := F.complexEmbedding (D.nativeTable s.val t.val / (κ : F.K))
  have scalar (s : Dom tag) (t : Dom (1-tag)) : F.complexEmbedding (D.nativeTable s.val t.val) = scale * N s t := by
    simp only [scale,N,← map_mul]
    exact congrArg F.complexEmbedding
        (by rw [div_eq_mul_inv, mul_comm (κ : F.K), mul_assoc, inv_mul_cancel₀ κ.ne_zero, mul_one])
  have split (s : Dom tag) (t : Dom (1-tag)) : N s t =
      φ s.val * H (D.quotientClass s.val) (D.quotientClass t.val) * φ t.val := by
    rw [normal]
    simp only [N,φ,← map_mul,D.nativeTable_eq_class_mul_phases tag s t,div_eq_mul_inv]
    rw [mul_assoc (D.phaseAt s.val), mul_assoc (D.phaseAt s.val)]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    ac_rfl
  have complement (s : Dom tag) (t : Dom (1-tag)) : (N s t) ^ (h-1) = star (N s t) := by
    have periodic : (N s t) ^ h = 1 := by
      simp only [N, ← map_pow, D.nativeTable_div_pow tag κ h phaseDivides root, map_one]
    simpa only [pow_one] using power_eq_star_power_of_complement (a := 1) (c := h-1) positive periodic (by omega)
  simp only [map_mul,map_pow,scalar]
  simp only [mul_pow,complement]
  simp only [split,diamondColumnPhase,star_mul,star_star]
  calc
    _ = scale ^ (1+(h-1)+1+(h-1)) *
        ((φ u.val * star (φ u.val)) * (φ v.val * star (φ v.val)) *
          (φ x.val * star (φ x.val)) * (φ y.val * star (φ y.val))) *
        ((H (D.quotientClass u.val) (D.quotientClass x.val) * star (H (D.quotientClass u.val) (D.quotientClass y.val)))
            *
          (H (D.quotientClass v.val) (D.quotientClass y.val) *
              star (H (D.quotientClass v.val) (D.quotientClass x.val)))) := by
      simp only [pow_add,pow_one]
      ring
    _ = _ := by
      rw [show 1+(h-1)+1+(h-1) = 2*h by omega]
      simp only [φ,D.complexPhaseAt_unit h positive phaseDivides,mul_one,scale]

private theorem sum_pairFibres {L R I K : Type} [Fintype L] [Fintype R] [Fintype I] [CommSemiring K]
    (left : L → I) (right : R → I) (n m : ℕ)
    (leftFibres : ∀ i, Nat.card {x : L // left x = i} = n)
    (rightFibres : ∀ i, Nat.card {x : R // right x = i} = m) (f : I → I → K) :
    (∑ x : L, ∑ y : R, f (left x) (right y)) = (n : K) * (m : K) * ∑ x : I, ∑ y : I, f x y := by
  conv_lhs => enter [2,x]; rw [sum_over_uniform_classes right _ m rightFibres]
  rw [← Finset.mul_sum, sum_over_uniform_classes left (fun z => ∑ y : I, f z y) n leftFibres]
  ac_rfl

private theorem indicator_sum {I K : Type} [Fintype I] [AddCommMonoid K]
    (P : Setoid I) (i : I) (f : I → K) :
    (∑ j : I, if P.r i j then f j else 0) = ∑ j ∈ matrixAverageClass P i, f j := by
  rw [← Finset.sum_filter]
  congr 1

/-- Lift the quotient crossing to the actual original field and the same
two paid mask tables. The four fine multiplicities and the field power are
kept as the literal scalar. -/
theorem physicalQrimFourCycle_eq_of_weight (tag : Fin 2) (κ : F.Kˣ) (h : ℕ) (positive : 0 < h)
    (phaseDivides : D.period ∣ h) (root : ∀ a i, (D.orientedCore tag a i / (κ : F.K)) ^ h = 1)
    (H : Matrix (Fin q) (Fin q) ℂ)
    (normal : ∀ a i, H a i = F.complexEmbedding (D.orientedCore tag a i / (κ : F.K)))
    (P Q : Setoid (Fin q)) (pMask qMask : Matrix Colour Colour F.K)
    (pRead : ∀ a b : Dom tag, pMask a.val b.val = if P.r (D.quotientClass a.val) (D.quotientClass b.val) then 1 else 0)
    (qRead : ∀ i j : Dom (1-tag), qMask i.val j.val = if Q.r (D.quotientClass i.val)
        (D.quotientClass j.val) then 1 else 0)
    (n m : ℕ)
    (rowFibres : ∀ i, Nat.card {x : Dom tag // D.quotientClass x.val = i} = n)
    (columnFibres : ∀ i, Nat.card {x : Dom (1-tag) // D.quotientClass x.val = i} = m)
    (weight : F.K)
    (crossing : ∀ a i b j, classFourCycle H P Q a i b j = if P.r a b ∧ Q.r i j then F.complexEmbedding weight else 0)
    (a : Dom tag) (i : Dom (1-tag)) (b : Dom tag) (j : Dom (1-tag)) :
    D.physicalQrimFourCycle tag pMask qMask h a i b j =
      ((κ : F.K) ^ (2*h) * ((n : F.K) * (m : F.K)) ^ 2 * weight) *
        pMask a.val b.val * qMask i.val j.val := by
  let α := D.quotientClass a.val
  let β := D.quotientClass b.val
  let ι := D.quotientClass i.val
  let last := D.quotientClass j.val
  let g (x y u v : Fin q) := diamondColumnPhase H x y u * star (diamondColumnPhase H x y v)
  let f (x y u v : Fin q) :=
    if Q.r ι x then if Q.r last y then if P.r α u then if P.r β v then g x y u v else 0 else 0 else 0 else 0
  let π := F.complexEmbedding
  let rname (v : Dom tag) := D.quotientClass v.val
  let cname (v : Dom (1-tag)) := D.quotientClass v.val
  have collapse (x y : Fin q) : (∑ u : Dom tag, ∑ v : Dom tag, f x y (rname u) (rname v)) =
      (n : ℂ) * (n : ℂ) * ∑ u : Fin q, ∑ v : Fin q, f x y u v :=
    sum_pairFibres rname rname n n rowFibres rowFibres (f x y)
  have quotient : (∑ x : Fin q, ∑ y : Fin q, ∑ u : Fin q, ∑ v : Fin q, f x y u v) =
      classFourCycle H P Q α ι β last := by
    simp only [f,Finset.sum_ite_irrel,Finset.sum_const_zero,indicator_sum,g,classFourCycle]
  apply π.injective
  change π (D.physicalQrimFourCycle tag pMask qMask h a i b j) = _
  calc
    _ = ∑ x : Dom (1-tag), ∑ y : Dom (1-tag), ∑ u : Dom tag, ∑ v : Dom tag,
        π ((κ : F.K)^(2*h)) * f (cname x) (cname y) (rname u) (rname v) := by
      simp only [physicalQrimFourCycle,map_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul,D.alternatingPhysical_embed tag κ h positive phaseDivides root H normal x y u v]
      simp only [qRead,pRead,f,g,cname,rname,α,β,ι,last,π]
      split_ifs <;> simp [mul_left_comm]
    _ = π ((κ : F.K)^(2*h)) * ((n : ℂ) * (n : ℂ)) * ((m : ℂ) * (m : ℂ)) *
        classFourCycle H P Q α ι β last := by
      simp_rw [← Finset.mul_sum, collapse, ← Finset.mul_sum]
      rw [sum_pairFibres cname cname m m columnFibres columnFibres (fun x y => ∑ u : Fin q, ∑ v : Fin q, f x y u v),
          quotient]
      ac_rfl
    _ = _ := by
      rw [crossing,pRead,qRead]
      change π ((κ : F.K) ^ (2*h)) * ((n : ℂ) * (n : ℂ)) * ((m : ℂ) * (m : ℂ)) *
        (if P.r α β ∧ Q.r ι last then π weight else 0) =
        π (((κ : F.K) ^ (2*h) * ((n : F.K) * (m : F.K)) ^ 2 * weight) *
        (if P.r α β then 1 else 0) * (if Q.r ι last then 1 else 0))
      by_cases rows : P.r α β
      · by_cases columns : Q.r ι last
        · rw [ite_eq_left (And.intro rows columns), ite_eq_left rows, ite_eq_left columns]
          simp only [mul_one,map_mul,map_pow,map_natCast]
          ring
        · simp [rows,columns]
      · simp [rows]

/-- The fine-width crossing has quotient weight equal to the square
of the quotient order. -/
theorem physicalQrimFourCycle_eq (tag : Fin 2) (κ : F.Kˣ) (h : ℕ) (positive : 0 < h)
    (phaseDivides : D.period ∣ h) (root : ∀ a i, (D.orientedCore tag a i / (κ : F.K)) ^ h = 1)
    (H : Matrix (Fin q) (Fin q) ℂ)
    (normal : ∀ a i, H a i = F.complexEmbedding (D.orientedCore tag a i / (κ : F.K)))
    (P Q : Setoid (Fin q)) (pMask qMask : Matrix Colour Colour F.K)
    (pRead : ∀ a b : Dom tag, pMask a.val b.val = if P.r (D.quotientClass a.val) (D.quotientClass b.val) then 1 else 0)
    (qRead : ∀ i j : Dom (1-tag), qMask i.val j.val = if Q.r (D.quotientClass i.val)
        (D.quotientClass j.val) then 1 else 0)
    (n m : ℕ)
    (rowFibres : ∀ i, Nat.card {x : Dom tag // D.quotientClass x.val = i} = n)
    (columnFibres : ∀ i, Nat.card {x : Dom (1-tag) // D.quotientClass x.val = i} = m)
    (crossing : ∀ a i b j, classFourCycle H P Q a i b j = if P.r a b ∧ Q.r i j then (q : ℂ)^2 else 0)
    (a : Dom tag) (i : Dom (1-tag)) (b : Dom tag) (j : Dom (1-tag)) :
    D.physicalQrimFourCycle tag pMask qMask h a i b j =
      ((κ : F.K) ^ (2*h) * ((n : F.K) * (m : F.K)) ^ 2 * (q : F.K) ^ 2) *
        pMask a.val b.val * qMask i.val j.val := by
  apply D.physicalQrimFourCycle_eq_of_weight tag κ h positive phaseDivides root H normal
    P Q pMask qMask pRead qRead n m rowFibres columnFibres ((q : F.K)^2) _ a i b j
  intro a i b j
  simpa only [map_pow,map_natCast] using crossing a i b j

end SymPlGH.TwoSorted.TwinPhaseCompletionData
