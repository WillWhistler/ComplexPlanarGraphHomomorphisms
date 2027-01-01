module

public import SymPlGH.Problem.NativeRight.NativeRightSquareEnvelope

/-!
# A positive carrier word at each right square residue

The order of the square phase is half the full carrier
period. Reducing the exponent preserves both the original
marked input charge and the displayed class projection. At
zero residue the word has a full positive period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem table_castFanInputCurrent {u : Fin 1 → Bool} {n : ℕ} {v : Fin n → Bool}
    {a b : Fin 1 → R.PortCurrent} {c : Fin n → R.PortCurrent}
    (G : MarkedRectangularOperator R u v a c) (same : a = b) :
    (same ▸ G : MarkedRectangularOperator R u v b c).table = G.table := by
  subst b
  rfl

variable (conj : P.field.K →+* P.field.K)
  (chart : FieldReaderClassChart conj (rightSquareRows P) l)
  [Fintype (FieldReaderClass (rightSquareRows P))]

local notation "embed" => P.field.complexEmbedding
local notation "g" => inverseSquareFundamentalCurrent R
local notation "chartAt" => inverseSquareCarrierChart embed conj chart
local notation "invRoot" => (Real.sqrt (chart.width : ℝ) : ℂ)⁻¹

/-- A square-current inverse chart at any supplied representative
has an actual envelope of positive length bounded by the half
period. Its input carries the original representative's current. -/
theorem exists_nativeRightSquareEnvelope_at_residue
    (leftPositive : 0 < l) (N : ℕ) (positive : 0 < N)
    (rightDivides : R.rightOrder ∣ 2*N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (k : ℕ) :
    ∃ n : ℕ, n+1 ≤ N ∧ (n+1) % N = k % N ∧ (k % N = 0 → n+1 = N) ∧
      let K := chartAt k
      let W := repeatedClassInclusion (chartAt 1) (n+1)
      ∃ G : MarkedRectangularOperator R rightControl (fun _ : Fin (n+1) => true)
          (fun _ => k • g) (fun _ => g),
        ∃ (L : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] L.K) (s : L.K),
          (∀ z, L.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
          L.complexEmbedding s = ((l : ℂ)^(n+1) * (chart.width : ℂ)) *
            ((l : ℂ) * (chart.width : ℂ))^(n+1) * invRoot^n ∧
          Kᴴ*K=1 ∧ Wᴴ*W=1 ∧
          (G.table.submatrix (fun out : Fin (n+1) → Fin r => Sum.inr ∘ out) (controlEmbedding l r)).map embed =
            L.complexEmbedding s • (W*Kᴴ) := by
  let m := if k % N = 0 then N else k % N
  have mPositive : 0 < m := by by_cases h : k % N = 0 <;> simp [m,h,positive,Nat.pos_of_ne_zero]
  have mLe : m ≤ N := by by_cases h : k % N = 0 <;> simp [m,h,(Nat.mod_lt k positive).le]
  have residue : m % N = k % N := by by_cases h : k % N = 0 <;> simp [m,h]
  let n := m-1
  have length : n+1 = m := Nat.sub_add_cancel mPositive
  have reduced : (n+1) % N = k % N := length ▸ residue
  have squarePeriodic (x : Fin l) (y : Fin r) : (P.block x y ^ 2)^N = 1 := by rw [← pow_mul,periodic]
  have chartSame : chartAt (n+1) = chartAt k := by
    have power (y : Fin r) : fieldReaderPhase conj (rightSquareRows P) l y ^ (n+1) =
        fieldReaderPhase conj (rightSquareRows P) l y ^ k := by
      have torsion := squareClassPhase_periodic chart leftPositive N squarePeriodic y
      rw [pow_eq_pow_mod (n+1) torsion,pow_eq_pow_mod k torsion,reduced]
    ext y a
    simp only [inverseSquareCarrierChart,classDecoder,inverseSquareClassPhase,power]
  have currentPeriodic : N • g = 0 := by
    apply Prod.ext
    · exact nsmul_zero N
    · change (N • inverseSquareFundamentalCurrent R).2 = 0
      rw [inverseSquareFundamentalCurrent_nsmul_right,
        (ZMod.natCast_eq_zero_iff (2*N) R.rightOrder).mpr rightDivides,neg_zero]
  have currentSame : (fun _ : Fin 1 => (n+1) • g) = fun _ => k • g := by
    funext i
    rw [nsmul_eq_mod_nsmul (n+1) currentPeriodic,nsmul_eq_mod_nsmul k currentPeriodic,reduced]
  obtain ⟨G,L,e,s,preserve,live,scale,inputIso,outIso,read⟩ := exists_nativeRightSquareEnvelope R conj chart
    leftPositive (2*N) (by omega) rightDivides periodic compatible M edge left right n
  change (chartAt (n+1))ᴴ * chartAt (n+1) = 1 at inputIso
  rw [chartSame] at inputIso
  refine ⟨n,length ▸ mLe,reduced,fun h => length.trans (ite_eq_left h),currentSame ▸ G,
    L,e,s,preserve,live,scale,inputIso,outIso,?_⟩
  rw [table_castFanInputCurrent G currentSame]
  simpa only [chartSame] using read

end SymPlGH.TwoSorted.FieldReaderCycle
