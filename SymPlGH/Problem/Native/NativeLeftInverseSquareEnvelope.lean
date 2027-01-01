module

public import SymPlGH.Problem.Native.NativeLeftSquareToRightEnvelope

/-!
# The mirrored decoder's left square carrier

The inverse charge on the left uses the complementary
positive residue. The same original square-source unitary
then gives the fundamental right word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (conj : P.field.K →+* P.field.K)
  (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
  (rightChart : FieldReaderClassChart conj (rightSquareRows P) q)

local notation "embed" => P.field.complexEmbedding
local notation "h" => leftSquareFundamentalCurrent R
local notation "g" => inverseSquareFundamentalCurrent R
local notation "chartL" => leftSquareCarrierChart embed conj leftChart
local notation "chartR" => inverseSquareCarrierChart embed conj rightChart 1
local notation "invRoot" => (Real.sqrt (leftChart.width : ℝ) : ℂ)⁻¹

/-- The original left square coordinates with the inverse phase
used by the mirrored field decoder. -/
def leftInverseSquareCarrierChart (k : ℕ) : Matrix (Fin q) (FieldReaderClass (leftSquareRows P)) ℂ :=
  inverseSquareCarrierChart (P := P.transpose) embed conj leftChart k

local notation "inverseL" => leftInverseSquareCarrierChart conj leftChart

private theorem complementaryResidue_add (N k : ℕ) (positive : 0 < N) :
    N - k%N + k = N*(k/N+1) := by
  calc
    _ = (N-k%N) + (k%N + N*(k/N)) :=
      congrArg ((N-k%N) + ·) (Nat.mod_add_div k N).symm
    _ = _ := by rw [← add_assoc,Nat.sub_add_cancel (Nat.mod_lt k positive).le,Nat.mul_succ,add_comm]

/-- Complementing the residue gives the original inverse
left phase on each physical colour. -/
theorem leftSquareCarrierChart_complement_eq_inverse (order : 0 < q)
    (N k : ℕ) (positive : 0 < N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z)) :
    chartL (N-k%N) = inverseL k := by
  let phase (x : Fin q) := fieldReaderPhase conj (leftSquareRows P) q x
  have original_period (x y : Fin q) : (P.transpose.block x y ^ 2)^N = 1 := by
    rw [← pow_mul]
    exact periodic y x
  have roots (x : Fin q) : (embed (phase x))^N=1 := by
    rw [← map_pow]
    exact (congrArg embed (squareClassPhase_periodic (P := P.transpose) leftChart order N original_period x)).trans
      (map_one embed)
  have power (x : Fin q) :
      (embed (phase x))^(N-k%N) = embed (inverseSquareClassPhase (P := P.transpose) conj k x) := by
    let z := embed (phase x)
    have inv : z * star z = 1 := by
      simpa only [z,phase,map_mul,compatible,map_one] using congrArg embed (leftChart.unit x)
    have phaseComplement : z^(N-k%N) * z^k=1 := by
      rw [← pow_add,complementaryResidue_add N k positive,pow_mul,roots x,one_pow]
    change z^(N-k%N) = embed (conj ((phase x)^k))
    rw [compatible,map_pow]
    change z^(N-k%N) = star (z^k)
    calc
      _ = z^(N-k%N) * (z^k * star (z^k)) := by rw [star_pow,← mul_pow,inv,one_pow,mul_one]
      _ = _ := by rw [← mul_assoc,phaseComplement,one_mul]
  ext x j
  by_cases same : fieldReaderClass (leftSquareRows P) x = j
  · have swapped : fieldReaderClass (rightSquareRows P.transpose) x = j := same
    simp only [leftSquareCarrierChart,leftInverseSquareCarrierChart,inverseSquareCarrierChart,classDecoder,ite_eq_left same,ite_eq_left swapped]
    exact congrArg (invRoot * ·) (power x)
  · have swapped : fieldReaderClass (rightSquareRows P.transpose) x ≠ j := same
    simp only [leftSquareCarrierChart,leftInverseSquareCarrierChart,inverseSquareCarrierChart,classDecoder,ite_eq_right same,ite_eq_right swapped]

private theorem leftSquareCurrent_complement
    (N k : ℕ) (positive : 0 < N) (divides : R.leftOrder ∣ 2*N) :
    (N - k%N) • h = -(k • h) := by
  have period : N • h = 0 := by
    apply Prod.ext
    · change N • (2 : ZMod R.leftOrder) = 0
      rw [nsmul_eq_mul,mul_comm,← Nat.cast_ofNat,← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).2 divides
    · exact nsmul_zero _
  have sum : ((N-k%N)+k) • h = 0 := by
    calc
      _ = (k/N+1) • (N • h) := by rw [complementaryResidue_add N k positive,smul_smul,Nat.mul_comm N]
      _ = 0 := by rw [period,nsmul_zero]
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_nsmul] using sum)

variable [Fintype (FieldReaderClass (leftSquareRows P))] [Fintype (FieldReaderClass (rightSquareRows P))]

/-- The left decoder's inverse square carrier has a literal
placement into the same positive fundamental right word as the
right decoder. All inverse charges use one square-source unitary,
the class compression of the square source. -/
theorem exists_nativeLeftInverseSquareEnvelope
    (order : 0 < q) (N : ℕ) (positive : 0 < N)
    (leftDivides : R.leftOrder ∣ 2*N) (periodic : ∀ x y, P.block x y ^ (2*N) = 1)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y)) :
    leftChart.width = rightChart.width ∧
    ∃ T : Matrix (FieldReaderClass (leftSquareRows P)) (FieldReaderClass (rightSquareRows P)) ℂ,
      Tᴴ*T=1 ∧ T*Tᴴ=1 ∧
      squareSourceMatrix embed = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ) •
        (fieldClassInclusion leftChart embed * T * (chartR)ᴴ) ∧
      ∀ k : ℕ, ∃ n : ℕ, n+1 ≤ N ∧ (n+1+k) % N = 0 ∧ (k % N = 0 → n+1 = N) ∧
        ∃ G : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin (n+1) => true)
            (fun _ => -(k • h)) (fun _ => g),
          ∃ (L : ExactFieldPresentation) (e : P.field.K →ₐ[ℚ] L.K) (s : L.K),
            (∀ z, L.intoQbar (e z) = P.field.intoQbar z) ∧ s ≠ 0 ∧
            L.complexEmbedding s = (Real.sqrt ((q*rightChart.width : ℕ) : ℝ) : ℂ)^(n+1) *
              (((q : ℂ)^(n+1) * (leftChart.width : ℂ)) * ((q : ℂ) * (leftChart.width : ℂ))^(n+1) * invRoot^n) ∧
            let K := inverseL k
            let U := repeatedClassInclusion (chartR*Tᴴ) (n+1)
            Kᴴ*K=1 ∧ Uᴴ*U=1 ∧
            (G.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inr ∘ out) (leftColourEmbedding q q)).map embed =
              L.complexEmbedding s • (U*Kᴴ) := by
  obtain ⟨width,T,iso,coiso,factor,family⟩ := exists_nativeLeftSquareToRightEnvelope conj leftChart rightChart
    order N positive leftDivides periodic compatible M edge left right
  refine ⟨width,T,iso,coiso,factor,?_⟩
  intro k
  obtain ⟨n,nLe,nResidue,nZero,A,L,e,s,preserve,live,scalar,sourceIso,targetIso,read⟩ := family (N-k%N)
  have incoming : (fun _ : Fin 1 => (N-k%N) • h) = (fun _ => -(k • h)) :=
    funext fun _ => leftSquareCurrent_complement N k positive leftDivides
  let G : MarkedRectangularOperator R (fun _ : Fin 1 => false) (fun _ : Fin (n+1) => true)
      (fun _ => -(k • h)) (fun _ => g) := incoming ▸ A
  have table : G.table = A.table := by
    dsimp only [G]
    generalize (fun _ : Fin 1 => -(k • h)) = input at incoming
    subst input
    rfl
  have sourceChart := leftSquareCarrierChart_complement_eq_inverse conj leftChart order N k positive periodic compatible
  rw [sourceChart] at sourceIso read
  refine ⟨n,nLe,?_,?_,G,L,e,s,preserve,live,scalar,sourceIso,targetIso,?_⟩
  · rw [Nat.add_mod (n+1),nResidue,← Nat.add_mod,complementaryResidue_add N k positive,Nat.mul_mod_right]
  · intro zero
    apply nZero
    rw [zero,Nat.sub_zero,Nat.mod_self]
  · rw [table]
    exact read

end SymPlGH.TwoSorted.FieldReaderCycle
