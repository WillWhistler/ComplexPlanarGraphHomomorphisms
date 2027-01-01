module

public import SymPlGH.Problem.StrictGramLaurentChart
public import SymPlGH.Problem.CoherentLeftCharacter
public import SymPlGH.Problem.NormalizedMomentRootResources

/-!
# The moment law for a strict paid Gram cube

There is one Laurent amplitude on each shore. The cube
specializations therefore read the physical phase moments
themselves, over the exact number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character)
open scoped Classical BigOperators

variable {q k d : ℕ}

/-- The sum of powers of the actual phases in one fibre. -/
def gramCubeMoment {X K : Type} [Semiring K] (coord : X ≃ Fin k × Cube d)
    (gauge : X → K) (n : ℕ) (s : Cube d) : K :=
  ∑ j : Fin k, gauge (coord.symm (j,s)) ^ n

private theorem cubeCoordinate_root_of_order {K : Type} [Field K]
    (κ : Fin d → K) (m : ℕ) (power : ∀ j, κ j ^ m = 1) (x y : Cube d) :
    cubeCoordinateProduct κ x y ^ m = 1 := by
  unfold cubeCoordinateProduct
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun j _ => by split_ifs <;> simp [power])

set_option backward.isDefEq.respectTransparency false in
/-- Apply coherent character necessity to the original phase of
each physical row in the component. The diagonal amplitude does
not enter its moment. -/
theorem strictGramMoments_character_of_notHard
    [Nonempty (Fin k)] (P : Presentation q q)
    (coord : Fin q ≃ Fin k × Cube d)
    (gauge : Fin q → P.field.Kˣ) (ρ : Fin d → P.field.Kˣ) (scale : P.field.Kˣ)
    (p : ℕ) (pPositive : 0 < p) (gaugeRoot : ∀ x, gauge x ^ p = 1)
    (contracts : ∀ j, ‖P.field.complexEmbedding (ρ j : P.field.K)‖ < 1)
    (reads : ∀ x y, P.block x y =
      ((gauge x / gauge y * scale * cubeCoordinateProduct ρ (coord x).2 (coord y).2 : P.field.Kˣ) : P.field.K))
    (conj : P.field.K →+* P.field.K)
    (conjugates : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (imaginary : P.field.K) (iRead : P.field.complexEmbedding imaginary = Complex.I)
    (notHard : ¬ IsTuringHard P.symmetricBlockPresentation) (n : ℕ) :
    ∃ bits : Cube d, ∀ s : Cube d,
      P.field.complexEmbedding (gramCubeMoment coord (fun x => (gauge x : P.field.K)) n s) =
      P.field.complexEmbedding (gramCubeMoment coord (fun x => (gauge x : P.field.K)) n (fun _ => false)) *
        (character bits s : ℂ) := by
  by_cases nZero : n = 0
  · refine ⟨fun _ => false, fun s => ?_⟩
    simp [nZero, gramCubeMoment, character, PlanarHom.Boolean.bitCharacter]
  have nPositive := Nat.pos_of_ne_zero nZero
  have live (x y : Fin q) : P.block x y ≠ 0 := by
    rw [reads]
    exact Units.ne_zero _
  obtain ⟨J, _, ⟨data⟩⟩ := exists_crossGeneratorDecomposition P
  obtain ⟨amplitude, β, ℓ, basePhase, κ, pos, baseTorsion, κTorsion, chart, read⟩ :=
    strict_gram_laurent_chart P live data coord (Classical.choice inferInstance)
      gauge ρ scale p pPositive gaugeRoot contracts reads
  let a (i : Fin q) := (gauge i : P.field.K)
  let c (i : Fin q) := ((basePhase / gauge i : P.field.Kˣ) : P.field.K)
  let τ (j : Fin d) := (κ j : P.field.K)
  let Ψ (s t : Cube d) := cubeCoordinateProduct τ s t
  let units : (Fin q ⊕ Option (Fin d)) → P.field.Kˣ := Sum.elim gauge
    (Option.elim · basePhase κ)
  have unitTorsion (i) : IsOfFinOrder (units i) := by
    rcases i with i | (_ | j)
    · exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p,pPositive,gaugeRoot i⟩
    · exact baseTorsion
    · exact κTorsion j
  obtain ⟨m,mPositive,order⟩ := exists_rootOrder_of_zero_or_torsion
    (fun i => (units i : P.field.K)) (fun i =>
      Or.inr ((Units.coeHom P.field.K).isOfFinOrder (unitTorsion i)))
  have root (i) : (units i : P.field.K) ^ m = 1 := (order i).resolve_left (units i).ne_zero
  have rowRoot (i) : a i ^ m = 1 := root (.inl i)
  have colRoot (i) : c i ^ m = 1 := by
    change ((basePhase / gauge i : P.field.Kˣ) : P.field.K) ^ m = 1
    rw [Units.val_div_eq_div_val,div_pow,show (basePhase : P.field.K)^m = 1 from root (.inr none)]
    change 1 / a i ^ m = 1
    rw [rowRoot,one_div,inv_one]
  have coordRoot (j) : τ j ^ m = 1 := root (.inr (some j))
  have coreRoot (s t) : Ψ s t ^ m = 1 :=
    cubeCoordinate_root_of_order τ m coordRoot s t
  have κRoot (j) : τ j ^ (2*m) = 1 := by rw [pow_mul',coordRoot,one_pow]
  have phaseRead (x y : Fin q) :
      crossGeneratorPhase P live data x y = a x * c y * Ψ (coord x).2 (coord y).2 := by
    rw [read,Units.val_mul,Units.val_mul]
    congr 1
    unfold Ψ cubeCoordinateProduct
    rw [Units.coe_prod]
    exact Finset.prod_congr rfl (fun j _ => by split_ifs <;> rfl)
  have exponentRead (x y : Fin q) : data.exponent (crossEntryGroup P live x y) =
      amplitude * (1 : J → Multiplicative ℤ) *
        ∏ j, if (coord x).2 j = (coord y).2 j then 1 else β j := by
    simpa only [cubeCoordinateProduct,mul_one] using chart x y
  have phaseUnit (s : Cube d) : (1 : P.field.K) ^ (2*m) = 1 := one_pow _
  obtain ⟨bits, shape⟩ := coherentSignedTwinMoment_character_of_public_notHard P live data
    coord coord (fun _ => amplitude) (fun _ => 1) β exponentRead ℓ pos a c Ψ phaseRead
    m mPositive rowRoot colRoot coreRoot τ (fun _ => 1) (fun _ => 1)
    κRoot phaseUnit phaseUnit (fun s t => by simp [Ψ,cubeCoordinateProduct])
    conj conjugates imaginary iRead notHard n nPositive
  refine ⟨bits, fun s => ?_⟩
  have back (s : Cube d) (i : Fin k) :
      (coord.trans (Equiv.prodComm (Fin k) (Cube d))).symm (s,i) = coord.symm (i,s) := rfl
  simpa only [signedTwinMoment,back,mul_one,zpow_natCast,a,gramCubeMoment] using shape s

end SymPlGH.TwoSorted
