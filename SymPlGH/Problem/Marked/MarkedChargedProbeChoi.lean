module

public import SymPlGH.Problem.Marked.MarkedChargedTrace
public import SymPlGH.Problem.Marked.MarkedProbeChoiRead

/-!
# The mixed probe twirl on a charged probe word

The probe word of the cable may carry port currents `d`. The probe
identity carries `d` at both ends, the cable carries `d` on the probe
at input and output, and the genuine mate carries the same currents
reversed. In the closed twirl the two occurrences of each probe port
carry the same current, so the exterior trace of the probe is legal
and the host keeps zero currents (Section 14, the cup `X^v ⊗ X`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- The planar closure of the sandwiched probe-and-host operator on a
charged probe word computes the exterior partial trace. -/
theorem exists_chargedProbeTwirl
    (G : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0))
    (d : Fin b → R.PortCurrent)
    (I : MarkedRectangularOperator R probe probe d d)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append d 0) (Fin.append 0 d))
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x))) :
    ∃ T : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0),
      ∀ y x, embed (T.table y x) = ∑ z : Fin b → Colour,
        ((L.table.map embed) * probeAndHostTable (I.table.map embed) (G.table.map embed) * (L.table.map embed)ᴴ)
          (Fin.append y z) (Fin.append x z) := by
  let B : MarkedRectangularOperator R (Fin.append probe host) (Fin.append probe host)
      (Fin.append d 0) (Fin.append d 0) := I.parallel G
  have hB : B.table.map embed = probeAndHostTable (I.table.map embed) (G.table.map embed) := by
    ext y x
    obtain ⟨⟨probeY,hostY⟩,rfl⟩ := (Fin.appendEquiv b a).surjective y
    obtain ⟨⟨probeX,hostX⟩,rfl⟩ := (Fin.appendEquiv b a).surjective x
    change embed (B.table (Fin.append probeY hostY) (Fin.append probeX hostX)) = _
    rw [table_parallel,map_mul]
    change _ = (I.table.map embed ⊗ₖ G.table.map embed)
      ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (probeY,hostY)))
      ((Fin.appendEquiv b a).symm ((Fin.appendEquiv b a) (probeX,hostX)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply]
    rfl
  let Q := ((L.adjoint mirror).series B).series L
  have value : Q.table.map embed = (L.table.map embed) *
      probeAndHostTable (I.table.map embed) (G.table.map embed) * (L.table.map embed)ᴴ := by
    unfold Q
    rw [table_map_series,table_map_series,hB,table_map_adjoint _ _ _ edge left right,Matrix.mul_assoc]
  obtain ⟨T,trace⟩ := Q.exists_chargedTraceLastWord probe d
  refine ⟨T,fun y x => ?_⟩
  rw [trace,map_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact congrFun (congrFun value (Fin.append y z)) (Fin.append x z)

private theorem orderedProductChart_twosided_charged {n m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ)
    (S : Matrix (X×Y) (X×Y) ℂ) :
    orderedProductChart A B * S * (orderedProductChart A B)ᴴ =
      ((A ⊗ₖ B) * S * (A ⊗ₖ B)ᴴ).submatrix (Fin.appendEquiv n m).symm (Fin.appendEquiv n m).symm := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix]
  change (A ⊗ₖ B).submatrix (Fin.appendEquiv n m).symm (Equiv.refl (X×Y)) *
      S.submatrix (Equiv.refl (X×Y)) (Equiv.refl (X×Y)) *
      (A ⊗ₖ B)ᴴ.submatrix (Equiv.refl (X×Y)) (Fin.appendEquiv n m).symm = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

private theorem probeAndHostTable_support_charged {D I : Type*} [Fintype D] [Fintype I] [DecidableEq D]
    (J : Matrix (Fin b → Colour) D ℂ) (K : Matrix (Fin a → Colour) I ℂ)
    (A : Matrix I I ℂ) (s t : ℂ) :
    probeAndHostTable (s • (J*Jᴴ)) (t • (K*A*Kᴴ)) =
      (s*t) • (orderedProductChart J K * ((1 : Matrix D D ℂ) ⊗ₖ A) * (orderedProductChart J K)ᴴ) := by
  rw [orderedProductChart_twosided_charged]
  unfold probeAndHostTable
  simp only [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.submatrix_smul]
  rw [mul_comm t s,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one]
  rfl

variable {I D Z : Type} [Fintype I] [Fintype D] [Fintype Z] [Nonempty D]
  [DecidableEq I] [DecidableEq D]
  (K : Matrix (Fin a → Fin l ⊕ Fin r) (I×I) ℂ) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)
  (A B : Matrix (I×D) (D×I) ℂ) (U : Matrix (I×I) Z ℂ) (mass : ℕ)

local notation "S" => orderedProductChart J K
local notation "T" => orderedProductChart K J
local notation "Lbar" => Matrix.map (mixedProbePassage A B) (starRingEnd ℂ)
local notation "G₀" => adjacentChoiOperator (normalizedGramChannel U mass)
local notation "G₁" => adjacentChoiOperator (normalizedGramChannel (mixedProbeFactor A B U) (mass * Fintype.card D))

/-- Actual supported placements whose probe word carries currents `d`
give the normalized exterior mixed twirl on the same host, with no
coefficient-field upgrade (Section 14, the channel `Ψ`). -/
theorem exists_chargedMixedProbeChoi
    (kIso : Kᴴ*K = 1) (jIso : Jᴴ*J = 1)
    (G : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0))
    (d : Fin b → R.PortCurrent)
    (E : MarkedRectangularOperator R probe probe d d)
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe)
      (Fin.append d 0) (Fin.append 0 d))
    (mirror : MarkedMirrorPlacement R) (embed : P.field.K →+* ℂ) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (g e s : P.field.K) (gLive : g ≠ 0) (eLive : e ≠ 0) (sLive : s ≠ 0)
    (readG : G.table.map embed = embed g • (K * G₀ * Kᴴ))
    (readE : E.table.map embed = embed e • (J * Jᴴ))
    (readL : L.table.map embed = embed s • (T * Lbar * Sᴴ)) :
    let multiplier := s * (e*g) * conjugate s * (Fintype.card D : P.field.K)
    multiplier ≠ 0 ∧ ∃ Q : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0),
      Q.table.map embed = embed multiplier • (K * G₁ * Kᴴ) := by
  let α := s * (e*g) * conjugate s
  let β := α * (Fintype.card D : P.field.K)
  have cardLive : (Fintype.card D : P.field.K) ≠ 0 := by
    intro zero
    have contradict := congrArg embed zero
    rw [map_natCast,map_zero] at contradict
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) contradict
  have alphaLive : α ≠ 0 := mul_ne_zero (mul_ne_zero sLive (mul_ne_zero eLive gLive))
    ((map_ne_zero conjugate).mpr sLive)
  obtain ⟨Q,qRead⟩ := exists_chargedProbeTwirl G d E L mirror embed edge left right
  refine ⟨mul_ne_zero alphaLive cardLive,Q,?_⟩
  let V := Lbar * ((1 : Matrix D D ℂ) ⊗ₖ G₀) * Lbarᴴ
  have unitS : Sᴴ*S = 1 := orderedProductChart_isometry J K jIso kIso
  have combined : (L.table.map embed) * probeAndHostTable (E.table.map embed) (G.table.map embed) *
      (L.table.map embed)ᴴ = embed α • (T * V * Tᴴ) := by
    rw [readL,readE,readG,probeAndHostTable_support_charged]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have core : (T * Lbar * Sᴴ) * (S * ((1 : Matrix D D ℂ) ⊗ₖ G₀) * Sᴴ) *
        (S * (Lbarᴴ * Tᴴ)) = T * V * Tᴴ := by
      calc
        _ = ((T * Lbar) * (Sᴴ*S)) * ((1 : Matrix D D ℂ) ⊗ₖ G₀) * (Sᴴ*S) * (Lbarᴴ * Tᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by
          simp only [unitS,Matrix.mul_one,V,Matrix.mul_assoc]
    rw [core]
    congr 1
    simp only [α,map_mul,compatible]
    ring
  ext y x
  change embed (Q.table y x) = (embed β • (K * G₁ * Kᴴ)) y x
  rw [qRead,combined,orderedProductChart_twosided_charged]
  have appended (x : Fin a → Colour) (z : Fin b → Colour) :
      (Fin.appendEquiv a b).symm (Fin.append x z) = (x,z) :=
    (Fin.appendEquiv a b).symm_apply_apply (x,z)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,appended,← Finset.mul_sum]
  have cut := congrArg (fun M : Matrix (Fin a → Colour) (Fin a → Colour) ℂ => M y x)
    (traceSecondFactor_supported K J jIso V)
  have computed : traceSecondFactor V = (Fintype.card D : ℂ) • G₁ :=
    mixedProbeTwirlTrace_eq_choi A B U mass
  first | rw [computed,Matrix.mul_smul,Matrix.smul_mul] at cut | (rw [computed] at cut; dsimp only at cut; rw [Matrix.mul_smul, Matrix.smul_mul] at cut)
  change (∑ z, ((K ⊗ₖ J) * V * (K ⊗ₖ J)ᴴ) (y,z) (x,z)) =
    (Fintype.card D : ℂ) * (K * G₁ * Kᴴ) y x at cut
  rw [cut,← mul_assoc,show β = α * (Fintype.card D : P.field.K) from rfl,
    map_mul embed α (Fintype.card D : P.field.K),map_natCast]

end SymPlGH.TwoSorted.MarkedRectangularOperator
