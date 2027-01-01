module

public import SymPlGH.Problem.Marked.MarkedProbeTwirl
public import SymPlGH.Core.MixedProbeCableChoi
public import SymPlGH.Core.PartialTraceIsometricSupport

/-!
# Exact normalization of the native mixed twirl

The physically closed probe chart contracts to its identity.
The host retains both original chart maps, and the displayed
normalizing scalar belongs to the coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {host : Fin a → Bool} {probe : Fin b → Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- The tensor of two supported charts in the physical order of
the concatenated port assignments. -/
def orderedProductChart {n m : ℕ} {X Y : Type*}
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ) :
    Matrix (Fin (n+m) → Colour) (X×Y) ℂ :=
  (A ⊗ₖ B).submatrix (Fin.appendEquiv n m).symm id

/-- The ordered product of isometric charts is an isometry. -/
theorem orderedProductChart_isometry {n m : ℕ} {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Fin n → Colour) X ℂ) (B : Matrix (Fin m → Colour) Y ℂ)
    (aIso : Aᴴ*A = 1) (bIso : Bᴴ*B = 1) :
    (orderedProductChart A B)ᴴ * orderedProductChart A B = 1 := by
  unfold orderedProductChart
  rw [Matrix.conjTranspose_submatrix]
  change ((A ⊗ₖ B)ᴴ).submatrix (Equiv.refl (X×Y)) (Fin.appendEquiv n m).symm *
    (A ⊗ₖ B).submatrix (Fin.appendEquiv n m).symm (Equiv.refl (X×Y)) = _
  rw [Matrix.submatrix_mul_equiv]
  simp only [Equiv.coe_refl,Matrix.submatrix_id_id,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,aIso,bIso,Matrix.one_kronecker_one]

private theorem orderedProductChart_twosided {n m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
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

private theorem probeAndHostTable_support {D I : Type*} [Fintype D] [Fintype I] [DecidableEq D]
    (J : Matrix (Fin b → Colour) D ℂ) (K : Matrix (Fin a → Colour) I ℂ)
    (A : Matrix I I ℂ) (s t : ℂ) :
    probeAndHostTable (s • (J*Jᴴ)) (t • (K*A*Kᴴ)) =
      (s*t) • (orderedProductChart J K * ((1 : Matrix D D ℂ) ⊗ₖ A) * (orderedProductChart J K)ᴴ) := by
  rw [orderedProductChart_twosided]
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

/-- Actual supported placements give the normalized exterior
mixed twirl on the same host, with no coefficient-field upgrade. -/
theorem exists_nativeMixedProbeChoi
    (kIso : Kᴴ*K = 1) (jIso : Jᴴ*J = 1)
    (G : MarkedRectangularOperator R host host (fun _ => 0) (fun _ => 0))
    (E : MarkedRectangularOperator R probe probe (fun _ => 0) (fun _ => 0))
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) (fun _ => 0) (fun _ => 0))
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
  obtain ⟨Q,qRead⟩ := exists_neutralProbeTwirl G E L mirror embed edge left right
  refine ⟨mul_ne_zero alphaLive cardLive,Q,?_⟩
  let V := Lbar * ((1 : Matrix D D ℂ) ⊗ₖ G₀) * Lbarᴴ
  have unitS : Sᴴ*S = 1 := orderedProductChart_isometry J K jIso kIso
  have combined : (L.table.map embed) * probeAndHostTable (E.table.map embed) (G.table.map embed) *
      (L.table.map embed)ᴴ = embed α • (T * V * Tᴴ) := by
    rw [readL,readE,readG,probeAndHostTable_support]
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
  rw [qRead,combined,orderedProductChart_twosided]
  have appended (x : Fin a → Colour) (z : Fin b → Colour) :
      (Fin.appendEquiv a b).symm (Fin.append x z) = (x,z) :=
    (Fin.appendEquiv a b).symm_apply_apply (x,z)
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,appended,← Finset.mul_sum]
  have cut := congrArg (fun M : Matrix (Fin a → Colour) (Fin a → Colour) ℂ => M y x)
    (traceSecondFactor_supported K J jIso V)
  have computed : traceSecondFactor V = (Fintype.card D : ℂ) • G₁ :=
    mixedProbeTwirlTrace_eq_choi A B U mass
  rw [computed,Matrix.mul_smul,Matrix.smul_mul] at cut
  change (∑ z, ((K ⊗ₖ J) * V * (K ⊗ₖ J)ᴴ) (y,z) (x,z)) =
    (Fintype.card D : ℂ) * (K * G₁ * Kᴴ) y x at cut
  rw [cut,← mul_assoc,show β = α * (Fintype.card D : P.field.K) from rfl,
    map_mul embed α (Fintype.card D : P.field.K),map_natCast]

end SymPlGH.TwoSorted.MarkedRectangularOperator
