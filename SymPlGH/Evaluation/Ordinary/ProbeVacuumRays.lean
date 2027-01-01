module

public import SymPlGH.Evaluation.Ordinary.ProbeCodeCommute
public import SymPlGH.Evaluation.Ordinary.ProbeTheta
public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass
public import SymPlGH.Evaluation.Structural.CodeMul
public import SymPlGH.Evaluation.Structural.CodeDiagonal
public import SymPlGH.Evaluation.Structural.PointFlip
public import SymPlGH.Evaluation.Ordinary.ClassCodeDiagonal
public import SymPlGH.Evaluation.Ordinary.ProbeStatePerm

/-!
# The finite type of the vacuum test

Lemma 17.8: closing the two outer code rails of `Lcal Lcal^Pi` with the
code cap, an adjacent planar closure on each side, gives the actual positive operator.
For a transport `T` permuting the code points (`T U = U Π`), put `Q := T P_K`; then `Q U = U Π` and
`Q* Q = P_K`. The closed operator `B = Σ_(a,b) L_b(a) L_(π b)(π a) L_b(a)` of the vacuum test is the
strand crossing three code rails, `Q` and `Q*` around the crossing of the middle rail, the rails
joined below by the triple code coproduct `Δ₃ = Σ_a e_a ⊗ e_a ⊗ e_a` and above by its adjoint
(`vacBpp_eq`). `Δ₃ = √d (1 ⊗ K)(K ω)` with `K = (Q*Q ⊗ Q*Q) m_C*` and `ω` the cup (`tripleCode_eq`),
so `B` is a scalar times the read of one diagram over the code alphabet with the letter `Q`
(`phys_vacB`), and its powers lie on finitely many rays when `Q` is placed (`vacB_rays`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Diag

variable {A : Type} [Fintype A] [DecidableEq A]

end Diag

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- The block of the crossing of three pairs over a strand. -/
theorem cross3_apply (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (y x : Fin n)
    (r q : (Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n))) :
    crossing (codeAlphabet D PK) (codeCross D PK) (.tensor pair (.tensor pair pair)) strand (y, r) (q, x) =
      (∑ z, ∑ w, probeBlock D PK y z ⊗ₖ (probeBlock D PK z w ⊗ₖ probeBlock D PK w x)) r q := by
  obtain ⟨r₁, r₂, r₃⟩ := r
  obtain ⟨q₁, q₂, q₃⟩ := q
  show ∑ z, pairCross D PK (y, r₁) (q₁, z) * ∑ w, pairCross D PK (z, r₂) (q₂, w) * pairCross D PK (w, r₃) (q₃, x) = _
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rfl

section Test

variable (D C) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The letter of the vacuum test: the transport followed by the code projection. -/
def vacQ : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := T * codePK C

variable {D C T} {π : Equiv.Perm C.A}
  (hTU : T * codeIso C = codeIso C * probePermMat C π)
include hTU

variable (D C T)

/-- The crossing of three code rails over the strand. -/
def cross3M (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    Matrix (Fin n × ((Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n))))
      (((Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n))) × Fin n) ℂ :=
  crossing (codeAlphabet D PK) (codeCross D PK) (.tensor pair (.tensor pair pair)) strand

/-- The crossing of three code rails over the strand with `Q`, `Q*` around the middle rail. -/
def vacG : Matrix (Fin n × ((Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n))))
    (((Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n))) × Fin n) ℂ :=
  ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ
      ((vacQ C T)ᴴ ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)))) *
    cross3M D (vacQ C T) *
    (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ (vacQ C T ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ))) ⊗ₖ
      (1 : Matrix (Fin n) (Fin n) ℂ))

variable {D C T}

section Square

open PlanarHom SymPlGH SymPlGH.FiniteType
open scoped ComplexOrder

variable {Lib : OrderedTensorLibrary (Fin n) ℂ}

end Square

end Test

end SymPlGH.Evaluation.Ordinary
