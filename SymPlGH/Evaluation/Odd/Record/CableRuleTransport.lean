module

public import SymPlGH.Evaluation.Odd.Record.OBimodFrame
public import SymPlGH.Evaluation.Odd.Record.BendTrace
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners

/-!
# The projection rule read at the unit, and its transport along isometries (Section 15)

Lemma 15.16 (in its proof, an `A`-bimodule projection on `F_A(T)` is a `K'`-bimodule projection of this
realisation, to which the projection rule applies, and transporting back through the two free presentations gives the
identity over `A`), Lemma 13.25 (the tensor rule).

* `matrix_natural_transport`: **naturality transfers back along an isometry**: if a map `C` is carried by `σs`, `σt`
  (`σtᴴ σt = 1`) to a map `C′`, and maps `Q`, `P` to `Q′`, `P′`, then `C′ Q′ = P′ C′` gives `C Q = P C`;
* `RecordDatum.eq_of_atUnit_map`: two left-linear opened maps with equal values at the unit, read in `ℂ`, are equal;
* `RecordDatum.cable_natural_of_atUnit`: the naturality of a cable `C` of a host `h` through a word `u` for a map `J`
  of `u` from the identity of the values at the unit, read in `ℂ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **Naturality transfers back along an isometry** (Lemma 15.16: transporting back through the two free
presentations): when `C′ σs = σt C`, `σs Q = Q′ σs`, `σt P = P′ σt` and `σtᴴ σt = 1`, the square `C′ Q′ = P′ C′`
gives `C Q = P C`. -/
theorem matrix_natural_transport {S T S' T' : Type} [Fintype S] [Fintype T] [Fintype S'] [Fintype T']
    [DecidableEq T] {C : Matrix T S ℂ} {Q : Matrix S S ℂ} {P : Matrix T T ℂ} {C' : Matrix T' S' ℂ}
    {Q' : Matrix S' S' ℂ} {P' : Matrix T' T' ℂ} {σs : Matrix S' S ℂ} {σt : Matrix T' T ℂ} (hσ : σtᴴ * σt = 1)
    (hC : C' * σs = σt * C) (hQ : σs * Q = Q' * σs) (hP : σt * P = P' * σt) (h' : C' * Q' = P' * C') :
    C * Q = P * C := by
  have key : σt * (C * Q) = σt * (P * C) := by
    calc σt * (C * Q) = C' * σs * Q := by rw [← Matrix.mul_assoc, hC]
      _ = C' * Q' * σs := by rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc]
      _ = P' * (C' * σs) := by rw [h', Matrix.mul_assoc]
      _ = σt * (P * C) := by rw [hC, ← Matrix.mul_assoc, ← hP, Matrix.mul_assoc]
  calc C * Q = σtᴴ * σt * (C * Q) := by rw [hσ, Matrix.one_mul]
    _ = σtᴴ * σt * (P * C) := by rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc]
    _ = P * C := by rw [hσ, Matrix.one_mul]

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Two left-linear opened maps with equal values at the unit, read in `ℂ`, are equal.** -/
theorem eq_of_atUnit_map {u v : List (Fin R.letters)} {f g : R.OMap u v} (hf : R.LeftLinear f)
    (hg : R.LeftLinear g)
    (h : (atUnit (R.regAlgebra laws) f).map L.complexEmbedding =
      (atUnit (R.regAlgebra laws) g).map L.complexEmbedding) :
    f = g := by
  rw [R.eq_leftExtend_atUnit laws hf, R.eq_leftExtend_atUnit laws hg,
    Matrix.map_injective (RingHom.injective L.complexEmbedding) h]

/-- **The naturality of a cable read at the unit** (Section 15): a left-linear cable `C` of a host `h` through a word
`u` is natural for a map `J` of `u` when the values at the unit, read in `ℂ`, satisfy the square. -/
theorem cable_natural_of_atUnit {h u : List (Fin R.letters)} {C : R.OMap (h ++ u) (u ++ h)} (hC : R.LeftLinear C)
    (J : R.OMap u u)
    (hsq : (atUnit (R.regAlgebra laws) C).map L.complexEmbedding *
        (atUnit (R.regAlgebra laws) (otensor laws (oid laws h) J)).map L.complexEmbedding =
      (atUnit (R.regAlgebra laws) (otensor laws J (oid laws h))).map L.complexEmbedding *
        (atUnit (R.regAlgebra laws) C).map L.complexEmbedding) :
    ocomp laws C (otensor laws (oid laws h) J) = ocomp laws (otensor laws J (oid laws h)) C := by
  refine eq_of_atUnit_map laws (leftLinear_ocomp_of_left laws hC _)
    (leftLinear_ocomp_of_left laws (leftLinear_otensor laws _ _) _) ?_
  rw [atUnit_ocomp, atUnit_ocomp, Matrix.map_mul, Matrix.map_mul]
  exact hsq

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
