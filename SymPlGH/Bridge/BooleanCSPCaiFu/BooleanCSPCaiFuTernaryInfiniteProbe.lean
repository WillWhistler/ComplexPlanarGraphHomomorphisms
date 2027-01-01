module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryDetZeroProductType

/-!
# The projective probe at infinity in the ternary pencil

The normalized probes `[1,a]` and `[1,b]`, together with the
projective probe `[0,1]`, are three pairwise independent unary
vectors when `a ≠ b`. The last probe reads the one slice, so its
binary determinant is the leading coefficient of the first-port
determinant quadratic. Two finite zeros and that leading zero force
all coefficient equations; the all-corner product theorem then
applies without introducing a third finite weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {K : Type} [Field K]

/-- Contract the first ternary port against the projective unary
`[0,1]`, retaining the original second and third port order. -/
def caiFuTernaryFirstInfiniteContraction
    (table : (Fin 3 → Fin 2) → K) :
    (Fin 2 → Fin 2) → K :=
  fun bits => table (Fin.cons 1 bits)

/-- Its determinant is exactly the leading coefficient in the
normalized first-port determinant quadratic. -/
theorem caiFuTernaryFirstInfiniteDet_eq_coeff2
    (table : (Fin 3 → Fin 2) → K) :
    caiFuTernaryFirstInfiniteContraction table ![0, 0] *
        caiFuTernaryFirstInfiniteContraction table ![1, 1] -
      caiFuTernaryFirstInfiniteContraction table ![0, 1] *
        caiFuTernaryFirstInfiniteContraction table ![1, 0] =
      caiFuTernaryFirstDetCoeff2 table := rfl

/-- Two distinct finite determinant zeros and the determinant
zero at `[0,1]` force all three polynomial coefficients to vanish. -/
theorem caiFuTernaryFirstDet_twoFinite_oneInfinite_coefficients
    (table : (Fin 3 → Fin 2) → K)
    (a b : K) (hab : a ≠ b)
    (ha : caiFuTernaryFirstDet table a = 0)
    (hb : caiFuTernaryFirstDet table b = 0)
    (hinfinite :
      caiFuTernaryFirstInfiniteContraction table ![0, 0] *
          caiFuTernaryFirstInfiniteContraction table ![1, 1] -
        caiFuTernaryFirstInfiniteContraction table ![0, 1] *
          caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0) :
    caiFuTernaryFirstDetCoeff0 table = 0 ∧
      caiFuTernaryFirstDetCoeff1 table = 0 ∧
      caiFuTernaryFirstDetCoeff2 table = 0 := by
  have hcoeff2 : caiFuTernaryFirstDetCoeff2 table = 0 := by
    rw [caiFuTernaryFirstInfiniteDet_eq_coeff2] at hinfinite
    exact hinfinite
  rw [caiFuTernaryFirstDet_quadratic] at ha hb
  have ha' : caiFuTernaryFirstDetCoeff0 table +
      caiFuTernaryFirstDetCoeff1 table * a = 0 := by
    simpa [hcoeff2] using ha
  have hb' : caiFuTernaryFirstDetCoeff0 table +
      caiFuTernaryFirstDetCoeff1 table * b = 0 := by
    simpa [hcoeff2] using hb
  have hdiff : (a - b) *
      caiFuTernaryFirstDetCoeff1 table = 0 := by
    calc
      _ = (caiFuTernaryFirstDetCoeff0 table +
            caiFuTernaryFirstDetCoeff1 table * a) -
          (caiFuTernaryFirstDetCoeff0 table +
            caiFuTernaryFirstDetCoeff1 table * b) := by ring
      _ = 0 := by rw [ha', hb']; ring
  have hcoeff1 : caiFuTernaryFirstDetCoeff1 table = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr hab)
  have hcoeff0 : caiFuTernaryFirstDetCoeff0 table = 0 := by
    simpa [hcoeff1] using ha'
  exact ⟨hcoeff0, hcoeff1, hcoeff2⟩

/-- Cai–Fu Lemma 7.3's determinant-zero branch when one of the
three independent first-port probes is `[0,1]`. The two finite
weights supply the product-type contractions needed at each port. -/
theorem caiFuTernaryFirstDet_twoFinite_oneInfinite_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hdetA : caiFuTernaryFirstDet table a = 0)
    (hdetB : caiFuTernaryFirstDet table b = 0)
    (hdetInfinite :
      caiFuTernaryFirstInfiniteContraction table ![0, 0] *
          caiFuTernaryFirstInfiniteContraction table ![1, 1] -
        caiFuTernaryFirstInfiniteContraction table ![0, 1] *
          caiFuTernaryFirstInfiniteContraction table ![1, 0] = 0)
    (hfirstA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table a)))
    (hfirstB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table b)))
    (hlastA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table a)))
    (hlastB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table b)))
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨hcoeff0, hcoeff1, hcoeff2⟩ :=
    caiFuTernaryFirstDet_twoFinite_oneInfinite_coefficients
      table a b hab hdetA hdetB hdetInfinite
  exact caiFuTernaryFirstDet_coefficients_productType
    P table a b hab hcoeff0 hcoeff1 hcoeff2
    hfirstA hfirstB hlastA hlastB hmiddleA hmiddleB

end SymPlGH.Bridge
