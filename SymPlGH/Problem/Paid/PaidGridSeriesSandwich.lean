module

public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Problem.GridMomentSandwich

/-!
# Series sandwiching by a paid grid equality

Each series composition uses the same prescribed shore.
The complete paid roster survives both substitutions, including
the middle interaction and the equality needed for further reads.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.PrescribedDomains
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {K : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}

/-- The two series substitutions realizing (E,Q,E) on a fixed
shore, acting on a whole placed graph language. -/
def appendGridSeriesSandwichStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q)) (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (equal selected : Fin b) (tag : Fin dt) (placed : B equal tag tag) (selectedPlaced : B selected tag tag) :
    let P (x y : Fin dt) := x = tag ∧ y = tag
    let first := restrictedSeriesTable (M equal) (M selected) (D tag)
    let final := restrictedSeriesTable first (M equal) (D tag)
    let B' := appendOne (appendOne B P) P
    let M' := appendOne (appendOne M first) final
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B' T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph B' T g} => totalEvaluation M' (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} => totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let P (x y : Fin dt) := x = tag ∧ y = tag
  let first := restrictedSeriesTable (M equal) (M selected) (D tag)
  let A := appendOne M first
  let C := appendOne B P
  let top := Fin.last b
  have newTag : C top tag tag := by simp [C,P,top,appendOne_aux]
  have oldTag : C (equal.castAdd 1) tag tag := by simpa only [C,appendOne_old] using placed
  have payFirst := restrictedSeriesAppendStructuredFiniteQuery basis M U D B T equal selected tag tag tag
    placed selectedPlaced
  have payLast := restrictedSeriesAppendStructuredFiniteQuery basis A U D C T top
    (equal.castAdd 1) tag tag tag newTag oldTag
  rw [show A top = first from appendOne_aux _ _,show A (equal.castAdd 1) = M equal from appendOne_old _ _ _] at payLast
  exact payFirst.comp payLast

omit [Algebra ℚ K] in
/-- The exact series table agrees with multiplication on the
physical prescribed domain, after any fixed field embedding. -/
theorem mapRestrictedSeriesTable_eq_mul {L : Type} [Field L]
    (φ : K →+* L) (D : Set (Fin q)) (U V : Matrix (Fin q) (Fin q) K)
    (U' V' : Matrix D D L)
    (readU : ∀ x y : D, φ (U x.val y.val) = U' x y)
    (readV : ∀ x y : D, φ (V x.val y.val) = V' x y)
    (x y : D) :
    φ (restrictedSeriesTable U V D x.val y.val) = (U' * V') x y := by
  rw [restrictedSeriesTable_apply,map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun a _ => by rw [map_mul,readU,readV])

/-- The uniform positive amplitude may be taken outside the sum
over precisely the active component characters. -/
theorem gridCharacterSum_eq_active {A : Type} [Fintype A] {d : ℕ}
    (coef : A → ℂ) (h : A → PlanarHom.Boolean.Cube d) (L : ℝ)
    (amplitude : ∀ a, coef a ≠ 0 → ‖coef a‖ ^ 2 = L)
    (s t : PlanarHom.Boolean.Cube d) :
    (∑ a : A, ((‖coef a‖ ^ 2 : ℝ) : ℂ) * (PlanarHom.Boolean.character (h a) s : ℂ) *
      (PlanarHom.Boolean.character (h a) t : ℂ)) =
        (L : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => coef a ≠ 0),
          (PlanarHom.Boolean.character (h a) s : ℂ) * (PlanarHom.Boolean.character (h a) t : ℂ) := by
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases live : coef a ≠ 0
  · rw [ite_eq_left live,amplitude a live,mul_assoc]
  · simp [not_ne_iff.mp live]

end SymPlGH.TwoSorted
