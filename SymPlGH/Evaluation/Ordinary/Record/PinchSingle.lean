module

public import SymPlGH.Evaluation.Ordinary.Record.PinchMain

/-!
# The code-natural presentation of the value of the single vertex

See Section 17. The single vertex
consumes one line, the even line of degree zero, read at the even representative `N` of its residue:
its field state is proportional to the class sizes. The counit of the strand is a generated costate
that does not vanish on it, so the value `q` of the single vertex is a nonzero multiple of the
counit applied to the field state (`pinchPresentation_single`). With the nonempty walks
(`pinchPresentation_nonempty`) this gives the presentation of every input (`pinchPresentation`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement
open OrderedCoordinateMatrix Matrix
open scoped Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)
  {N r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- The moments at a period are the class sizes. -/
theorem liftMoment_period (hper : ∀ x, Lf.rowPhase x ^ N = 1) (a : Fin Lf.order) :
    liftMoment Lf a N = Lf.rowSize := by
  unfold liftMoment
  simp only [hper, ite_self]
  rw [← Lf.row_card a, Fintype.card_subtype, Finset.sum_boole]

/-- The counit of the strand beside the empty word: a generated costate. -/
theorem counitCol_mem :
    ((unitMatrix (n := Lf.order))ᴴ * ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit)) ∈
      (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan
        (.tensor (.letter ()) .empty) .empty :=
  (codeAlphabet _ _).read_mem (.comp (.unitR (.letter ())) (.adjoint (.gen (Sum.inl StructuralGen.unit))))

/-- The counit column applied to `v` is the sum of the entries of `v`. -/
theorem counitCol_apply (v : Fin Lf.order × Unit → ℂ) :
    (((unitMatrix (n := Lf.order))ᴴ * ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit)) *ᵥ v) () =
      ∑ x, v (x, ()) := by
  rw [← Matrix.mulVec_mulVec, ofEquiv_mulVec']
  simp [Matrix.mulVec, dotProduct, unitMatrix, Matrix.conjTranspose_apply]

/-- **The state of an even line letter with nonvanishing moments** is the even line on the
strand. -/
theorem lineLetterPass_even (ℓ : LineLetter N) (hW : ∃ a, liftMoment Lf a ((ℓ.1 : ℕ) + N) ≠ 0)
    (hd : Even ((ℓ.1 : ℕ) + N)) :
    (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word = .letter () ∧
      HEq (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state (evenLineT Lf ((ℓ.1 : ℕ) + N)) := by
  unfold lineLetterPass
  rw [dite_eq_left_of_eq_true (eq_true hW), dite_eq_left_of_eq_true (eq_true hd)]
  exact ⟨rfl, HEq.rfl⟩

/-- **The single line of degree zero has a generated costate not vanishing on it.** -/
theorem single_costate (hN : 0 < N) (hNe : Even N) (hper : ∀ x, Lf.rowPhase x ^ N = 1)
    {E : Matrix (Fin Lf.order × Fin Lf.order) (Fin Lf.order × Fin Lf.order) ℂ}
    (hgen : ∀ {X Y : Word Unit} {g : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) Y)
        (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) X) ℂ},
      g ∈ (codeAlphabet (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))).homSpan X Y →
        ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E g) :
    ∀ a' : CompiledLetter N, a' = .line (residue hN 0) false →
      ∃ Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
          (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
            (.tensor (physWordOf Lf hdiag scale frt hr₀ hrh₀ hW₀ a') .empty)) ℂ,
        ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
        (Dc *ᵥ fun z => physVec Lf hdiag scale frt hr₀ hrh₀ hW₀ a' ⟨0, Lf.order_pos⟩ z.1 * 1) () ≠ 0 := by
  rintro a' rfl
  have hr : ((residue hN 0 : Fin N) : ℕ) = 0 := Nat.zero_mod N
  have hd : Even (((residue hN 0 : Fin N) : ℕ) + N) := by rw [hr, zero_add]; exact hNe
  have hmom : ∀ a, liftMoment Lf a (((residue hN 0 : Fin N) : ℕ) + N) = Lf.rowSize := by
    intro a; rw [hr, zero_add]; exact liftMoment_period Lf hper a
  have hW : ∃ a, liftMoment Lf a (((residue hN 0 : Fin N) : ℕ) + N) ≠ 0 :=
    ⟨⟨0, Lf.order_pos⟩, by rw [hmom]; exact_mod_cast Lf.rowSize_pos.ne'⟩
  show ∃ Dc : Matrix (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) .empty)
      (cI (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt)))
        (.tensor (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (residue hN 0, false)).word .empty)) ℂ,
      ProjPasses (triangleDataOfLift Lf hdiag) (codePK (codeAtomsOf (liftCodeModel Lf frt))) E Dc ∧
      (Dc *ᵥ fun z => (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (residue hN 0, false)).state z.1 * 1) () ≠ 0
  have hcase := lineLetterPass_even Lf hdiag scale frt hr₀ hrh₀ hW₀ (residue hN 0, false) hW hd
  generalize lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (residue hN 0, false) = LP at hcase ⊢
  obtain ⟨Y, t, σ, hp⟩ := LP
  obtain ⟨hY, ht⟩ := hcase
  subst hY
  have ht' := eq_of_heq ht
  subst ht'
  refine ⟨(unitMatrix (n := Lf.order))ᴴ * ofEquiv (Equiv.prodUnique (Fin Lf.order) Unit),
    hgen (counitCol_mem Lf hdiag frt), ?_⟩
  refine (counitCol_apply Lf _).trans_ne ?_
  have hpos := evenLineNorm_pos Lf hW
  have hs : ((Real.sqrt (evenLineNorm Lf (((residue hN 0 : Fin N) : ℕ) + N)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have e : ∀ x : Fin Lf.order, evenLineT Lf (((residue hN 0 : Fin N) : ℕ) + N) x * 1 =
      ((Real.sqrt (evenLineNorm Lf (((residue hN 0 : Fin N) : ℕ) + N)) : ℝ) : ℂ)⁻¹ * Lf.rowSize := by
    intro x; rw [mul_one, evenLineT, hmom]
  show ∑ x : Fin Lf.order, evenLineT Lf (((residue hN 0 : Fin N) : ℕ) + N) x * 1 ≠ 0
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  refine mul_ne_zero (by exact_mod_cast Lf.order_pos.ne') (mul_ne_zero (inv_ne_zero hs) ?_)
  exact_mod_cast Lf.rowSize_pos.ne'

end SymPlGH.Evaluation.Ordinary.TypedRecord
