module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionTypedBlocks

/-!
# The graded-block data of super points of the read strand

See Section 17.

Super points of the read strand carry the data of the graded blocks of their coordinate superalgebra in the form of the
even points: the even points are orthonormal and carry the read product and unit in the even coordinates
(`SuperPoints.pointsOrth_even`, `SuperPoints.mulCoords_even`, `SuperPoints.unitCoords_even`); the product of the
coordinate superalgebra is special, its graded blocks have no odd coordinates, and its product and unit on the even
coordinates are the rescaled coordinates `s M`, `s⁻¹ e` (`SuperPoints.blockData_of_read`); the blocks have one
dimension `μ B²` with `μ ∈ {1, 2}` and `B > 0` (`SuperPoints.exists_blockDim_of_read`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e)

include hP in
/-- **The even super points are orthonormal.** -/
theorem SuperPoints.pointsOrth_even : PointsOrth R U :=
  (superPointsOrth_of_smul hP.orthU hP.orthV).even

include hP in
/-- **The even super points carry the read product in the even coordinates.** -/
theorem SuperPoints.mulCoords_even : MulCoords R U (fun k ab => M (.inl ab.1) (.inl ab.2) (.inl k)) := fun a b k => by
  have hM : SuperMulCoords d U Wo ε (strandMulRead R) M :=
    superMulCoords_of_closure (superPointsOrth_of_smul hP.orthU hP.orthV) hP.ee hP.eo hP.oe hP.oo
  have h := hM.ee a b k
  simp only [GeneratedReading.tensorPoint, OpenedPoints.tensorPt, Category.assoc] at h ⊢
  exact h

include hP in
/-- **The even super points carry the read unit in the even coordinates.** -/
theorem SuperPoints.unitCoords_even : UnitCoords R U (fun k => e (.inl k)) := fun n => by
  have h := congrArg (· ≫ d.adjoint (U n)) hP.unit
  simp only [Preadditive.sum_comp, Linear.smul_comp, (superPointsOrth_of_smul hP.orthU hP.orthV).even,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  simpa only [unitReadA, Category.assoc] using h

/-- **The graded-block data of the coordinate superalgebra of super points of the read strand**
(Section 17): its product is special, its graded blocks have no odd coordinates, and its product and unit on the even
coordinates are `s M` and `s⁻¹ e`. -/
theorem SuperPoints.blockData_of_read {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) :
    (hP.coordAlgebra eqv s laws hn).m * (hP.coordAlgebra eqv s laws hn).mᴴ = 1 ∧
      (∀ l j, Zb.z l (eqv (.inr j)) = 0) ∧
      (∀ k a b, s • M (.inl a) (.inl b) (.inl k) =
        (hP.coordAlgebra eqv s laws hn).m (eqv (.inl k)) (eqv (.inl a), eqv (.inl b))) ∧
      (∀ k, s⁻¹ • e (.inl k) = (hP.coordAlgebra eqv s laws hn).u (eqv (.inl k))) := by
  refine ⟨hP.coordAlgebra_special eqv s laws hn, fun l j => ?_,
    fun k a b => hP.coordAlgebra_even_mul eqv s laws hn k a b,
    fun k => by rw [hP.coordAlgebra_u eqv s laws hn, smul_eq_mul]⟩
  have h := hP.coordAlgebra_γ eqv s laws hn (Zb.z l) (.inr j)
  rw [(Zb.central l).1] at h
  have h1 : SymPlGH.Algebra.Super.sgn (GeneratedReading.ptPar (m := m) (m' := m') (.inr j)) = -1 := by
    simp [SymPlGH.Algebra.Super.sgn, GeneratedReading.ptPar]
  rw [h1] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **The graded blocks of super points of the read strand have one dimension** `μ B²` with `μ ∈ {1, 2}` and `B > 0`
Lemmas 17.19 and 17.27. -/
theorem SuperPoints.exists_blockDim_of_read {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) {c₀ : ℂ}
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj d U Wo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips U Wo (strandCrossRead R)) (hscale : pzScale P * c₀ ^ 20 = s * star s)
    (h1 : 𝟙 (𝟙_ Q) ≠ 0) (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) :
    ∃ μ B : ℕ, (μ = 1 ∨ μ = 2) ∧ 0 < B ∧ (∀ l, Zb.k l = μ * B ^ 2) ∧ μ * B ^ 2 ≠ 0 := by
  obtain ⟨μ, B, -, hμ12, hB, hk, -, -⟩ :=
    SuperPoints.exists_typedDiagonalUnits_of_read R hP eqv hs laws hn hf0 hε hpin hc₀ hX hscale h1 Zb
  refine ⟨μ, B, hμ12, hB, hk, ?_⟩
  rcases hμ12 with rfl | rfl <;> positivity

end SymPlGH.Evaluation.Ordinary.Palette
