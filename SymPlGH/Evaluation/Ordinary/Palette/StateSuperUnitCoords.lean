module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockData
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutCoreTagFamilies
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CoordBasis

/-!
# The coordinates of the even matrix units at the graded blocks are invertible

Lemma 17.27 (type Q: an even basis of each eigenspace), Lemma 17.19.
Let `f_{lpq} = Σ_n c_{lpq}(n) U_n` be matrix units of the blocks with coordinates in orthonormal even points `U`, whose
diagonal sums are the block states of graded blocks without odd coordinates. A combination of the units reads off one
coefficient between two diagonal units, and no unit vanishes since no block unit does, so the coordinates are linearly
independent (`evenUnitCoords_linearIndependent`). When there are as many units as even points (`card_evenUnits`: for
blocks of total dimension `2 B²` and as many odd as even coordinates, as at the blocks of type Q; `card_evenUnits_even`:
for blocks of dimension `B²` without odd coordinates), the coordinates have a two-sided inverse
(`evenUnitCoords_inverse`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open Matrix SymPlGH.Algebra.SuperStar FinSuperStarAlgebra

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horth : PointsOrth R U) {A : FinSuperStarAlgebra} (Zb : A.EvenBlocks) (e : Fin m ⊕ Fin m' ≃ Fin A.N)
  (hodd : ∀ l j, Zb.z l (e (.inr j)) = 0) {s : ℂ} (hs : s ≠ 0) {B : ℕ}
  {cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ}
  (hf : StateMatrixUnits P words R fun i p q => coordPt U (cc (i, p, q)))
  (hblk : ∀ l, ∑ p, coordPt U (cc (l, p, p)) = superBlockState Zb e U s l)

include horth hodd hs hf hblk in
/-- **The coordinates of the even matrix units at the graded blocks are linearly independent.** -/
theorem evenUnitCoords_linearIndependent : LinearIndependent ℂ cc := by
  have h1 := reading_unit_ne_zero R
  have hne : ∀ i, ∑ p, coordPt U (cc (i, p, p)) ≠ 0 := fun i h0 => by
    rw [hblk i, superBlockState] at h0
    have h := coordPt_injective horth h1 (h0.trans (map_zero (coordPt U)).symm)
    apply Zb.ne i
    funext k
    obtain ⟨n | j, rfl⟩ := e.surjective k
    · have hn := congrFun h n
      simp only [Pi.zero_apply, mul_eq_zero, hs, false_or] at hn
      exact hn
    · exact hodd i j
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  obtain ⟨i, p, q⟩ := t
  have hsum : ∑ x : Fin Zb.r × Fin B × Fin B, g x • coordPt U (cc (x.1, x.2.1, x.2.2)) =
      coordPt U (∑ x : Fin Zb.r × Fin B × Fin B, g x • cc x) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
  have hz := hf.sandwich_sum g i p q
  rw [hsum, hg, map_zero, prodStates_zero_left, prodStates_zero_right] at hz
  exact (smul_eq_zero.mp hz.symm).resolve_right (hf.ne_zero hne i p q)

include horth hodd hs hf hblk in
/-- **The coordinates of the even matrix units at the graded blocks have a two-sided inverse** when there are as many
units as even points. -/
theorem evenUnitCoords_inverse (hcard : Fintype.card (Fin Zb.r × Fin B × Fin B) = m) :
    ∃ D : Fin m → Fin Zb.r × Fin B × Fin B → ℂ, (∀ t w, ∑ n, cc t n * D n w = if t = w then 1 else 0) ∧
      ∀ l n, ∑ t, D l t * cc t n = if l = n then 1 else 0 :=
  exists_inverse_coords cc (evenUnitCoords_linearIndependent horth Zb e hodd hs hf hblk) hcard

/-- **As many even matrix units as even points** at blocks of total dimension `2 B²` with as many odd as even
coordinates. -/
theorem card_evenUnits {A' : FinSuperStarAlgebra} (Z : A'.EvenBlocks) (e' : Fin m ⊕ Fin m' ≃ Fin A'.N)
    (hk : ∀ l, Z.k l = 2 * B ^ 2) (hmm : m = m') : Fintype.card (Fin Z.r × Fin B × Fin B) = m := by
  have h := Z.sum_k_eq_dim
  have hN : A'.N = m + m' := by simpa using (Fintype.card_congr e').symm
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  simp only [Fintype.card_prod, Fintype.card_fin]
  subst hmm
  refine Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) ?_
  calc 2 * (Z.r * (B * B)) = Z.r * (2 * B ^ 2) := by ring
    _ = m + m := h.trans hN
    _ = 2 * m := by ring

end SymPlGH.Evaluation.Ordinary.Palette
