module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperBlockState
public import SymPlGH.Algebra.SuperStar.SuperMatrixUnitsTyped

/-!
# The even matrix units of the blocks of queer type as states of the strand

Lemmas 17.19 and 17.27 (type Q).

A finite super star algebra with an odd involution has as many even as odd coordinates: the multiplication by the
involution carries each side of the parity injectively into the other (`card_even_eq_odd_of_oddInvolution`). At super
points with blocks of queer type the even matrix units of the blocks (`exists_queerStarMatrixUnits`) are matrix units of
the neutral algebra as states of the strand whose diagonal sums are the block states (`exists_queerStateUnits`, as
`stateMatrixUnits_of_blocks` at the even case), and the block states are fixed by both stars of the strand
(`superBlockState_starState`, `superBlockState_starStateR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix

/-! ## As many even as odd coordinates -/

section Count

variable {A : FinSuperStarAlgebra} {c : Fin A.N → ℂ} (hc : A.γ *ᵥ c = -c) (hcc : A.mul c c = A.u)

end Count

/-! ## The matrix units and the block states at super points -/

section Units

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)}
  {fo : Q} {m m' : ℕ} {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {V : Fin m' → (fo ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  (htot : Pr = ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j)
  (h₁f : ∀ g : 𝟙_ Q ⟶ fo, g = 0)
  (horthU : ∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
  {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (hee : ∀ i j, (λ_ (𝟙_ Q)).inv ≫ (U i ⊗ₘ U j) ≫ mulReadA P words R = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
  (hη : unitReadA P words R = ∑ k, e (.inl k) • U k)
  {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ)
  (hmulA : ∀ x y k, A.mul x y (eqv k) = ∑ a, ∑ b, s * M a b k * x (eqv a) * y (eqv b))
  (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => 0) (fun _ => 1) k) * x (eqv k))
  (hu : ∀ k, A.u (eqv (.inl k)) = s⁻¹ * e (.inl k))
  (hst : ∀ x a, A.sstar x (eqv a) =
    (star s * s⁻¹) * ∑ b, (∑ k, e (.inl k) * star (M a b (.inl k))) * star (x (eqv b)))
  {D : ℕ} {gr : Fin D → (R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  (horthG : ∀ t s, t ≠ s → gr t ≫ gr s = 0) (hadj : ∀ t, d.adjoint (gr t) = gr t) (htotG : ∑ t, gr t = 𝟙 _)
  {mulIdx : Fin D → Fin D → Fin D} (hmul : GradedMulR P words R gr mulIdx)
  {t₀ : Fin D} (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k)
  (hunit : unitReadA P words R ≫ gr t₀ = unitReadA P words R)
  (hgt : gr t₀ = Pr) (hU : ∀ i, U i ≫ Pr = U i)

include htot h₁f horthU hee hη hmulA hγ hu hst horthG hadj htotG hmul hl hr hunit hgt hU in
/-- **Matrix units of the neutral algebra of queer type as states of the strand** (Lemma 17.27, type
Q; Lemma 17.19): when every graded block of the coordinate superalgebra has dimension `2 B²`, the even matrix units of
the blocks give matrix units of the neutral algebra with coordinates in the even points, the diagonal ones of a
block summing to its block state and being the even diagonal units of the blocks. -/
theorem exists_queerStateUnits (hs : s ≠ 0) (Zb : A.EvenBlocks) {B : ℕ} (hB : 0 < B)
    (hk : ∀ l, Zb.k l = 2 * B ^ 2) :
    ∃ cc : Fin Zb.r × Fin B × Fin B → Fin m → ℂ,
      StateMatrixUnits P words R (fun i p q => coordPt U (cc (i, p, q))) ∧
        (∀ l, ∑ p, coordPt U (cc (l, p, p)) = coordPt U (fun n => s * Zb.z l (eqv (.inl n)))) ∧
        ∃ Du : FinSuperStarAlgebra.SuperDiagonalUnits A Zb B,
          ∀ l p, cc (l, p, p) = fun i => s * Du.y l p (eqv (.inl i)) := by
  obtain ⟨c, hcS, hev, hdiag, Du, hDu⟩ := FinSuperStarAlgebra.exists_queerStarMatrixUnits Zb hB hk
  refine ⟨fun ipq n => s * c ipq.1 ipq.2.1 ipq.2.2 (eqv (.inl n)), ?_, fun l => ?_,
    ⟨Du, fun l p => funext fun i => by rw [hDu]⟩⟩
  · have h := stateMatrixUnits_superEvenPt (htot := htot) (h₁f := h₁f) (horthU := horthU) (hee := hee) (hη := hη)
      (hmulA := hmulA) (hγ := hγ) (hu := hu) (hst := hst) (horthG := horthG) (hadj := hadj) (htotG := htotG)
      (hmul := hmul) (hl := hl) (hr := hr) (hunit := hunit) (hgt := hgt) (hU := hU) eqv s hs hcS.mul hcS.star
      hcS.sum hev
    have e : (fun i p q => coordPt U (fun n => s * c i p q (eqv (.inl n)))) =
        fun l p q => superEvenPt U eqv s (c l p q) := by
      funext i p q
      rw [superEvenPt_eq_coordPt]
    simp only
    rw [e]
    exact h
  · rw [← map_sum]
    congr 1
    funext n
    rw [Finset.sum_apply, ← Finset.mul_sum, ← hdiag l, Finset.sum_apply]

include htot h₁f horthU hee hη hmulA hγ hu hst horthG hadj htotG hmul hl hunit hgt hU in
/-- **The left star of the strand fixes the block states** at super points. -/
theorem superBlockState_starState (hs : s ≠ 0) (Zb : A.EvenBlocks) (l : Fin Zb.r) :
    starState P words R (coordPt U (fun n => s * Zb.z l (eqv (.inl n)))) =
      coordPt U (fun n => s * Zb.z l (eqv (.inl n))) := by
  rw [← superEvenPt_eq_coordPt, starState_superEvenPt (htot := htot) (h₁f := h₁f) (horthU := horthU) (hee := hee)
    (hη := hη) (hmulA := hmulA) (hγ := hγ) (hu := hu) (hst := hst) (horthG := horthG) (hadj := hadj)
    (htotG := htotG) (hmul := hmul) (hl := hl) (hunit := hunit) (hgt := hgt) (hU := hU) eqv s hs (Zb.central l).1,
    Zb.sa l]

include htot h₁f horthU hee hη hγ hst horthG hadj htotG hmul hr hunit hgt hU in
/-- **The right star of the strand fixes the block states** at super points. -/
theorem superBlockState_starStateR (hs : s ≠ 0) (Zb : A.EvenBlocks) (l : Fin Zb.r) :
    starStateR P words R (coordPt U (fun n => s * Zb.z l (eqv (.inl n)))) =
      coordPt U (fun n => s * Zb.z l (eqv (.inl n))) := by
  rw [← superEvenPt_eq_coordPt, starStateR_superEvenPt (htot := htot) (h₁f := h₁f) (horthU := horthU) (hee := hee)
    (hη := hη) (hγ := hγ) (hst := hst) (horthG := horthG) (hadj := hadj) (htotG := htotG) (hmul := hmul) (hr := hr)
    (hunit := hunit) (hgt := hgt) (hU := hU) eqv s hs (Zb.central l).1, Zb.sa l]

end Units

end SymPlGH.Evaluation.Ordinary.Palette
