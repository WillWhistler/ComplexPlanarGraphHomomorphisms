module

public import SymPlGH.Evaluation.Odd.Fine.ReaderLaws
public import SymPlGH.Evaluation.Odd.Fine.CarrierLetter
public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Fine.BalRead

/-!
# The opened strand of a carrier with a reader at a passing component

Lemma 15.16 (the opened readers `Π_k` are orthogonal projections on
`F(D)` with sum `I`, and `F(μ)(Π_a ⊗ I)F(μ)^* = I / s`), Lemma 13.19 and Sections 15 and 42 (the
opened grades of the code on the
strand).

For any code family with a slot resolution at full width, a family of carriers with the carrier
column law and the row unit, passed by a component, the opened COPY letters of the carriers
(`carrierLetterData`) are the letters of a balanced word category over the corner (`readerLetters`).
Given a reader of one code on the carrier of a designated letter `a₀`, the opened COPY letter at `a₀`
is a special dagger Frobenius algebra of that category (`readerAlgebra`). The opened readers at the slots of the code
(`actionReader … (slotIdem …) ρ`) compress to endomorphisms of the letter (`readerProj`): self-adjoint,
orthogonal and summing to the identity (`readerProj_adjoint`, `readerProj_mul`, `readerProj_sum`),
and, when the reader satisfies the exposed row `Δ^*(ρ_x ⊗ 1)Δ = I / s` on the carrier, the opened
exposed row holds (`readerProj_exposed`). With the closure, the vacuum row, the unit in the vacuum
reader and the finite rays of the three tables at the component, the opened strand is a strand
component (`readerStrandComponent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record SymPlGH.Evaluation.Symmetric
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Pair.BalObj
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)


variable {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (P : ∀ a, F.Carrier (Y a)) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (hV : CornerData R.refAlg V)
  (hp : V * Vᴴ ∈ R.refAlg) (hM : ∀ a t, CarrierMagic ((P a).pass t))
  (hU : ∀ a t, CarrierRowUnit ((P a).pass t))
  (pass : ∀ a, PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P a) sort R.ι) (V * Vᴴ))

/-- The opened COPY letters of the carriers at the component. -/
abbrev readerLetters : L → OpenedLetterData R.specialDaggerFrobenius R.unitValue_eq_leftTrace hV hp :=
  fun a => carrierLetterData R (P a) hV hp (hM a) (hU a) (pass a)

variable (a₀ : L) {s₀ : σ} (ρ : F.Reader (P a₀) s₀)

/-- **The opened strand at the component**: the opened COPY letter of the designated carrier, a
special dagger Frobenius algebra of the balanced word category over the corner. -/
abbrev readerAlgebra :
    FrobeniusAlgebra (BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))) :=
  openedFrobeniusAlgebra (readerLetters R P hV hp hM hU pass) a₀

/-- The slot readers of a carrier commute with the letter actions. -/
theorem carrierSlotReader_commutes (i : Fin (F.slotCount sort s₀)) :
    OpenedLetterData.Commutes (readerLetters R P hV hp hM hU pass) a₀ (carrierSlotReader R (P a₀) ρ i) where
  left T hT := actionReader_left_comm R.specialDaggerFrobenius _ _ hT
  right T := by
    change carrierSlotReader R (P a₀) ρ i * openedRight _ R.unitCol (F.compPass (P a₀) sort R.ι) T =
      openedRight _ R.unitCol (F.compPass (P a₀) sort R.ι) T * carrierSlotReader R (P a₀) ρ i
    rw [openedRight_eq_rightActM (R.compPass_unitary' _).1 (R.compPass_unitary' _).2
      (R.compPass_mul' _)]
    exact actionReader_right_comm _ _ (openedActionReader_right R ρ i) _

/-- **The opened reader at a slot, on the letter at the component.** -/
def readerProj (i : Fin (F.slotCount sort s₀)) :
    (readerAlgebra R P hV hp hM hU pass a₀).obj ⟶ (readerAlgebra R P hV hp hM hU pass a₀).obj :=
  OpenedLetterData.compressEnd (carrierSlotReader_commutes R P hV hp hM hU pass a₀ ρ i)

/-- The reader projections of the opened strand are self-adjoint. -/
theorem readerProj_adjoint (i : Fin (F.slotCount sort s₀)) :
    (BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
      (readerProj R P hV hp hM hU pass a₀ ρ i) = readerProj R P hV hp hM hU pass a₀ ρ i :=
  compressEnd_adjoint _ (carrierSlotReader_herm R (P a₀) ρ i)

/-- With all slots present, the reader projections are orthogonal idempotents. -/
theorem readerProj_mul (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (i j : Fin (F.slotCount sort s₀)) :
    readerProj R P hV hp hM hU pass a₀ ρ i ≫ readerProj R P hV hp hM hU pass a₀ ρ j =
      if i = j then readerProj R P hV hp hM hU pass a₀ ρ i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have e := carrierSlotReader_mul R (P a₀) ρ full i i
    simp only [↓reduceIte] at e
    exact compressEnd_comp _ _ _ e
  · simp only [hij, ↓reduceIte]
    have e := carrierSlotReader_mul R (P a₀) ρ full j i
    simp only [Ne.symm hij, ↓reduceIte] at e
    exact compressEnd_comp_zero _ _ e

/-- With all slots present, the reader projections sum to the identity. -/
theorem readerProj_sum (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    ∑ i, readerProj R P hV hp hM hU pass a₀ ρ i = 𝟙 (readerAlgebra R P hV hp hM hU pass a₀).obj :=
  compressEnd_sum _ (fun i => carrierSlotReader_commutes R P hV hp hM hU pass a₀ ρ i) (carrierSlotReader_sum R (P a₀) ρ full)

/-- **Lemma 15.16, the exposed identity on the letter at the component.** -/
theorem readerProj_exposed {s : ℕ}
    (ex : ∀ x, (copyMatrix (Y a₀))ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) * copyMatrix (Y a₀) = ((s : ℂ))⁻¹ • 1)
    (i : Fin (F.slotCount sort s₀)) :
    (BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
        (readerAlgebra R P hV hp hM hU pass a₀).mul ≫
      (readerProj R P hV hp hM hU pass a₀ ρ i ▷ (readerAlgebra R P hV hp hM hU pass a₀).obj) ≫
        (readerAlgebra R P hV hp hM hU pass a₀).mul = ((s : ℂ))⁻¹ • 𝟙 _ :=
  compressEnd_exposed _ _ (carrierSlotReader_exposed R (P a₀) ρ ex i)

/-- **The opened strand of a carrier with a reader at a component is a strand component**
(Lemma 15.16), given the exposed row of the reader, the closure, the vacuum row, the unit in the
vacuum reader and the finite rays of the cup table, of the Gram table and of the count of commuting
positions at the component. -/
def readerStrandComponent (hk : 0 < (cornerRefFrobenius hV).k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : ℕ) (s_pos : 0 < s)
    (ex : ∀ x, (copyMatrix (Y a₀))ᴴ * (ρ.proj x ⊗ₖ (1 : Matrix (Y a₀) (Y a₀) ℂ)) * copyMatrix (Y a₀) = ((s : ℂ))⁻¹ • 1)
    (vac : Fin (F.slotCount sort s₀)) (dd : ℝ) (dd_pos : 0 < dd)
    (closure : ∀ a, (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
      closureRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
        (readerProj R P hV hp hM hU pass a₀ ρ a)) = (dd : ℂ))
    (unit_vac : (readerAlgebra R P hV hp hM hU pass a₀).unit ≫ readerProj R P hV hp hM hU pass a₀ ρ vac =
      (readerAlgebra R P hV hp hM hU pass a₀).unit)
    (vacuum : ∀ a, (BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
        (readerAlgebra R P hV hp hM hU pass a₀).mul ≫
      (readerProj R P hV hp hM hU pass a₀ ρ a ⊗ₘ readerProj R P hV hp hM hU pass a₀ ρ vac) ≫
        (readerAlgebra R P hV hp hM hU pass a₀).mul = ((s : ℂ))⁻¹ • readerProj R P hV hp hM hU pass a₀ ρ a)
    (powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) =>
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          cupRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ) c.1 c.2)) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun c : Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) × Fin (F.slotCount sort s₀) =>
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) c)) ^ (n + 1))).Finite)
    (powersZ : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
      (fun a : Fin (F.slotCount sort s₀) => ∑ b, ∑ c,
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) (c, a, b)) *
        (letI := frobeniusPairing (readerAlgebra R P hV hp hM hU pass a₀);
          gramRead (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk)
            (readerProj R P hV hp hM hU pass a₀ ρ)
            ((BalObj.monoidalDagger (openedLetters (readerLetters R P hV hp hM hU pass))).adjoint
              (readerAlgebra R P hV hp hM hU pass a₀).mul) (c, b, a))) ^ (n + 1))).Finite) :
    StrandComponent (balPositiveRead (openedLetters (readerLetters R P hV hp hM hU pass)) hk) where
  A := readerAlgebra R P hV hp hM hU pass a₀
  ι := Fin (F.slotCount sort s₀)
  proj := readerProj R P hV hp hM hU pass a₀ ρ
  vac := vac
  s := s
  d := dd
  s_pos := s_pos
  d_pos := dd_pos
  adj := readerProj_adjoint R P hV hp hM hU pass a₀ ρ
  mul := readerProj_mul R P hV hp hM hU pass a₀ ρ full
  sum := readerProj_sum R P hV hp hM hU pass a₀ ρ full
  closure := closure
  exposed := readerProj_exposed R P hV hp hM hU pass a₀ ρ ex
  unit_vac := unit_vac
  vacuum := vacuum
  powersU := powersU
  powersG := powersG
  powersZ := powersZ

end SymPlGH.Evaluation.Odd.Fine
