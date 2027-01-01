module

public import SymPlGH.Paper.Section15StepsLiftsBase
public import SymPlGH.Problem.CurrentCodeMapBankAssociator

/-!
# Section 15: a string of wires read on boundaries as a typed word of the palette

A string of wires read on boundaries (`WordChart`) has a side and a current at each terminal. A typed word of the
palette with the same sides and currents (`WordChart.Fits`) carries the chart of the string (`WordChart.chartOn`); the
pin word of the string (`wordChartPinWord`) is such a word. A realisable map between two strings is a member between the words
that fit them (`WordChart.Realisable.bank`, and back: `WordChart.realisable_of_bank`), and two strings side by side fit
the two words side by side (`WordChart.Fits.tensor`), with the ordered product of the charts
(`WordChart.chartOn_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The pin word of a list of letters**: the letters side by side, one terminal each. -/
def wordChartPinWord : (k : ℕ) → (Fin k → Letter R) → Word (Letter R)
  | 0, _ => .empty
  | k + 1, f => .tensor (.letter (f 0)) (wordChartPinWord k (Fin.tail f))

theorem len_wordChartPinWord : ∀ (k : ℕ) (f : Fin k → Letter R), len (wordChartPinWord k f) = k
  | 0, _ => rfl
  | k + 1, f => by
    show 1 + len (wordChartPinWord k (Fin.tail f)) = k + 1
    rw [len_wordChartPinWord k]
    omega

theorem flat_wordChartPinWord : ∀ (k : ℕ) (f : Fin k → Letter R) (j : Fin (len (wordChartPinWord k f))),
    flat (wordChartPinWord k f) j = f (Fin.cast (len_wordChartPinWord k f) j)
  | 0, _, j => j.elim0
  | k + 1, f, j => by
    show Fin.append (flat (.letter (f 0) : Word (Letter R))) (flat (wordChartPinWord k (Fin.tail f))) j = _
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left]
      show f 0 = _
      congr 1
      ext
      have h := a.2
      simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_zero]
      change a.val < 1 at h
      omega
    · rw [Fin.append_right, flat_wordChartPinWord k]
      show f (Fin.succ _) = _
      congr 1
      ext
      simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      show b.val + 1 = 1 + b.val
      omega

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A word fits a string** when it has as many letters as the string has terminals, with their sides and currents. -/
structure WordChart.Fits (A : WordChart R X) (W : Word (Letter R)) : Prop where
  len_eq : len W = A.k
  shores_eq : A.side ∘ Fin.cast len_eq = shores W
  currents_eq : A.current ∘ Fin.cast len_eq = currents W

/-- **The chart of a string on a word that fits it.** -/
def WordChart.chartOn (A : WordChart R X) {W : Word (Letter R)} (h : A.Fits W) :
    Matrix (Fin (len W) → Fin q ⊕ Fin q) X ℂ :=
  A.chart.submatrix (fun pins => pins ∘ Fin.cast h.len_eq.symm) id

/-- The pin word of a string fits it. -/
theorem WordChart.fits_wordChartPinWord (A : WordChart R X) :
    A.Fits (wordChartPinWord A.k fun i => (A.side i, A.current i)) where
  len_eq := len_wordChartPinWord _ _
  shores_eq := by
    funext j
    simp only [Function.comp_apply, shores, flat_wordChartPinWord]
  currents_eq := by
    funext j
    simp only [Function.comp_apply, currents, flat_wordChartPinWord]

/-- The chart of a string on a word that fits it is an isometry. -/
theorem WordChart.chartOn_iso (A : WordChart R X) {W : Word (Letter R)} (h : A.Fits W) :
    (A.chartOn h)ᴴ * A.chartOn h = 1 := by
  let e : (Fin (len W) → Fin q ⊕ Fin q) ≃ (Fin A.k → Fin q ⊕ Fin q) :=
    Equiv.arrowCongr (finCongr h.len_eq) (Equiv.refl _)
  have he : (fun pins : Fin (len W) → Fin q ⊕ Fin q => pins ∘ Fin.cast h.len_eq.symm) = e := by
    funext pins j
    rfl
  unfold WordChart.chartOn
  rw [he, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e _, Matrix.submatrix_id_id, A.iso]

/-- **A realisable map between two strings is a member between two words that fit them.** -/
theorem WordChart.Realisable.bank {A : WordChart R X} {B : WordChart R Y} {f : Matrix Y X ℂ}
    (hf : A.Realisable B f) {W W' : Word (Letter R)} (hA : A.Fits W) (hB : B.Fits W') :
    f ∈ R.currentCodeMapBank (shores W) (shores W') (currents W) (currents W') (A.chartOn hA) (B.chartOn hB) :=
  R.currentCodeMapBank_recastCuts hf hA.len_eq hB.len_eq hA.shores_eq hB.shores_eq hA.currents_eq
    hB.currents_eq (Equiv.refl X) (Equiv.refl Y) rfl rfl

/-- **A member between two words that fit two strings is realisable between the strings.** -/
theorem WordChart.realisable_of_bank {A : WordChart R X} {B : WordChart R Y} {f : Matrix Y X ℂ}
    {W W' : Word (Letter R)} (hA : A.Fits W) (hB : B.Fits W')
    (hf : f ∈ R.currentCodeMapBank (shores W) (shores W') (currents W) (currents W') (A.chartOn hA)
      (B.chartOn hB)) : A.Realisable B f := by
  have k : f.submatrix (Equiv.refl Y) (Equiv.refl X) ∈
      R.currentCodeMapBank A.side B.side A.current B.current A.chart B.chart :=
    R.currentCodeMapBank_recastCuts hf hA.len_eq.symm hB.len_eq.symm
      (by rw [← hA.shores_eq]; rfl) (by rw [← hB.shores_eq]; rfl) (by rw [← hA.currents_eq]; rfl)
      (by rw [← hB.currents_eq]; rfl)
      (Equiv.refl X) (Equiv.refl Y) (by ext z x; rfl) (by ext z x; rfl)
  exact k

/-- **Two words side by side fit two strings side by side.** -/
theorem WordChart.Fits.tensor {A : WordChart R X} {B : WordChart R Y} {W W' : Word (Letter R)} (hA : A.Fits W)
    (hB : B.Fits W') : (A.tensor B).Fits (.tensor W W') where
  len_eq := show len W + len W' = A.k + B.k by rw [hA.len_eq, hB.len_eq]
  shores_eq := by
    rw [shores_tensor, ← hA.shores_eq, ← hB.shores_eq]
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left]
      show Fin.append A.side B.side _ = _
      rw [show Fin.cast (show len W + len W' = A.k + B.k by rw [hA.len_eq, hB.len_eq]) (Fin.castAdd (len W') a) =
          Fin.castAdd B.k (Fin.cast hA.len_eq a) from Fin.ext rfl, Fin.append_left]
      rfl
    · rw [Fin.append_right]
      show Fin.append A.side B.side _ = _
      rw [show Fin.cast (show len W + len W' = A.k + B.k by rw [hA.len_eq, hB.len_eq]) (Fin.natAdd (len W) b) =
          Fin.natAdd A.k (Fin.cast hB.len_eq b) from Fin.ext (by simp [hA.len_eq]), Fin.append_right]
      rfl
  currents_eq := by
    rw [currents_tensor, ← hA.currents_eq, ← hB.currents_eq]
    funext j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [Fin.append_left]
      show Fin.append A.current B.current _ = _
      rw [show Fin.cast (show len W + len W' = A.k + B.k by rw [hA.len_eq, hB.len_eq]) (Fin.castAdd (len W') a) =
          Fin.castAdd B.k (Fin.cast hA.len_eq a) from Fin.ext rfl, Fin.append_left]
      rfl
    · rw [Fin.append_right]
      show Fin.append A.current B.current _ = _
      rw [show Fin.cast (show len W + len W' = A.k + B.k by rw [hA.len_eq, hB.len_eq]) (Fin.natAdd (len W) b) =
          Fin.natAdd A.k (Fin.cast hB.len_eq b) from Fin.ext (by simp [hA.len_eq]), Fin.append_right]
      rfl

/-- **The chart of two strings side by side on two words side by side** is the ordered product of their charts. -/
theorem WordChart.chartOn_tensor {A : WordChart R X} {B : WordChart R Y} {W W' : Word (Letter R)} (hA : A.Fits W)
    (hB : B.Fits W') : (A.tensor B).chartOn (hA.tensor hB) = orderedProductChart (A.chartOn hA) (B.chartOn hB) := by
  ext pins ⟨x, y⟩
  simp only [WordChart.chartOn, WordChart.tensor, orderedProductChart, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, id, Fin.appendEquiv, Equiv.coe_fn_symm_mk, Function.comp_apply]
  congr 2 <;> funext i <;> congr 1 <;> try (ext; simp [hA.len_eq])

/-- **A string is typed** when its chart vanishes off the colour tuples with the sides of its terminals. -/
def WordChart.Typed (A : WordChart R X) : Prop :=
  ∀ z, ¬ (∀ j, shoreSide (z j) = A.side j) → ∀ x, A.chart z x = 0

/-- The chart of a typed string on a word that fits it vanishes off the typed tuples of the word. -/
theorem WordChart.chartOn_typed {A : WordChart R X} (hT : A.Typed) {W : Word (Letter R)} (h : A.Fits W) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores W j) → ∀ x, A.chartOn h z x = 0 := by
  intro z hz x
  refine hT _ (fun hall => hz fun j => ?_) x
  have e := hall (Fin.cast h.len_eq j)
  rw [← h.shores_eq]
  simpa using e

/-- Two typed strings side by side are typed. -/
theorem WordChart.Typed.tensor {A : WordChart R X} {B : WordChart R Y} (hA : A.Typed) (hB : B.Typed) :
    (A.tensor B).Typed := by
  intro z hz ⟨x, y⟩
  show A.chart _ x * B.chart _ y = 0
  by_cases h1 : ∀ i, shoreSide (z (Fin.castAdd B.k i)) = A.side i
  · by_cases h2 : ∀ j, shoreSide (z (Fin.natAdd A.k j)) = B.side j
    · exfalso
      refine hz fun j => ?_
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · show _ = Fin.append A.side B.side _
        rw [Fin.append_left]; exact h1 a
      · show _ = Fin.append A.side B.side _
        rw [Fin.append_right]; exact h2 b
    · rw [hB _ h2 y, mul_zero]
  · rw [hA _ h1 x, zero_mul]

/-- The chart of an algebraic string on a word that fits it is algebraic. -/
theorem WordChart.chartOn_algebraic {A : WordChart R X} (hA : ∀ z x, IsAlgebraic ℚ (A.chart z x))
    {W : Word (Letter R)} (h : A.Fits W) : ∀ z x, IsAlgebraic ℚ (A.chartOn h z x) :=
  fun _ _ => hA _ _

end SymPlGH.Paper.Section15Steps
