module

public import SymPlGH.Problem.Ordinary.OrdinaryWordCutCoordinates
public import SymPlGH.Problem.Ordinary.OrdinaryWordChart
/-!
# Zero-extended ordinary word charts

Each site chart is extended by zero to the common exact colour
coordinates. This description has the same physical read as the
typed product chart. It lets a seam use the same ambient colour
sum as the contraction certificate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {S C X I K : Type} {Code : S → Type}

/-- The site chart extended by zero from its coordinate colours to all colours. -/
def ordinaryAmbientSiteChart (coordinates : I ↪ C) (chart : Matrix (Fin 1 → X) I ℂ) : Matrix X C ℂ :=
  Matrix.of fun pin colour =>
    if h : colour ∈ Set.range coordinates then chart (fun _ => pin) (Classical.choose h) else 0

/-- The ambient site chart at an embedded colour is the site chart at that colour. -/
theorem ordinaryAmbientSiteChart_on (coordinates : I ↪ C) (chart : Matrix (Fin 1 → X) I ℂ)
    (pin : X) (colour : I) :
    ordinaryAmbientSiteChart coordinates chart pin (coordinates colour) = chart (fun _ => pin) colour := by
  let h : coordinates colour ∈ Set.range coordinates := Set.mem_range_self colour
  simp only [ordinaryAmbientSiteChart,Matrix.of_apply,dite_eq_left h]
  exact congrArg (chart (fun _ => pin)) (coordinates.injective (Classical.choose_spec h))

/-- The ambient site chart vanishes off the chart. -/
theorem ordinaryAmbientSiteChart_off (coordinates : I ↪ C) (chart : Matrix (Fin 1 → X) I ℂ)
    (pin : X) (colour : C) (outside : colour ∉ Set.range coordinates) :
    ordinaryAmbientSiteChart coordinates chart pin colour = 0 := by
  simp only [ordinaryAmbientSiteChart,Matrix.of_apply,dite_eq_right outside]

/-- The ordinary bilinear seam reads the diagonal projector onto
the exact support of a real isometric code. -/
theorem ordinaryAmbientSiteChart_contract [Fintype X]
    (coordinates : I ↪ C) (chart : Matrix (Fin 1 → X) I ℂ)
    (real : ∀ p i, star (chart p i) = chart p i) (unit : chartᴴ * chart = 1)
    (c d : C) :
    (∑ x : X, ordinaryAmbientSiteChart coordinates chart x c *
      ordinaryAmbientSiteChart coordinates chart x d) =
        if c = d ∧ c ∈ Set.range coordinates then 1 else 0 := by
  by_cases hc : c ∈ Set.range coordinates
  · by_cases hd : d ∈ Set.range coordinates
    · rcases hc with ⟨i,rfl⟩
      rcases hd with ⟨j,rfl⟩
      calc
        _ = (chartᴴ * chart) i j := by
          rw [Matrix.mul_apply]
          apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) X).symm
          intro x
          rw [ordinaryAmbientSiteChart_on,ordinaryAmbientSiteChart_on,Matrix.conjTranspose_apply,real]
          rfl
        _ = _ := by
          rw [unit,Matrix.one_apply]
          simp only [coordinates.injective.eq_iff,Set.mem_range_self,and_true]
    · have unequal : c ≠ d := fun same => hd (same ▸ hc)
      simp only [ordinaryAmbientSiteChart_off coordinates chart _ d hd,mul_zero,Finset.sum_const_zero,
        unequal,false_and,ite_false]
  · simp only [ordinaryAmbientSiteChart_off coordinates chart _ c hc,zero_mul,Finset.sum_const_zero,
      hc,and_false,ite_false]

variable (coordinates : ∀ s, Code s ↪ C) (chart : ∀ s, Matrix (Fin 1 → X) (Code s) ℂ)

/-- The zero-extended chart of a word: the product of the zero-extended site charts of its letters. -/
def ordinaryAmbientWordChart {n : ℕ} (word : Fin n → S) :
    Matrix (Fin n → X) (Fin n → C) ℂ :=
  Matrix.of fun pins colours => ∏ i, ordinaryAmbientSiteChart (coordinates (word i)) (chart (word i))
    (pins i) (colours i)

/-- A pin word lies in the range of the word coordinates exactly when each pin is in its letter's
    range. -/
theorem mem_range_ordinaryWordCoordinates {n : ℕ} (word : Fin n → S) (pins : Fin n → C) :
    pins ∈ Set.range (ordinaryWordCoordinates coordinates word) ↔
      ∀ i, pins i ∈ Set.range (coordinates (word i)) := by
  constructor
  · rintro ⟨p,rfl⟩ i
    exact Set.mem_range_self (p i)
  · intro present
    exact ⟨fun i => Classical.choose (present i),funext fun i => Classical.choose_spec (present i)⟩

/-- The ambient word chart at embedded word coordinates is the ordinary word chart at those
    colours. -/
theorem ordinaryAmbientWordChart_on {n : ℕ} (word : Fin n → S) (pins : Fin n → X)
    (q : OrdinaryWordColours Code word) :
    ordinaryAmbientWordChart coordinates chart word pins (ordinaryWordCoordinates coordinates word q) =
      ordinaryWordChart chart word pins q := by
  simp only [ordinaryAmbientWordChart,ordinaryWordChart,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact ordinaryAmbientSiteChart_on (coordinates (word i)) (chart (word i)) (pins i) (q i)

/-- The ambient word chart of a concatenation is the product of the charts. -/
theorem ordinaryAmbientWordChart_append {a b : ℕ} (u : Fin a → S) (v : Fin b → S)
    (p : Fin a → X) (q : Fin b → X) (x : Fin a → C) (y : Fin b → C) :
    ordinaryAmbientWordChart coordinates chart (Fin.append u v) (Fin.append p q) (Fin.append x y) =
      ordinaryAmbientWordChart coordinates chart u p x * ordinaryAmbientWordChart coordinates chart v q y := by
  simp only [ordinaryAmbientWordChart,Matrix.of_apply]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun s => ordinaryAmbientSiteChart (coordinates s) (chart s) (p i) (x i))
      (Fin.append_left u v i)
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun s => ordinaryAmbientSiteChart (coordinates s) (chart s) (q i) (y i))
      (Fin.append_right u v i)

variable [Fintype C] [Field K] (embed : K →+* ℂ)

/-- Physical tensor entries read with the padded charts. -/
def ambientOrdinaryWordRead {n : ℕ} (word : Fin n → S) (f : (Fin n → C) → K) (pins : Fin n → X) : ℂ :=
  ∑ z : Fin n → C, ordinaryAmbientWordChart coordinates chart word pins z * embed (f z)

/-- The ambient word read of a tensor on a concatenated word is the sum over split colourings of
    the two ambient word charts times the embedded tensor. -/
theorem ambientOrdinaryWordRead_append {a b : ℕ} (u : Fin a → S) (v : Fin b → S)
    (f : (Fin (a+b) → C) → K) (p : Fin a → X) (q : Fin b → X) :
    ambientOrdinaryWordRead coordinates chart embed (Fin.append u v) f (Fin.append p q) =
      ∑ z : (Fin a → C) × (Fin b → C),
        ordinaryAmbientWordChart coordinates chart u p z.1 *
          ordinaryAmbientWordChart coordinates chart v q z.2 * embed (f (Fin.append z.1 z.2)) := by
  unfold ambientOrdinaryWordRead
  apply Fintype.sum_equiv (Fin.appendEquiv a b).symm
  intro z
  obtain ⟨z,rfl⟩ := (Fin.appendEquiv a b).surjective z
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun value => value * embed (f (Fin.append z.1 z.2)))
    (ordinaryAmbientWordChart_append coordinates chart u v p q z.1 z.2)

end SymPlGH.TwoSorted
