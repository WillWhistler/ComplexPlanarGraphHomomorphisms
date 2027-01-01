module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhysicalShiftHom
public import SymPlGH.Core.Finite.FiniteUnitGramShiftedSurvivorSpanning

/-!
# Physical prime-power shifts span mixed-order orthogonal remainders

The selected unit block can sit inside a redundant common-modulus
Smith word. The paid cyclic and pair correction rows are additive
maps on surviving words. Their basis cancellation, together with
surjectivity of the source word, proves that the next physical
generators span the actual orthogonal kernel.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Encoding.FinRemoval
open scoped Classical Matrix

/-- Package the paid cyclic correction as a one-coordinate block
shift, in the form consumed by the general unit-Gram spanning lemma. -/
def primePowerPhysicalCyclicShiftVectorHom
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ) (pivot : Fin (n + 1))
    (rows : List (List ℕ)) :
    (Fin n → ZMod (p ^ a)) →+
      (Fin 1 → ZMod (p ^ a)) where
  toFun c _ :=
    primePowerPhysicalCyclicShiftHom
      p a hp ha n pivot rows c
  map_zero' := by
    funext i
    exact map_zero
      (primePowerPhysicalCyclicShiftHom
        p a hp ha n pivot rows)
  map_add' x y := by
    funext i
    exact map_add
      (primePowerPhysicalCyclicShiftHom
        p a hp ha n pivot rows) x y

/-- The cyclic shift homomorphism sends the unit vector of a survivor to the Schur shift value of
    the pivot entry and that survivor's entry against the pivot. -/
@[simp] theorem primePowerPhysicalCyclicShiftVectorHom_basis
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (n : ℕ) (pivot : Fin (n + 1))
    (rows : List (List ℕ)) (i : Fin n) :
    primePowerPhysicalCyclicShiftVectorHom
      p a hp ha n pivot rows
      (groupCopyCyclicUnit (p ^ a) n i) 0 =
        (primePowerSchurShiftValue p a hp ha
          (primePowerGramRead rows pivot.val pivot.val)
          (primePowerGramRead rows
            ((removeOneEquivOfIndex pivot).symm i).val
            pivot.val) : ZMod (p ^ a)) := by
  exact primePowerPhysicalCyclicShiftHom_basis
    p a hp ha n pivot rows i

/-- One paid cyclic shift preserves spanning onto the true
orthogonal remainder of a possibly redundant source word. -/
theorem primePowerPhysicalCyclic_survivingSpan
    {A : Type*} [AddCommGroup A]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (n : ℕ) (pivot : Fin (n + 1))
    (rows : List (List ℕ))
    (word : ((Fin 1 → ZMod (p ^ a)) ×
      (Fin n → ZMod (p ^ a))) →+ A)
    (hword : Function.Surjective word)
    (includeBlock : (Fin 1 → ZMod (p ^ a)) →+ A)
    (hwordBlock : ∀ b, word (b, 0) = includeBlock b)
    (gram : Matrix (Fin 1) (Fin 1) (ZMod (p ^ a)))
    (hunit : IsUnit gram)
    (pairWithBlock : A →+
      (Fin 1 → ZMod (p ^ a)))
    (hgram : ∀ b,
      pairWithBlock (includeBlock b) = gram *ᵥ b)
    (hgram00 : gram 0 0 =
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a)))
    (hself : IsUnit
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a)))
    (hcross : ∀ i : Fin n,
      (pairWithBlock
        (word (0, groupCopyCyclicUnit (p ^ a) n i))) 0 =
          (primePowerGramRead rows
            ((removeOneEquivOfIndex pivot).symm i).val
            pivot.val : ZMod (p ^ a))) :
    ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        pairWithBlock
          (word
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot rows c, c)) = 0,
      Function.Surjective
        (unitGramShiftedSurvivorHom word pairWithBlock
          (primePowerPhysicalCyclicShiftVectorHom
            p a hp ha n pivot rows) hshiftKer) := by
  let shift := primePowerPhysicalCyclicShiftVectorHom
    p a hp ha n pivot rows
  have hshiftBasis (i : Fin n) :
      pairWithBlock
        (word (shift (groupCopyCyclicUnit (p ^ a) n i),
          groupCopyCyclicUnit (p ^ a) n i)) = 0 := by
    let unit := groupCopyCyclicUnit (p ^ a) n i
    have hpair : (shift unit, unit) =
        (shift unit, 0) + (0, unit) := by
      ext <;> simp
    rw [hpair, map_add, map_add, hwordBlock,
      hgram]
    funext j
    fin_cases j
    have hshift := primePowerPhysicalCyclicShiftVectorHom_basis
      p a hp ha n pivot rows i
    have hcancel := primePowerSchurShiftValue_orthogonal
      p a hp ha
      (primePowerGramRead rows pivot.val pivot.val)
      (primePowerGramRead rows
        ((removeOneEquivOfIndex pivot).symm i).val
        pivot.val) hself
    simpa [Matrix.mulVec, dotProduct,
      hgram00, hcross i, shift, unit, hshift,
      add_comm, mul_comm] using hcancel
  exact unitGram_shiftedSurvivor_surjective_of_basis
    (p ^ a) n word hword includeBlock hwordBlock
    gram hunit pairWithBlock hgram shift hshiftBasis

/-- The paid two-generator shift also preserves spanning. The four
numeric Gram equations record the symmetric selected block; both
canonical correction coefficients are used at characteristic two. -/
theorem primePowerPhysicalPair_survivingSpan
    {A : Type*} [AddCommGroup A]
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    [NeZero (p ^ a)]
    (n : ℕ)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (rows : List (List ℕ))
    (word : ((Fin 2 → ZMod (p ^ a)) ×
      (Fin n → ZMod (p ^ a))) →+ A)
    (hword : Function.Surjective word)
    (includeBlock : (Fin 2 → ZMod (p ^ a)) →+ A)
    (hwordBlock : ∀ b, word (b, 0) = includeBlock b)
    (gram : Matrix (Fin 2) (Fin 2) (ZMod (p ^ a)))
    (hunit : IsUnit gram)
    (pairWithBlock : A →+
      (Fin 2 → ZMod (p ^ a)))
    (hgram : ∀ b,
      pairWithBlock (includeBlock b) = gram *ᵥ b)
    (hgram00 : gram 0 0 =
      (primePowerGramRead rows first.val first.val :
        ZMod (p ^ a)))
    (hgram01 : gram 0 1 =
      (primePowerGramRead rows first.val second.val :
        ZMod (p ^ a)))
    (hgram10 : gram 1 0 =
      (primePowerGramRead rows first.val second.val :
        ZMod (p ^ a)))
    (hgram11 : gram 1 1 =
      (primePowerGramRead rows second.val second.val :
        ZMod (p ^ a)))
    (hdet : IsUnit
      ((primePowerGramRead rows first.val first.val :
          ZMod (p ^ a)) *
        (primePowerGramRead rows second.val second.val :
          ZMod (p ^ a)) -
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a)) *
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a))))
    (hcross : ∀ i : Fin n,
      pairWithBlock
        (word (0, groupCopyCyclicUnit (p ^ a) n i)) =
          ![(primePowerGramRead rows
              ((removeTwoEquivOfDistinct
                first second hdistinct).symm i).val
              first.val : ZMod (p ^ a)),
            (primePowerGramRead rows
              ((removeTwoEquivOfDistinct
                first second hdistinct).symm i).val
              second.val : ZMod (p ^ a))]) :
    ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
        pairWithBlock
          (word
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct rows c,
              c)) = 0,
      Function.Surjective
        (unitGramShiftedSurvivorHom word pairWithBlock
          (primePowerPhysicalPairShiftHom
            p a hp ha n first second hdistinct rows)
          hshiftKer) := by
  let shift := primePowerPhysicalPairShiftHom
    p a hp ha n first second hdistinct rows
  have hshiftBasis (i : Fin n) :
      pairWithBlock
        (word (shift (groupCopyCyclicUnit (p ^ a) n i),
          groupCopyCyclicUnit (p ^ a) n i)) = 0 := by
    let unit := groupCopyCyclicUnit (p ^ a) n i
    have hpair : (shift unit, unit) =
        (shift unit, 0) + (0, unit) := by
      ext <;> simp
    rw [hpair, map_add, map_add, hwordBlock,
      hgram]
    let old := ((removeTwoEquivOfDistinct
      first second hdistinct).symm i).val
    let b := primePowerGramRead rows first.val first.val
    let c := primePowerGramRead rows first.val second.val
    let d := primePowerGramRead rows second.val second.val
    let u := primePowerGramRead rows old first.val
    let v := primePowerGramRead rows old second.val
    have hshift := primePowerPhysicalPairShiftHom_basis
      p a hp ha n first second hdistinct rows i
    have hcancel := primePowerPairSchurShiftValue_orthogonal
      p a hp ha b c d u v hdet
    rcases hcancel with ⟨hfirst, hsecond⟩
    funext j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct,
        hgram00, hgram01, hcross i, shift,
        unit, old, b, c, d, u, v, hshift,
        add_assoc] using hfirst
    · simpa [Matrix.mulVec, dotProduct,
        hgram10, hgram11, hcross i, shift,
        unit, old, b, c, d, u, v, hshift,
        add_assoc] using hsecond
  exact unitGram_shiftedSurvivor_surjective_of_basis
    (p ^ a) n word hword includeBlock hwordBlock
    gram hunit pairWithBlock hgram shift hshiftBasis

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
