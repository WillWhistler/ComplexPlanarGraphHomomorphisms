module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerCyclicSourceProjection

/-!
# Two-generator source projection and physical survivor spanning

At a selected unit cross Gram entry, the paid two-generator Schur
correction spans the orthogonal remainder of a redundant source
Smith word. The primitive root turns the field bicharacter table
into the additive rank-two projection; symmetric canonical Gram
rows identify all four selected entries.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open SymPlGH.Encoding.FinRemoval
open scoped Classical Matrix

/-- The paid two-generator pivot constructs its additive projection
from the source field pairing and makes the shifted survivors
surjective onto the orthogonal kernel. -/
theorem exists_primePowerPairSource_survivingSpan
    {A K : Type*} [AddCommGroup A] [Field K]
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second : Fin (n + 2))
    (hdistinct : first ≠ second)
    (generatorMap :
      (Fin (n + 2) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → K)
    (hzero : ∀ y, pairing 0 y = 1)
    (hadd : ∀ x z y,
      pairing (x + z) y = pairing x y * pairing z y)
    (hpower : ∀ x y, pairing x y ^ (p ^ a) = 1)
    (root : K) (hroot : IsPrimitiveRoot root (p ^ a))
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 2) rows)
    (hsymm : PrimePowerSymmetricGramWord rows)
    (hsourceGram : ∀ i j : Fin (n + 2),
      pairing
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 2) j)) =
        root ^ primePowerGramRead rows i.val j.val)
    (hdet : IsUnit
      ((primePowerGramRead rows first.val first.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows second.val second.val -
        (primePowerGramRead rows first.val second.val :
          ZMod (p ^ a)) *
        primePowerGramRead rows first.val second.val)) :
    ∃ pairWithBlock : A →+
        (Fin 2 → ZMod (p ^ a)),
      (∀ x : A, ∀ i : Fin 2,
        root ^ (pairWithBlock x i).val =
          pairing x
            (![generatorMap
                (groupCopyCyclicUnit (p ^ a)
                  (n + 2) first),
              generatorMap
                (groupCopyCyclicUnit (p ^ a)
                  (n + 2) second)] i)) ∧
      (∀ coefficients : Fin 2 → ZMod (p ^ a),
        pairWithBlock
          (sourceWordSelectedBlockHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
            coefficients) =
          !![(primePowerGramRead rows first.val first.val :
              ZMod (p ^ a)),
            (primePowerGramRead rows first.val second.val :
              ZMod (p ^ a));
            (primePowerGramRead rows first.val second.val :
              ZMod (p ^ a)),
            (primePowerGramRead rows second.val second.val :
              ZMod (p ^ a))] *ᵥ coefficients) ∧
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
          pairWithBlock
            ((primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
              (primePowerPhysicalPairShiftHom
                p a hp ha n first second hdistinct
                rows c, c)) = 0,
        Function.Surjective
          (unitGramShiftedSurvivorHom
            (primePowerPairSourceWord
              (p ^ a) n first second hdistinct
              generatorMap)
            pairWithBlock
            (primePowerPhysicalPairShiftHom
              p a hp ha n first second hdistinct rows)
            hshiftKer) := by
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let word := primePowerPairSourceWord
    m n first second hdistinct generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let selected : Fin 2 → A :=
    ![generatorMap (groupCopyCyclicUnit m (n + 2) first),
      generatorMap (groupCopyCyclicUnit m (n + 2) second)]
  obtain ⟨pairWithBlock, hpair⟩ :=
    exists_pairing_residue_block m hm root hroot
      pairing hzero hadd hpower selected
  let b : ZMod m :=
    primePowerGramRead rows first.val first.val
  let c : ZMod m :=
    primePowerGramRead rows first.val second.val
  let d : ZMod m :=
    primePowerGramRead rows second.val second.val
  let gram : Matrix (Fin 2) (Fin 2) (ZMod m) :=
    !![b, c; c, d]
  have hinclude : ∀ j : Fin 2,
      includeBlock (Pi.single j 1) = selected j := by
    intro j
    fin_cases j
    · change includeBlock (Pi.single 0 1) = selected 0
      have hword : (Pi.single (0 : Fin 2) 1 :
          Fin 2 → ZMod m) =
          groupCopyCyclicUnit m 2 0 := by
        funext i
        fin_cases i <;> simp [groupCopyCyclicUnit]
      rw [hword]
      exact primePowerPairSourceWord_first
        m n first second hdistinct generatorMap
    · change includeBlock (Pi.single 1 1) = selected 1
      have hword : (Pi.single (1 : Fin 2) 1 :
          Fin 2 → ZMod m) =
          groupCopyCyclicUnit m 2 1 := by
        funext i
        fin_cases i <;> simp [groupCopyCyclicUnit]
      rw [hword]
      exact primePowerPairSourceWord_second
        m n first second hdistinct generatorMap
  have hcanonical (i j : Fin (n + 2)) :
      (primePowerGramRead rows i.val j.val :
        ZMod m).val =
        primePowerGramRead rows i.val j.val := by
    simp [ZMod.val_natCast,
      Nat.mod_eq_of_lt
        (primePowerGramRead_lt m (n + 2) hm
          rows hrows i.val j.val)]
  have hgramPower : ∀ i j : Fin 2,
      root ^ (gram i j).val =
        pairing (selected j) (selected i) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change root ^ b.val =
        pairing (selected 0) (selected 0)
      rw [show b.val =
        primePowerGramRead rows first.val first.val from
          hcanonical first first]
      exact (hsourceGram first first).symm
    · change root ^ c.val =
        pairing (selected 1) (selected 0)
      rw [show c.val =
        primePowerGramRead rows first.val second.val from
          hcanonical first second]
      have hsymmRead :
          primePowerGramRead rows first.val second.val =
            primePowerGramRead rows second.val first.val :=
        hsymm first.val second.val
      rw [hsymmRead]
      exact (hsourceGram second first).symm
    · change root ^ c.val =
        pairing (selected 0) (selected 1)
      rw [show c.val =
        primePowerGramRead rows first.val second.val from
          hcanonical first second]
      exact (hsourceGram first second).symm
    · change root ^ d.val =
        pairing (selected 1) (selected 1)
      rw [show d.val =
        primePowerGramRead rows second.val second.val from
          hcanonical second second]
      exact (hsourceGram second second).symm
  have hgramLaw :=
    pairing_residue_block_gram_of_generators
      m hm root hroot selected includeBlock hinclude
      pairWithBlock pairing hpair gram hgramPower
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_two]
    simpa [gram, b, c, d] using hdet
  have hcross (i : Fin n) :
      pairWithBlock
        (word (0, groupCopyCyclicUnit m n i)) =
        ![(primePowerGramRead rows
            ((removeTwoEquivOfDistinct
              first second hdistinct).symm i).val
            first.val : ZMod m),
          (primePowerGramRead rows
            ((removeTwoEquivOfDistinct
              first second hdistinct).symm i).val
            second.val : ZMod m)] := by
    let old : Fin (n + 2) :=
      ((removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
    funext j
    fin_cases j
    · apply primitiveRoot_pow_val_injective
        m hm root hroot
      rw [hpair, primePowerPairSourceWord_survivor]
      change pairing
          (generatorMap
            (groupCopyCyclicUnit m (n + 2) old))
          (generatorMap
            (groupCopyCyclicUnit m (n + 2) first)) =
        root ^
          (primePowerGramRead rows old.val first.val :
            ZMod m).val
      rw [hsourceGram old first, hcanonical old first]
    · apply primitiveRoot_pow_val_injective
        m hm root hroot
      rw [hpair, primePowerPairSourceWord_survivor]
      change pairing
          (generatorMap
            (groupCopyCyclicUnit m (n + 2) old))
          (generatorMap
            (groupCopyCyclicUnit m (n + 2) second)) =
        root ^
          (primePowerGramRead rows old.val second.val :
            ZMod m).val
      rw [hsourceGram old second, hcanonical old second]
  obtain ⟨hshiftKer, hsurjLower⟩ :=
    primePowerPhysicalPair_survivingSpan
      p a hp ha n first second hdistinct rows word
      (primePowerPairSourceWord_surjective
        m n first second hdistinct generatorMap hsurj)
      includeBlock (fun _ => rfl)
      gram hgramUnit pairWithBlock hgramLaw
      rfl rfl rfl rfl hdet hcross
  exact ⟨pairWithBlock, hpair, hgramLaw,
    hshiftKer, hsurjLower⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
