module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourceWordSplit
public import SymPlGH.Core.Finite.FinitePrimaryPrimitiveRootCharacterResidue

/-!
# Cyclic source projection and physical survivor spanning

Given a surjective printed generator word, a primitive root and a
field-valued bicharacter table, a unit physical self-Gram entry
constructs the actual additive pairing projection. The paid Schur
correction then makes the ordered surviving generator word surject
onto its orthogonal kernel. No full common-modulus Gram determinant
is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open SymPlGH.Encoding.FinRemoval
open scoped Classical Matrix

/-- Restrict a split coefficient word to its selected block. -/
def sourceWordSelectedBlockHom
    {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (word : (B × C) →+ A) : B →+ A where
  toFun b := word (b, 0)
  map_zero' := by
    change word (0 : B × C) = 0
    exact map_zero word
  map_add' x y := by
    change word (x + y, 0) =
      word (x, 0) + word (y, 0)
    rw [show (x + y, (0 : C)) =
      (x, (0 : C)) + (y, (0 : C)) by ext <;> simp]
    exact map_add word (x, 0) (y, 0)

/-- The selected block map reads the word at `(b, 0)`. -/
@[simp] theorem sourceWordSelectedBlockHom_apply
    {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (word : (B × C) →+ A) (b : B) :
    sourceWordSelectedBlockHom word b = word (b, 0) := rfl

/-- A unit physical cyclic pivot produces a source-derived pairing
projection and a surjective word onto its orthogonal remainder. -/
theorem exists_primePowerCyclicSource_survivingSpan
    {A K : Type*} [AddCommGroup A] [Field K]
    (p a n : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : Fin (n + 1))
    (generatorMap :
      (Fin (n + 1) → ZMod (p ^ a)) →+ A)
    (hsurj : Function.Surjective generatorMap)
    (pairing : A → A → K)
    (hzero : ∀ y, pairing 0 y = 1)
    (hadd : ∀ x z y,
      pairing (x + z) y = pairing x y * pairing z y)
    (hpower : ∀ x y, pairing x y ^ (p ^ a) = 1)
    (root : K) (hroot : IsPrimitiveRoot root (p ^ a))
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ a) (n + 1) rows)
    (hsourceGram : ∀ i j : Fin (n + 1),
      pairing
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 1) i))
        (generatorMap
          (groupCopyCyclicUnit (p ^ a) (n + 1) j)) =
        root ^ primePowerGramRead rows i.val j.val)
    (hself : IsUnit
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod (p ^ a))) :
    ∃ pairWithBlock : A →+
        (Fin 1 → ZMod (p ^ a)),
      (∀ x : A, ∀ i : Fin 1,
        root ^ (pairWithBlock x i).val =
          pairing x
            (generatorMap
              (groupCopyCyclicUnit (p ^ a)
                (n + 1) pivot))) ∧
      (∀ coefficients : Fin 1 → ZMod (p ^ a),
        pairWithBlock
          (sourceWordSelectedBlockHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
            coefficients) =
          (fun _ _ =>
            (primePowerGramRead rows pivot.val pivot.val :
              ZMod (p ^ a))) *ᵥ coefficients) ∧
      ∃ hshiftKer : ∀ c : Fin n → ZMod (p ^ a),
          pairWithBlock
            ((primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
              (primePowerPhysicalCyclicShiftVectorHom
                p a hp ha n pivot rows c, c)) = 0,
        Function.Surjective
          (unitGramShiftedSurvivorHom
            (primePowerCyclicSourceWord
              (p ^ a) n pivot generatorMap)
            pairWithBlock
            (primePowerPhysicalCyclicShiftVectorHom
              p a hp ha n pivot rows)
            hshiftKer) := by
  let m := p ^ a
  have hm : 0 < m := pow_pos hp.pos a
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let word := primePowerCyclicSourceWord
    m n pivot generatorMap
  let includeBlock := sourceWordSelectedBlockHom word
  let selected : Fin 1 → A := fun _ =>
    generatorMap (groupCopyCyclicUnit m (n + 1) pivot)
  obtain ⟨pairWithBlock, hpair⟩ :=
    exists_pairing_residue_block m hm root hroot
      pairing hzero hadd hpower selected
  let gram : Matrix (Fin 1) (Fin 1) (ZMod m) :=
    fun _ _ => primePowerGramRead rows pivot.val pivot.val
  have hinclude : ∀ j : Fin 1,
      includeBlock (Pi.single j 1) = selected j := by
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    have hword : (Pi.single (0 : Fin 1) 1 :
        Fin 1 → ZMod m) =
        groupCopyCyclicUnit m 1 0 := by
      funext i
      fin_cases i
      simp [groupCopyCyclicUnit]
    rw [hword]
    exact primePowerCyclicSourceWord_pivot
      m n pivot generatorMap
  have hcanonical (i j : Fin (n + 1)) :
      (primePowerGramRead rows i.val j.val :
        ZMod m).val =
        primePowerGramRead rows i.val j.val := by
    simp [ZMod.val_natCast,
      Nat.mod_eq_of_lt
        (primePowerGramRead_lt m (n + 1) hm
          rows hrows i.val j.val)]
  have hgramPower : ∀ i j : Fin 1,
      root ^ (gram i j).val =
        pairing (selected j) (selected i) := by
    intro i j
    fin_cases i
    fin_cases j
    change root ^
      (primePowerGramRead rows pivot.val pivot.val :
        ZMod m).val =
      pairing
        (generatorMap
          (groupCopyCyclicUnit m (n + 1) pivot))
        (generatorMap
          (groupCopyCyclicUnit m (n + 1) pivot))
    rw [hcanonical]
    exact (hsourceGram pivot pivot).symm
  have hgramLaw :=
    pairing_residue_block_gram_of_generators
      m hm root hroot selected includeBlock hinclude
      pairWithBlock pairing hpair gram hgramPower
  have hgramUnit : IsUnit gram := by
    apply (Matrix.isUnit_iff_isUnit_det gram).2
    rw [Matrix.det_fin_one]
    exact hself
  have hcross (i : Fin n) :
      (pairWithBlock
        (word (0, groupCopyCyclicUnit m n i))) 0 =
        (primePowerGramRead rows
          ((removeOneEquivOfIndex pivot).symm i).val
          pivot.val : ZMod m) := by
    let old : Fin (n + 1) :=
      ((removeOneEquivOfIndex pivot).symm i).val
    apply primitiveRoot_pow_val_injective
      m hm root hroot
    rw [hpair]
    rw [primePowerCyclicSourceWord_survivor]
    rw [hsourceGram old pivot]
    exact (congrArg (fun value : ℕ => root ^ value)
      (hcanonical old pivot)).symm
  obtain ⟨hshiftKer, hsurjLower⟩ :=
    primePowerPhysicalCyclic_survivingSpan
      p a hp ha n pivot rows word
      (primePowerCyclicSourceWord_surjective
        m n pivot generatorMap hsurj)
      includeBlock (fun _ => rfl)
      gram hgramUnit pairWithBlock hgramLaw
      rfl hself hcross
  exact ⟨pairWithBlock, hpair, hgramLaw,
    hshiftKer, hsurjLower⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
