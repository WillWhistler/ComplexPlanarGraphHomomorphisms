module

public import SymPlGH.Core.Finite.FiniteUnitGramOrthogonalSplit
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticSchurShearSum

/-!
# Shifted surviving generators span a unit-Gram remainder

A mixed-order presentation can use one common modulus with redundant
or lower-order generators. Its full coefficient-word map is then only
surjective. After a unit cyclic or pair pivot, the physical Schur
shifted survivors still surject onto the orthogonal kernel. This is
the source-spanning invariant for repeated paid elimination.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical Matrix

/-- The shifted survivor word map with codomain restricted to the
orthogonal projection kernel. -/
def unitGramShiftedSurvivorHom
    {A C ι R : Type*}
    [AddCommGroup A] [AddCommGroup C]
    [CommRing R] [Fintype ι]
    (word : ((ι → R) × C) →+ A)
    (pairWithBlock : A →+ (ι → R))
    (shift : C →+ (ι → R))
    (hshiftKer : ∀ c : C,
      pairWithBlock (word (shift c, c)) = 0) :
    C →+ pairWithBlock.ker where
  toFun c := ⟨word (shift c, c), hshiftKer c⟩
  map_zero' := by
    apply Subtype.ext
    change word (shift 0, 0) = 0
    rw [map_zero shift]
    change word (0 : (ι → R) × C) = 0
    exact map_zero word
  map_add' x y := by
    apply Subtype.ext
    change word (shift (x + y), x + y) =
      word (shift x, x) + word (shift y, y)
    rw [map_add]
    exact map_add word (shift x, x) (shift y, y)

/-- The shifted survivor homomorphism sends `c` to `word (shift c, c)`. -/
@[simp] theorem unitGramShiftedSurvivorHom_val
    {A C ι R : Type*}
    [AddCommGroup A] [AddCommGroup C]
    [CommRing R] [Fintype ι]
    (word : ((ι → R) × C) →+ A)
    (pairWithBlock : A →+ (ι → R))
    (shift : C →+ (ι → R))
    (hshiftKer : ∀ c : C,
      pairWithBlock (word (shift c, c)) = 0)
    (c : C) :
    (unitGramShiftedSurvivorHom
      word pairWithBlock shift hshiftKer c).val =
      word (shift c, c) := rfl

/-- Surjectivity of the original coefficient-word map survives the
unit-Gram Schur step. The new target is the actual orthogonal kernel;
the original word map need not be injective. -/
theorem unitGram_shiftedSurvivor_surjective
    {A C ι R : Type*}
    [AddCommGroup A] [AddCommGroup C]
    [CommRing R] [Fintype ι] [DecidableEq ι]
    (word : ((ι → R) × C) →+ A)
    (hwordSurjective : Function.Surjective word)
    (includeBlock : (ι → R) →+ A)
    (hwordBlock : ∀ b : ι → R,
      word (b, 0) = includeBlock b)
    (gram : Matrix ι ι R) (hunit : IsUnit gram)
    (pairWithBlock : A →+ (ι → R))
    (hgram : ∀ b : ι → R,
      pairWithBlock (includeBlock b) = gram *ᵥ b)
    (shift : C →+ (ι → R))
    (hshiftKer : ∀ c : C,
      pairWithBlock (word (shift c, c)) = 0) :
    Function.Surjective
      (unitGramShiftedSurvivorHom
        word pairWithBlock shift hshiftKer) := by
  intro remainder
  obtain ⟨⟨b, c⟩, hpreimage⟩ :=
    hwordSurjective remainder.val
  have hsplit :
      word (b, c) =
        includeBlock (b - shift c) +
          word (shift c, c) := by
    have hpair : (b, c) =
        (b - shift c, 0) + (shift c, c) := by
      ext <;> simp
    rw [hpair, map_add, hwordBlock]
  have hzero : gram *ᵥ (b - shift c) = 0 := by
    have hprojection :
        pairWithBlock (word (b, c)) = 0 := by
      rw [hpreimage]
      exact remainder.property
    rw [hsplit, map_add, hgram,
      hshiftKer c, add_zero] at hprojection
    exact hprojection
  have hcoeff : b - shift c = 0 :=
    (Matrix.mulVec_injective_of_isUnit hunit)
      (by simpa using hzero)
  have hb : b = shift c := sub_eq_zero.mp hcoeff
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change word (shift c, c) = remainder.val
  rw [← hb]
  exact hpreimage

/-- A homomorphism on a finite common-modulus coefficient word is zero
as soon as it vanishes on every canonical generator. The natural
representative argument works at the even prime as well. -/
theorem zmodWordHom_zero_of_basis
    {M : Type*} [AddCommGroup M]
    (modulus count : ℕ) [NeZero modulus]
    (f : (Fin count → ZMod modulus) →+ M)
    (hbasis : ∀ i : Fin count,
      f (groupCopyCyclicUnit modulus count i) = 0) :
    f = 0 := by
  apply AddMonoidHom.ext
  intro coefficients
  change f coefficients = 0
  have hdecomp :
      coefficients = ∑ i : Fin count,
        (coefficients i).val •
          groupCopyCyclicUnit modulus count i := by
    calc
      coefficients = ∑ i : Fin count,
          (coefficients i) •
            groupCopyCyclicUnit modulus count i :=
        pi_eq_sum_univ coefficients
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ZMod.natCast_zmod_val (coefficients i)]
        funext coordinate
        simp [groupCopyCyclicUnit, ZMod.cast_id]
  rw [hdecomp, map_sum]
  change (∑ i : Fin count,
      f ((coefficients i).val •
        groupCopyCyclicUnit modulus count i)) = 0
  apply Finset.sum_eq_zero
  intro i _
  rw [map_nsmul, hbasis i, nsmul_zero]

/-- It is enough to verify the paid shift's kernel equation on the
finitely many surviving basis generators before applying the
mixed-order spanning theorem. -/
theorem unitGram_shiftedSurvivor_surjective_of_basis
    {A ι R : Type*}
    [AddCommGroup A] [CommRing R]
    [Fintype ι] [DecidableEq ι]
    (modulus count : ℕ) [NeZero modulus]
    (word : ((ι → R) ×
      (Fin count → ZMod modulus)) →+ A)
    (hwordSurjective : Function.Surjective word)
    (includeBlock : (ι → R) →+ A)
    (hwordBlock : ∀ b : ι → R,
      word (b, 0) = includeBlock b)
    (gram : Matrix ι ι R) (hunit : IsUnit gram)
    (pairWithBlock : A →+ (ι → R))
    (hgram : ∀ b : ι → R,
      pairWithBlock (includeBlock b) = gram *ᵥ b)
    (shift : (Fin count → ZMod modulus) →+ (ι → R))
    (hshiftBasis : ∀ i : Fin count,
      pairWithBlock
        (word (shift
          (groupCopyCyclicUnit modulus count i),
          groupCopyCyclicUnit modulus count i)) = 0) :
    ∃ hshiftKer : ∀ c : Fin count → ZMod modulus,
        pairWithBlock (word (shift c, c)) = 0,
      Function.Surjective
        (unitGramShiftedSurvivorHom
          word pairWithBlock shift hshiftKer) := by
  let shiftedWord :
      (Fin count → ZMod modulus) →+ A := {
    toFun := fun c => word (shift c, c)
    map_zero' := by
      change word (shift 0, 0) = 0
      rw [map_zero shift]
      change word (0 : (ι → R) ×
        (Fin count → ZMod modulus)) = 0
      exact map_zero word
    map_add' := by
      intro x y
      change word (shift (x + y), x + y) =
        word (shift x, x) + word (shift y, y)
      rw [map_add]
      exact map_add word (shift x, x) (shift y, y)
  }
  have hzero : pairWithBlock.comp shiftedWord = 0 :=
    zmodWordHom_zero_of_basis modulus count
      (pairWithBlock.comp shiftedWord)
      (by intro i; exact hshiftBasis i)
  have hshiftKer (c : Fin count → ZMod modulus) :
      pairWithBlock (word (shift c, c)) = 0 := by
    have h := congrArg
      (fun f : (Fin count → ZMod modulus) →+
          (ι → R) => f c) hzero
    change pairWithBlock (word (shift c, c)) = 0 at h
    exact h
  exact ⟨hshiftKer,
    unitGram_shiftedSurvivor_surjective
      word hwordSurjective includeBlock hwordBlock
      gram hunit pairWithBlock hgram
      shift hshiftKer⟩

end SymPlGH.Core
