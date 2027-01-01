module

public import SymPlGH.Core.Finite.FinitePrimeSeparation
public import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Prime characters on split abelian groups

Given a splitting into a finite-rank free group and a torsion group,
replace the free generators by distinct positive rational primes and
leave the torsion factor unchanged under a supplied complex character.
The resulting character agrees with the original on every finite-order
element. The splitting supplied by the finitely generated abelian-group
structure theorem is noncanonical.
-/

@[expose] public section

namespace SymPlGH.Core

variable {G T : Type*} [CommGroup G] [CommGroup T]
variable (J : Type*) [Fintype J]

/-- A character that replaces each free coordinate by its designated
prime and retains the original image of the torsion component. -/
noncomputable def splitPrimeCharacter
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ) : G →* ℂˣ where
  toFun g :=
    finitePrimeCharacter J (split g).1 *
      original (split.symm (1, (split g).2))
  map_one' := by
    change finitePrimeCharacter J (split 1).1 *
      original (split.symm (1, (split 1).2)) = 1
    simp only [map_one, Prod.fst_one, Prod.snd_one, one_mul]
    change original (split.symm (1 : (J → Multiplicative ℤ) × T)) = 1
    simp
  map_mul' x y := by
    have hfactor :
        split.symm (1, (split (x * y)).2) =
          split.symm (1, (split x).2) *
            split.symm (1, (split y).2) := by
      calc
        split.symm (1, (split (x * y)).2) =
            split.symm ((1, (split x).2) * (1, (split y).2)) := by
          congr 1
          simp [map_mul]
        _ = _ := map_mul _ _ _
    change finitePrimeCharacter J (split (x * y)).1 *
        original (split.symm (1, (split (x * y)).2)) = _
    rw [hfactor, map_mul]
    simp only [Prod.fst_mul, map_mul]
    ac_rfl

omit [Fintype J] in
/-- The free component of a finite-order element is trivial. -/
theorem freePart_eq_one_of_finiteOrder
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (g : G) (hg : IsOfFinOrder g) :
    (split g).1 = 1 := by
  have hsplit : IsOfFinOrder (split g) :=
    split.toMonoidHom.isOfFinOrder hg
  funext j
  exact (hsplit.fst.apply j).eq_one'

/-- A split prime character agrees with the original character on
every finite-order element. -/
theorem splitPrimeCharacter_torsion
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (g : G) (hg : IsOfFinOrder g) :
    splitPrimeCharacter J split original g = original g := by
  have hfree := freePart_eq_one_of_finiteOrder J split g hg
  have hrecover : split.symm (1, (split g).2) = g := by
    have hpair : (1, (split g).2) = split g := by
      apply Prod.ext
      · exact hfree.symm
      · rfl
    rw [hpair]
    simp
  simp [splitPrimeCharacter, hfree, hrecover]

/-- The torsion component contributes no complex magnitude. -/
theorem splitPrimeCharacter_norm
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (g : G) :
    ‖((splitPrimeCharacter J split original g : ℂˣ) : ℂ)‖ =
      ‖((finitePrimeCharacter J (split g).1 : ℂˣ) : ℂ)‖ := by
  have ht : IsOfFinOrder
      (split.symm (1, (split g).2)) :=
    split.symm.toMonoidHom.isOfFinOrder
      (IsOfFinOrder.prod_mk IsOfFinOrder.one
        (isOfFinOrder_of_finite _))
  have hphase : IsOfFinOrder
      (((original (split.symm (1, (split g).2)) : ℂˣ) : ℂ)) :=
    (Units.coeHom ℂ).isOfFinOrder
      (original.isOfFinOrder ht)
  change ‖((finitePrimeCharacter J (split g).1 : ℂˣ) : ℂ) *
      ((original (split.symm (1, (split g).2)) : ℂˣ) : ℂ)‖ = _
  rw [norm_mul, hphase.norm_eq_one, mul_one]

/-- Equality of magnitudes after prime purification forces equality
of the free coordinates in the chosen splitting. -/
theorem splitPrimeCharacter_free_eq_of_norm
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (first second : G)
    (heq :
      ‖((splitPrimeCharacter J split original first : ℂˣ) : ℂ)‖ =
        ‖((splitPrimeCharacter J split original second : ℂˣ) : ℂ)‖) :
    (split first).1 = (split second).1 := by
  rw [splitPrimeCharacter_norm J split original first,
    splitPrimeCharacter_norm J split original second] at heq
  exact finitePrimeCharacter_norm_injective J heq

/-- Equal prime-purified magnitudes imply that the quotient of the
original group elements has finite order. -/
theorem splitPrimeCharacter_ratio_finiteOrder_of_norm_eq
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (first second : G)
    (heq :
      ‖((splitPrimeCharacter J split original first : ℂˣ) : ℂ)‖ =
        ‖((splitPrimeCharacter J split original second : ℂˣ) : ℂ)‖) :
    IsOfFinOrder (first / second) := by
  have hfree := splitPrimeCharacter_free_eq_of_norm
    J split original first second heq
  have hfreeRatio : (split (first / second)).1 = 1 := by
    simp [map_div, hfree]
  have hsplit : IsOfFinOrder (split (first / second)) :=
    IsOfFinOrder.prod_iff.mpr
      ⟨by simpa only [hfreeRatio] using
          (IsOfFinOrder.one : IsOfFinOrder
            (1 : J → Multiplicative ℤ)),
        isOfFinOrder_of_finite _⟩
  simpa using split.symm.toMonoidHom.isOfFinOrder hsplit

/-- A finite-order quotient has equal image magnitudes under every
complex unit character. -/
theorem character_norm_eq_of_ratio_finiteOrder
    (character : G →* ℂˣ)
    (first second : G)
    (hfinite : IsOfFinOrder (first / second)) :
    ‖((character first : ℂˣ) : ℂ)‖ =
      ‖((character second : ℂˣ) : ℂ)‖ := by
  have hratio : IsOfFinOrder
      (((character (first / second) : ℂˣ) : ℂ)) :=
    (Units.coeHom ℂ).isOfFinOrder
      (character.isOfFinOrder hfinite)
  have hfactor : (character first : ℂˣ) =
      character second * character (first / second) := by
    simp [map_div]
  rw [hfactor, Units.val_mul, norm_mul,
    hratio.norm_eq_one, mul_one]

/-- The split prime character has equal norms exactly when the ratio has finite order. -/
theorem splitPrimeCharacter_norm_eq_iff_finiteOrder_ratio
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (first second : G) :
    ‖((splitPrimeCharacter J split original first : ℂˣ) : ℂ)‖ =
        ‖((splitPrimeCharacter J split original second : ℂˣ) : ℂ)‖ ↔
      IsOfFinOrder (first / second) := by
  constructor
  · exact splitPrimeCharacter_ratio_finiteOrder_of_norm_eq
      J split original first second
  · exact character_norm_eq_of_ratio_finiteOrder
      (splitPrimeCharacter J split original) first second

/-- When the original character is injective, replacing the free
coordinates by distinct primes preserves injectivity. -/
theorem splitPrimeCharacter_injective
    [Finite T]
    (split : G ≃* (J → Multiplicative ℤ) × T)
    (original : G →* ℂˣ)
    (horiginal : Function.Injective original) :
    Function.Injective (splitPrimeCharacter J split original) := by
  intro first second heq
  have hnorm := congrArg
    (fun unit : ℂˣ => ‖(unit : ℂ)‖) heq
  have hfinite := splitPrimeCharacter_ratio_finiteOrder_of_norm_eq
    J split original first second hnorm
  have hcharacter :
      splitPrimeCharacter J split original (first / second) = 1 := by
    simp [map_div, heq]
  rw [splitPrimeCharacter_torsion J split original
    (first / second) hfinite] at hcharacter
  have hratio : first / second = 1 := by
    apply horiginal
    simpa using hcharacter
  exact div_eq_one.mp hratio

end SymPlGH.Core
