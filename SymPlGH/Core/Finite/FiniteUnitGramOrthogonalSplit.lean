module

public import SymPlGH.Core.Finite.FinitePrimePowerGramUnitEntry
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Orthogonal remainder from any unit Gram block

One matrix theorem covers a selected cyclic block and an invertible
two-generator block at every residue characteristic. It constructs
the unique projection onto the selected coordinates and an additive
equivalence with the orthogonal kernel. The physical generator choice
and the source-paid computation of the matrix remain separate.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- A unit Gram block projects every ambient element onto unique
block coefficients, with its remainder in the pairing kernel. -/
theorem unitGram_orthogonal_decomposition
    {A : Type*} [AddCommGroup A]
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup (ι → R)]
    (gram : Matrix ι ι R) (hunit : IsUnit gram)
    (includeBlock : (ι → R) →+ A)
    (pairWithBlock : A →+ (ι → R))
    (hgram : ∀ coefficients,
      pairWithBlock (includeBlock coefficients) =
        gram *ᵥ coefficients)
    (v : A) :
    ∃! parts : (ι → R) × A,
      v = includeBlock parts.1 + parts.2 ∧
        pairWithBlock parts.2 = 0 := by
  obtain ⟨coefficients, hcoefficients⟩ :=
    (Matrix.mulVec_surjective_iff_isUnit.mpr hunit)
      (pairWithBlock v)
  let remainder := v - includeBlock coefficients
  have hrem : pairWithBlock remainder = 0 := by
    rw [show remainder = v - includeBlock coefficients from rfl,
      map_sub, hgram, hcoefficients, sub_self]
  have hsum : v = includeBlock coefficients + remainder := by
    dsimp [remainder]
    abel
  refine ⟨(coefficients, remainder), ⟨hsum, hrem⟩, ?_⟩
  intro parts hparts
  rcases parts with ⟨other, rest⟩
  rcases hparts with ⟨hv, hrest⟩
  have hother : gram *ᵥ other = pairWithBlock v := by
    rw [hv, map_add, hgram, hrest, add_zero]
  have hcoeff : other = coefficients :=
    (Matrix.mulVec_injective_of_isUnit hunit)
      (hother.trans hcoefficients.symm)
  rw [hcoeff] at hv
  have hrestEq : rest = remainder :=
    add_left_cancel (hv.symm.trans hsum)
  exact Prod.ext hcoeff hrestEq

/-- The selected unit Gram block and its pairing kernel are an
additive product presentation of the whole ambient group. -/
noncomputable def unitGramOrthogonalAddEquiv
    {A : Type*} [AddCommGroup A]
    {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [AddCommGroup (ι → R)]
    (gram : Matrix ι ι R) (hunit : IsUnit gram)
    (includeBlock : (ι → R) →+ A)
    (pairWithBlock : A →+ (ι → R))
    (hgram : ∀ coefficients,
      pairWithBlock (includeBlock coefficients) =
        gram *ᵥ coefficients) :
    ((ι → R) × pairWithBlock.ker) ≃+ A := by
  classical
  let f : ((ι → R) × pairWithBlock.ker) →+ A := {
    toFun := fun parts => includeBlock parts.1 + parts.2.val
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add,
        map_add, AddSubgroup.coe_add]
      abel
  }
  apply AddEquiv.ofBijective f
  constructor
  · intro x y hxy
    obtain ⟨chosen, _, hunique⟩ :=
      unitGram_orthogonal_decomposition gram hunit
        includeBlock pairWithBlock hgram (f x)
    have hx : (x.1, x.2.val) = chosen :=
      hunique _ ⟨rfl, x.2.property⟩
    have hy : (y.1, y.2.val) = chosen :=
      hunique _ ⟨hxy, y.2.property⟩
    have hparts : (x.1, x.2.val) = (y.1, y.2.val) :=
      hx.trans hy.symm
    exact Prod.ext (congrArg (fun p : (ι → R) × A => p.1) hparts)
      (Subtype.ext (congrArg (fun p : (ι → R) × A => p.2) hparts))
  · intro v
    obtain ⟨parts, hparts, _⟩ :=
      unitGram_orthogonal_decomposition gram hunit
        includeBlock pairWithBlock hgram v
    exact ⟨(parts.1, ⟨parts.2, hparts.2⟩), hparts.1.symm⟩

/-- A unit Gram block contributes its complete exact sum as a factor
when its cross-polarization with the orthogonal remainder is trivial.
The result applies uniformly to one- and two-generator pivots. -/
theorem unitGram_quadratic_orthogonal_sum_factor
    {A : Type*} [AddCommGroup A] [Fintype A]
    {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Fintype R]
    (gram : Matrix ι ι R) (hunit : IsUnit gram)
    (includeBlock : (ι → R) →+ A)
    (pairWithBlock : A →+ (ι → R))
    (hgram : ∀ coefficients,
      pairWithBlock (includeBlock coefficients) =
        gram *ᵥ coefficients)
    (phase : A → ℂ)
    (hphase : GroupCopyQuadraticPhase (⊤ : AddSubgroup A)
      (fun x => phase x.val))
    (horth : ∀ coefficients remainder,
      pairWithBlock remainder = 0 →
        groupCopyPolarization (⊤ : AddSubgroup A)
          (fun x => phase x.val)
          ⟨includeBlock coefficients, trivial⟩
          ⟨remainder, trivial⟩ = 1) :
    (∑ v : A, phase v) =
      (∑ coefficients : ι → R,
        phase (includeBlock coefficients)) *
      (∑ remainder : pairWithBlock.ker,
        phase remainder.val) := by
  classical
  let e := unitGramOrthogonalAddEquiv gram hunit
    includeBlock pairWithBlock hgram
  have hfactor (coefficients : ι → R)
      (remainder : pairWithBlock.ker) :
      phase (includeBlock coefficients + remainder.val) =
        phase (includeBlock coefficients) * phase remainder.val := by
    have hleft : phase (includeBlock coefficients) ≠ 0 :=
      hphase.ne_zero ⟨includeBlock coefficients, trivial⟩
    have hright : phase remainder.val ≠ 0 :=
      hphase.ne_zero ⟨remainder.val, trivial⟩
    have hpolar := horth coefficients remainder.val
      remainder.property
    have hquot :
        phase (includeBlock coefficients + remainder.val) /
          (phase (includeBlock coefficients) *
            phase remainder.val) = 1 := by
      simpa only [groupCopyPolarization, AddSubgroup.coe_add]
        using hpolar
    exact (div_eq_one_iff_eq
      (mul_ne_zero hleft hright)).mp hquot
  calc
    (∑ v : A, phase v) =
        ∑ parts : (ι → R) × pairWithBlock.ker,
          phase (e parts) := by
            exact Fintype.sum_equiv e.symm _ _ (fun v => by simp)
    _ = (∑ coefficients : ι → R,
          phase (includeBlock coefficients)) *
        (∑ remainder : pairWithBlock.ker,
          phase remainder.val) := by
      rw [Fintype.sum_prod_type]
      change (∑ coefficients : ι → R,
          ∑ remainder : pairWithBlock.ker,
            phase (includeBlock coefficients + remainder.val)) = _
      simp_rw [hfactor]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]

end SymPlGH.Core
