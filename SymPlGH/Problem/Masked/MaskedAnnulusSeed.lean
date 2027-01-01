module

public import SymPlGH.Problem.Marked.MarkedBundledStar
public import SymPlGH.Problem.Masked.MaskedAnnulusOrbit
public import SymPlGH.Problem.Masked.MaskedAnnulusRadialMoment
public import SymPlGH.Problem.Marked.MarkedBinaryPower

/-!
# Actual seed and radial path for the annulus

Both are single marked-star graphs with one bundle per leg.
The alternating four-leg seed drives the annulus orbit, and
pointwise powers of the two-leg radial path give the fourth
moment needed to identify the eigenvalue.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.MaskedAnnulusLayer

open SymPlGH Matrix
open SymPlGH.GHStatement (finiteOrderPhase_conjugate_eq_power)
open scoped Classical BigOperators Matrix ComplexConjugate

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

def fourWidth (period : ℕ) (i : Fin 4) := copies period (.radial i true)
def twoWidth (period : ℕ) : Fin 2 → ℕ := ![1,period - 1]

theorem fourWidth_sum (period : ℕ) (positive : 0 < period) :
    ∑ i, fourWidth period i = 2 * period := by
  rw [Fin.sum_univ_four]
  norm_num [fourWidth,copies,conjugated,show ¬ Even (3 : ℕ) by decide]
  omega

theorem twoWidth_sum (period : ℕ) (positive : 0 < period) :
    ∑ i, twoWidth period i = period := by
  rw [Fin.sum_univ_two]
  simp [twoWidth]
  omega

/-- The seed has the same alternating currents as the outer rim
of every subsequent annulus. -/
def seed (common : R.rightOrder = R.leftOrder) :
    ResidueBoundaryGadget R (fun _ : Fin 4 => false) :=
  MarkedBundledStar.gadget R (fourWidth R.leftOrder) [] (by
    rw [fourWidth_sum _ R.leftPositive,common]
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨2,Nat.mul_comm _ _⟩).symm)

/-- When the two shore orders agree, the annulus seed gadget has alternating current. -/
theorem seed_alternatingCurrent (common : R.rightOrder = R.leftOrder) :
    AlternatingCurrent (seed (R := R) common) := fun i =>
  MarkedBundledStar.portDegree R _ _ _ i

/-- A neutral mask at the centre of a path with one positive and
one conjugate incidence. -/
def radialPath (mask : Fin P.rightFields.length) (common : R.rightOrder = R.leftOrder)
    (neutralMask : R.right_grade mask = 0) : ResidueBoundaryGadget R (fun _ : Fin 2 => false) :=
  MarkedBundledStar.gadget R (twoWidth R.leftOrder) [mask] (by
    rw [twoWidth_sum _ R.leftPositive,common]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,neutralMask,zero_add]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm)

variable (embed : P.field.K →+* ℂ) (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)

abbrev MaskedAnnulusSeed.entries : Matrix (Fin l) (Fin r) ℂ := Matrix.of fun a b => embed (P.block a b)
open MaskedAnnulusSeed

include torsion in
/-- The embedded tensor of the annulus seed at four left colours is the alternating four-star of
    the embedded entries. -/
theorem embed_seed (common : R.rightOrder = R.leftOrder) (a : Fin 4 → Fin l) :
    embed ((seed (R := R) common).tensor (fun i => Sum.inl (a i))) =
      alternatingFourStar (entries (P := P) embed) a := by
  rw [seed,MarkedBundledStar.tensor_eq_sum]
  simp only [gradedProductTable,List.map_nil,List.prod_nil,Pi.one_apply,one_mul,map_sum,map_prod,
    alternatingFourStar]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  by_cases parity : Even i.val
  · simp [fourWidth,copies,conjugated,alternatingEntry,parity]
  · simpa [fourWidth,copies,conjugated,alternatingEntry,parity] using
      (finiteOrderPhase_conjugate_eq_power _ R.leftOrder R.leftPositive (torsion (a i) y)).symm

variable {q : ℕ} {Q : Presentation q q} {T : ResiduePalette Q}

def pairPins_maskedAnnulusSeed (a b : Fin q) : Fin 2 → Fin q ⊕ Fin q := fun i => Sum.inl ((![a,b] : Fin 2 → Fin q) i)

/-- The radial path reads the masked radial matrix. -/
theorem embed_radialPath (embed : Q.field.K →+* ℂ)
    (torsion : ∀ x y, embed (Q.block x y) ^ T.leftOrder = 1)
    (mask : Fin Q.rightFields.length) (common : T.rightOrder = T.leftOrder)
    (neutralMask : T.right_grade mask = 0)
    (S : Finset (Fin q)) (maskRead : ∀ j, embed (Q.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (a b : Fin q) :
    embed ((radialPath (R := T) mask common neutralMask).tensor (pairPins_maskedAnnulusSeed a b)) =
      maskedRadialMatrix (entries (P := Q) embed) S a b := by
  change embed ((radialPath (R := T) mask common neutralMask).tensor
    (fun i => Sum.inl ((![a,b] : Fin 2 → Fin q) i))) = _
  rw [radialPath,MarkedBundledStar.tensor_eq_sum,map_sum]
  simp only [Fin.prod_univ_two,twoWidth,Matrix.cons_val_zero,Matrix.cons_val_one,pow_one,
    gradedProductTable_apply,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    map_mul,map_pow,maskRead]
  have conjRead (j : Fin q) : embed (Q.block b j) ^ (T.leftOrder-1) = star (embed (Q.block b j)) :=
    (finiteOrderPhase_conjugate_eq_power _ T.leftOrder T.leftPositive (torsion b j)).symm
  simp_rw [conjRead]
  have sumOn : (∑ j : S, embed (Q.block a j.val) * star (embed (Q.block b j.val))) =
      ∑ j ∈ S, embed (Q.block a j) * star (embed (Q.block b j)) :=
    Finset.sum_attach S (fun j => embed (Q.block a j) * star (embed (Q.block b j)))
  change (∑ j, (if j ∈ S then 1 else 0) * (embed (Q.block a j) * star (embed (Q.block b j)))) =
    ∑ j : S, embed (Q.block a j.val) * star (embed (Q.block b j.val))
  rw [sumOn]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  simp

private def pairRead : ((Fin 2 → Fin q ⊕ Fin q) → Q.field.K) →ₗ[Q.field.K] (Fin q × Fin q → Q.field.K) where
  toFun f p := f (pairPins_maskedAnnulusSeed p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Schur powers of the radial path use actual parallel marked
graphs, all over the same fixed number field. -/
theorem finite_radialPowerRays (embed : Q.field.K →+* ℂ)
    (torsion : ∀ x y, embed (Q.block x y) ^ T.leftOrder = 1)
    (mask : Fin Q.rightFields.length) (common : T.rightOrder = T.leftOrder)
    (neutralMask : T.right_grade mask = 0)
    (S : Finset (Fin q)) (maskRead : ∀ j, embed (Q.rightFields.get mask j) = if j ∈ S then 1 else 0)
    (finite : (ResidueBoundaryGadget.rays T (fun _ : Fin 2 => false)).Finite) :
    (Set.range (fun n : ℕ => projectiveRay ℂ
      (fun p : Fin q × Fin q => maskedRadialMatrix (entries (P := Q) embed) S p.1 p.2 ^ (n+1)))).Finite := by
  let G := radialPath (R := T) mask common neutralMask
  let powers (n : ℕ) := Classical.choose (G.exists_tensor_power n)
  let f (n : ℕ) := pairRead (powers n).tensor
  have rays := ResidueBoundaryGadget.finite_linearRead_rays powers pairRead finite
  have mapped := finite_projectiveRays_coefficientMap embed (Set.range f) rays
  apply mapped.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨embed ∘ f n,⟨f n,Set.mem_range_self n,rfl⟩,congrArg (projectiveRay ℂ) ?_⟩
  funext p
  change embed ((powers n).tensor (pairPins_maskedAnnulusSeed p.1 p.2)) = _
  rw [Classical.choose_spec (G.exists_tensor_power n),map_pow,
    embed_radialPath embed torsion mask common neutralMask S maskRead]

end SymPlGH.TwoSorted.MaskedAnnulusLayer
