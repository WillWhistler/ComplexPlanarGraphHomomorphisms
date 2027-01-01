module

public import SymPlGH.Decision.GroupBound.Minkowski
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Data.ZMod.Basic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The finite group bound `3^{bt²}`

Lemma 42.3, the finite group bound.

`card_le_three_pow_finrank`: a finite group of invertible endomorphisms of a
finite-dimensional rational vector space, all lying in a rational subspace `W`
of endomorphisms, has order at most `3 ^ dim W`. The lattice is the sum of
the translates of the lattice of a rational basis; it is `G`-stable, finitely
generated and spans. The `ℤ`-module `E` of elements of `W` preserving the
lattice is free of rank at most `dim W` (integral elements independent over
`ℤ` are independent over `ℚ`). Reduction of `E`-coordinates modulo three is
injective on `G` by Minkowski's lemma (`GroupBound.Minkowski`).

`card_le_three_pow`: a finite subgroup of `GL_t(K)` for a field `K` of degree
`b` over `ℚ` has order at most `3 ^ (b t²)`, taking for `W` the `K`-linear
endomorphisms of `K^t` as rational maps.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.GroupBound

open Module

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- **Finite group bound**, rational form (Lemma 42.3). -/
theorem card_le_three_pow_finrank (G : Subgroup (Module.End ℚ V)ˣ) [Finite G]
    (W : Submodule ℚ (Module.End ℚ V)) (hW : ∀ g ∈ G, ((g : (Module.End ℚ V)ˣ) : Module.End ℚ V) ∈ W) :
    Nat.card G ≤ 3 ^ finrank ℚ W := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set n := finrank ℚ V
  let e := Module.finBasis ℚ V
  -- the invariant lattice
  let gen : G × Fin n → V := fun p => ((p.1 : (Module.End ℚ V)ˣ) : Module.End ℚ V) (e p.2)
  let Λ : Submodule ℤ V := Submodule.span ℤ (Set.range gen)
  have hfin : Module.Finite ℤ Λ :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range gen))
  have he : ∀ i, e i ∈ Λ := fun i => Submodule.subset_span ⟨(1, i), by simp [gen]⟩
  have spans : Submodule.span ℚ (Λ : Set V) = ⊤ := by
    rw [eq_top_iff, ← e.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.2 he)
  have stable : ∀ g ∈ G, Preserves Λ ((g : (Module.End ℚ V)ˣ) : Module.End ℚ V) := by
    intro g hg v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨k, i⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨(⟨g, hg⟩ * k, i), ?_⟩
      simp [gen, Module.End.mul_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Λ.add_mem hx hy
    | smul z x _ hx => rw [map_zsmul]; exact Λ.smul_mem z hx
  -- the integral elements of `W`
  let E : Submodule ℤ (Module.End ℚ V) :=
    { carrier := {A | A ∈ W ∧ Preserves Λ A}
      add_mem' := fun ha hb => ⟨W.add_mem ha.1 hb.1, ha.2.add hb.2⟩
      zero_mem' := ⟨W.zero_mem, fun _ _ => by simp⟩
      smul_mem' := fun z A ha => ⟨by
          rw [← Int.cast_smul_eq_zsmul ℚ]; exact W.smul_mem _ ha.1,
        fun v hv => by
          rw [LinearMap.smul_apply]; exact Λ.smul_mem z (ha.2 v hv)⟩ }
  have hfree : Module.Free ℤ Λ := Module.free_of_finite_type_torsion_free'
  -- restriction to the lattice is injective
  let res : E →ₗ[ℤ] (Λ →ₗ[ℤ] Λ) :=
    { toFun := fun A =>
        { toFun := fun v => ⟨(A : Module.End ℚ V) v, A.2.2 v v.2⟩
          map_add' := fun x y => Subtype.ext (by simp)
          map_smul' := fun z x => Subtype.ext (by simp) }
      map_add' := fun A B => by ext; simp
      map_smul' := fun z A => by ext; simp }
  have res_inj : Function.Injective res := by
    intro A B hAB
    apply Subtype.ext
    apply LinearMap.ext_on spans
    intro v hv
    have := congrArg (fun f : Λ →ₗ[ℤ] Λ => ((f ⟨v, hv⟩ : Λ) : V)) hAB
    simpa [res] using this
  have hEfin : Module.Finite ℤ E := Module.Finite.of_injective res res_inj
  have hEfree : Module.Free ℤ E := Module.free_of_finite_type_torsion_free'
  let β := Module.Free.chooseBasis ℤ E
  let ι := Module.Free.ChooseBasisIndex ℤ E
  -- rank bound
  have hrank : Fintype.card ι ≤ finrank ℚ W := by
    have hZ : LinearIndependent ℤ fun i => ((β i : E) : Module.End ℚ V) :=
      β.linearIndependent.map' E.subtype (by simp)
    have hQ : LinearIndependent ℚ fun i => ((β i : E) : Module.End ℚ V) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).1 hZ
    have hW' : LinearIndependent ℚ fun i => (⟨(β i : E), (β i).2.1⟩ : W) :=
      LinearIndependent.of_comp W.subtype hQ
    exact hW'.fintype_card_le_finrank
  -- reduction modulo three
  have hGE : ∀ g ∈ G, ((g : (Module.End ℚ V)ˣ) : Module.End ℚ V) ∈ E :=
    fun g hg => ⟨hW g hg, stable g hg⟩
  let red : G → ι → ZMod 3 := fun g i => ((β.repr ⟨_, hGE g.1 g.2⟩ i : ℤ) : ZMod 3)
  have red_inj : Function.Injective red := by
    intro g h hgh
    have hdiv : ∀ i, (3 : ℤ) ∣ β.repr (⟨_, hGE g.1 g.2⟩ - ⟨_, hGE h.1 h.2⟩) i := by
      intro i
      have := congrFun hgh i
      simp only [red] at this
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
      rw [map_sub, Finsupp.sub_apply]
      have := dvd_neg.2 this
      simpa using this
    choose c hc using hdiv
    let D : E := β.repr.symm (Finsupp.equivFunOnFinite.symm c)
    have hdiff : (⟨_, hGE g.1 g.2⟩ - ⟨_, hGE h.1 h.2⟩ : E) = (3 : ℤ) • D := by
      apply β.repr.injective
      ext i
      have := hc i
      simp only [map_sub, Finsupp.sub_apply] at this
      simp [D, this]
    have hDiv : Div Λ 1 (((g : (Module.End ℚ V)ˣ) : Module.End ℚ V) -
        ((h : (Module.End ℚ V)ˣ) : Module.End ℚ V)) := by
      have := congrArg Subtype.val hdiff
      simp only [Submodule.coe_sub, Submodule.coe_smul] at this
      rw [this]
      intro v hv
      refine ⟨(D : Module.End ℚ V) v, D.2.2 v hv, ?_⟩
      rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℚ]
      simp
    have hk : (((h⁻¹ * g : G) : (Module.End ℚ V)ˣ) : Module.End ℚ V) - 1 =
        (((h⁻¹ : G) : (Module.End ℚ V)ˣ) : Module.End ℚ V) *
          (((g : (Module.End ℚ V)ˣ) : Module.End ℚ V) - ((h : (Module.End ℚ V)ˣ) : Module.End ℚ V)) := by
      simp [mul_sub]
    have hfo : IsOfFinOrder (((h⁻¹ * g : G) : (Module.End ℚ V)ˣ) : Module.End ℚ V) := by
      have hp : (h⁻¹ * g) ^ Nat.card G = 1 := pow_card_eq_one'
      have hp' : (((h⁻¹ * g : G) : (Module.End ℚ V)ˣ) : Module.End ℚ V) ^ Nat.card G = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← SubgroupClass.coe_pow, hp]; rfl
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.card_pos, hp'⟩
    have := eq_one_of_div_three spans hfo (stable _ (h⁻¹ * g).2)
      (by rw [hk]; exact hDiv.mul_left (stable _ (h⁻¹).2))
    have h1 : h⁻¹ * g = 1 := Subtype.ext (Units.ext (by simpa using this))
    rw [inv_mul_eq_one] at h1
    exact h1.symm
  calc Nat.card G ≤ Nat.card (ι → ZMod 3) := Nat.card_le_card_of_injective red red_inj
    _ = 3 ^ Fintype.card ι := by simp [Nat.card_eq_fintype_card]
    _ ≤ 3 ^ finrank ℚ W := Nat.pow_le_pow_right (by norm_num) hrank

section NumberField

variable {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] {t : ℕ}

/-- Matrices over `K` as rational endomorphisms of `K^t`. -/
def matrixEnd : Matrix (Fin t) (Fin t) K →ₗ[ℚ] Module.End ℚ (Fin t → K) where
  toFun M := (Matrix.toLin' M).restrictScalars ℚ
  map_add' M N := by ext; simp
  map_smul' q M := by
    apply LinearMap.ext; intro v
    simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, RingHom.id_apply,
      LinearMap.smul_apply]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_mul_assoc]
    simp only [Algebra.smul_def, Finset.mul_sum]

/-- The endomorphism of a product of matrices is the product of the endomorphisms. -/
theorem matrixEnd_mul (M N : Matrix (Fin t) (Fin t) K) :
    matrixEnd (M * N) = matrixEnd M * matrixEnd N := by
  ext v
  simp [matrixEnd, Matrix.toLin'_mul]

/-- The endomorphism of the identity matrix is the identity. -/
theorem matrixEnd_one : matrixEnd (1 : Matrix (Fin t) (Fin t) K) = 1 := by
  ext v
  simp [matrixEnd]

/-- Sending a matrix to its endomorphism is injective. -/
theorem matrixEnd_injective : Function.Injective (matrixEnd (K := K) (t := t)) := by
  intro M N h
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v; funext i
  exact congrFun (congrArg (fun f : Module.End ℚ (Fin t → K) => f v) h) i

/-- The monoid embedding `GL_t(K) → (End_ℚ K^t)ˣ`. -/
def glEnd : GL (Fin t) K →* (Module.End ℚ (Fin t → K))ˣ :=
  Units.map
    { toFun := matrixEnd
      map_one' := matrixEnd_one
      map_mul' := matrixEnd_mul }

/-- Sending an invertible matrix to its endomorphism is injective. -/
theorem glEnd_injective : Function.Injective (glEnd (K := K) (t := t)) := by
  intro g h hgh
  apply Units.ext
  exact matrixEnd_injective (congrArg Units.val hgh)

/-- **Finite group bound** (Lemma 42.3): a finite subgroup of `GL_t(K)`
for a field `K` of degree `b` over `ℚ` has order at most `3 ^ (b t²)`. -/
theorem card_le_three_pow (G : Subgroup (GL (Fin t) K)) [Finite G] :
    Nat.card G ≤ 3 ^ (finrank ℚ K * t ^ 2) := by
  let G' := G.map glEnd
  have hcard : Nat.card G' = Nat.card G :=
    Nat.card_congr (G.equivMapOfInjective glEnd glEnd_injective).symm
  have : Finite G' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  let W := LinearMap.range (matrixEnd (K := K) (t := t))
  have hW : ∀ g ∈ G', ((g : (Module.End ℚ (Fin t → K))ˣ) : Module.End ℚ (Fin t → K)) ∈ W := by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨(g : Matrix (Fin t) (Fin t) K), rfl⟩
  have hdim : finrank ℚ W ≤ finrank ℚ K * t ^ 2 := by
    calc finrank ℚ W ≤ finrank ℚ (Matrix (Fin t) (Fin t) K) := LinearMap.finrank_range_le _
      _ = finrank ℚ K * t ^ 2 := by rw [Module.finrank_matrix]; simp; ring
  rw [← hcard]
  exact (card_le_three_pow_finrank G' W hW).trans (Nat.pow_le_pow_right (by norm_num) hdim)

end NumberField

end SymPlGH.Decision.GroupBound
