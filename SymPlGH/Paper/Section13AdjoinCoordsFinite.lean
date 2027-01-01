module

public import SymPlGH.Paper.Section13AdjoinCoordsFull
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Lemma 13.33(i): finite dimension at a full small calculus

If the small calculus is full in the large one, the maps of the result from a wire `X` of the large
calculus to another wire `X'` form a space of finite dimension whenever `X` has a dual with cups in
the large calculus (`passing_hom_finiteDimensional`).

The argument: by clause (j) the space is the direct sum over the simple wires `S_k` of the maps of the
large calculus from `S_k X` to `X'`, tensor the coordinate space of `S_k`; with the dual of `X` the
maps from `S_k X` to `X'` are the maps from `S_k` to `Z = X' X^∨`. By fullness the simple wires have
no nonzero maps between two of them and only numbers as maps to themselves in the large calculus; so
for the `k` with a nonzero map `f_k` from `S_k` to `Z` the maps `q_k = f_k^* f_k` of `Z` to itself
(`Z → S_k → Z`) are linearly independent in the finite-dimensional space of the maps of `Z` to itself
(the positivity of the large calculus gives `f_k f_k^* ≠ 0`), so only finitely many `k` occur
(`passing_nonzero_sectors_finite`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped DirectSum TensorProduct

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- A direct sum whose summands vanish outside a finite set, each of finite dimension, has finite
dimension. -/
theorem directSum_finite_of_support {ι : Type*} [DecidableEq ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] (T : Set ι) (hT : T.Finite)
    (zero : ∀ i, i ∉ T → Subsingleton (M i)) (fin : ∀ i, Module.Finite ℂ (M i)) :
    Module.Finite ℂ (⨁ i, M i) := by
  classical
  have := hT.fintype
  let φ : (∀ i : T, M i) →ₗ[ℂ] (⨁ i, M i) :=
    ∑ i : T, (DirectSum.lof ℂ ι M i).comp (LinearMap.proj i)
  have mem : ∀ x : ⨁ i, M i, x ∈ LinearMap.range φ := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i m =>
      by_cases hi : i ∈ T
      · refine ⟨Pi.single ⟨i, hi⟩ m, ?_⟩
        simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single ⟨i, hi⟩]
        · simp [DirectSum.lof_eq_of]
        · intro j _ hj; simp [Pi.single_apply, hj]
        · simp
      · haveI := zero i hi
        rw [Subsingleton.elim m 0, map_zero]
        exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have surj : Function.Surjective φ := fun x => mem x
  exact Module.Finite.of_surjective φ surj

variable (rows : ∀ X : C, d.toComplexDagger.RowState X)
  (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include fin in
/-- The maps of the large calculus between two wires form a space of finite dimension. -/
theorem large_hom_finite (P Q : LargeRanges d) : Module.Finite ℂ (P ⟶ Q) := by
  have := fin P.obj.X Q.obj.X
  exact Module.Finite.of_injective
    ({ toFun := fun f => DaggerKaroubi.underlying d.toComplexDagger f
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (P ⟶ Q) →ₗ[ℂ] (P.obj.X ⟶ Q.obj.X))
    (DaggerKaroubi.underlying_injective _)

include rows in
/-- **Positivity of the large calculus**: `f f^* = 0` only for `f = 0`. -/
theorem large_faithful {P Q : LargeRanges d} (f : P ⟶ Q)
    (h : f ≫ (largeDagger d).adjoint f = 0) : f = 0 := by
  have h' : DaggerKaroubi.underlying d.toComplexDagger f ≫
      d.toComplexDagger.adjoint (DaggerKaroubi.underlying d.toComplexDagger f) = 0 :=
    congrArg (DaggerKaroubi.underlying d.toComplexDagger) h
  apply DaggerKaroubi.underlying_injective d.toComplexDagger
  have := (rows (show DaggerKaroubi d.toComplexDagger from P).obj.X).faithful
    (show DaggerKaroubi d.toComplexDagger from Q).obj.X _ (by rw [h', map_zero])
  rw [this]
  rfl

/-- At a full small calculus, two different simple wires have no nonzero maps between them in the
large calculus. -/
theorem passingFull_sector_hom_zero (full : PassingFull R) {k l : SimpleSector (Ranges A)}
    (hkl : k ≠ l) (f : (centralImage (largeCentral R)).obj k.obj ⟶ (centralImage (largeCentral R)).obj l.obj) :
    f = 0 := by
  obtain ⟨g, hg⟩ := full k.obj l.obj f
  rw [← hg, (realSectors (A := A)).hom_zero k l hkl g, (centralImage (largeCentral R)).map_zero]

/-- At a full small calculus, the maps of a simple wire to itself in the large calculus are numbers. -/
theorem passingFull_sector_scalar (full : PassingFull R) (k : SimpleSector (Ranges A))
    (f : (centralImage (largeCentral R)).obj k.obj ⟶ (centralImage (largeCentral R)).obj k.obj) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨g, hg⟩ := full k.obj k.obj f
  obtain ⟨c, hc⟩ := (realSectors (A := A)).hom_scalar k g
  exact ⟨c, by rw [← hg, hc, (centralImage (largeCentral R)).map_smul,
    (centralImage (largeCentral R)).map_id]⟩

include rows fin in
/-- **Only finitely many simple wires map to a given wire**: at a full small calculus, the simple
wires with a nonzero map of the large calculus to a wire `Z` are finitely many. -/
theorem passing_nonzero_sectors_finite (full : PassingFull R) (Z : LargeRanges d) :
    {k : SimpleSector (Ranges A) |
      ∃ f : (centralImage (largeCentral R)).obj k.obj ⟶ Z, f ≠ 0}.Finite := by
  classical
  set T := {k : SimpleSector (Ranges A) |
    ∃ f : (centralImage (largeCentral R)).obj k.obj ⟶ Z, f ≠ 0}
  choose fk hfk using fun k : T => k.2
  let q : T → (Z ⟶ Z) := fun k => (largeDagger d).adjoint (fk k) ≫ fk k
  -- `f_k f_l^* = 0` for `k ≠ l`, and `f_k f_k^* = c_k 1` with `c_k ≠ 0`
  have cross : ∀ k l : T, k ≠ l → fk k ≫ (largeDagger d).adjoint (fk l) = 0 := by
    intro k l hkl
    exact passingFull_sector_hom_zero R full (fun e => hkl (Subtype.ext e)) _
  have self : ∀ k : T, ∃ c : ℂ, c ≠ 0 ∧ fk k ≫ (largeDagger d).adjoint (fk k) = c • 𝟙 _ := by
    intro k
    obtain ⟨c, hc⟩ := passingFull_sector_scalar R full k.1 (fk k ≫ (largeDagger d).adjoint (fk k))
    refine ⟨c, fun c0 => hfk k (large_faithful rows (fk k) ?_), hc⟩
    rw [hc, c0, zero_smul]
  have := large_hom_finite fin Z Z
  have li : LinearIndependent ℂ q := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    obtain ⟨c, hc0, hc⟩ := self i
    have e := congrArg (fun m => fk i ≫ m) hg
    simp only [Preadditive.comp_sum, Linear.comp_smul, Limits.comp_zero, q] at e
    rw [Finset.sum_eq_single i] at e
    · rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp, smul_smul] at e
      have := hfk i
      rcases smul_eq_zero.mp e with h | h
      · exact (mul_eq_zero.mp h).resolve_right hc0
      · exact absurd h this
    · intro j _ hj
      rw [← Category.assoc, cross i j (Ne.symm hj), Limits.zero_comp, smul_zero]
    · intro hi'; exact absurd hi hi'
  haveI : Finite T := li.finite
  exact Set.toFinite T

include rows fin in
/-- **Lemma 13.33(i), finite dimension**: at a full small calculus, the maps of the result from a
wire `X` of the large calculus to a wire `X'` form a space of finite dimension whenever `X` has a dual
`X^∨` with cups in the large calculus. -/
theorem passing_hom_finiteDimensional (full : PassingFull R) (X Xd X' : LargeRanges d)
    [ExactPairing X Xd] :
    FiniteDimensional ℂ (Hom (centralImage (largeCentral R)) (General.fibre A) X X') := by
  classical
  have hT := passing_nonzero_sectors_finite R rows fin full (X' ⊗ Xd)
  have zero : ∀ k : SimpleSector (Ranges A),
      k ∉ {k : SimpleSector (Ranges A) |
        ∃ f : (centralImage (largeCentral R)).obj k.obj ⟶ X' ⊗ Xd, f ≠ 0} →
      Subsingleton (((centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ X') ⊗[ℂ]
        ((General.fibre A).obj k.obj : Type)) := by
    intro k hk
    have hz : ∀ t : (centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ X', t = 0 := by
      intro t
      by_contra ht
      apply hk
      refine ⟨tensorRightHomEquiv _ X Xd X' t, fun h0 => ht ?_⟩
      rw [← (tensorRightHomEquiv _ X Xd X').symm_apply_apply t, h0]
      simp [tensorRightHomEquiv]
    haveI : Subsingleton ((centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ X') :=
      ⟨fun a b => by rw [hz a, hz b]⟩
    infer_instance
  have finM : ∀ k : SimpleSector (Ranges A), Module.Finite ℂ
      (((centralImage (largeCentral R)).obj k.obj ⊗ X ⟶ X') ⊗[ℂ]
        ((General.fibre A).obj k.obj : Type)) := by
    intro k
    haveI := large_hom_finite fin ((centralImage (largeCentral R)).obj k.obj ⊗ X) X'
    haveI : Module.Finite ℂ ((General.fibre A).obj k.obj : Type) :=
      Module.Finite.of_basis (General.fibreBasis k.obj)
    infer_instance
  have := directSum_finite_of_support _ _ hT zero finM
  exact Module.Finite.equiv (sectorEquiv (I := centralImage (largeCentral R)) (F := General.fibre A)
    (X := X) (Y := X') (realSectors (A := A))).symm

end SymPlGH.Paper.OneSided
