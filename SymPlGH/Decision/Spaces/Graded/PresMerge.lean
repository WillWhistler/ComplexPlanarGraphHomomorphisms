module

public import SymPlGH.Decision.Spaces.Graded.WrapMem
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.WithTopology

/-!
# Presentations with merged summands (Section 44)

Theorem 44.4: the components going to each identical word `P` are merged; the positive scalar matrix
`a^*a=Σ_m μ_m v_mv_m^*` is diagonalized on its range; in particular at most
`Σ_{P∈W_s} dim Hom(A,P) ≤ Σ_{P∈W_s} dim A dim P` components are needed for the finite word list `W_s` at the
prescribed length. The summands of an isometric embedding that end in the same word are merged: the maps `f_k : A → P`
contribute `Σ_k f_k f_k^*`, and diagonalizing the Gram matrix of their coefficients in a basis of `Hom(A, P)`
rewrites this sum as `Σ_m μ_m g_m g_m^*` with at most `dim Hom(A, P)` maps and positive weights `μ_m`
(`exists_merge`). An isometric embedding into the words of a finite set therefore gives a presentation (Section 43,
with the weights of `Pres`) with at most `Σ_P dim Hom(A, P)` summands (`exists_pres`); no inverse square root of a
Gram map is needed in the category.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory Matrix SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open scoped ComplexOrder

universe u v

section Merge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] (d : ComplexDagger C)

/-- The adjoint of a linear combination is the conjugate combination of the adjoints. -/
theorem adjoint_finset_sum_smul {A Q : C} {ι : Type*} (s : Finset ι) (c : ι → ℂ) (e : ι → (A ⟶ Q)) :
    d.adjoint (∑ i ∈ s, c i • e i) = ∑ i ∈ s, (starRingEnd ℂ (c i)) • d.adjoint (e i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ]

/-- The Gram map of a linear combination. -/
theorem comb_gram {A Q : C} {ι : Type*} [Fintype ι] (c : ι → ℂ) (e : ι → (A ⟶ Q)) :
    (∑ l, c l • e l) ≫ d.adjoint (∑ l, c l • e l) =
      ∑ l, ∑ l', (c l * starRingEnd ℂ (c l')) • (e l ≫ d.adjoint (e l')) := by
  rw [adjoint_finset_sum_smul, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Linear.smul_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [Linear.comp_smul, smul_smul]

/-- **Merging the summands into one word** (Theorem 44.4): a finite sum `Σ_k f_k f_k^*` of maps `A → P` equals
`Σ_m μ_m g_m g_m^*` for at most `dim Hom(A, P)` maps `g_m` and positive weights `μ_m`, by diagonalizing the Gram
matrix of the coefficients of the `f_k` in a basis of `Hom(A, P)`. -/
theorem exists_merge {A Q : C} [FiniteDimensional ℂ (A ⟶ Q)] {K : Type*} [Fintype K] (f : K → (A ⟶ Q)) :
    ∃ (n : ℕ) (g : Fin n → (A ⟶ Q)) (μ : Fin n → ℝ), n ≤ Module.finrank ℂ (A ⟶ Q) ∧ (∀ m, 0 < μ m) ∧
      ∑ k, f k ≫ d.adjoint (f k) = ∑ m, (μ m : ℂ) • (g m ≫ d.adjoint (g m)) := by
  classical
  set r := Module.finrank ℂ (A ⟶ Q)
  let e : Module.Basis (Fin r) ℂ (A ⟶ Q) := Module.finBasis ℂ (A ⟶ Q)
  let c : K → Fin r → ℂ := fun k => e.equivFun (f k)
  have hc : ∀ k, f k = ∑ l, c k l • e l := fun k => (e.sum_equivFun (f k)).symm
  let M : Matrix (Fin r) (Fin r) ℂ := ∑ k, vecMulVec (c k) (star (c k))
  have hM : M.PosSemidef := Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_vecMulVec_self_star (c k)
  have hMe : ∀ l l', M l l' = ∑ k, c k l * starRingEnd ℂ (c k l') := by
    intro l l'
    simp only [M, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    rfl
  -- the Gram sum in the basis
  have h1 : ∑ k, f k ≫ d.adjoint (f k) = ∑ l, ∑ l', M l l' • (e l ≫ d.adjoint (e l')) := by
    calc ∑ k, f k ≫ d.adjoint (f k)
        = ∑ k, ∑ l, ∑ l', (c k l * starRingEnd ℂ (c k l')) • (e l ≫ d.adjoint (e l')) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [hc k]
          exact comb_gram d (c k) e
      _ = ∑ l, ∑ l', M l l' • (e l ≫ d.adjoint (e l')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [hMe, Finset.sum_smul]
  -- the spectral decomposition of the coefficient Gram matrix
  let U : Matrix (Fin r) (Fin r) ℂ := (hM.1.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  let lam : Fin r → ℝ := hM.1.eigenvalues
  have hspec : M = U * diagonal (RCLike.ofReal ∘ lam) * star U := by
    have := hM.1.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have hMs : ∀ l l', M l l' = ∑ m, (lam m : ℂ) * (U l m * starRingEnd ℂ (U l' m)) := by
    intro l l'
    rw [hspec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    change U l m * ((lam m : ℂ)) * star (U l' m) = (lam m : ℂ) * (U l m * starRingEnd ℂ (U l' m))
    rw [RCLike.star_def]
    ring
  let g : Fin r → (A ⟶ Q) := fun m => ∑ l, U l m • e l
  have h2 : ∑ l, ∑ l', M l l' • (e l ≫ d.adjoint (e l')) = ∑ m, (lam m : ℂ) • (g m ≫ d.adjoint (g m)) := by
    calc ∑ l, ∑ l', M l l' • (e l ≫ d.adjoint (e l'))
        = ∑ l, ∑ l', ∑ m, (lam m : ℂ) • ((U l m * starRingEnd ℂ (U l' m)) • (e l ≫ d.adjoint (e l'))) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
          rw [hMs, Finset.sum_smul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [smul_smul]
      _ = ∑ l, ∑ m, ∑ l', (lam m : ℂ) • ((U l m * starRingEnd ℂ (U l' m)) • (e l ≫ d.adjoint (e l'))) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ m, ∑ l, ∑ l', (lam m : ℂ) • ((U l m * starRingEnd ℂ (U l' m)) • (e l ≫ d.adjoint (e l'))) :=
          Finset.sum_comm
      _ = ∑ m, (lam m : ℂ) • (g m ≫ d.adjoint (g m)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [comb_gram d (fun l => U l m) e, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.smul_sum]
  -- keep the positive eigenvalues
  have hnn : ∀ m, 0 ≤ lam m := fun m => hM.eigenvalues_nonneg m
  let P := {m : Fin r // 0 < lam m}
  have hP : ∑ m, (lam m : ℂ) • (g m ≫ d.adjoint (g m)) =
      ∑ p : P, (lam p.1 : ℂ) • (g p.1 ≫ d.adjoint (g p.1)) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun m => 0 < lam m) (fun m => by simp)
      (fun m => (lam m : ℂ) • (g m ≫ d.adjoint (g m)))]
    rw [Finset.sum_filter_of_ne]
    intro m _ hne
    by_contra hlt
    have h0 : lam m = 0 := le_antisymm (not_lt.1 hlt) (hnn m)
    apply hne
    rw [h0, Complex.ofReal_zero, zero_smul]
  refine ⟨Fintype.card P, fun i => g ((Fintype.equivFin P).symm i).1,
    fun i => lam ((Fintype.equivFin P).symm i).1, ?_, fun i => ((Fintype.equivFin P).symm i).2, ?_⟩
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
  · rw [h1, h2, hP]
    exact (Equiv.sum_comp (Fintype.equivFin P).symm
      (fun p : P => (lam p.1 : ℂ) • (g p.1 ≫ d.adjoint (g p.1)))).symm

end Merge

section Pres

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {τ : Type} {L : τ → C}

/-- A transport does not change the Gram map of a map. -/
theorem gram_eqToHom {A X Y : C} (f : A ⟶ X) (h : X = Y) :
    (f ≫ eqToHom h) ≫ d.adjoint (f ≫ eqToHom h) = f ≫ d.adjoint f := by
  subst h
  simp

/-- **A presentation from an isometric embedding into words** (Sections 43 and 44): maps `f_k : A → P_k` into the
readings of words of a finite set `Ws`, with `Σ_k f_k f_k^* = 1`, merged word by word (`exists_merge`), give a
presentation of `A` with at most `Σ_{P ∈ Ws} dim Hom(A, P)` summands, all of whose words lie in `Ws`, when every map
between the readings of two words of `Ws` belongs to `T`. -/
theorem exists_pres (T : WordCat L d) {A : C} (Ws : Finset (Word τ))
    [∀ P : Word τ, FiniteDimensional ℂ (A ⟶ real L P)]
    (fs : List (Σ P : Word τ, A ⟶ real L P)) (hfs : ∀ p ∈ fs, p.1 ∈ Ws)
    (hgram : (fs.map fun p => p.2 ≫ d.adjoint p.2).sum = 𝟙 A)
    (hT : ∀ P ∈ Ws, ∀ Q ∈ Ws, ∀ g : real L P ⟶ real L Q, g ∈ T.S P Q) :
    ∃ p : Pres T A, Fintype.card p.ι ≤ ∑ P ∈ Ws, Module.finrank ℂ (A ⟶ real L P) ∧ ∀ i, p.P i ∈ Ws := by
  classical
  let key : Fin fs.length → Ws := fun k => ⟨fs[k.1].1, hfs _ (List.getElem_mem k.2)⟩
  let fP : ∀ P : Ws, {k // key k = P} → (A ⟶ real L P.1) := fun P k =>
    fs[k.1.1].2 ≫ eqToHom (congrArg (fun x : Ws => real L x.1) k.2)
  have hm := fun P : Ws => exists_merge d.toComplexDagger (fP P)
  choose n g μ hn hμ hsum using hm
  refine ⟨⟨Σ P : Ws, Fin (n P), fun i => i.1.1, fun i => g i.1 i.2, fun i => μ i.1 i.2, fun i => hμ i.1 i.2, ?_,
    fun i k => hT _ i.1.2 _ k.1.2 _⟩, ?_, fun i => i.1.2⟩
  · rw [Fintype.sum_sigma]
    calc ∑ P : Ws, ∑ m, (μ P m : ℂ) • (g P m ≫ d.adjoint (g P m))
        = ∑ P : Ws, ∑ k : {k // key k = P}, fP P k ≫ d.adjoint (fP P k) :=
          Finset.sum_congr rfl fun P _ => (hsum P).symm
      _ = ∑ P : Ws, ∑ k : {k // key k = P}, fs[k.1.1].2 ≫ d.adjoint fs[k.1.1].2 :=
          Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun k _ => gram_eqToHom _ _
      _ = ∑ k : Fin fs.length, fs[k.1].2 ≫ d.adjoint fs[k.1].2 :=
          Fintype.sum_fiberwise key (fun k => fs[k.1].2 ≫ d.adjoint fs[k.1].2)
      _ = (fs.map fun p => p.2 ≫ d.adjoint p.2).sum :=
          Fin.sum_univ_fun_getElem fs (fun p => p.2 ≫ d.adjoint p.2)
      _ = 𝟙 A := hgram
  · show Fintype.card (Σ P : Ws, Fin (n P)) ≤ _
    rw [Fintype.card_sigma]
    calc ∑ P : Ws, Fintype.card (Fin (n P)) = ∑ P : Ws, n P := by simp
      _ ≤ ∑ P : Ws, Module.finrank ℂ (A ⟶ real L P.1) := Finset.sum_le_sum fun P _ => hn P
      _ = ∑ P ∈ Ws, Module.finrank ℂ (A ⟶ real L P) :=
          Finset.sum_coe_sort Ws (fun P => Module.finrank ℂ (A ⟶ real L P))

end Pres

end SymPlGH.Decision.Spaces.Graded
