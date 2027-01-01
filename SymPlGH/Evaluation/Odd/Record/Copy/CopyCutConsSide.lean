module

public import Mathlib.Analysis.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The side of the cut at a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time, the later pairs crossing the first code),
Lemma 13.19.

* `sum6_reorder`: six finite sums, reordered;
* `consSide_algebra` (function algebra): **the side of the cut at `t :: ts` is the step merge of the first pair and
  the relative passage of `t`, the code `t` crossing the old frame (`Pk`, `Bk`), after the side at `ts`**, from the
  twisted merge (`hMC`), the code part of `t` after the code part of `ts` (`hC`), the twisted code part of `t` as its
  relative passage after the later pairs cross `t` (`hNt`), and the naturality of the merge of the later pairs for that
  crossing (`hMN`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

/-- Six finite sums, reordered. -/
theorem sum6_reorder {A B C D E G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype G]
    (F : A → B → C → D → E → G → ℂ) :
    ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ g : G, F a b c d e g =
      ∑ g : G, ∑ c : C, ∑ d : D, ∑ b : B, ∑ e : E, ∑ a : A, F a b c d e g := by
  have e1 : ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ g : G, F a b c d e g =
      ∑ q : A × B × C × D × E × G, F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  have e2 : ∑ g : G, ∑ c : C, ∑ d : D, ∑ b : B, ∑ e : E, ∑ a : A, F a b c d e g =
      ∑ q : G × C × D × B × E × A, F q.2.2.2.2.2 q.2.2.2.1 q.2.1 q.2.2.1 q.2.2.2.2.1 q.1 := by
    simp only [Fintype.sum_prod_type]
  rw [e1, e2]
  exact Fintype.sum_equiv
    { toFun := fun q => (q.2.2.2.2.2, q.2.2.1, q.2.2.2.1, q.2.1, q.2.2.2.2.1, q.1)
      invFun := fun q => (q.2.2.2.2.2, q.2.2.2.1, q.2.1, q.2.2.1, q.2.2.2.2.1, q.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ (fun _ => rfl)

section ConsSideAlgebra

variable {K Pt Pn Pn1 R Y Ht Wd Xc : Type} [Fintype K] [Fintype Pt] [Fintype Pn] [Fintype Pn1] [Fintype Y]
  [Fintype Ht]

/-- **The side of the cut at `t :: ts` from the side at `ts`** (function algebra): the step merge of the first pair
and the relative passage of `t`, then the code `t` crossing the old frame (`Pk` on the rows, `Bk` on the columns),
after the side at `ts`. -/
theorem consSide_algebra (e : Pn1 ≃ Pt × Pn)
    (m1 : K × Pn1 → K → ℂ) (m0 : K × Pn → K → ℂ) (s1 : K × Pt → K → ℂ) (T : Pt × Pn → Pn × Pt → ℂ)
    (hMC : ∀ a f b, m1 (a, f) b = ∑ U : Pt, ∑ G : Pn, T (e f) (G, U) * ∑ a₁ : K, m0 (a, G) a₁ * s1 (a₁, U) b)
    (C1 : Pn1 × R → Ht × Wd × Xc → ℂ) (C0 : Pn × Y → Wd × Xc → ℂ)
    (Dt : Pn1 × R → Ht × Pn × Y → ℂ) (Ot : Pt × R → Ht × Y → ℂ) (Mc : Pn × Ht → Ht × Pn → ℂ)
    (Pk : K × Ht → Ht × K → ℂ) (Bk : Ht × K → K × Ht → ℂ)
    (hC : ∀ f r h ω x', C1 (f, r) (h, ω, x') =
      ∑ g : Pn, ∑ x₁ : Y, Dt (f, r) (h, g, x₁) * C0 (g, x₁) (ω, x'))
    (hNt : ∀ (G : Pn) (U : Pt) r h (g : Pn) x₁,
      ∑ f : Pn1, star (T (e f) (G, U)) * Dt (f, r) (h, g, x₁) =
        ∑ h' : Ht, Ot (U, r) (h', x₁) * Mc (G, h') (h, g))
    (hMN : ∀ (b a₁ : K) (h' h : Ht) (g : Pn),
      ∑ G : Pn, star (m0 (b, G) a₁) * Mc (G, h') (h, g) =
        ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht, Pk (a₁, h') (h'', a₂) * star (m0 (b', g) a₂) * Bk (h'', b') (b, h))
    (a b : K) (r : R) (x' : Xc) (h : Ht) (ω : Wd) :
    ∑ f : Pn1, star (m1 (b, f) a) * C1 (f, r) (h, ω, x') =
      ∑ a₁ : K, ∑ x₁ : Y, ∑ U : Pt, ∑ h' : Ht, ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht,
        star (s1 (a₁, U) a) * Ot (U, r) (h', x₁) * Pk (a₁, h') (h'', a₂) * Bk (h'', b') (b, h) *
          ∑ g : Pn, star (m0 (b', g) a₂) * C0 (g, x₁) (ω, x') := by
  have e1 : ∀ f : Pn1, star (m1 (b, f) a) * C1 (f, r) (h, ω, x') =
      ∑ g : Pn, ∑ x₁ : Y, ∑ U : Pt, ∑ G : Pn, ∑ a₁ : K, star (s1 (a₁, U) a) * star (m0 (b, G) a₁) *
        (star (T (e f) (G, U)) * Dt (f, r) (h, g, x₁)) * C0 (g, x₁) (ω, x') := by
    intro f
    rw [hMC, hC]
    simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun U _ =>
      Finset.sum_congr rfl fun G _ => Finset.sum_congr rfl fun a₁ _ => ?_
    ring
  simp only [e1]
  rw [sum6_reorder]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun U _ => ?_
  have e2 : ∀ g : Pn, ∑ G : Pn, ∑ f : Pn1, star (s1 (a₁, U) a) * star (m0 (b, G) a₁) *
      (star (T (e f) (G, U)) * Dt (f, r) (h, g, x₁)) * C0 (g, x₁) (ω, x') =
      ∑ h' : Ht, ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht, star (s1 (a₁, U) a) * Ot (U, r) (h', x₁) *
        Pk (a₁, h') (h'', a₂) * Bk (h'', b') (b, h) * (star (m0 (b', g) a₂) * C0 (g, x₁) (ω, x')) := by
    intro g
    have e3 : ∀ G : Pn, ∑ f : Pn1, star (s1 (a₁, U) a) * star (m0 (b, G) a₁) *
        (star (T (e f) (G, U)) * Dt (f, r) (h, g, x₁)) * C0 (g, x₁) (ω, x') =
        star (s1 (a₁, U) a) * C0 (g, x₁) (ω, x') *
          (star (m0 (b, G) a₁) * ∑ h' : Ht, Ot (U, r) (h', x₁) * Mc (G, h') (h, g)) := by
      intro G
      rw [← hNt G U r h g x₁, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [e3]
    rw [← Finset.mul_sum]
    have e4 : ∑ G : Pn, star (m0 (b, G) a₁) * ∑ h' : Ht, Ot (U, r) (h', x₁) * Mc (G, h') (h, g) =
        ∑ h' : Ht, Ot (U, r) (h', x₁) * ∑ a₂ : K, ∑ b' : K, ∑ h'' : Ht,
          Pk (a₁, h') (h'', a₂) * star (m0 (b', g) a₂) * Bk (h'', b') (b, h) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [show (∑ G : Pn, star (m0 (b, G) a₁) * (Ot (U, r) (h', x₁) * Mc (G, h') (h, g))) =
          Ot (U, r) (h', x₁) * ∑ G : Pn, star (m0 (b, G) a₁) * Mc (G, h') (h, g) from by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun G _ => by ring, hMN b a₁ h' h g]
      simp only [Finset.mul_sum]
    rw [e4]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b' _ =>
      Finset.sum_congr rfl fun h'' _ => ?_
    ring
  simp only [e2]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]

end ConsSideAlgebra

end SymPlGH.Evaluation.Odd.Record
