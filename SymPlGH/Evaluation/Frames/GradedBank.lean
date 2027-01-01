module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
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
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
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
# Graded charted banks

See Lemma 13.19 (the opened category: bimodules over the reference `K`, the balanced tensor
product, extra compatible maps), Lemma 15.17 (the bundles over one old slot and their
actual maps) and Section 15 (a map of the opened category is actual when it is the restriction of an actual
bimodule map).

A *graded charted bank* abstracts the bank of actual maps used by the frame theorems. Words are
tensored; a word is read through *charts*, isometries from a bigraded coordinate family into the word,
the grading by pairs `(α, β)` of points of the reference `K` (the multiplicity spaces `W_{αβ}` of a
`K`-bimodule). Maps between charted words are graded families of matrices, one per pair of points. The
tensor of two charted words is read on the fibred product `(I ⊗ J)_{αγ} = Σ_β I_{αβ} × J_{βγ}`: the
balanced tensor product over `K` contracts the middle point. Membership is closed under series (at an
isometric middle chart), parallel (the blockwise Kronecker product over the middle point), relabelling
along equivalences of the coordinates, and the reassociation of words.

* `GIdx G`: a bigraded coordinate family; `fprod`: the fibred product; `GMat I J`: graded maps;
  `gmul`, `gone`, `gkron`, `gsub`: series, identity, parallel and relabelling of graded maps.
* `GradedBank G`: the structure. At `G = Unit` it is an ordinary charted bank (the palette bank is its
  first instance); its restriction to diagonal families (`I_{αβ} = ∅` for `α ≠ β`) is the bank of the
  codes at each point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **A bigraded coordinate family**: finite coordinates `T α β` at every pair of points. -/
structure GIdx (G : Type) where
  T : G → G → Type
  [fin : ∀ a b, Fintype (T a b)]
  [dec : ∀ a b, DecidableEq (T a b)]

attribute [instance] GIdx.fin GIdx.dec

/-- **The fibred product** of two bigraded families, contracting the middle point:
`(I ⊗ J)_{αγ} = Σ_β I_{αβ} × J_{βγ}`. -/
abbrev fprod (I J : GIdx G) : GIdx G where
  T a c := Σ b : G, I.T a b × J.T b c

/-- **Graded maps** from `I` to `J`: one matrix at every pair of points. -/
abbrev GMat (I J : GIdx G) : Type := ∀ a b, Matrix (J.T a b) (I.T a b) ℂ

/-- Equivalences of bigraded families, pointwise. -/
abbrev GEquiv (I J : GIdx G) : Type := ∀ a b, I.T a b ≃ J.T a b

/-- Series of graded maps. -/
def gmul {I J K : GIdx G} (N : GMat J K) (M : GMat I J) : GMat I K := fun a b => N a b * M a b

/-- The identity graded map. -/
def gone (I : GIdx G) : GMat I I := fun _ _ => 1

/-- **Parallel of graded maps**: blockwise over the middle point, the Kronecker product of the blocks. -/
def gkron {I I' J J' : GIdx G} (M : GMat I J) (N : GMat I' J') : GMat (fprod I I') (fprod J J') :=
  fun a c => Matrix.blockDiagonal' (fun b => M a b ⊗ₖ N b c)

/-- Relabelling of a graded map along equivalences of the coordinates. -/
def gsub {I I' J J' : GIdx G} (M : GMat I J) (eJ : GEquiv J' J) (eI : GEquiv I' I) : GMat I' J' :=
  fun a b => (M a b).submatrix (eJ a b) (eI a b)

/-- The reassociation of the fibred product. -/
def fprodAssoc (I J K : GIdx G) : GEquiv (fprod (fprod I J) K) (fprod I (fprod J K)) := fun _ _ =>
  { toFun := fun ⟨c, ⟨b, i, j⟩, k⟩ => ⟨b, i, ⟨c, j, k⟩⟩
    invFun := fun ⟨b, i, ⟨c, j, k⟩⟩ => ⟨c, ⟨b, i, j⟩, k⟩
    left_inv := fun ⟨_, ⟨_, _, _⟩, _⟩ => rfl
    right_inv := fun ⟨_, _, ⟨_, _, _⟩⟩ => rfl }

/-- The identity equivalence of a bigraded family. -/
def grefl (I : GIdx G) : GEquiv I I := fun _ _ => Equiv.refl _

/-- Composition of equivalences of bigraded families. -/
def gtrans {I J K : GIdx G} (e : GEquiv I J) (f : GEquiv J K) : GEquiv I K := fun a b => (e a b).trans (f a b)

/-- The inverse of an equivalence of bigraded families. -/
def gsymm {I J : GIdx G} (e : GEquiv I J) : GEquiv J I := fun a b => (e a b).symm

/-- **A graded charted bank** (Lemma 13.19 and Section 15): words with a tensor, charts of bigraded coordinate
families, and membership of graded maps between charted words, closed under series at an isometric
middle chart, parallel over the fibred product, relabelling and the reassociation of words. -/
structure GradedBank.{u} (G : Type) [Fintype G] [DecidableEq G] where
  Wd : Type u
  tensor : Wd → Wd → Wd
  Chart : Wd → GIdx G → Type
  iso : ∀ {w : Wd} {I : GIdx G}, Chart w I → Prop
  prod : ∀ {u v : Wd} {I J : GIdx G}, Chart u I → Chart v J → Chart (tensor u v) (fprod I J)
  relabel : ∀ {w : Wd} {I I' : GIdx G}, Chart w I → GEquiv I' I → Chart w I'
  /-- The reassociation of a chart of `(u ⊗ v) ⊗ w` to `u ⊗ (v ⊗ w)`. -/
  assocW : ∀ {u v w : Wd} {I : GIdx G}, Chart (tensor (tensor u v) w) I → Chart (tensor u (tensor v w)) I
  Mem : ∀ {u v : Wd} {I J : GIdx G}, Chart u I → Chart v J → Set (GMat I J)
  series : ∀ {u v w : Wd} {I J K : GIdx G} {A : Chart u I} {B : Chart v J} {C : Chart w K}
    {M : GMat I J} {N : GMat J K}, iso B → M ∈ Mem A B → N ∈ Mem B C → gmul N M ∈ Mem A C
  parallel : ∀ {u v u' v' : Wd} {I J I' J' : GIdx G} {A : Chart u I} {B : Chart v J} {A' : Chart u' I'}
    {B' : Chart v' J'} {M : GMat I J} {N : GMat I' J'},
    M ∈ Mem A B → N ∈ Mem A' B' → gkron M N ∈ Mem (prod A A') (prod B B')
  relabel_mem : ∀ {u v : Wd} {I J I' J' : GIdx G} {A : Chart u I} {B : Chart v J} {M : GMat I J}
    (eI : GEquiv I' I) (eJ : GEquiv J' J), M ∈ Mem A B → gsub M eJ eI ∈ Mem (relabel A eI) (relabel B eJ)
  relabel_refl : ∀ {w : Wd} {I : GIdx G} (A : Chart w I), relabel A (grefl I) = A
  relabel_relabel : ∀ {w : Wd} {I I' I'' : GIdx G} (A : Chart w I) (e : GEquiv I' I) (f : GEquiv I'' I'),
    relabel (relabel A e) f = relabel A (gtrans f e)
  assocW_in : ∀ {u v w x : Wd} {I J : GIdx G} (X : Chart (tensor (tensor u v) w) I) (Y : Chart x J)
    (M : GMat I J), M ∈ Mem X Y ↔ M ∈ Mem (assocW X) Y
  assocW_out : ∀ {u v w x : Wd} {I J : GIdx G} (Y : Chart x I) (X : Chart (tensor (tensor u v) w) J)
    (M : GMat I J), M ∈ Mem Y X ↔ M ∈ Mem Y (assocW X)
  assocW_prod : ∀ {u v w : Wd} {I J K : GIdx G} (A : Chart u I) (B : Chart v J) (C : Chart w K),
    assocW (prod (prod A B) C) = relabel (prod A (prod B C)) (fprodAssoc I J K)
  iso_prod : ∀ {u v : Wd} {I J : GIdx G} {A : Chart u I} {B : Chart v J}, iso A → iso B → iso (prod A B)
  iso_relabel : ∀ {w : Wd} {I I' : GIdx G} {A : Chart w I} (e : GEquiv I' I), iso A → iso (relabel A e)
  iso_assocW : ∀ {u v w : Wd} {I : GIdx G} {X : Chart (tensor (tensor u v) w) I}, iso X → iso (assocW X)

end SymPlGH.Evaluation.Frames
