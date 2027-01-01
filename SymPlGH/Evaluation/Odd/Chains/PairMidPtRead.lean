module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The action in the middle read at a point of the reference, through the passage of the point (Lemma 15.17)

See Lemma 15.17 (`J` is brought through `W^v`, and the two `C` legs act by the right action on `S^v` and the
left action on `S` at the matching cut; the reading at a pair of outer points) and Lemma 13.25 (the tensor rule:
the second branch is moved past `F(Y)` by `chi_Y`).

A **reading at the points of a reference** (`PtRead`) reads maps of words as matrices on a point and the coordinates
of the bundle, block-diagonal in the point; whiskering on the right by a word of a class (`wire`) reads by the right
tensor rule, whiskering on the left by the left tensor rule, the point passing the whiskering word by its passage
`pass`; associators of such words read as the regrouping of coordinates. Through such a reading the action in the
middle `midTensor r l` of a right action `r` and a left action `l` reads at a point `t` as the action of `r` at `t`
beside the action of `l` at the points `s` reached by passing `Wᵛ`, weighted by the passage
(`PtRead.rd_midTensor`): `Σ_(y₃, z, s) conj pass((z, s), (t, y')) pass((z, s), (t, y₃)) l_s(x' | b, x) r_t(y₃ | y, a)`.
When `l` is read at one point `t₀` only (the cut at the matching point), the action of `(a, b)` at `t` is the product
`R_(t, a) ⊗ L_b` of the right leg cut to `t₀` past `Wᵛ` (`PtRead.cutRAct`) and the left leg at `t₀`
(`PtRead.cutLAct`) (`PtRead.rd_midTensor_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- **A reading at the points of a reference**: block-diagonal in the point, the right tensor rule and the left
tensor rule through the passage of the point for whiskerings by words of a class, associators of such words as the
regrouping of coordinates. -/
structure PtRead where
  /-- The points of the reference. -/
  Pt : Type
  [ptFin : Fintype Pt]
  [ptDec : DecidableEq Pt]
  /-- The coordinates of the bundle of a word. -/
  ι : C → Type
  [fin : ∀ X, Fintype (ι X)]
  [dec : ∀ X, DecidableEq (ι X)]
  tens : ∀ X Y, ι (X ⊗ Y) ≃ ι X × ι Y
  /-- The words whiskered by the tensor rules. -/
  wire : C → Prop
  /-- The maps read. -/
  act : ∀ {X Y : C}, (X ⟶ Y) → Prop
  rd : ∀ {X Y : C}, (X ⟶ Y) → Matrix (Pt × ι Y) (Pt × ι X) ℂ
  /-- The passage of the point past a word. -/
  pass : ∀ X, Matrix (ι X × Pt) (Pt × ι X) ℂ
  act_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, act f → act g → act (f ≫ g)
  act_whiskerLeft : ∀ {X : C} {Y Y' : C} {f : Y ⟶ Y'}, wire X → act f → act (X ◁ f)
  act_whiskerRight : ∀ {X X' : C} {f : X ⟶ X'} {Y : C}, wire Y → act f → act (f ▷ Y)
  act_assoc_hom : ∀ {X Y Z : C}, wire X → wire Y → wire Z → act (α_ X Y Z).hom
  act_assoc_inv : ∀ {X Y Z : C}, wire X → wire Y → wire Z → act (α_ X Y Z).inv
  rd_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, act f → act g → rd (f ≫ g) = rd g * rd f
  rd_diag : ∀ {X Y : C} {f : X ⟶ Y}, act f → ∀ u w, u.1 ≠ w.1 → rd f u w = 0
  rd_whiskerRight : ∀ {X X' : C} {f : X ⟶ X'} {Y : C}, wire Y → act f → ∀ u w,
    rd (f ▷ Y) u w = rd f (u.1, (tens X' Y u.2).1) (w.1, (tens X Y w.2).1) *
      (if (tens X' Y u.2).2 = (tens X Y w.2).2 then 1 else 0)
  rd_whiskerLeft : ∀ {X : C} {Y Y' : C} {f : Y ⟶ Y'}, wire X → act f → ∀ u w,
    rd (X ◁ f) u w = ∑ z, ∑ s, ∑ s', star (pass X (z, s) (u.1, (tens X Y' u.2).1)) *
      rd f (s, (tens X Y' u.2).2) (s', (tens X Y w.2).2) * pass X (z, s') (w.1, (tens X Y w.2).1)
  rd_assoc_hom : ∀ {X Y Z : C}, wire X → wire Y → wire Z → ∀ u w, rd (α_ X Y Z).hom u w =
    if u.1 = w.1 ∧ (tens X (Y ⊗ Z) u.2).1 = (tens X Y (tens (X ⊗ Y) Z w.2).1).1 ∧
      (tens Y Z (tens X (Y ⊗ Z) u.2).2).1 = (tens X Y (tens (X ⊗ Y) Z w.2).1).2 ∧
      (tens Y Z (tens X (Y ⊗ Z) u.2).2).2 = (tens (X ⊗ Y) Z w.2).2 then 1 else 0
  rd_assoc_inv : ∀ {X Y Z : C}, wire X → wire Y → wire Z → ∀ u w, rd (α_ X Y Z).inv u w =
    if u.1 = w.1 ∧ (tens X Y (tens (X ⊗ Y) Z u.2).1).1 = (tens X (Y ⊗ Z) w.2).1 ∧
      (tens X Y (tens (X ⊗ Y) Z u.2).1).2 = (tens Y Z (tens X (Y ⊗ Z) w.2).2).1 ∧
      (tens (X ⊗ Y) Z u.2).2 = (tens Y Z (tens X (Y ⊗ Z) w.2).2).2 then 1 else 0
  wire_tensor : ∀ {X Y : C}, wire X → wire Y → wire (X ⊗ Y)

attribute [instance] PtRead.ptFin PtRead.ptDec PtRead.fin PtRead.dec

/-- A sum of a term under a condition independent of the summation variable. -/
theorem ptSum_ite_irrel {α : Type} [Fintype α] (P : Prop) [Decidable P] (g : α → ℂ) :
    ∑ z, (if P then g z else 0) = if P then ∑ z, g z else 0 := by
  split_ifs <;> simp

namespace PtRead

variable {C} (K : PtRead C)

/-- The coordinates of a product, as a pair. -/
abbrev pt (X Y : C) (a : K.ι X) (b : K.ι Y) : K.ι (X ⊗ Y) := (K.tens X Y).symm (a, b)

/-- A sum over the indices of `X ⊗ Y` is a double sum over the indices of `X` and `Y`. -/
theorem sum_tens (X Y : C) (f : K.ι (X ⊗ Y) → ℂ) : ∑ z, f z = ∑ a, ∑ b, f (K.pt X Y a b) := by
  rw [Fintype.sum_equiv (K.tens X Y) f (fun p => f (K.pt X Y p.1 p.2)) (fun z => by simp [pt]),
    Fintype.sum_prod_type]

/-- A sum over pairs of a point and an index is a double sum. -/
theorem sum_pair (X : C) (f : K.Pt × K.ι X → ℂ) : ∑ z, f z = ∑ s, ∑ x, f (s, x) := Fintype.sum_prod_type _

/-- Splitting the index of `X ⊗ Y` built from `a`, `b` returns `(a, b)`. -/
@[simp] theorem tens_pt (X Y : C) (a : K.ι X) (b : K.ι Y) : K.tens X Y (K.pt X Y a b) = (a, b) := by
  simp [pt]

/-- The index of `X ⊗ Y` built from two indices determines them. -/
@[simp] theorem pt_inj (X Y : C) (a a' : K.ι X) (b b' : K.ι Y) :
    K.pt X Y a b = K.pt X Y a' b' ↔ a = a' ∧ b = b' := by
  rw [(K.tens X Y).symm.injective.eq_iff, Prod.mk.injEq]

/-- **The action in the middle read at a point** (Lemma 15.17): `midTensor r l` at the point `t` is `r` at `t` beside
`l` at the points `s` reached by passing `Wᵛ`, weighted by the passage of the point. -/
theorem rd_midTensor {Wd X₁ X₂ W : C} {r : Wd ⊗ X₁ ⟶ Wd} {l : X₂ ⊗ W ⟶ W} (hWd : K.wire Wd) (h₁ : K.wire X₁)
    (h₂ : K.wire X₂) (hW : K.wire W) (hr : K.act r) (hl : K.act l) (t : K.Pt) (y' y : K.ι Wd) (x' x : K.ι W)
    (a : K.ι X₁) (b : K.ι X₂) :
    K.rd (((α_ Wd X₁ X₂).inv ▷ W) ≫ ((r ▷ X₂) ▷ W) ≫ (α_ Wd X₂ W).hom ≫ (Wd ◁ l)) (t, K.pt Wd W y' x')
        (t, K.pt (Wd ⊗ (X₁ ⊗ X₂)) W (K.pt Wd (X₁ ⊗ X₂) y (K.pt X₁ X₂ a b)) x) =
      ∑ y₃, ∑ z, ∑ s, star (K.pass Wd (z, s) (t, y')) * K.rd l (s, x') (s, K.pt X₂ W b x) *
        K.pass Wd (z, s) (t, y₃) * K.rd r (t, y₃) (t, K.pt Wd X₁ y a) := by
  have a1 := K.act_whiskerRight hW (K.act_assoc_inv hWd h₁ h₂)
  have a2 := K.act_whiskerRight hW (K.act_whiskerRight h₂ hr)
  have a3 := K.act_assoc_hom hWd h₂ hW
  have a4 := K.act_whiskerLeft hWd hl
  rw [K.rd_comp a1 (K.act_comp a2 (K.act_comp a3 a4)), K.rd_comp a2 (K.act_comp a3 a4), K.rd_comp a3 a4]
  simp only [Matrix.mul_apply, K.sum_pair, K.sum_tens, K.rd_whiskerLeft hWd hl,
    K.rd_whiskerRight hW (K.act_assoc_inv hWd h₁ h₂), K.rd_whiskerRight hW (K.act_whiskerRight h₂ hr),
    K.rd_whiskerRight h₂ hr, K.rd_assoc_inv hWd h₁ h₂, K.rd_assoc_hom hWd h₂ hW, tens_pt, pt_inj, mul_ite,
    ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, ite_and, ptSum_ite_irrel]
  rw [Finset.sum_eq_single t (fun s _ hs => Finset.sum_eq_zero fun y₂ _ => by
    rw [K.rd_diag hr _ _ hs, mul_zero]) (by simp)]
  have hl0 : ∀ y₂ z s, ∑ s', star (K.pass Wd (z, s) (t, y')) * K.rd l (s, x') (s', K.pt X₂ W b x) *
      K.pass Wd (z, s') (t, y₂) = star (K.pass Wd (z, s) (t, y')) * K.rd l (s, x') (s, K.pt X₂ W b x) *
      K.pass Wd (z, s) (t, y₂) := fun y₂ z s =>
    Finset.sum_eq_single s (fun s' _ h => by rw [K.rd_diag hl _ _ (Ne.symm h)]; ring) (by simp)
  simp only [hl0, Finset.sum_mul]

/-- **The right leg of the action in the middle at a point, cut to the point `t₀` reached past `Wᵛ`**:
`R_(t, a)(y', y) = Σ_(y₃, z) conj pass((z, t₀), (t, y')) pass((z, t₀), (t, y₃)) r_t(y₃ | y, a)`. -/
def cutRAct {Wd X₁ : C} (r : Wd ⊗ X₁ ⟶ Wd) (t₀ : K.Pt) (ta : K.Pt × K.ι X₁) : Matrix (K.ι Wd) (K.ι Wd) ℂ :=
  fun y' y => ∑ y₃, ∑ z, star (K.pass Wd (z, t₀) (ta.1, y')) * K.pass Wd (z, t₀) (ta.1, y₃) *
    K.rd r (ta.1, y₃) (ta.1, K.pt Wd X₁ y ta.2)

/-- **The left leg of the action in the middle at the point `t₀`**: `L_b(x', x) = l_(t₀)(x' | b, x)`. -/
def cutLAct {X₂ W : C} (l : X₂ ⊗ W ⟶ W) (t₀ : K.Pt) (b : K.ι X₂) : Matrix (K.ι W) (K.ι W) ℂ :=
  fun x' x => K.rd l (t₀, x') (t₀, K.pt X₂ W b x)

/-- **The action in the middle at a point is the product of its legs when the left action is read at one point**
(Lemma 15.17, the cut at the matching point): if `l` reads as zero at every point but `t₀`, the action of `(a, b)` in
the middle at `t` is `R_(t, a) ⊗ L_b`. -/
theorem rd_midTensor_cut {Wd X₁ X₂ W : C} {r : Wd ⊗ X₁ ⟶ Wd} {l : X₂ ⊗ W ⟶ W} (hWd : K.wire Wd)
    (h₁ : K.wire X₁) (h₂ : K.wire X₂) (hW : K.wire W) (hr : K.act r) (hl : K.act l) (t₀ : K.Pt)
    (hcut : ∀ s, s ≠ t₀ → ∀ x' u, K.rd l (s, x') (s, u) = 0) (t : K.Pt) (y' y : K.ι Wd) (x' x : K.ι W)
    (a : K.ι X₁) (b : K.ι X₂) :
    K.rd (((α_ Wd X₁ X₂).inv ▷ W) ≫ ((r ▷ X₂) ▷ W) ≫ (α_ Wd X₂ W).hom ≫ (Wd ◁ l)) (t, K.pt Wd W y' x')
        (t, K.pt (Wd ⊗ (X₁ ⊗ X₂)) W (K.pt Wd (X₁ ⊗ X₂) y (K.pt X₁ X₂ a b)) x) =
      K.cutRAct r t₀ (t, a) y' y * K.cutLAct l t₀ b x' x := by
  rw [K.rd_midTensor hWd h₁ h₂ hW hr hl]
  have h0 : ∀ y₃ z, ∑ s, star (K.pass Wd (z, s) (t, y')) * K.rd l (s, x') (s, K.pt X₂ W b x) *
      K.pass Wd (z, s) (t, y₃) * K.rd r (t, y₃) (t, K.pt Wd X₁ y a) =
      star (K.pass Wd (z, t₀) (t, y')) * K.rd l (t₀, x') (t₀, K.pt X₂ W b x) *
      K.pass Wd (z, t₀) (t, y₃) * K.rd r (t, y₃) (t, K.pt Wd X₁ y a) := fun y₃ z =>
    Finset.sum_eq_single t₀ (fun s _ hs => by rw [hcut s hs]; ring) (by simp)
  simp only [h0, cutRAct, cutLAct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end PtRead

end SymPlGH.Evaluation.Odd.Chains
