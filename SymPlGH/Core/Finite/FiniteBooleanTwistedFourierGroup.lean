module

public import SymPlGH.Core.Finite.FiniteBooleanFourthDifference
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten

/-!
# The hidden-colour group of a Boolean fourth-difference phase

The third derivative of a normalized Boolean phase is a symmetric
trilinear sign. Once that sign is represented through a separating
Boolean pairing, its representing vectors form a symmetric bilinear
map `κ`. The resulting twisted sum is an abelian group. These are the
source algebra steps, before any rank
classification or field/coset condition.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V C : Type*} [AddCommGroup V] [CommGroup C]

/-- Bilinear hidden correction for the visible Boolean group. -/
structure BooleanKappa (V : Type*) [AddCommGroup V] where
  kappa : V → V → V
  two_eq_zero : ∀ x : V, x + x = 0
  symmetric : ∀ x y, kappa x y = kappa y x
  add_left : ∀ x y z, kappa (x + y) z = kappa x z + kappa y z
  add_right : ∀ x y z, kappa x (y + z) = kappa x y + kappa x z

/-- Hidden and visible colours, with the group law determined by `κ`. -/
structure TwistedBoolean (K : BooleanKappa V) where
  visible : V
  hidden : V

namespace TwistedBoolean

variable (K : BooleanKappa V)

/-- The twisted law changes addition, not the finite colour carrier. -/
def equivProd : TwistedBoolean K ≃ V × V where
  toFun x := (x.visible, x.hidden)
  invFun p := ⟨p.1, p.2⟩
  left_inv := by rintro ⟨s, a⟩; rfl
  right_inv := by rintro ⟨s, a⟩; rfl

noncomputable instance [Fintype V] :
    Fintype (TwistedBoolean K) :=
  Fintype.ofEquiv (V × V) (equivProd K).symm

theorem kappa_zero_left (x : V) : K.kappa 0 x = 0 := by
  have h := K.add_left (0 : V) 0 x
  simp only [zero_add] at h
  have h' : K.kappa 0 x + 0 = K.kappa 0 x + K.kappa 0 x := by
    simpa only [add_zero] using h
  exact (add_left_cancel h').symm

theorem kappa_zero_right (x : V) : K.kappa x 0 = 0 := by
  rw [K.symmetric, kappa_zero_left]

/-- The twisted addition: add both parts, with the cocycle `κ` of the visible parts added to the
    hidden part. -/
def add (x y : TwistedBoolean K) : TwistedBoolean K :=
  ⟨x.visible + y.visible,
    x.hidden + y.hidden + K.kappa x.visible y.visible⟩

/-- The negation in the twisted group. -/
def neg (x : TwistedBoolean K) : TwistedBoolean K :=
  ⟨x.visible, x.hidden + K.kappa x.visible x.visible⟩

instance : Add (TwistedBoolean K) := ⟨add K⟩
instance : Zero (TwistedBoolean K) := ⟨⟨0, 0⟩⟩
instance : Neg (TwistedBoolean K) := ⟨neg K⟩
instance : Sub (TwistedBoolean K) := ⟨fun x y => add K x (neg K y)⟩

/-- Two elements of the twisted group with the same visible and hidden parts are equal. -/
@[ext] theorem ext {x y : TwistedBoolean K}
    (hvisible : x.visible = y.visible)
    (hhidden : x.hidden = y.hidden) : x = y := by
  cases x with
  | mk s a =>
    cases y with
    | mk t b =>
      cases hvisible
      cases hhidden
      rfl

instance : AddCommGroup (TwistedBoolean K) where
  add := add K
  zero := ⟨0, 0⟩
  neg := neg K
  sub x y := add K x (neg K y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    intro x y z
    apply TwistedBoolean.ext
    · change (x.visible + y.visible) + z.visible =
        x.visible + (y.visible + z.visible)
      exact add_assoc _ _ _
    · change (x.hidden + y.hidden + K.kappa x.visible y.visible) +
        z.hidden + K.kappa (x.visible + y.visible) z.visible =
          x.hidden + (y.hidden + z.hidden +
            K.kappa y.visible z.visible) +
            K.kappa x.visible (y.visible + z.visible)
      rw [K.add_left, K.add_right]
      abel
  zero_add := by
    intro x
    apply TwistedBoolean.ext
    · change (0 : V) + x.visible = x.visible
      exact zero_add _
    · change (0 : V) + x.hidden + K.kappa 0 x.visible = x.hidden
      simp [kappa_zero_left]
  add_zero := by
    intro x
    apply TwistedBoolean.ext
    · change x.visible + (0 : V) = x.visible
      exact add_zero _
    · change x.hidden + (0 : V) + K.kappa x.visible 0 = x.hidden
      simp [kappa_zero_right]
  neg_add_cancel := by
    intro x
    apply TwistedBoolean.ext
    · change x.visible + x.visible = 0
      exact K.two_eq_zero _
    · change (x.hidden + K.kappa x.visible x.visible) +
        x.hidden + K.kappa x.visible x.visible = 0
      rw [show (x.hidden + K.kappa x.visible x.visible) +
        x.hidden + K.kappa x.visible x.visible =
          (x.hidden + x.hidden) +
            (K.kappa x.visible x.visible +
              K.kappa x.visible x.visible) by abel]
      rw [K.two_eq_zero, K.two_eq_zero, zero_add]
  add_comm := by
    intro x y
    apply TwistedBoolean.ext
    · change x.visible + y.visible = y.visible + x.visible
      exact add_comm _ _
    · change x.hidden + y.hidden + K.kappa x.visible y.visible =
        y.hidden + x.hidden + K.kappa y.visible x.visible
      rw [K.symmetric y.visible x.visible]
      abel

/-- The visible part of a sum is the sum of the visible parts. -/
@[simp] theorem add_visible (x y : TwistedBoolean K) :
    (x + y).visible = x.visible + y.visible := rfl

/-- The hidden part of a sum is the sum of the hidden parts plus the kappa of the two visible
    parts. -/
@[simp] theorem add_hidden (x y : TwistedBoolean K) :
    (x + y).hidden =
      x.hidden + y.hidden + K.kappa x.visible y.visible := rfl

/-- The visible part of zero is zero. -/
@[simp] theorem zero_visible :
    (0 : TwistedBoolean K).visible = 0 := rfl

/-- The hidden part of zero is zero. -/
@[simp] theorem zero_hidden :
    (0 : TwistedBoolean K).hidden = 0 := rfl

/-- Twice an element of the twisted group has zero visible part and hidden part `κ(v, v)`. -/
theorem double (x : TwistedBoolean K) :
    x + x = ⟨0, K.kappa x.visible x.visible⟩ := by
  apply TwistedBoolean.ext
  · simp [K.two_eq_zero]
  · simp [K.two_eq_zero]

end TwistedBoolean

/-- A separating sign pairing represents each third derivative by a
unique hidden vector. This theorem derives the bilinear correction
law from the vanishing fourth difference, rather than assuming it. -/
def booleanKappaOfThirdDerivative
    (q : V → C)
    (htwo : ∀ x : V, x + x = 0)
    (hfour : ∀ a b c d x,
      groupFourthDerivative q a b c d x = 1)
    (sign : V → V → C)
    (hsign_add_left : ∀ x y z,
      sign (x + y) z = sign x z * sign y z)
    (hsign_separates : ∀ x y,
      (∀ z, sign x z = sign y z) → x = y)
    (kappa : V → V → V)
    (hkappa : ∀ x y z,
      sign (kappa x y) z =
        groupThirdDerivative q x y z 0) :
    BooleanKappa V where
  kappa := kappa
  two_eq_zero := htwo
  symmetric := by
    intro x y
    apply hsign_separates
    intro z
    rw [hkappa, hkappa,
      groupThirdDerivative_swap_first_second]
  add_left := by
    intro x y z
    apply hsign_separates
    intro r
    rw [hkappa, hsign_add_left, hkappa, hkappa,
      groupThirdDerivative_add_first q hfour]
  add_right := by
    intro x y z
    apply hsign_separates
    intro r
    rw [hkappa, hsign_add_left, hkappa, hkappa,
      groupThirdDerivative_add_second q hfour]

end SymPlGH.Core
