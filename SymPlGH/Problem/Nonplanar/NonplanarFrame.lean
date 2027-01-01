module

public import SymPlGH.Problem.Language
public import SymPlGH.Core.Finite.FiniteHadamardPowers

/-!
# The nonplanar weighted-constraint frame

This is the semantic closure of a fixed finite weighted language under
parallel placement, arbitrary variable identification, unused boundary
variables and summation of an internal variable. No planar ordering is
imposed. No encoded CSP instance or machine-cost bound enters here.

The first finite-type result below needs only parallel placement and
identification: finiteness at external arity `d * d` forces every nonzero
entry ratio of every realized function to have finite multiplicative order.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {F : Type*} [Field F] {d : ℕ}

/-- The nonplanar closure of a fixed weighted language. All operations
have direct finite-CSP interpretations, including repeated variable
occurrences. -/
inductive NonplanarRealizable (L : WeightedLanguage F d) :
    (arity : ℕ) → ((Fin arity → Fin d) → F) → Prop
  | generator (label : Fin L.signatureCount) :
      NonplanarRealizable L (L.arity label) (L.signature label)
  | one (arity : ℕ) :
      NonplanarRealizable L arity (fun _ => 1)
  | mul {arity : ℕ} {first second : (Fin arity → Fin d) → F} :
      NonplanarRealizable L arity first →
      NonplanarRealizable L arity second →
      NonplanarRealizable L arity (fun x => first x * second x)
  | reindex {arity newArity : ℕ}
      {f : (Fin arity → Fin d) → F} :
      NonplanarRealizable L arity f →
      (index : Fin arity → Fin newArity) →
      NonplanarRealizable L newArity (fun x => f (x ∘ index))
  | sumLast {arity : ℕ} {f : (Fin (arity + 1) → Fin d) → F} :
      NonplanarRealizable L (arity + 1) f →
      NonplanarRealizable L arity
        (fun x => ∑ y : Fin d, f (Fin.snoc x y))

namespace WeightedLanguage

variable (L : WeightedLanguage F d)

/-- Realized functions of a fixed arity form a pointwise multiplicative
monoid. This is the Hadamard product, not matrix multiplication. -/
def hadamardMonoid (arity : ℕ) :
    Submonoid ((Fin arity → Fin d) → F) where
  carrier := {f | NonplanarRealizable L arity f}
  one_mem' := by
    change NonplanarRealizable L arity (fun _ => (1 : F))
    exact NonplanarRealizable.one arity
  mul_mem' := by
    intro first second hfirst hsecond
    change NonplanarRealizable L arity (fun x => first x * second x)
    exact NonplanarRealizable.mul hfirst hsecond

/-- The actual nonplanar projective frame, with a zero marker. -/
def frame (arity : ℕ) :
    Set (Submodule F ((Fin arity → Fin d) → F)) :=
  (L.hadamardMonoid arity).projectiveFrame F

/-- Finiteness at one external arity. -/
def FiniteFrameAt (arity : ℕ) : Prop := (L.frame arity).Finite

/-- Finiteness at all external arities. -/
def FiniteType : Prop := ∀ arity, L.FiniteFrameAt arity

/-- The finite-type property gives a root-of-unity condition on the
nonzero entries of each realized function. -/
theorem nonzero_entry_ratio_has_finite_order
    {arity : ℕ} (hfinite : L.FiniteFrameAt arity)
    {f : (Fin arity → Fin d) → F}
    (hf : NonplanarRealizable L arity f)
    {a b : Fin arity → Fin d} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (f a / f b) ^ k = 1 :=
  (L.hadamardMonoid arity).nonzero_entry_ratio_has_finite_order
    hfinite hf ha hb

end WeightedLanguage

/-- Encode the ordered pair of two labels at one coordinate in `d*d`
possible classes. -/
def assignmentPairIndex {arity : ℕ}
    (a b : Fin arity → Fin d) : Fin arity → Fin (d * d) :=
  fun i => finProdFinEquiv (a i, b i)

/-- The first colour of a numbered pair of colours. -/
def assignmentPairFirst : Fin (d * d) → Fin d :=
  fun i => (finProdFinEquiv.symm i).1

/-- The second colour of a numbered pair of colours. -/
def assignmentPairSecond : Fin (d * d) → Fin d :=
  fun i => (finProdFinEquiv.symm i).2

/-- Projecting a paired assignment to its first component recovers the first assignment. -/
@[simp] theorem assignmentPairFirst_comp {arity : ℕ}
    (a b : Fin arity → Fin d) :
    assignmentPairFirst ∘ assignmentPairIndex a b = a := by
  funext i
  simp [assignmentPairFirst, assignmentPairIndex]

/-- Projecting a paired assignment to its second component recovers the second assignment. -/
@[simp] theorem assignmentPairSecond_comp {arity : ℕ}
    (a b : Fin arity → Fin d) :
    assignmentPairSecond ∘ assignmentPairIndex a b = b := by
  funext i
  simp [assignmentPairSecond, assignmentPairIndex]

/-- External arity `d*d` is enough to force the root-of-unity ratio
condition at every arity. The size of a witnessing CSP gadget is *not*
bounded here. -/
theorem NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
    (L : WeightedLanguage F d)
    (hfinite : L.FiniteFrameAt (d * d))
    {arity : ℕ} {f : (Fin arity → Fin d) → F}
    (hf : NonplanarRealizable L arity f)
    {a b : Fin arity → Fin d} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ (f a / f b) ^ k = 1 := by
  let index := assignmentPairIndex a b
  let restricted : (Fin (d * d) → Fin d) → F :=
    fun x => f (x ∘ index)
  have hrestricted : NonplanarRealizable L (d * d) restricted :=
    NonplanarRealizable.reindex hf index
  have hfirst : restricted assignmentPairFirst = f a := by
    simp [restricted, index]
  have hsecond : restricted assignmentPairSecond = f b := by
    simp [restricted, index]
  obtain ⟨k, hk, hratio⟩ := L.nonzero_entry_ratio_has_finite_order
    hfinite hrestricted (a := assignmentPairFirst)
      (b := assignmentPairSecond)
      (by simpa only [hfirst] using ha)
      (by simpa only [hsecond] using hb)
  exact ⟨k, hk, by simpa only [hfirst, hsecond] using hratio⟩

namespace WeightedLanguage

end WeightedLanguage

end SymPlGH.Problem
