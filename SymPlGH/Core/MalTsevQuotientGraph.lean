module

public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# A common-prefix frame for the quotient-last graph

The graph appends the label as a coordinate of its own sort.
Before that coordinate the original frame handles common prefixes.
At the label coordinate, equal prefixes already fix the label.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH
open scoped Classical

noncomputable section

variable {D Q : Type*} {n : ℕ}

local notation "Tuple" => Fin n → D

/-- Extend the two operations to the union of their disjoint sorts. -/
def quotientGraphOperation (operation : D → D → D → D) (quotient : Q → Q → Q → Q) :
    D ⊕ Q → D ⊕ Q → D ⊕ Q → D ⊕ Q
  | .inl a, .inl b, .inl c => .inl (operation a b c)
  | .inr a, .inr b, .inr c => .inr (quotient a b c)
  | a, b, c => if a = b then c else a

/-- The quotient graph operation is Mal'tsev. -/
theorem quotientGraphOperation_malTsev
    {operation : D → D → D → D} {quotient : Q → Q → Q → Q}
    (first : IsMalTsev operation) (second : IsMalTsev quotient) :
    IsMalTsev (quotientGraphOperation operation quotient) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [quotientGraphOperation, first.1, second.1]
  · intro a b
    cases a <;> cases b <;> simp [quotientGraphOperation, first.2, second.2]

/-- The appended coordinate is separated from all original variables. -/
def quotientGraphRow (label : Tuple → Q) (a : Tuple) : Fin (n+1) → D ⊕ Q :=
  Fin.snoc (Sum.inl ∘ a) (Sum.inr (label a))

/-- The quotient graph row of a tuple agrees with the tuple on its first `n` positions. -/
@[simp] theorem quotientGraphRow_prefix (label : Tuple → Q) (a : Tuple) (i : Fin n) :
    quotientGraphRow label a i.castSucc = Sum.inl (a i) := by simp [quotientGraphRow]

/-- The last entry of a quotient graph row is the label. -/
@[simp] theorem quotientGraphRow_label (label : Tuple → Q) (a : Tuple) :
    quotientGraphRow label a (Fin.last n) = Sum.inr (label a) := by simp [quotientGraphRow]

/-- The labelled graph uses the original support and an exact last read. -/
def quotientGraph (support : Tuple → Prop) (label : Tuple → Q) (a : Fin (n+1) → D ⊕ Q) : Prop :=
  ∃ x, support x ∧ quotientGraphRow label x = a

/-- The quotient graph relation is preserved by the operation. -/
theorem quotientGraph_preserved {support : Tuple → Prop} {label : Tuple → Q}
    {operation : D → D → D → D} {quotient : Q → Q → Q → Q}
    (closure : PreservesRelation operation support)
    (hom : ∀ a b c, support a → support b → support c →
      label (tupleTernaryOperation operation a b c) = quotient (label a) (label b) (label c)) :
    PreservesRelation (quotientGraphOperation operation quotient) (quotientGraph support label) := by
  rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
  refine ⟨tupleTernaryOperation operation a b c,closure a b c ha hb hc,?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [quotientGraphRow_label, quotientGraphOperation, Sum.inr.injEq]
    exact hom a b c ha hb hc
  · simp [quotientGraphOperation, tupleTernaryOperation]

/-- Keep the original frame and one representative of each attained
label. Appending the labels to these rows gives a full frame. -/
theorem MalTsevFrame.quotientGraph_frame {support frame extended : Tuple → Prop}
    (base : MalTsevFrame support frame) (label : Tuple → Q)
    (keeps : ∀ a, frame a → extended a) (sound : ∀ a, extended a → support a)
    (cover : ∀ a, support a → ∃ b, extended b ∧ label b = label a) :
    MalTsevFrame (quotientGraph support label) (quotientGraph extended label) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a, sound a ha, rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := base.nonempty_of_nonempty a ha
    exact ⟨_,b,keeps b hb,rfl⟩
  · rintro i _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine Fin.lastCases (motive := fun i =>
      (∀ j : Fin (n+1), j.val < i.val → quotientGraphRow label a j = quotientGraphRow label b j) →
        ∃ first second : Fin (n+1) → D ⊕ Q,
          quotientGraph extended label first ∧ quotientGraph extended label second ∧
          first i = quotientGraphRow label a i ∧ second i = quotientGraphRow label b i ∧
          ∀ j, j.val < i.val → first j = second j) ?_ (fun j => ?_) i
    · intro pre
      have same : a = b := by
        funext j
        have h := pre j.castSucc j.isLt
        simpa only [quotientGraphRow_prefix, Sum.inl.injEq] using h
      subst b
      obtain ⟨a',ha',reads⟩ := cover a ha
      exact ⟨_,_,⟨a',ha',rfl⟩,⟨a',ha',rfl⟩,
        by simp [reads],by simp [reads],fun _ _ => rfl⟩
    · intro pre
      have before (j' : Fin n) (early : j'.val < j.val) : a j' = b j' := by
        have h := pre j'.castSucc early
        simpa only [quotientGraphRow_prefix, Sum.inl.injEq] using h
      obtain ⟨a',b',ha',hb',sameA,sameB,common⟩ := base.commonPrefix j a b ha hb before
      refine ⟨_,_,⟨a',keeps a' ha',rfl⟩,⟨b',keeps b' hb',rfl⟩,
        by simp [sameA],by simp [sameB],fun j' early => ?_⟩
      let inner : Fin n := ⟨j'.val, early.trans j.isLt⟩
      have address : inner.castSucc = j' := Fin.ext rfl
      rw [← address]
      simp [common inner early]

end
end SymPlGH.Core
