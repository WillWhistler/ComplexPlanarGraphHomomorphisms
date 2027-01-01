module

public import SymPlGH.Problem.Graph.GraphNormAssembly

/-!
# Norm certificates for a fixed ordinary coupon roster

A primitive coupon can have any fixed arity, and ordinary COPY
is available at every positive arity. The contraction certificate
records the one-port and adjacent two-port Grams at exactly the
joins and caps where their scalar factors are used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH Matrix
open scoped Classical BigOperators

variable {C K : Type} [Fintype C] [Field K]

/-- A finite ordinary coupon consists of its arity and coefficient
table in the ordered basis. -/
abbrev OrderedCoupon (C K : Type) := Σ n : ℕ, (Fin n → C) → K

/-- COPY on a nonempty word has one coefficient for each
constant assignment in its chosen sort. -/
def positiveCopyTensor (support : Finset C) (n : ℕ) (pins : Fin (n+1) → C) : K :=
  if pins 0 ∈ support ∧ ∀ i, pins i = pins 0 then 1 else 0

/-- A certificate for the arithmetic of ordered contractions.
It records the paired intervals and the reduced Grams used in
joining and closing them. Each sort uses a fixed support in the
common coordinate set. -/
inductive OrderedRosterAssembly (conjugate : K →+* K) (roster : Finset (OrderedCoupon C K))
    (copies : Finset (Finset C)) (one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)) (two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)) :
    ∀ n : ℕ, ((Fin n → C) → K) → Prop
  | coupon {n : ℕ} {table : (Fin n → C) → K} (listed : (⟨n,table⟩ : OrderedCoupon C K) ∈ roster) :
      OrderedRosterAssembly conjugate roster copies one two n table
  | copy {support : Finset C} (listed : support ∈ copies) (n : ℕ) :
      OrderedRosterAssembly conjugate roster copies one two (n+1) (positiveCopyTensor support n)
  | reindex {a b : ℕ} {f : (Fin a → C) → K} (pins : (Fin b → C) ≃ (Fin a → C))
      (source : OrderedRosterAssembly conjugate roster copies one two a f) :
      OrderedRosterAssembly conjugate roster copies one two b (f ∘ pins)
  | juxtapose {a b : ℕ} {f : (Fin a → C) → K} {g : (Fin b → C) → K}
      (first : OrderedRosterAssembly conjugate roster copies one two a f)
      (second : OrderedRosterAssembly conjugate roster copies one two b g) :
      OrderedRosterAssembly conjugate roster copies one two (a+b) (juxtaposeBoundaryTensors f g)
  | join {a b : ℕ} {f : (Fin (a+1) → C) → K} {g : (Fin (b+1) → C) → K}
      (leftGram : normalizedOrdinaryReducedGram conjugate (finalBoundaryArray f) ∈ one)
      (rightGram : normalizedOrdinaryReducedGram conjugate (finalBoundaryArray g) ∈ one)
      (first : OrderedRosterAssembly conjugate roster copies one two (a+1) f)
      (second : OrderedRosterAssembly conjugate roster copies one two (b+1) g) :
      OrderedRosterAssembly conjugate roster copies one two (a+b) (joinFinalTensor f g)
  | cap {b : ℕ} {f : (Fin (2+b) → C) → K}
      (gram : normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) ∈ two)
      (source : OrderedRosterAssembly conjugate roster copies one two (2+b) f) :
      OrderedRosterAssembly conjugate roster copies one two b (capInitialTensor f)

namespace OrderedRosterAssembly

variable {conjugate : K →+* K} {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)} {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

private def joinFactor (pair : Matrix (Fin 1 → C) (Fin 1 → C) K ×
    Matrix (Fin 1 → C) (Fin 1 → C) K) : K := (pair.1 * pair.2ᵀ).trace

private def capFactor (G : Matrix (Fin 2 → C) (Fin 2 → C) K) : K :=
  let cup : Matrix Unit (Fin 2 → C) K := initialPairCovector
  (cup * G * cupᵀ) () ()

end OrderedRosterAssembly
end SymPlGH
