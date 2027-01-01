module

public import SymPlGH.Problem.Ordinary.OrdinaryRosterReflection

/-!
# Close matching ordered boundaries in a fixed roster

After juxtaposing a tensor and the reflection of the other,
each cap pairs the next corresponding two ports. The
certificate records the Gram of that adjacent cut before it
is closed. The final scalar is the full colour pairing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedRosterAssembly

open Matrix SymPlGH
open scoped Classical BigOperators

variable {C K : Type} [Fintype C] [Field K]

/-- At each step the two selected ports precede the remaining pairs. -/
def pairedPortCount : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 + pairedPortCount n

omit [Fintype C] in
/-- Assignments in the cap order correspond to one assignment
on each of the original ordered boundaries. -/
def pairedAssignments : (n : ℕ) → (Fin (pairedPortCount n) → C) ≃ (Fin n → C) × (Fin n → C)
  | 0 => ⟨fun _ => (Fin.elim0,Fin.elim0),fun _ => Fin.elim0,
      fun _ => funext fun i => i.elim0,
      fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)⟩
  | n+1 => (Fin.appendEquiv 2 (pairedPortCount n)).symm.trans
      (((finTwoArrowEquiv C).prodCongr (pairedAssignments n)).trans
        ((Equiv.prodProdProdComm C C (Fin n → C) (Fin n → C)).trans
          ((Fin.consEquiv (fun _ : Fin (n+1) => C)).prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => C)))))

/-- Juxtapose the two boundary tensors and put the corresponding
pairs in the cap order. -/
def pairedTensor {n : ℕ} (f g : (Fin n → C) → K) (pins : Fin (pairedPortCount n) → C) : K :=
  let pair := pairedAssignments n pins
  f pair.1 * g pair.2

/-- The exact value after all the ordered caps. -/
def pairedCapValue : (n : ℕ) → ((Fin (pairedPortCount n) → C) → K) → K
  | 0, f => f Fin.elim0
  | n+1, f => pairedCapValue n (capInitialTensor f)

variable {conjugate : K →+* K} {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

/-- The successive adjacent retained Grams of the closed pairing.
The discarded coordinates may be ordered by their later caps. -/
def PairedCapReads (conjugate : K →+* K) (two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)) :
    (n : ℕ) → ((Fin (pairedPortCount n) → C) → K) → Prop
  | 0, _ => True
  | n+1, f => normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) ∈ two ∧
      PairedCapReads conjugate two n (capInitialTensor f)

end SymPlGH.OrderedRosterAssembly
