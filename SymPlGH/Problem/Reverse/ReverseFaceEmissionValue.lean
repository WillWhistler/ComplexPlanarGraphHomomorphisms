module

public import SymPlGH.Problem.Reverse.ReverseFaceEmissionIncidence
public import SymPlGH.Problem.Reverse.ReverseFaceNumberedValue

/-!
# Value on the literal emitted graph

Replacing its flagged arms by the charged pure-block copies uses the
same incidence equivalence. Every old vertex weight, including a pin
indicator, keeps its original left vertex address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider.ReverseFaceEmissionRead

open PlanarHom.MultiGraph SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {O : Type} [Fintype O] {n q : ℕ} {tail : O → ℕ}
    {negative : ∀ o : O, Fin (tail o+1) → Bool} {arrive : ReverseFaceVisit tail → Fin n}
    {out : ReverseFaceEmitterOutput} (r : ReverseFaceEmissionRead negative arrive out)

/-- The vertex weights of the emitted graph: the given weights at the original vertices and one at
    the new vertices. -/
def weights (weight : Fin n → Fin q → ℂ) : Fin out.1.1 → Fin q → ℂ :=
  Sum.elim weight (fun _ _ => 1) ∘ r.left.symm

omit [Fintype O] in
/-- The emitted weight at an old vertex is its original weight. -/
@[simp] theorem weights_old (weight : Fin n → Fin q → ℂ) (v : Fin n) :
    r.weights weight (r.left (.inl v)) = weight v := by
  simp [weights]

/-- The exact pure-block value on the graph written by the numerical
compiler, with duplicate correcting arms preserved. -/
theorem value (D : PlaneDrawing (reversePaidFaceGraph negative arrive).graph)
    (F : Matrix (Fin q) (Fin q) ℂ) (period : ℕ) (weight : Fin n → Fin q → ℂ) :
    let query := (r.flagged D).replicateEdges 1 (period-1)
    weightedEdgeTableValue query.val (Classical.choose query.property) (fun _ => F) (r.weights weight) (fun _ _ => 1) =
      reversePaidFaceValue negative arrive F period weight := by
  let flags := r.flagged D
  let count (e : Fin flags.val.1.val.edges.length) := if flags.flag e then period-1 else 1
  exact reverse_paid_face_replicated_value negative arrive period F weight flags.val.1 r.left r.right r.codeEdge count
    r.at_code_edge (fun e => by
      change (if (r.flagged D).flag (r.codeEdge e) then period-1 else 1) = _
      rw [r.flagged_at D,reversePaidFaceArmCopies_of_flag])

end SymPlGH.ProjectingSpider.ReverseFaceEmissionRead

namespace SymPlGH.ProjectingSpider

open scoped Classical BigOperators

/-- The three paid counters read the exact scalar of the selected pure
face object. One unit is charged per arm occurrence, including repeats. -/
theorem reverseFaceEmit_charge {O : Type} [Fintype O] {count n m q : ℕ} {tail : O → ℕ}
    (P : ProjectingHalf q) (payment : ℂ)
    (orbit : Fin count ≃ O) (visit : ReverseFaceVisit tail ≃ Fin m)
    (negative : ∀ o : O, Fin (tail o+1) → Bool) (arrive : ReverseFaceVisit tail → Fin n) :
    let ledger := (reverseFaceEmit (reverseFaceTypedRows orbit visit negative arrive)).2.2
    reversePaidFaceCharge negative P payment = P.scale⁻¹ ^ ledger.2.1 * payment ^ ledger.2.2 := by
  dsimp only
  rw [reverseFaceEmit_ledger,reversePaidFaceCharge,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum]
  change P.scale⁻¹ ^ (∑ o, Fintype.card (ReverseFacePaidColumn (negative o))) *
    payment ^ (∑ o, ∑ c : ReverseFacePaidColumn (negative o), _) =
      P.scale⁻¹ ^ Fintype.card (ReversePaidFaceColumn negative) *
        payment ^ (∑ c : ReversePaidFaceColumn negative, _)
  rw [Fintype.card_sigma,Fintype.sum_sigma]
  rfl

end SymPlGH.ProjectingSpider
