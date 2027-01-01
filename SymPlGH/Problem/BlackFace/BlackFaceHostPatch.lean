module

public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Diagram.OrderedGadgetCorolla
public import SymPlGH.Diagram.OrderedGadgetStrand
public import SymPlGH.Diagram.OrderedGadgetAdjacentPairPlanarity
public import SymPlGH.Source.Substitution.RotationSplice
public import SymPlGH.Bridge.Palette.PaletteLastFirstJoinValue

/-!
# Ordered product patch for a black face

The product coupon has its output first, followed by its left and
right inputs. Attach the tail at the right input, then cap the
root with the trace. The exterior positions are the original
leaf inputs in their walk order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Source.Permutation

open SymPlGH.Bridge

variable {K : Type} {d : ℕ}

/-- Sew the last port of the first disc to the first port of the
second, preserving the two surviving intervals. -/
def attachHostDiscs {a b : ℕ} (first : OrderedGadget K d (a+1))
    (second : OrderedGadget K d (b+1)) : OrderedGadget K d (a+b) :=
  let both := (first.juxtapose second).castPortCount (by omega : (a+1)+(b+1) = (a+b)+2)
  (both.closePair (middlePairFirst a b) (middlePairSecond a b) (middlePair_distinct a b)).castPortCount
    (by omega)

open scoped BigOperators in
private theorem attachHostDiscs_value [CommSemiring K] {a b : ℕ}
    (first : OrderedGadget K d (a+1)) (second : OrderedGadget K d (b+1))
    (left : Fin a → Domain d) (right : Fin b → Domain d) :
    (attachHostDiscs first second).evaluate (Fin.append left right) =
      ∑ x : Domain d, first.evaluate (Fin.snoc left x) * second.evaluate (Fin.cons x right) := by
  rw [attachHostDiscs,evaluate_castPortCount,evaluate_closePair]
  unfold HalfEdge.contractBoundaryPair
  apply Finset.sum_congr rfl
  intro x _
  rw [evaluate_castPortCount]
  simp only [Function.comp_assoc]
  rw [lastFirstJoin_extendedAssignment,evaluate_juxtapose]
  congr 1
  · apply congrArg first.evaluate
    funext i
    exact Fin.append_left _ _ i
  · apply congrArg second.evaluate
    funext i
    exact Fin.append_right _ _ i

private theorem vertexCount_castPortCount {m n : ℕ} (h : m = n) (G : OrderedGadget K d m) :
    (G.castPortCount h).shape.vertexCount = G.shape.vertexCount := by
  subst n
  rfl

private theorem attachHostDiscs_count {a b : ℕ}
    (first : OrderedGadget K d (a+1)) (second : OrderedGadget K d (b+1)) :
    (attachHostDiscs first second).shape.vertexCount = first.shape.vertexCount + second.shape.vertexCount := by
  rw [attachHostDiscs,vertexCount_castPortCount]
  change (ShapeCode.gluePair _ _ _ _ _).vertexCount = _
  rw [ShapeCode.gluePair_vertexCount,vertexCount_castPortCount]
  rfl

/-- The open comb has one output followed by all its input
strands. The single-input comb is a literal wire. -/
def blackFaceOpenHostPatch (product : (Fin 3 → Domain d) → K) :
    (n : ℕ) → OrderedGadget K d (n+2)
  | 0 => strand K d
  | n+1 => (attachHostDiscs (a := 2) (b := n+1)
      (corolla d 3 product) (blackFaceOpenHostPatch product n)).castPortCount (by omega)

open scoped BigOperators in
/-- The first product receives the next occurrence and the output
of the ordered tail. The same output colour is used at both ends. -/
theorem blackFaceOpenHostPatch_value_succ [CommSemiring K]
    (product : (Fin 3 → Domain d) → K) (n : ℕ) (out first : Domain d)
    (tail : Fin (n+1) → Domain d) :
    (blackFaceOpenHostPatch product (n+1)).evaluate (Fin.cons out (Fin.cons first tail)) =
      ∑ x : Domain d, product ![out,first,x] *
        (blackFaceOpenHostPatch product n).evaluate (Fin.cons x tail) := by
  rw [blackFaceOpenHostPatch,evaluate_castPortCount]
  have inputs : Fin.cons out (Fin.cons first tail) ∘ Fin.cast (by omega : 2+(n+1)=(n+1)+2) =
      Fin.append (![out,first] : Fin 2 → Domain d) tail := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      fin_cases j <;> rfl
    · rw [Fin.append_right,Function.comp_apply]
      have position : Fin.cast (by omega : 2+(n+1)=(n+1)+2) (Fin.natAdd 2 j) = j.succ.succ := by
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd,Fin.val_succ]
        omega
      rw [position,Fin.cons_succ,Fin.cons_succ]
  rw [inputs,attachHostDiscs_value]
  apply Finset.sum_congr rfl
  intro x _
  rw [evaluate_corolla]
  have slots : Fin.snoc (![out,first] : Fin 2 → Domain d) x = ![out,first,x] := by
    funext i
    fin_cases i <;> rfl
  rw [slots]

/-- Close the comb by one trace coupon, retaining the walk
positions as its ordered input ports. -/
def blackFaceClosedHostPatch (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
    (n : ℕ) : OrderedGadget K d (n+1) :=
  (attachHostDiscs (a := 0) (b := n+1) (corolla d 1 trace) (blackFaceOpenHostPatch product n)).castPortCount
    (Nat.zero_add _)

open scoped BigOperators in
/-- The final trace sees the whole product output, with no change
to the order of the original occurrence inputs. -/
theorem blackFaceClosedHostPatch_value [CommSemiring K] (product : (Fin 3 → Domain d) → K)
    (trace : (Fin 1 → Domain d) → K) (n : ℕ) (word : Fin (n+1) → Domain d) :
    (blackFaceClosedHostPatch product trace n).evaluate word =
      ∑ x : Domain d, trace (fun _ : Fin 1 => x) *
        (blackFaceOpenHostPatch product n).evaluate (Fin.cons x word) := by
  rw [blackFaceClosedHostPatch,evaluate_castPortCount,← Fin.append_left_nil Fin.elim0 word rfl]
  rw [attachHostDiscs_value]
  apply Finset.sum_congr rfl
  intro x _
  rw [evaluate_corolla]
  have slot : Fin.snoc (Fin.elim0 : Fin 0 → Domain d) x = (fun _ : Fin 1 => x) := by
    funext i
    fin_cases i
    rfl
  rw [slot]

/-- The open host patch of size `n` has `n` vertices. -/
theorem blackFaceOpenHostPatch_couponCount (product : (Fin 3 → Domain d) → K) (n : ℕ) :
    (blackFaceOpenHostPatch product n).shape.vertexCount = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blackFaceOpenHostPatch,vertexCount_castPortCount,attachHostDiscs_count,ih]
    change 1+n = n+1
    omega

/-- The patch adds one product for each additional leaf and one
trace. A separately placed leaf contributes one more coupon. -/
theorem blackFaceClosedHostPatch_couponCount (product : (Fin 3 → Domain d) → K)
    (trace : (Fin 1 → Domain d) → K) (n : ℕ) :
    (blackFaceClosedHostPatch product trace n).shape.vertexCount = n+1 := by
  rw [blackFaceClosedHostPatch,vertexCount_castPortCount,attachHostDiscs_count,blackFaceOpenHostPatch_couponCount]
  change 1+n = n+1
  omega

end SymPlGH.Record
