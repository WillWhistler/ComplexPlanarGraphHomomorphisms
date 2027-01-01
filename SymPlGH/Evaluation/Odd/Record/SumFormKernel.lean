module

public import SymPlGH.Evaluation.Odd.Record.SumForm

/-!
# Sums over colourings with a kernel on every leg

See Lemma 15.7. `sumFormK labs W cs = ∑_c W c ∏_j k_j(cs_j, c(i_j))`: as
`sumForm`, with the indicator of the colour of each leg replaced by a kernel between the colour of the leg and the
colour of its vertex (`labs` lists the vertex `i_j` and the kernel `k_j` of each leg). The colour indicators give
`sumForm` (`sumForm_eq_sumFormK`); a one-leg map composes with the kernel of its leg (`insertValue_kernel`); a cap
on two legs pairs their kernels (`insertValue_capK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

variable {q : ℕ} [NeZero q] {K : Type} [CommRing K]

/-- The kernel product of the leg colours `cs` against the vertices and kernels `labs` (zero on a length
mismatch). -/
def kmatch {N : ℕ} (c : Fin N → Fin q) : List (Fin q) → List (ℕ × (Fin q → Fin q → K)) → K
  | [], [] => 1
  | x :: cs, l :: labs => l.2 x (extend c l.1) * kmatch c cs labs
  | _, _ => 0

/-- **The sum over colourings with a kernel on every leg.** -/
def sumFormK {N : ℕ} (labs : List (ℕ × (Fin q → Fin q → K))) (W : (Fin N → Fin q) → K)
    (cs : List (Fin q)) : K :=
  ∑ c : Fin N → Fin q, kmatch c cs labs * W c

/-- The colour indicator kernel. -/
def deltaK : Fin q → Fin q → K := fun x v => if x = v then 1 else 0

/-- The kernel match of a concatenation is the product of the matches. -/
theorem kmatch_append {N : ℕ} (c : Fin N → Fin q) : ∀ (A B : List (Fin q))
    (LA LB : List (ℕ × (Fin q → Fin q → K))), A.length = LA.length →
    kmatch c (A ++ B) (LA ++ LB) = kmatch c A LA * kmatch c B LB
  | [], B, [], LB, _ => by simp [kmatch]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: A, B, l :: LA, LB, h => by
    simp only [List.cons_append, kmatch]
    rw [kmatch_append c A B LA LB (by simpa using h), mul_assoc]

/-- The kernel match of the Kronecker deltas is the indicator of the extended labels. -/
theorem kmatch_delta {N : ℕ} (c : Fin N → Fin q) : ∀ (cs : List (Fin q)) (ls : List ℕ),
    kmatch c cs (ls.map fun i => (i, (deltaK : Fin q → Fin q → K))) =
      if cs = ls.map (extend c) then 1 else 0
  | [], [] => by simp [kmatch]
  | [], _ :: _ => by simp [kmatch]
  | _ :: _, [] => by simp [kmatch]
  | x :: cs, i :: ls => by
    simp only [List.map_cons, kmatch, kmatch_delta c cs ls, deltaK, List.cons.injEq]
    by_cases h1 : x = extend c i <;> by_cases h2 : cs = ls.map (extend c) <;> simp [h1, h2]

/-- The sum form is the kernel sum form with the Kronecker delta kernels. -/
theorem sumForm_eq_sumFormK {N : ℕ} (ls : List ℕ) (W : (Fin N → Fin q) → K) (cs : List (Fin q)) :
    sumForm ls W cs = sumFormK (ls.map fun i => (i, (deltaK : Fin q → Fin q → K))) W cs := by
  unfold sumForm sumFormK
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [kmatch_delta]
  split_ifs <;> simp

omit [NeZero q] in
/-- A sum over functions on `Fin 1` is a sum over single values. -/
theorem sum_fin_one (X : List (Fin q) → K) :
    ∑ f : Fin 1 → Fin q, X (List.ofFn f) = ∑ x : Fin q, X [x] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1

omit [NeZero q] in
/-- A sum over functions on `Fin 2` is a double sum over pairs of values. -/
theorem sum_fin_two (X : List (Fin q) → K) :
    ∑ f : Fin 2 → Fin q, X (List.ofFn f) = ∑ x : Fin q, ∑ y : Fin q, X [x, y] := by
  rw [← (piFinTwoEquiv fun _ => Fin q).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1

/-- **A one-leg map on a sum with kernels**: the kernel of its leg is composed with the map. -/
theorem insertValue_kernel {N : ℕ} (p : ℕ) (LA LB : List (ℕ × (Fin q → Fin q → K))) (hA : LA.length = p)
    (i : ℕ) (k k' : Fin q → Fin q → K) (G : List (Fin q) → List (Fin q) → K)
    (hk : ∀ z v, k' z v = ∑ x, G [z] [x] * k x v) (W : (Fin N → Fin q) → K) (cs : List (Fin q))
    (hcs : cs.length = p + 1 + LB.length) :
    insertValue p 1 1 G (sumFormK (LA ++ [(i, k)] ++ LB) W) cs = sumFormK (LA ++ [(i, k')] ++ LB) W cs := by
  have hp : p < cs.length := by omega
  have hsplit : cs = cs.take p ++ [cs[p]] ++ cs.drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p cs, List.drop_eq_getElem_cons hp]
    simp
  have hmid : (cs.drop p).take 1 = [cs[p]] := by
    rw [List.drop_eq_getElem_cons hp, List.take_succ_cons, List.take_zero]
  have htake : (cs.take p).length = LA.length := by simp; omega
  have hsp : ∀ (c : Fin N → Fin q) (y : Fin q) (kk : Fin q → Fin q → K),
      kmatch c (cs.take p ++ [y] ++ cs.drop (p + 1)) (LA ++ [(i, kk)] ++ LB) =
        kmatch c (cs.take p) LA * kk y (extend c i) * kmatch c (cs.drop (p + 1)) LB := by
    intro c y kk
    rw [List.append_assoc, List.append_assoc, kmatch_append c _ _ _ _ htake]
    simp only [List.singleton_append, kmatch]
    ring
  unfold insertValue sumFormK
  rw [hmid]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [hsplit]
  rw [sum_fin_one (fun l => G [cs[p]] l * (kmatch c (cs.take p ++ l ++ cs.drop (p + 1)) (LA ++ [(i, k)] ++ LB) *
    W c)), hsp, hk]
  simp only [hsp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **A cap on two legs of a sum with kernels**: the weight is multiplied by the pairing of their kernels. -/
theorem insertValue_capK {N : ℕ} (p : ℕ) (LA LB : List (ℕ × (Fin q → Fin q → K))) (hA : LA.length = p)
    (i j : ℕ) (k₁ k₂ : Fin q → Fin q → K) (G : List (Fin q) → List (Fin q) → K)
    (hG : ∀ x y, G [] [x, y] = if x = y then 1 else 0) (h : Fin q → Fin q → K)
    (hh : ∀ a b, h a b = ∑ f, k₁ f a * k₂ f b) (W : (Fin N → Fin q) → K) (cs : List (Fin q))
    (hcs : cs.length = p + 0 + LB.length) :
    insertValue p 2 0 G (sumFormK (LA ++ [(i, k₁), (j, k₂)] ++ LB) W) cs =
      sumFormK (LA ++ LB) (fun c => h (extend c i) (extend c j) * W c) cs := by
  have htake : (cs.take p).length = LA.length := by simp; omega
  have hsp : ∀ (c : Fin N → Fin q) (x y : Fin q),
      kmatch c (cs.take p ++ [x, y] ++ cs.drop (p + 0)) (LA ++ [(i, k₁), (j, k₂)] ++ LB) =
        kmatch c (cs.take p) LA * (k₁ x (extend c i) * k₂ y (extend c j)) * kmatch c (cs.drop p) LB := by
    intro c x y
    rw [List.append_assoc, List.append_assoc, kmatch_append c _ _ _ _ htake]
    simp only [List.cons_append, List.nil_append, kmatch, Nat.add_zero]
    ring
  have hsplit : ∀ c : Fin N → Fin q,
      kmatch c cs (LA ++ LB) = kmatch c (cs.take p) LA * kmatch c (cs.drop p) LB := by
    intro c
    conv_lhs => rw [← List.take_append_drop p cs]
    exact kmatch_append c _ _ _ _ htake
  unfold insertValue sumFormK
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fin_two (fun l => G ((cs.drop p).take 0) l *
    (kmatch c (cs.take p ++ l ++ cs.drop (p + 0)) (LA ++ [(i, k₁), (j, k₂)] ++ LB) * W c))]
  simp only [List.take_zero, hG, hsp, hsplit, hh, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end SymPlGH.Evaluation.Odd.Record
