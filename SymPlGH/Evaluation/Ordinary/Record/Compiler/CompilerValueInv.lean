module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCentre
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerInvariant

/-!
# The state of the scan in class coordinates

See Section 17. Before the step `k`
of the scan of a walk the compiled expression has produced the combination of product vectors
over the configurations `x = (σ, c)` (`Cfg`): a class `σ v` for every vertex and a class `c j`
for every position. The coefficient (`coefAt`) is
* `1` only if `σ v` is the base class `c₀` for every vertex not entered before `k` and `c j = c₀` for
  every position that is not an outgoing off-tree leg before `k` (`entInd`, `freeInd`);
* the weights `wt (vertexLine v) (σ v)` of the vertices whose weight is consumed before `k`;
* `U (σ child) (σ parent)` for every tree edge crossed before `k`;
* `U (c j) (σ (vertexAt j))` for every outgoing off-tree leg `j` before `k`.
The classes (`scanFam`) are those of the done legs (`c j` on an outgoing leg, the class of its
vertex on an incoming leg) followed by those of the items (`itemCls`: the class of the centre of
`u` is `σ u`, a leg takes the class of the item after it).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {𝕜 : Type} [CommRing 𝕜] {n : ℕ}

/-! ## Releasing a constrained class -/

/-- **Releasing a class**: summing a function independent of the value at `i` over the functions
with value `b₀` at `i` and over a separate value is summing over all functions with that value at
`i`. -/
theorem sum_release_fun {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (i : α) (b₀ : β) (F : (α → β) → β → 𝕜)
    (hF : ∀ f y z, F (Function.update f i z) y = F f y) :
    ∑ f : α → β, (if f i = b₀ then (1 : 𝕜) else 0) * ∑ y, F f y = ∑ f : α → β, F f (f i) := by
  have key : ∀ y, ∑ f : α → β, (if f i = y then F f y else 0) =
      ∑ f : α → β, (if f i = b₀ then F f y else 0) := by
    intro y
    let e : (α → β) ≃ (α → β) :=
      { toFun := fun f => Function.update f i (Equiv.swap b₀ y (f i))
        invFun := fun f => Function.update f i (Equiv.swap b₀ y (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← e.sum_comp]
    refine Fintype.sum_congr _ _ fun f => ?_
    simp only [e, Equiv.coe_fn_mk, Function.update_self, hF]
    by_cases h : f i = b₀
    · simp [h]
    · have h' : Equiv.swap b₀ y (f i) ≠ y := by
        intro e'
        apply h
        have := congrArg (Equiv.swap b₀ y) e'
        simpa using this
      simp [h, h']
  calc ∑ f : α → β, (if f i = b₀ then (1 : 𝕜) else 0) * ∑ y, F f y
      = ∑ y, ∑ f : α → β, (if f i = b₀ then F f y else 0) := by
        simp_rw [Finset.mul_sum, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
    _ = ∑ y, ∑ f : α → β, (if f i = y then F f y else 0) := by
        simp only [key]
    _ = ∑ f : α → β, F f (f i) := by
        rw [Finset.sum_comm]
        refine Fintype.sum_congr _ _ fun f => ?_
        simp

/-! ## The configurations and the state -/

section State

/-- The configurations: a class for every vertex and a class for every position. -/
abbrev Cfg (steps : List WalkStep) (n : ℕ) :=
  (Fin (vertexCountN steps) → Fin n) × (Fin steps.length → Fin n)

variable {steps : List WalkStep} (c₀ : Fin n)

/-- The class of a vertex. -/
def colAt (x : Cfg steps n) (v : ℕ) : Fin n :=
  if h : v < vertexCountN steps then x.1 ⟨v, h⟩ else c₀

/-- The class of a position. -/
def freeAt (x : Cfg steps n) (j : ℕ) : Fin n :=
  if h : j < steps.length then x.2 ⟨j, h⟩ else c₀

/-- The classes of items: the centre of `u` has the class `f u`, a leg the class of the item
after it. -/
def itemCls (f : ℕ → Fin n) : List Item → List (Fin n)
  | [] => []
  | .centre u :: rest => f u :: itemCls f rest
  | .leg _ :: rest => (itemCls f rest).headD c₀ :: itemCls f rest

/-- The list of item classes has the length of the item list. -/
theorem length_itemCls (f : ℕ → Fin n) : ∀ I : List Item, (itemCls c₀ f I).length = I.length
  | [] => rfl
  | .centre _ :: rest => by simp [itemCls, length_itemCls f rest]
  | .leg _ :: rest => by simp [itemCls, length_itemCls f rest]

variable (steps) in
/-- An outgoing off-tree leg. -/
def OutLeg (j : ℕ) : Prop := tagAt steps j = 2 ∧ outN steps j = true

instance (j : ℕ) : Decidable (OutLeg steps j) := by unfold OutLeg; infer_instance

/-- The classes of the done legs before `k`. -/
def doneCls (k : ℕ) (x : Cfg steps n) : List (Fin n) :=
  ((List.range k).filter fun j => tagAt steps j = 2).map fun j =>
    if outN steps j then freeAt c₀ x j else colAt c₀ x (vertexAt steps j)

/-- The list of done classes has the length of the done list. -/
theorem length_doneCls (k : ℕ) (x : Cfg steps n) :
    (doneCls c₀ k x).length = (doneAt steps k).length := by
  simp [doneCls, doneAt]

/-- The vertices not entered before `k` have the base class. -/
def entInd (k : ℕ) (x : Cfg steps n) : 𝕜 :=
  if ∀ v : Fin (vertexCountN steps), (stackState steps k).2 ≤ v.val → x.1 v = c₀ then 1 else 0

/-- The positions other than the outgoing legs before `k` have the base class. -/
def freeInd (k : ℕ) (x : Cfg steps n) : 𝕜 :=
  if ∀ j : Fin steps.length, ¬ (j.val < k ∧ OutLeg steps j) → x.2 j = c₀ then 1 else 0

variable (hN : 0 < N) (U : Fin n → Fin n → 𝕜) (wt : LineLetter N → Fin n → 𝕜)

/-- The weights consumed before the key `T`. -/
def wtsBelow (T : ℕ) (x : Cfg steps n) : 𝕜 :=
  ∏ v : Fin (vertexCountN steps),
    if vertexKey steps v < T then wt (vertexLine hN steps v) (x.1 v) else 1

/-- The edge matrices of the tree edges crossed before `k`. -/
def treeW (k : ℕ) (x : Cfg steps n) : 𝕜 :=
  ∏ j ∈ Finset.range k,
    if tagAt steps j = 0 then U (colAt c₀ x (childAt steps j)) (colAt c₀ x (vertexAt steps j)) else 1

/-- The edge matrices of the outgoing off-tree legs before `k`. -/
def outW (k : ℕ) (x : Cfg steps n) : 𝕜 :=
  ∏ j ∈ Finset.range k,
    if OutLeg steps j then U (freeAt c₀ x j) (colAt c₀ x (vertexAt steps j)) else 1

/-- **The coefficient of a configuration before the step `k`.** -/
def coefAt (k : ℕ) (x : Cfg steps n) : 𝕜 :=
  entInd c₀ k x * freeInd c₀ k x * wtsBelow hN wt (2 * k) x * treeW c₀ U k x * outW c₀ U k x

/-- **The state before the step `k`** with the items `I`: coefficients and classes. -/
def scanFam (k : ℕ) (I : List Item) (x : Cfg steps n) : 𝕜 × List (Fin n) :=
  (coefAt c₀ hN U wt k x, doneCls c₀ k x ++ itemCls c₀ (colAt c₀ x) I)

end State

end SymPlGH.Evaluation.Ordinary.TypedRecord
