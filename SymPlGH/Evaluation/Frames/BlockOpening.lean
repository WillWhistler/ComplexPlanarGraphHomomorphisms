module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Opening a reference with a block of code lines

See Lemma 13.19 (on `F(D_s)` the merges `β_i = m(I ⊗ γ_i)` together identify
it unitarily with `n_s` copies of `K`. In coordinates at each list `u` this is evaluation at all
`u_s(i)` once each; the images of a point at distinct slots are
orthogonal).

On the regular algebra `K` in orthonormal coordinates `Fin k`, the merge of a code line into a slot `j` is
read on the coordinates `c` of the line: `z c j`. *Line merges* (`LineMerges`) are these maps for the
coordinates `c : P` of the lines of all codes and the slots `j : Q` of the frame, with one law: at two
slots the merges are orthogonal and at one slot they resolve the identity, `Σ_c z c j (z c j')ᴴ = [j = j'] I`
(Lemma 13.19: the merges identify the opened line unitarily with copies of `K`).

A block of `p` code lines at the coordinates `x`, merged into the slots `js` one after the other, acts by
`lineProd x js = z(x_{p-1}, j_{p-1}) ⋯ z(x_0, j_0)`. The **block opening** `blockOpenMat ι js` reads a
reference with its block at the row `(r, v)` (a regular coordinate and a leg tuple `v`, sent to slots by
`js`) as `(lineProd x (js v) ιᴴ) r t` on the physical column `(t, x)`.

* `LineMerges.sum_lineProd_mul_conjTranspose`: `Σ_x lineProd x js (lineProd x js')ᴴ = [js = js'] I`;
* `LineMerges.lineProd_snoc`: the last line is merged last;
* `LineMerges.blockOpenMat_coiso`: when `ι` is an isometry and `js` injective, the block opening is a
  coisometry (Lemma 13.19: the merges identify the opened block with one copy of `K` for each leg tuple);
* `LineMerges.typedBlockOpen_coiso`: the same on the lines whose coordinates have the sorts `τ` of the
  legs, when the leg tuples go to slots of these sorts and the merge at a slot of another sort vanishes.

*Slot readers* (`SlotReaders`) are the line merges of codes in their points (Lemma 13.19): the merge of the
point `c` into the slot `j` is the right multiplication `z c j` by the image of `c` at `j`, self-adjoint,
idempotent and orthogonal for one point at distinct slots and for distinct points at one slot, summing to
the identity over the points at one slot and over the slots of one point. They are line merges
(`SlotReaders.toLineMerges`), and their block openings are those of their line merges.

`SlotReaders.twoPoint`: the slot readers of the literal frame on two slots and two points (the function
algebra on the two regular lists).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Matrix
open scoped BigOperators

/-- **Line merges on the regular algebra** (Lemma 13.19): for every coordinate `c` of a code
line and slot `j`, the merge `z c j` of the line read at `c` into the slot `j`; at two slots the merges are
orthogonal and at one slot they resolve the identity: `Σ_c z c j (z c j')ᴴ = [j = j'] I`. -/
structure LineMerges (k : ℕ) (P Q : Type) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] where
  z : P → Q → Matrix (Fin k) (Fin k) ℂ
  orth : ∀ j j', ∑ c, z c j * (z c j')ᴴ = if j = j' then 1 else 0

namespace LineMerges

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (S : LineMerges k P Q)

/-- **The merges of a block of code lines**, line `0` first: `z(x_{p-1}, j_{p-1}) ⋯ z(x_0, j_0)`. -/
def lineProd : ∀ {p : ℕ}, (Fin p → P) → (Fin p → Q) → Matrix (Fin k) (Fin k) ℂ
  | 0, _, _ => 1
  | _ + 1, x, js => lineProd (Fin.tail x) (Fin.tail js) * S.z (x 0) (js 0)

/-- The product of the line entries over an empty line of code points is `1`. -/
theorem lineProd_zero (x : Fin 0 → P) (js : Fin 0 → Q) : S.lineProd x js = 1 := rfl

/-- The product of the line entries over a line of length `p + 1` is the product over its tail
    times the entry `z (x 0) (js 0)` of the first position. -/
theorem lineProd_succ {p : ℕ} (x : Fin (p + 1) → P) (js : Fin (p + 1) → Q) :
    S.lineProd x js = S.lineProd (Fin.tail x) (Fin.tail js) * S.z (x 0) (js 0) := rfl

/-- **The last line is merged last.** -/
theorem lineProd_snoc : ∀ {p : ℕ} (x : Fin (p + 1) → P) (js : Fin (p + 1) → Q),
    S.lineProd x js = S.z (x (Fin.last p)) (js (Fin.last p)) * S.lineProd (Fin.init x) (Fin.init js)
  | 0, x, js => by
    rw [lineProd_succ, lineProd_zero, lineProd_zero, Matrix.one_mul, Matrix.mul_one]
    rfl
  | p + 1, x, js => by
    rw [S.lineProd_succ, lineProd_snoc (Fin.tail x) (Fin.tail js), S.lineProd_succ (Fin.init x) (Fin.init js),
      Matrix.mul_assoc]
    rfl

/-- **The merges at two slot tuples are orthogonal unless the tuples agree** (Lemma 13.19):
`Σ_x lineProd x js (lineProd x js')ᴴ = [js = js'] I`. -/
theorem sum_lineProd_mul_conjTranspose : ∀ {p : ℕ} (js js' : Fin p → Q),
    ∑ x : Fin p → P, S.lineProd x js * (S.lineProd x js')ᴴ = if js = js' then 1 else 0
  | 0, js, js' => by
    have : js = js' := funext fun l => l.elim0
    simp only [this, ite_true, lineProd_zero, conjTranspose_one, Matrix.mul_one]
    simp
  | p + 1, js, js' => by
    classical
    rw [← (Fin.consEquiv (fun _ : Fin (p + 1) => P)).sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (x0 : P) (xt : Fin p → P),
        S.lineProd (Fin.consEquiv (fun _ : Fin (p + 1) => P) (x0, xt)) js *
            (S.lineProd (Fin.consEquiv (fun _ : Fin (p + 1) => P) (x0, xt)) js')ᴴ =
          S.lineProd xt (Fin.tail js) * (S.z x0 (js 0) * (S.z x0 (js' 0))ᴴ) *
            (S.lineProd xt (Fin.tail js'))ᴴ := by
      intro x0 xt
      rw [lineProd_succ, lineProd_succ, conjTranspose_mul]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Matrix.mul_assoc]
    simp only [hsplit]
    rw [Finset.sum_comm]
    have hz : ∀ xt : Fin p → P,
        ∑ x0 : P, S.lineProd xt (Fin.tail js) * (S.z x0 (js 0) * (S.z x0 (js' 0))ᴴ) *
            (S.lineProd xt (Fin.tail js'))ᴴ =
          if js 0 = js' 0 then S.lineProd xt (Fin.tail js) * (S.lineProd xt (Fin.tail js'))ᴴ else 0 := by
      intro xt
      rw [← Finset.sum_mul, ← Finset.mul_sum, S.orth]
      split_ifs <;> simp
    simp only [hz]
    have key : js = js' ↔ js 0 = js' 0 ∧ Fin.tail js = Fin.tail js' := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, ht⟩
        funext l
        refine Fin.cases h0 (fun i => ?_) l
        exact congrFun ht i
    by_cases h : js 0 = js' 0
    · simp only [h, ite_true]
      rw [sum_lineProd_mul_conjTranspose (Fin.tail js) (Fin.tail js')]
      exact if_congr ⟨fun ht => key.mpr ⟨h, ht⟩, fun e => (key.mp e).2⟩ rfl rfl
    · have hne : ¬ js = js' := fun e => h (key.mp e).1
      simp [h, hne]

/-- **The opening of a reference with a block of code lines** (Lemma 13.19): at the row `(r, v)` and
the column `(t, x)`, the merges of the lines at `x` into the slots `js v` after the compression `ιᴴ` of
the frame coordinate `t`. -/
def blockOpenMat {T V : Type} (ι : Matrix T (Fin k) ℂ) {p : ℕ} (js : V → Fin p → Q) :
    Matrix (Fin k × V) (T × (Fin p → P)) ℂ :=
  Matrix.of fun r c => (S.lineProd c.2 (js r.2) * ιᴴ) r.1 c.1

/-- For isometric coordinates `ι`, the Gram entries of the block opening matrix, summed over the
    lines `x ∈ X'`, are the `(r, r')` entries of `∑ x ∈ X', lineProd x (js v) * (lineProd x (js
    v'))ᴴ`. -/
theorem blockOpenMat_mul_conjTranspose {T V : Type} [Fintype T] (ι : Matrix T (Fin k) ℂ)
    (hι : ιᴴ * ι = 1) {p : ℕ} (js : V → Fin p → Q) (X' : Finset (Fin p → P)) (r r' : Fin k) (v v' : V) :
    ∑ x ∈ X', ∑ t : T, S.blockOpenMat ι js (r, v) (t, x) * star (S.blockOpenMat ι js (r', v') (t, x)) =
      (∑ x ∈ X', S.lineProd x (js v) * (S.lineProd x (js v'))ᴴ) r r' := by
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : S.lineProd x (js v) * (S.lineProd x (js v'))ᴴ =
      S.lineProd x (js v) * ιᴴ * (S.lineProd x (js v') * ιᴴ)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ ι, hι,
      Matrix.one_mul]
  rw [e, Matrix.mul_apply]
  simp [blockOpenMat, Matrix.conjTranspose_apply]

/-- **The opening of a block on typed lines**: the columns whose line coordinates have the sorts `τ`. -/
def typedBlockOpen {T V σ : Type} (ι : Matrix T (Fin k) ℂ) (sortP : P → σ) {p : ℕ} (τ : Fin p → σ)
    (js : V → Fin p → Q) : Matrix (Fin k × V) (T × {x : Fin p → P // ∀ l, sortP (x l) = τ l}) ℂ :=
  (S.blockOpenMat ι js).submatrix id (fun c => (c.1, c.2.1))

/-- The merges vanish on untyped lines when the merge at a slot of another sort vanishes. -/
theorem lineProd_eq_zero_of_untyped {σ : Type} (sortP : P → σ) (sortQ : Q → σ)
    (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0) {p : ℕ} (x : Fin p → P) (js : Fin p → Q)
    (h : ¬ ∀ l, sortP (x l) = sortQ (js l)) : S.lineProd x js = 0 := by
  induction p with
  | zero => exact absurd (fun l => l.elim0) h
  | succ p ih =>
    rw [lineProd_succ]
    by_cases h0 : sortP (x 0) = sortQ (js 0)
    · have ht : ¬ ∀ l, sortP (Fin.tail x l) = sortQ (Fin.tail js l) := by
        intro ht
        apply h
        intro l
        refine Fin.cases h0 (fun i => ?_) l
        exact ht i
      rw [ih _ _ ht, Matrix.zero_mul]
    · rw [zero _ _ h0, Matrix.mul_zero]

/-- **The opening of a block on typed lines is a coisometry**, when the slots of the legs have the
sorts of the legs and the merge at a slot of another sort vanishes. -/
theorem typedBlockOpen_coiso {T V σ : Type} [Fintype T] [DecidableEq V] [DecidableEq σ]
    (ι : Matrix T (Fin k) ℂ) (hι : ιᴴ * ι = 1) (sortP : P → σ) (sortQ : Q → σ)
    (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0) {p : ℕ} (τ : Fin p → σ) (js : V → Fin p → Q)
    (hjs : Function.Injective js) (typed : ∀ v l, sortQ (js v l) = τ l) :
    S.typedBlockOpen ι sortP τ js * (S.typedBlockOpen ι sortP τ js)ᴴ = 1 := by
  classical
  ext ⟨r, v⟩ ⟨r', v'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, typedBlockOpen, Matrix.submatrix_apply, id]
  have hsub : ∑ x : {x : Fin p → P // ∀ l, sortP (x l) = τ l}, ∑ t : T,
      S.blockOpenMat ι js (r, v) (t, x.1) * star (S.blockOpenMat ι js (r', v') (t, x.1)) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin p → P => ∀ l, sortP (x l) = τ l), ∑ t : T,
        S.blockOpenMat ι js (r, v) (t, x) * star (S.blockOpenMat ι js (r', v') (t, x)) :=
    (Finset.sum_subtype (Finset.univ.filter (fun x : Fin p → P => ∀ l, sortP (x l) = τ l))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun x => ∑ t : T, S.blockOpenMat ι js (r, v) (t, x) * star (S.blockOpenMat ι js (r', v') (t, x)))).symm
  rw [hsub, S.blockOpenMat_mul_conjTranspose ι hι js]
  have hall : ∑ x ∈ Finset.univ.filter (fun x : Fin p → P => ∀ l, sortP (x l) = τ l),
      S.lineProd x (js v) * (S.lineProd x (js v'))ᴴ =
      ∑ x : Fin p → P, S.lineProd x (js v) * (S.lineProd x (js v'))ᴴ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [S.lineProd_eq_zero_of_untyped sortP sortQ zero x (js v) (fun h => hx fun l => (h l).trans
        (typed v l)), Matrix.zero_mul]
  rw [hall, S.sum_lineProd_mul_conjTranspose]
  by_cases hv : v = v'
  · subst hv
    simp [Matrix.one_apply]
  · have : js v ≠ js v' := fun e => hv (hjs e)
    simp [this, hv]

end LineMerges

/-- **Slot readers on the regular algebra** (Lemma 13.19): for every point `c`
and slot `j`, the right multiplication `z c j` by the image of `c` at `j`; self-adjoint; idempotent and
orthogonal for one point at distinct slots and for distinct points at one slot; summing to the identity
over the points at one slot and over the slots of one point. -/
structure SlotReaders (k : ℕ) (P Q : Type) [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] where
  z : P → Q → Matrix (Fin k) (Fin k) ℂ
  herm : ∀ c j, (z c j)ᴴ = z c j
  mul_point : ∀ c j j', z c j * z c j' = if j = j' then z c j else 0
  mul_slot : ∀ c c' j, z c j * z c' j = if c = c' then z c j else 0
  sum : ∀ j, ∑ c, z c j = 1
  sum_slot : ∀ c, ∑ j, z c j = 1

namespace SlotReaders

variable {k : ℕ} {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (S : SlotReaders k P Q)

/-- **Slot readers are line merges**: the merges of the points of a line at two slots are orthogonal,
and at one slot they sum to the identity. -/
def toLineMerges : LineMerges k P Q where
  z := S.z
  orth j j' := by
    by_cases h : j = j'
    · subst h
      simp [S.herm, S.mul_point, S.sum]
    · simp [S.herm, S.mul_point, h]

/-- **The merges of a block of code lines**, line `0` first: `z(x_{p-1}, j_{p-1}) ⋯ z(x_0, j_0)`. -/
abbrev lineProd {p : ℕ} (x : Fin p → P) (js : Fin p → Q) : Matrix (Fin k) (Fin k) ℂ :=
  S.toLineMerges.lineProd x js

/-- The product of the line entries over an empty line of code points is `1`. -/
theorem lineProd_zero (x : Fin 0 → P) (js : Fin 0 → Q) : S.lineProd x js = 1 := rfl

/-- The product of the line entries over a line of length `p + 1` is the product over its tail
    times the entry `z (x 0) (js 0)` of the first position. -/
theorem lineProd_succ {p : ℕ} (x : Fin (p + 1) → P) (js : Fin (p + 1) → Q) :
    S.lineProd x js = S.lineProd (Fin.tail x) (Fin.tail js) * S.z (x 0) (js 0) := rfl

/-- **The last line is merged last.** -/
theorem lineProd_snoc {p : ℕ} (x : Fin (p + 1) → P) (js : Fin (p + 1) → Q) :
    S.lineProd x js = S.z (x (Fin.last p)) (js (Fin.last p)) * S.lineProd (Fin.init x) (Fin.init js) :=
  S.toLineMerges.lineProd_snoc x js

/-- **The merges at two slot tuples are orthogonal unless the tuples agree** (Lemma 13.19). -/
theorem sum_lineProd_mul_conjTranspose {p : ℕ} (js js' : Fin p → Q) :
    ∑ x : Fin p → P, S.lineProd x js * (S.lineProd x js')ᴴ = if js = js' then 1 else 0 :=
  S.toLineMerges.sum_lineProd_mul_conjTranspose js js'

/-- **The opening of a reference with a block of code lines** (Lemma 13.19). -/
abbrev blockOpenMat {T V : Type} (ι : Matrix T (Fin k) ℂ) {p : ℕ} (js : V → Fin p → Q) :
    Matrix (Fin k × V) (T × (Fin p → P)) ℂ :=
  S.toLineMerges.blockOpenMat ι js

/-- For isometric coordinates, the block opening matrix is a coisometry. -/
theorem blockOpenMat_mul_conjTranspose {T V : Type} [Fintype T] (ι : Matrix T (Fin k) ℂ)
    (hι : ιᴴ * ι = 1) {p : ℕ} (js : V → Fin p → Q) (X' : Finset (Fin p → P)) (r r' : Fin k) (v v' : V) :
    ∑ x ∈ X', ∑ t : T, S.blockOpenMat ι js (r, v) (t, x) * star (S.blockOpenMat ι js (r', v') (t, x)) =
      (∑ x ∈ X', S.lineProd x (js v) * (S.lineProd x (js v'))ᴴ) r r' :=
  S.toLineMerges.blockOpenMat_mul_conjTranspose ι hι js X' r r' v v'

/-- **The opening of a block on typed lines**: the columns whose line points have the sorts `τ`. -/
abbrev typedBlockOpen {T V σ : Type} (ι : Matrix T (Fin k) ℂ) (sortP : P → σ) {p : ℕ} (τ : Fin p → σ)
    (js : V → Fin p → Q) : Matrix (Fin k × V) (T × {x : Fin p → P // ∀ l, sortP (x l) = τ l}) ℂ :=
  S.toLineMerges.typedBlockOpen ι sortP τ js

/-- The merges vanish on untyped lines when the image of a point at a slot of another sort vanishes. -/
theorem lineProd_eq_zero_of_untyped {σ : Type} (sortP : P → σ) (sortQ : Q → σ)
    (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0) {p : ℕ} (x : Fin p → P) (js : Fin p → Q)
    (h : ¬ ∀ l, sortP (x l) = sortQ (js l)) : S.lineProd x js = 0 :=
  S.toLineMerges.lineProd_eq_zero_of_untyped sortP sortQ zero x js h

/-- **The opening of a block on typed lines is a coisometry**, when the slots of the legs have the
sorts of the legs and the image of a point at a slot of another sort vanishes. -/
theorem typedBlockOpen_coiso {T V σ : Type} [Fintype T] [DecidableEq V] [DecidableEq σ]
    (ι : Matrix T (Fin k) ℂ) (hι : ιᴴ * ι = 1) (sortP : P → σ) (sortQ : Q → σ)
    (zero : ∀ c j, sortP c ≠ sortQ j → S.z c j = 0) {p : ℕ} (τ : Fin p → σ) (js : V → Fin p → Q)
    (hjs : Function.Injective js) (typed : ∀ v l, sortQ (js v l) = τ l) :
    S.typedBlockOpen ι sortP τ js * (S.typedBlockOpen ι sortP τ js)ᴴ = 1 :=
  S.toLineMerges.typedBlockOpen_coiso ι hι sortP sortQ zero τ js hjs typed

end SlotReaders

end SymPlGH.Evaluation.Frames

namespace SymPlGH.Evaluation.Frames.SlotReaders

open Matrix

end SymPlGH.Evaluation.Frames.SlotReaders
