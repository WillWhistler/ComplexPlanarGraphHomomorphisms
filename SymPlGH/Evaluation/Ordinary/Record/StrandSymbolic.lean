module

public import SymPlGH.Evaluation.Ordinary.Record.StrandRun
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Int.CharZero
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun

/-!
# Symbolic arc states

Lemma 17.27: when the kernels of a strand
program come from a fixed table of matrices, the arc states of `StrandRun` are carried by finite
data. The matrix of an arc is the product of a word of letters: table matrices, their transposes,
and the parity diagonal `D = diag((-1)^{p(x)})`. A closed curve contributes the sign of a bit
times the trace of a word (`curveVal`).

* `Letter`, `letterMat`, `wordMat`, `flipWord`: words of letters, their matrices, and the word of
  the transpose.
* `SymState`, `SymState.interp`: the symbolic arc state and the arc state it denotes.
* `SymState.advance`, `interp_advance`: the symbolic step denotes the step of the arc state.
* `value_eq_curves`: the value of a valid closed program is the product of the curve values times
  the sign of the constant.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Matrix

namespace Strand

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
variable {m : ℕ} (T : Fin m → Matrix (Fin d) (Fin d) K)

/-! ## Words of letters -/

/-- A letter: a table matrix, possibly transposed (`some (a, b)`), or the parity diagonal
(`none`). -/
abbrev Letter (m : ℕ) := Option (Fin m × Bool)

/-- The matrix of a letter. -/
def letterMat : Letter m → Matrix (Fin d) (Fin d) K
  | none => Matrix.diagonal fun x => bitSign (par x)
  | some (a, false) => T a
  | some (a, true) => (T a)ᵀ

/-- The matrix of a word: the product of its letters from left to right. -/
def wordMat (w : List (Letter m)) : Matrix (Fin d) (Fin d) K := (w.map (letterMat par T)).prod

/-- The letter of the transpose. -/
def flipLetter : Letter m → Letter m
  | none => none
  | some (a, b) => some (a, !b)

/-- The word of the transpose. -/
def flipWord (w : List (Letter m)) : List (Letter m) := (w.map flipLetter).reverse

/-- The matrix of a flipped letter is the transpose. -/
theorem letterMat_flip (l : Letter m) : letterMat par T (flipLetter l) = (letterMat par T l)ᵀ := by
  rcases l with _ | ⟨a, _ | _⟩
  · simp [letterMat, flipLetter]
  · simp [letterMat, flipLetter]
  · simp [letterMat, flipLetter]

/-- The matrix of a flipped word is the transpose. -/
theorem wordMat_flip (w : List (Letter m)) : wordMat par T (flipWord w) = (wordMat par T w)ᵀ := by
  simp only [wordMat, flipWord, Matrix.transpose_list_prod, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => letterMat_flip par T l

/-- The matrix of a concatenation is the product of the matrices. -/
theorem wordMat_append (u v : List (Letter m)) :
    wordMat par T (u ++ v) = wordMat par T u * wordMat par T v := by
  simp [wordMat]

/-- The matrix of `l :: w` is the matrix of `l` times that of `w`. -/
theorem wordMat_cons (l : Letter m) (w : List (Letter m)) :
    wordMat par T (l :: w) = letterMat par T l * wordMat par T w := by
  simp [wordMat]

/-- The matrix of the empty word is the identity. -/
theorem wordMat_nil : wordMat par T ([] : List (Letter m)) = 1 := rfl

/-- The value of a closed curve: the sign of its bit times the trace of its word. -/
def curveVal (c : List (Letter m) × ZMod 2) : K := bitSign c.2 * (wordMat par T c.1).trace

/-- A strand move with a table letter as kernel. -/
inductive SMove (m : ℕ) where
  | mat (i : ℕ) (a : Fin m)
  | cup (i : ℕ) (a : Fin m)
  | cap (i : ℕ) (a : Fin m)
  | cross (i : ℕ)

/-- The strand move of a symbolic move. -/
def SMove.toMove : SMove m → Move K d
  | .mat i a => .mat i (T a)
  | .cup i a => .cup i (T a)
  | .cap i a => .cap i (T a)
  | .cross i => .cross i

/-! ## Symbolic arc states -/

/-- **A symbolic arc state**: the discrete data of an arc state, a word for every arc matrix, and
the list of closed curves. -/
structure SymState (m : ℕ) where
  len : ℕ
  ids : ℕ → ℕ
  partner : ℕ → ℕ
  lin : ℕ → ZMod 2
  mat : ℕ → List (Letter m)
  shift : ℕ → ZMod 2
  curves : List (List (Letter m) × ZMod 2)
  const : ZMod 2
  fresh : ℕ

namespace SymState

variable (τ : SymState m)

/-- **The arc state of a symbolic arc state.** -/
def interp : ArcState K d where
  len := τ.len
  ids := τ.ids
  partner := τ.partner
  lin := τ.lin
  mat a := wordMat par T (τ.mat a)
  shift := τ.shift
  factor := (τ.curves.map (curveVal par T)).prod
  const := τ.const
  fresh := τ.fresh

/-- The discrete skeleton, an arc state over `ℤ` with zero matrices. -/
def skel : ArcState ℤ d where
  len := τ.len
  ids := τ.ids
  partner := τ.partner
  lin := τ.lin
  mat _ := 0
  shift := τ.shift
  factor := 0
  const := τ.const
  fresh := τ.fresh

/-- The exchange of two adjacent slots of distinct arcs. -/
def crossNe (i : ℕ) : SymState m :=
  { τ with
    ids := τ.ids ∘ Equiv.swap i (i + 1)
    partner := Equiv.swap i (i + 1) ∘ τ.partner ∘ Equiv.swap i (i + 1)
    lin := τ.lin ∘ Equiv.swap i (i + 1) }

/-- The exchange of the two adjacent ends of one arc. -/
def crossSame (i : ℕ) : SymState m :=
  { τ with
    lin := fun j => τ.lin (Equiv.swap i (i + 1) j) + if j = i then 1 + τ.shift (τ.ids i) else 0
    mat := fun a => if a = τ.ids i then flipWord (τ.mat a) else τ.mat a }

/-- A table matrix on one slot. -/
def matState (i : ℕ) (a : Fin m) (sA : ZMod 2) : SymState m :=
  { τ with
    mat := Function.update τ.mat (τ.ids i)
      (if i < τ.partner i then τ.mat (τ.ids i) ++ [some (a, true)] else some (a, false) :: τ.mat (τ.ids i))
    shift := Function.update τ.shift (τ.ids i) (τ.shift (τ.ids i) + sA)
    lin := fun j => if j = i then τ.lin i else τ.lin j + sA * (skel τ (d := d)).pairCoef i j
    const := τ.const + τ.lin i * sA }

/-- A cup with a table matrix. -/
def cupState (i : ℕ) (a : Fin m) (sA : ZMod 2) : SymState m where
  len := τ.len + 2
  ids j := if j < i then τ.ids j else if j = i ∨ j = i + 1 then τ.fresh else τ.ids (j - 2)
  partner j := if j < i then ins2 i (τ.partner j) else if j = i then i + 1 else if j = i + 1 then i
    else ins2 i (τ.partner (j - 2))
  lin j := if j < i then τ.lin j + sA else if j = i ∨ j = i + 1 then 0 else τ.lin (j - 2)
  mat := Function.update τ.mat τ.fresh [some (a, false)]
  shift := Function.update τ.shift τ.fresh sA
  curves := τ.curves
  const := τ.const
  fresh := τ.fresh + 1

/-- The word of a closed curve at a cap with the table matrix `a`. -/
def closeWord (i : ℕ) (a : Fin m) : List (Letter m) :=
  some (a, true) :: τ.mat (τ.ids i) ++ (if τ.lin i + τ.lin (i + 1) = 1 then [none] else [])

/-- A cap closing an arc. -/
def capClose (i : ℕ) (a : Fin m) : SymState m where
  len := τ.len - 2
  ids k := τ.ids (ins2 i k)
  partner k := del2 i (τ.partner (ins2 i k))
  lin k := τ.lin (ins2 i k) + τ.shift (τ.ids i) * edgeCoef τ.ids i i k
  mat := τ.mat
  shift := τ.shift
  curves := τ.curves ++ [(τ.closeWord i a, τ.lin (i + 1) * τ.shift (τ.ids i))]
  const := τ.const
  fresh := τ.fresh

/-- The word of the first joined arc, from its far end to the capped slot `i`. -/
def wordP (i : ℕ) : List (Letter m) :=
  if τ.partner i < i then τ.mat (τ.ids i) else flipWord (τ.mat (τ.ids i))

/-- The word of the second joined arc, from the capped slot `i + 1` to its far end. -/
def wordQ (i : ℕ) : List (Letter m) :=
  if i + 1 < τ.partner (i + 1) then τ.mat (τ.ids (i + 1)) else flipWord (τ.mat (τ.ids (i + 1)))

/-- A cap joining two distinct arcs. -/
def capMerge (i : ℕ) (a : Fin m) (sA : ZMod 2) : SymState m :=
  let a' := del2 i (τ.partner i)
  let b' := del2 i (τ.partner (i + 1))
  let P := τ.ids i
  let Q := τ.ids (i + 1)
  let sP := τ.shift P
  let sR := τ.shift P + sA + τ.shift Q
  let C := τ.wordQ i ++ some (a, false) :: τ.wordP i
  { len := τ.len - 2
    ids := Function.update (fun k => τ.ids (ins2 i k)) b' P
    partner := fun k => if k = a' then b' else if k = b' then a' else del2 i (τ.partner (ins2 i k))
    lin := fun k => τ.lin (ins2 i k) + (skel τ (d := d)).mergeE i sA k +
      (if k = a' then (skel τ (d := d)).mergeLam i sA else 0)
    mat := Function.update τ.mat P (if τ.partner i < τ.partner (i + 1) then C else flipWord C)
    shift := Function.update τ.shift P sR
    curves := τ.curves
    const := τ.const + τ.lin i * sP + τ.lin (i + 1) * (sP + sA) +
      (if P < Q then sP + sP * sA else 0)
    fresh := τ.fresh }

/-- **One symbolic step.** -/
def advance : SMove m × ZMod 2 → SymState m
  | (.cross i, _) => if τ.partner i = i + 1 then τ.crossSame i else τ.crossNe i
  | (.mat i a, s) => τ.matState (d := d) i a s
  | (.cup i a, s) => τ.cupState i a s
  | (.cap i a, s) => if τ.partner i = i + 1 then τ.capClose i a else τ.capMerge (d := d) i a s

/-! ## The symbolic step denotes the step of the arc state -/

/-- Interpreting commutes with crossing two non-partner legs. -/
theorem interp_crossNe (i : ℕ) : (τ.crossNe i).interp par T = (τ.interp par T).crossNe i := rfl

/-- Interpreting commutes with crossing two partner legs. -/
theorem interp_crossSame (i : ℕ) : (τ.crossSame i).interp par T = (τ.interp par T).crossSame i := by
  simp only [interp, crossSame, ArcState.crossSame, ArcState.mk.injEq, true_and, and_true]
  funext a
  by_cases h : a = τ.ids i
  · simp only [h, ↓reduceIte]; exact wordMat_flip par T _
  · simp only [h, ↓reduceIte]

/-- Interpreting commutes with a matrix move. -/
theorem interp_matState (i : ℕ) (a : Fin m) (sA : ZMod 2) :
    (τ.matState (d := d) i a sA).interp par T = (τ.interp par T).matState i (T a) sA := by
  simp only [interp, matState, ArcState.matState, ArcState.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · funext j
    rfl
  · funext b
    by_cases hb : b = τ.ids i
    · subst hb
      simp only [Function.update_self]
      by_cases h : i < τ.partner i
      · simp only [h, ↓reduceIte, wordMat_append]; simp [wordMat, letterMat]
      · simp only [h, ↓reduceIte, wordMat_cons]; rfl
    · simp only [Function.update_of_ne hb]

/-- Interpreting commutes with a cup. -/
theorem interp_cupState (i : ℕ) (a : Fin m) (sA : ZMod 2) :
    (τ.cupState i a sA).interp par T = (τ.interp par T).cupState i (T a) sA := by
  simp only [interp, cupState, ArcState.cupState, ArcState.mk.injEq, true_and, and_true]
  funext b
  by_cases hb : b = τ.fresh
  · subst hb
    simp [wordMat, letterMat]
  · simp only [Function.update_of_ne hb]

/-- Closing an arc gives the curve value of its word. -/
theorem closeWord_trace (i : ℕ) (a : Fin m) :
    curveVal par T (τ.closeWord i a, τ.lin (i + 1) * τ.shift (τ.ids i)) =
      ∑ x, ∑ y, T a y x * wordMat par T (τ.mat (τ.ids i)) y x *
        bitSign ((τ.lin i + τ.lin (i + 1)) * par x + τ.lin (i + 1) * τ.shift (τ.ids i)) := by
  have key : ∀ l : ZMod 2, l = 0 ∨ l = 1 := by decide
  simp only [curveVal, closeWord, Matrix.trace, Matrix.diag]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases key (τ.lin i + τ.lin (i + 1)) with h | h
  · simp only [h, zero_ne_one, ↓reduceIte, List.append_nil, wordMat_cons, letterMat,
      Matrix.mul_apply, Matrix.transpose_apply, zero_mul, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · simp only [h, ↓reduceIte, wordMat_append, wordMat_cons, letterMat, wordMat_nil, Matrix.mul_one]
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, one_mul, bitSign_add]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

/-- Interpreting commutes with closing a cap. -/
theorem interp_capClose (i : ℕ) (a : Fin m) :
    (τ.capClose i a).interp par T = (τ.interp par T).capClose par i (T a) := by
  simp only [interp, capClose, ArcState.capClose, ArcState.mk.injEq, true_and, and_true]
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, closeWord_trace]

/-- Interpreting commutes with merging by a cap. -/
theorem interp_capMerge (i : ℕ) (a : Fin m) (sA : ZMod 2) :
    (τ.capMerge (d := d) i a sA).interp par T = (τ.interp par T).capMerge i (T a) sA := by
  simp only [interp, capMerge, ArcState.capMerge, ArcState.mk.injEq, true_and, and_true]
  refine ⟨by funext k; rfl, by funext k; rfl, ?_, ?_⟩
  rotate_left
  · rfl
  · funext b
    by_cases hb : b = τ.ids i
    · subst hb
      have hP : wordMat par T (τ.wordP i) = (τ.interp par T).matP i := by
        simp only [wordP, ArcState.matP, interp]
        by_cases h : τ.partner i < i
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact wordMat_flip par T _
      have hQ : wordMat par T (τ.wordQ i) = (τ.interp par T).matQ i := by
        simp only [wordQ, ArcState.matQ, interp]
        by_cases h : i + 1 < τ.partner (i + 1)
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; exact wordMat_flip par T _
      have hC : wordMat par T (τ.wordQ i ++ some (a, false) :: τ.wordP i) =
          (τ.interp par T).matQ i * T a * (τ.interp par T).matP i := by
        rw [wordMat_append, wordMat_cons, hP, hQ, Matrix.mul_assoc]
        rfl
      simp only [Function.update_self]
      by_cases h : τ.partner i < τ.partner (i + 1)
      · simp only [h, ↓reduceIte]; exact hC
      · simp only [h, ↓reduceIte]; rw [wordMat_flip, hC]; rfl
    · simp only [Function.update_of_ne hb]

/-- **The symbolic step denotes the step of the arc state.** -/
theorem interp_advance (μ : SMove m × ZMod 2) :
    (τ.advance (d := d) μ).interp par T = (τ.interp par T).advance par (μ.1.toMove T, μ.2) := by
  obtain ⟨mv, s⟩ := μ
  cases mv with
  | cross i =>
    by_cases h : τ.partner i = i + 1
    · have h' : (τ.interp par T).partner i = i + 1 := h
      simp only [advance, SMove.toMove, ArcState.advance, h, h', ↓reduceIte]
      exact τ.interp_crossSame par T i
    · have h' : ¬ (τ.interp par T).partner i = i + 1 := h
      simp only [advance, SMove.toMove, ArcState.advance, h, h', ↓reduceIte]
      exact τ.interp_crossNe par T i
  | mat i a => exact τ.interp_matState par T i a s
  | cup i a => exact τ.interp_cupState par T i a s
  | cap i a =>
    by_cases h : τ.partner i = i + 1
    · have h' : (τ.interp par T).partner i = i + 1 := h
      simp only [advance, SMove.toMove, ArcState.advance, h, h', ↓reduceIte]
      exact τ.interp_capClose par T i a
    · have h' : ¬ (τ.interp par T).partner i = i + 1 := h
      simp only [advance, SMove.toMove, ArcState.advance, h, h', ↓reduceIte]
      exact τ.interp_capMerge par T i a s

/-- Interpreting after advancing symbolically is advancing the interpretation. -/
theorem interp_foldl : ∀ (τ : SymState m) (ms : List (SMove m × ZMod 2)),
    (ms.foldl (fun σ μ => σ.advance (d := d) μ) τ).interp par T =
      (ms.map fun μ => (μ.1.toMove T, μ.2)).foldl (fun σ μ => σ.advance par μ) (τ.interp par T)
  | _, [] => rfl
  | τ, μ :: ms => by
    simp only [List.foldl_cons, List.map_cons]
    rw [interp_foldl _ ms, interp_advance]

/-- The symbolic state of the empty word. -/
def empty : SymState m where
  len := 0
  ids _ := 0
  partner j := j
  lin _ := 0
  mat _ := []
  shift _ := 0
  curves := []
  const := 0
  fresh := 0

/-- The interpretation of the empty symbolic state is well formed. -/
theorem interp_empty_wf : ((empty : SymState m).interp par T).WF :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The interpretation of the empty symbolic state is homogeneous. -/
theorem interp_empty_homog : ((empty : SymState m).interp par T).Homog par :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- The interpretation of the empty symbolic state evaluates to the start state. -/
theorem interp_empty_eval : ((empty : SymState m).interp par T).eval (par := par) = start := by
  funext w
  simp only [ArcState.eval, start, interp, empty, ArcState.arcProd, ArcState.linSum, ArcState.pairSum,
    Finset.range_zero, Finset.prod_empty, Finset.sum_empty, add_zero, mul_one, List.map_nil,
    List.prod_nil, List.length_eq_zero_iff]
  split_ifs <;> simp [bitSign_zero]

end SymState

/-- **The value of a valid closed symbolic program** (Lemma 17.27, matrix summands): the product of the
values of its closed curves times the sign of the final constant. -/
theorem value_eq_curves (ms : List (SMove m × ZMod 2))
    (hv : ValidProg (par := par) ((SymState.empty (m := m)).interp par T) (ms.map fun μ => (μ.1.toMove T, μ.2)))
    (hclosed : (ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).len = 0) :
    value par (ms.map fun μ => μ.1.toMove T) =
      ((ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).curves.map (curveVal par T)).prod *
        bitSign (ms.foldl (fun σ μ => σ.advance (d := d) μ) SymState.empty).const := by
  have hm : (ms.map fun μ => μ.1.toMove T) = (ms.map fun μ => (μ.1.toMove T, μ.2)).map Prod.fst := by
    simp
  rw [hm, value, ← SymState.interp_empty_eval par T,
    run_eval _ _ (SymState.interp_empty_wf par T) (SymState.interp_empty_homog par T) hv,
    ← SymState.interp_foldl]
  simp only [ArcState.eval, SymState.interp, List.length_nil, hclosed, ↓reduceIte, ArcState.arcProd,
    ArcState.linSum, ArcState.pairSum, Finset.range_zero, Finset.prod_empty, Finset.sum_empty,
    add_zero, mul_one]

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
