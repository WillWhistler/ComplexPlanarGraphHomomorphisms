module

public import SymPlGH.Problem.Counting.CountingPathVerifierParse
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The witness test of the path-counting problem as a structured program

See Theorem 39.5. The witness test is first restated with lists of physical length only (`acceptPhys`): the
factors are computed at the positions of the residue blocks, which are the positions `0, …, l` exactly when the
residue list has length `l + 1` (`acceptPhys_eq`). The restated test is a structured program on the fields of the
input and the block values of the witness (`acceptPhysProgram`): the factors come from fixed tables of absolute
values and signs (`absTable`, `negTable`), read at the colours and path indices gathered from the lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {q : ℕ} (P : Presentation q)

/-- The factor at position `t` of the residue list, with lists of physical length only. -/
def factorPhys (col srcs dsts pj : List ℕ) (l t : ℕ) : ℤ :=
  if t < l then natTable P (col.getD (srcs.getD t 0) 0) (col.getD (dsts.getD t 0) 0) (pj.getD t 0) (pj.getD (t + 1) 0)
  else natUnit P (pj.getD t 0)

/-- **The witness test with lists of physical length only.** -/
def acceptPhys (vs ws : List ℕ) : Bool :=
  let n := vs.getD 0 0
  let j := vs.getD 1 0
  let s := vs.getD 2 0
  let l := vs.getD 3 0
  let srcs := (vs.drop 4).take l
  let dsts := (vs.drop (4 + l)).take l
  let col := ws.take n
  let path := (ws.drop n).take l
  let res := (ws.drop (n + l)).take (l + 1)
  let tail := ws.drop (n + l + (l + 1))
  let fac := (List.range res.length).map (factorPhys P col srcs dsts (j :: path) l)
  decide (j < P.field.dimension) && col.all (fun v => decide (v < q)) &&
    path.all (fun v => decide (v < P.field.dimension)) && (res.length == l + 1) &&
    (List.zipWith (fun r f => decide (r < f.natAbs)) res fac).all id && tail.all (fun v => v == 0) &&
    (fac.countP (fun f => decide (f < 0)) % 2 == s)

theorem ofFn_eq_map_range {α : Type} {k : ℕ} (f : ℕ → α) :
    (List.ofFn fun t : Fin k => f t) = (List.range k).map f := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ', List.range_succ, List.map_append, ← ih]; simp [List.concat_eq_append]

theorem factorPhys_eq (col srcs dsts : List ℕ) (j : ℕ) (path : List ℕ) (l : ℕ) :
    (List.range (l + 1)).map (factorPhys P col srcs dsts (j :: path) l) =
      (List.range (l + 1)).map (fun t => factorAt P col srcs dsts j path l t) := by
  refine List.map_congr_left fun t ht => ?_
  have ht' : t < l + 1 := List.mem_range.mp ht
  unfold factorPhys factorAt
  by_cases h : t < l
  · simp [h]
  · have : t = l := by omega
    subst this
    simp

theorem acceptPhys_eq (vs ws : List ℕ) :
    acceptPhys P vs ws = acceptCore P (vs.getD 0 0) (vs.getD 1 0) (vs.getD 2 0) (vs.getD 3 0)
      ((vs.drop 4).take (vs.getD 3 0)) ((vs.drop (4 + vs.getD 3 0)).take (vs.getD 3 0)) ws := by
  unfold acceptPhys acceptCore
  simp only
  by_cases h : ((ws.drop (vs.getD 0 0 + vs.getD 3 0)).take (vs.getD 3 0 + 1)).length = vs.getD 3 0 + 1
  · rw [h]
    congr 3
    · congr 2
      rw [ofFn_eq_map_range (fun t => factorAt P _ _ _ _ _ _ t), factorPhys_eq]
    · rw [ofFn_eq_map_range (fun t => factorAt P _ _ _ _ _ _ t), factorPhys_eq]
  · have hb : (((ws.drop (vs.getD 0 0 + vs.getD 3 0)).take (vs.getD 3 0 + 1)).length == vs.getD 3 0 + 1) = false :=
      by simpa using h
    simp only [hb, Bool.and_false, Bool.false_and]

section Tables

/-- The absolute values of the integer transition table, nested by colours and indices. -/
def absTable : List (List (List (List ℕ))) :=
  List.ofFn fun a : Fin q => List.ofFn fun b : Fin q => List.ofFn fun i : Fin P.field.dimension =>
    List.ofFn fun k : Fin P.field.dimension => (intTable P a b i k).natAbs

/-- The signs of the integer transition table, nested by colours and indices. -/
def negTable : List (List (List (List Bool))) :=
  List.ofFn fun a : Fin q => List.ofFn fun b : Fin q => List.ofFn fun i : Fin P.field.dimension =>
    List.ofFn fun k : Fin P.field.dimension => decide (intTable P a b i k < 0)

/-- The absolute values of the integer start vector. -/
def absUnit : List ℕ :=
  List.ofFn fun i : Fin P.field.dimension => (intUnit P i).natAbs

/-- The signs of the integer start vector. -/
def negUnit : List Bool :=
  List.ofFn fun i : Fin P.field.dimension => decide (intUnit P i < 0)

theorem getD_ofFn4 {α : Type} {m d : ℕ} (f : Fin m → Fin m → Fin d → Fin d → α) (dflt : α) (a b i k : ℕ) :
    ((((List.ofFn fun a => List.ofFn fun b => List.ofFn fun i => List.ofFn fun k => f a b i k).getD a []).getD
      b []).getD i []).getD k dflt =
      if h : a < m ∧ b < m ∧ i < d ∧ k < d then f ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨i, h.2.2.1⟩ ⟨k, h.2.2.2⟩ else dflt := by
  by_cases ha : a < m
  · by_cases hb : b < m
    · by_cases hi : i < d
      · by_cases hk : k < d
        · simp [ha, hb, hi, hk]
        · simp [ha, hb, hi, hk]
      · simp [ha, hb, hi]
    · simp [ha, hb]
  · simp [ha]

theorem absTable_getD (a b i k : ℕ) :
    ((((absTable P).getD a []).getD b []).getD i []).getD k 0 = (natTable P a b i k).natAbs := by
  rw [absTable, getD_ofFn4, natTable]
  split_ifs <;> simp

theorem negTable_getD (a b i k : ℕ) :
    ((((negTable P).getD a []).getD b []).getD i []).getD k false = decide (natTable P a b i k < 0) := by
  rw [negTable, getD_ofFn4, natTable]
  split_ifs <;> simp

theorem absUnit_getD (i : ℕ) : (absUnit P).getD i 0 = (natUnit P i).natAbs := by
  unfold absUnit natUnit
  simp only [getD_ofFn]
  split_ifs <;> simp

theorem negUnit_getD (i : ℕ) : (negUnit P).getD i false = decide (natUnit P i < 0) := by
  unfold negUnit natUnit
  simp only [getD_ofFn]
  split_ifs <;> simp

end Tables

end SymPlGH.GHStatement.CountingEvaluation
