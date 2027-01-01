module

public import SymPlGH.Even.Direct.Compile.CompileNodes

/-!
# The two moves of the planar elimination on node states

Lemma 14.23 (body fusion along a planar spanning tree, then
the remaining edges cut and restored by genuine caps, innermost first, each cap joining two
adjacent occurrences), in the form of `PlanarElimination` (RecordHierarchy.lean).

* `rotK`: rotate a node by `k` ports (`nodeRep_rotK`).
* `fuseNodes`: the fusion of two nodes along one ribbon `e` (a contraction of the map): the first
  node is rotated to end with its end of `e`, the second to start with its other end, the two are
  placed side by side, rotated to bring the two ends to the front and joined by a cap
  (`nodeRep_fuseNodes`): the new node represents the product summed over the ribbon.
* `capLoop`: the cap of two cyclically adjacent ends of a ribbon at one node (a deletion of an
  adjacent loop) (`nodeRep_capLoop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

/-- Rotating a list to the index of `a` puts `a` first. -/
theorem rotate_idxOf {α : Type} [DecidableEq α] {l : List α} {a : α} (h : a ∈ l) :
    l.rotate (l.idxOf a) = a :: (l.drop (l.idxOf a + 1) ++ l.take (l.idxOf a)) := by
  have hk : l.idxOf a < l.length := List.idxOf_lt_length_of_mem h
  rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk, List.getElem_idxOf hk]
  rfl

variable {n : ℕ} {S : CouponSignature n}

/-- Rotate a node by `k` ports. -/
def rotK (e0 : ℕ) (addr : ℕ → ℕ) : ℕ → List (ℕ × Bool) × CExpr S → List (ℕ × Bool) × CExpr S
  | 0, x => x
  | _ + 1, ([],c) => ([],c)
  | k + 1, (p :: row,c) => rotK e0 addr k (row ++ [p],rotNode e0 addr p row c)

/-- Rotating a node rotates its row. -/
theorem rotK_fst (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S), (rotK e0 addr k x).1 = x.1.rotate k
  | 0, x => by simp [rotK]
  | _ + 1, ([],c) => by simp [rotK]
  | k + 1, (p :: row,c) => by
    rw [rotK, rotK_fst e0 addr k, List.rotate_cons_succ]

/-- The fusion of two nodes along the ribbon `e`, read at the port `(e, b)` of the first node and
`(e, !b)` of the second. -/
def fuseNodes (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × CExpr S) :
    List (ℕ × Bool) × CExpr S :=
  let x' := rotK e0 addr (x.1.idxOf (e,b) + 1) x
  let y' := rotK e0 addr (y.1.idxOf (e,!b)) y
  let t := rotK e0 addr (x'.1.length - 1) (x'.1 ++ y'.1,.tensor x'.2 y'.2)
  (t.1.drop 2,capNode e0 addr (e,!b) (t.1.drop 2) t.2)

/-- The cap of the two ends of a ribbon, cyclically adjacent at one node, the end `(e, b)` first. -/
def capLoop (e0 : ℕ) (addr : ℕ → ℕ) (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × CExpr S) :
    List (ℕ × Bool) × CExpr S :=
  let x' := rotK e0 addr (x.1.idxOf (e,b)) x
  (x'.1.drop 2,capNode e0 addr (e,!b) (x'.1.drop 2) x'.2)

variable {dim : Fin n → ℕ} {K : Type} [CommRing K]
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}
  {X : CompressedExpansion S} {ws : WordProgram} {D : ℕ → ℕ} {addr : ℕ → ℕ} {e0 : ℕ}

/-- Fitting of a row is invariant under rotation. -/
theorem RowFits.rotate {row : List (ℕ × Bool)} (h : RowFits dim X ws D addr row) (k : ℕ) :
    RowFits dim X ws D addr (row.rotate k) := h.sub fun _ hp => List.mem_rotate.mp hp

/-- **Rotation by `k` ports keeps the represented function.** -/
theorem nodeRep_rotK (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = []) :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × CExpr S) (V : (ℕ → List ℕ) → K), RowFits dim X ws D addr x.1 →
      NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) x.1 x.2 V →
      NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (rotK e0 addr k x).1
        (rotK e0 addr k x).2 V
  | 0, _, _, _, h => h
  | _ + 1, ([],_), _, _, h => h
  | k + 1, (p :: row,c), V, fit, h => by
    rw [rotK]
    have fit' : RowFits dim X ws D addr (row ++ [p]) := fit.sub fun q hq => by
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact List.mem_cons_of_mem p hq
      · exact List.mem_cons_self
    exact nodeRep_rotK turns empty k _ V fit' (nodeRep_rotNode turns empty fit h)

/-- The row after a fusion: the second row after its end of `e`, then the first row after its end. -/
theorem fuseNodes_fst {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr S} (hx : (e,b) ∈ x.1) (hy : (e,!b) ∈ y.1) :
    (fuseNodes e0 addr e b x y).1 = (y.1.drop (y.1.idxOf (e,!b) + 1) ++ y.1.take (y.1.idxOf (e,!b))) ++
      (x.1.drop (x.1.idxOf (e,b) + 1) ++ x.1.take (x.1.idxOf (e,b))) := by
  set L := x.1.drop (x.1.idxOf (e,b) + 1) ++ x.1.take (x.1.idxOf (e,b))
  have h1 : x.1.rotate (x.1.idxOf (e,b) + 1) = L ++ [(e,b)] := by
    rw [← List.rotate_rotate, rotate_idxOf hx]; simp [L]
  simp only [fuseNodes, rotK_fst, h1, rotate_idxOf hy]
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.append_assoc]
  rw [List.singleton_append, List.rotate_append_length_eq]
  simp

/-- **The fusion of two nodes along the ribbon `e`** represents the product of their functions
summed over the ribbon (a contraction, Lemma 14.23). -/
theorem nodeRep_fuseNodes (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {e : ℕ} {b : Bool} {x y : List (ℕ × Bool) × CExpr S} {V W : (ℕ → List ℕ) → K}
    (hx : (e,b) ∈ x.1) (hy : (e,!b) ∈ y.1)
    (fitx : RowFits dim X ws D addr x.1) (fity : RowFits dim X ws D addr y.1)
    (avoid : Avoids (fuseNodes e0 addr e b x y).1 e)
    (hV : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) x.1 x.2 V)
    (hW : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) y.1 y.2 W) :
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (fuseNodes e0 addr e b x y).1
      (fuseNodes e0 addr e b x y).2
      fun col => sumOver D (ribbonWord ws addr e) fun l => V (Function.update col e l) * W (Function.update col e l) := by
  set L := x.1.drop (x.1.idxOf (e,b) + 1) ++ x.1.take (x.1.idxOf (e,b))
  set Rr := y.1.drop (y.1.idxOf (e,!b) + 1) ++ y.1.take (y.1.idxOf (e,!b))
  have h1 : x.1.rotate (x.1.idxOf (e,b) + 1) = L ++ [(e,b)] := by
    rw [← List.rotate_rotate, rotate_idxOf hx]; simp [L]
  have h2 : y.1.rotate (y.1.idxOf (e,!b)) = (e,!b) :: Rr := rotate_idxOf hy
  have rx := nodeRep_rotK turns empty (x.1.idxOf (e,b) + 1) x V fitx hV
  have ry := nodeRep_rotK turns empty (y.1.idxOf (e,!b)) y W fity hW
  rw [rotK_fst, h1] at rx
  rw [rotK_fst, h2] at ry
  have t := nodeRep_tensor rx ry
  have fitT : RowFits dim X ws D addr ((L ++ [(e,b)]) ++ ((e,!b) :: Rr)) := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [← h1] at hq; exact fitx q (List.mem_rotate.mp hq)
    · rw [← h2] at hq; exact fity q (List.mem_rotate.mp hq)
  have r2 := nodeRep_rotK turns empty L.length (_,_) _ fitT t
  have rows : ((L ++ [(e,b)]) ++ ((e,!b) :: Rr)).rotate L.length = (e,b) :: (e,!b) :: (Rr ++ L) := by
    rw [List.append_assoc, List.singleton_append, List.rotate_append_length_eq]; simp
  rw [rotK_fst] at r2
  simp only [rows] at r2
  have fst := fuseNodes_fst (e0 := e0) (addr := addr) hx hy
  have fitC : RowFits dim X ws D addr ((e,b) :: (e,!b) :: (Rr ++ L)) := by
    rw [← rows]; exact fitT.rotate _
  have hlen : (rotK e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1 = L.length := by
    rw [rotK_fst, h1]; simp
  have avoid' : Avoids (Rr ++ L) e := by
    have : (fuseNodes e0 addr e b x y).1 = Rr ++ L := fst
    rw [← this]; exact avoid
  have c := nodeRep_capNode (e0 := e0) turns empty fitC avoid' r2
  have eq2 : (fuseNodes e0 addr e b x y) = (Rr ++ L, capNode e0 addr (e,!b) (Rr ++ L)
      (rotK e0 addr L.length ((rotK e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotK e0 addr (y.1.idxOf (e,!b)) y).1,
        .tensor (rotK e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotK e0 addr (y.1.idxOf (e,!b)) y).2)).2) := by
    have hl : (L ++ [(e,b)]).length - 1 = L.length := by simp
    simp only [fuseNodes, rotK_fst, h1, h2, hl, rows, List.drop_succ_cons, List.drop_zero]
  rw [eq2]
  simp only [rotK_fst, h1, h2] at c ⊢
  exact c

/-- **The cap of two adjacent ends of the ribbon `e` at one node** sums the ribbon (a deletion of
an adjacent loop, Lemma 14.23). -/
theorem nodeRep_capLoop (turns : GenuineTurns dim mat X D) (empty : ws.word e0 = [])
    {e : ℕ} {b : Bool} {x : List (ℕ × Bool) × CExpr S} {rest : List (ℕ × Bool)} {V : (ℕ → List ℕ) → K}
    (adjacent : x.1.rotate (x.1.idxOf (e,b)) = (e,b) :: (e,!b) :: rest)
    (fitx : RowFits dim X ws D addr x.1) (avoid : Avoids rest e)
    (hV : NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) x.1 x.2 V) :
    (capLoop e0 addr e b x).1 = rest ∧
    NodeRep (dim := dim) (mat := mat) (X := X) (ws := ws) (D := D) (addr := addr) (capLoop e0 addr e b x).1
      (capLoop e0 addr e b x).2 fun col => sumOver D (ribbonWord ws addr e) fun l => V (Function.update col e l) := by
  have r := nodeRep_rotK turns empty (x.1.idxOf (e,b)) x V fitx hV
  rw [rotK_fst, adjacent] at r
  have fitC : RowFits dim X ws D addr ((e,b) :: (e,!b) :: rest) := by
    rw [← adjacent]; exact fitx.rotate _
  have c := nodeRep_capNode (e0 := e0) turns empty fitC avoid r
  have fst : (capLoop e0 addr e b x).1 = rest := by simp [capLoop, rotK_fst, adjacent]
  refine ⟨fst,?_⟩
  have eq2 : capLoop e0 addr e b x = (rest, capNode e0 addr (e,!b) rest (rotK e0 addr (x.1.idxOf (e,b)) x).2) := by
    simp only [capLoop, rotK_fst, adjacent]
    rfl
  rw [eq2]
  exact c

end SymPlGH.Record.Direct
