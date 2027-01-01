module

public import SymPlGH.Even.Direct.White.WhitePetalFuseNode
public import SymPlGH.Even.Direct.Compile.CompileGreedy

/-!
# The steps of the fusion on nodes in the normal form

Section 14: the fusion of a disk is a planar elimination of its nodes, each
step contracting a ribbon between two nodes or closing a ribbon whose two ends are adjacent at one node, the nodes being
kept in the normal form (Section 14). A node is rotated by repeated rotations of its first port
(`rotKNF`); two nodes along
a ribbon are rotated to bring the two ends next to each other, juxtaposed and capped (`fuseNF`); a ribbon with adjacent
ends at one node is rotated to the front and capped (`capLoopNF`). Each step keeps the represented functions
(`NFRep.rotK`, `NFRep.fuseNF`, `NFRep.capLoopNF`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) (F : FuseAddrs)
  (ws : WordProgram) (pa : ℕ × Bool → ℕ)

/-- Rotating a node by `k` ports. -/
def rotKNF : ℕ → List (ℕ × Bool) × NFPay K → List (ℕ × Bool) × NFPay K
  | 0, x => x
  | _ + 1, ([],pay) => ([],pay)
  | k + 1, (p :: row,pay) => rotKNF k (row ++ [p],X.rotPay F ws pa p row pay)

/-- The row of an iterated rotation is the rotated row. -/
theorem rotKNF_fst : ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), (X.rotKNF F ws pa k x).1 = x.1.rotate k
  | 0, x => by simp [rotKNF]
  | _ + 1, ([],pay) => by simp [rotKNF]
  | k + 1, (p :: row,pay) => by
    rw [rotKNF,rotKNF_fst k,List.rotate_cons_succ]

/-- **The fusion of two nodes along a ribbon** (Section 14): the second node rotated so that the other end of the
ribbon comes last, the first so that its end comes first, the two juxtaposed and the two ends capped. -/
def fuseNF (p : ℕ × Bool) (x y : List (ℕ × Bool) × NFPay K) : List (ℕ × Bool) × NFPay K :=
  ((X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail,
    capNFPay F pa p (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast
      (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail
      (X.tensorPay F ws (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).2 (X.rotKNF F ws pa (x.1.idxOf p) x).2))

/-- **The cap of a ribbon with adjacent ends at one node** (Section 14): the node rotated so that
the two ends come first,
and capped. -/
def capLoopNF (p : ℕ × Bool) (x : List (ℕ × Bool) × NFPay K) : List (ℕ × Bool) × NFPay K :=
  ((X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2,
    capNFPay F pa (Direct.mate p) [] ((X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2) (X.rotKNF F ws pa (x.1.idxOf p) x).2)

variable {X F ws pa}

/-- **Rotating a node keeps the represented function.** -/
theorem NFRep.rotK {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) {V : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), (∀ q ∈ x.1, q.1 ∈ es) → T.NFRep X ws pa word S x.1 x.2 V →
      T.NFRep X ws pa word S (X.rotKNF F ws pa k x).1 (X.rotKNF F ws pa k x).2 V
  | 0, _, _, h => h
  | _ + 1, ([],_), _, h => h
  | k + 1, (p :: row,pay), hrow, h => by
    rw [rotKNF]
    refine NFRep.rotK fits pf k _ (fun q hq => hrow q ?_) (NFRep.rot X fits pf hrow h)
    simp only [List.mem_append,List.mem_cons] at hq ⊢
    tauto

/-- The row of a fusion of two nodes, in closed form. -/
theorem fuseNF_fst {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K} (hp : p ∈ x.1) (hq : Direct.mate p ∈ y.1) :
    (X.fuseNF F ws pa p x y).1 = (y.1.drop (y.1.idxOf (Direct.mate p) + 1) ++ y.1.take (y.1.idxOf (Direct.mate p))) ++
      (x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p)) := by
  simp only [fuseNF,rotKNF_fst]
  have hlt := List.idxOf_lt_length_of_mem hq
  rw [rotate_idxOf hp,List.tail_cons]
  congr 1
  rw [List.rotate_eq_drop_append_take (by omega),List.take_add_one,List.getElem?_eq_getElem hlt,List.getElem_idxOf]
  simp [List.dropLast_append_of_ne_nil]

/-- A normal form representation at a row is a representation at any row equal to it. -/
theorem NFRep.row_eq {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop} {row row' : List (ℕ × Bool)} (e : row = row') {pay : NFPay K}
    {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S row pay V) : T.NFRep X ws pa word S row' pay V := by
  subst e; exact h

/-- **The fusion of two nodes represents the contraction** of their functions over the ribbon (Section 14). -/
theorem NFRep.fuseNF {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) {p : ℕ × Bool} {x y : List (ℕ × Bool) × NFPay K}
    (hp : p ∈ x.1) (hq : Direct.mate p ∈ y.1) (hx : ∀ q ∈ x.1, q.1 ∈ es) (hy : ∀ q ∈ y.1, q.1 ∈ es)
    (avoid : ∀ r ∈ (X.fuseNF F ws pa p x y).1, r.1 ≠ p.1) {Vx Vy : (ℕ → List ℕ) → K}
    (rx : T.NFRep X ws pa word S x.1 x.2 Vx) (ry : T.NFRep X ws pa word S y.1 y.2 Vy) :
    T.NFRep X ws pa word S (X.fuseNF F ws pa p x y).1 (X.fuseNF F ws pa p x y).2
      (fun col => sumOver T.alphabet.dim (word p.1) (fun l =>
        Vy (Function.update col p.1 l) * Vx (Function.update col p.1 l))) := by
  have rx' := NFRep.rotK fits pf (x.1.idxOf p) x hx rx
  have ry' := NFRep.rotK fits pf (y.1.idxOf (Direct.mate p) + 1) y hy ry
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = p :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail := by
    rw [rotKNF_fst,rotate_idxOf hp,List.tail_cons]
  have ey : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++ [Direct.mate p] := by
    have hlt := List.idxOf_lt_length_of_mem hq
    rw [rotKNF_fst,List.rotate_eq_drop_append_take (by omega),List.take_add_one,
      List.getElem?_eq_getElem hlt,List.getElem_idxOf]
    simp [List.dropLast_append_of_ne_nil]
  have hrx : ∀ q ∈ (X.rotKNF F ws pa (x.1.idxOf p) x).1, q.1 ∈ es := by
    rw [rotKNF_fst]; exact fun q hq' => hx q ((List.rotate_perm _ _).subset hq')
  have hry : ∀ q ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1, q.1 ∈ es := by
    rw [rotKNF_fst]; exact fun q hq' => hy q ((List.rotate_perm _ _).subset hq')
  have rt := NFRep.tensor X fits pf hry ry' rx'
  have row : (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1 ++ (X.rotKNF F ws pa (x.1.idxOf p) x).1 =
      (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
        ((Direct.mate p) :: ((Direct.mate p).1,!(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail) := by
    conv_lhs => rw [ey,ex]
    simp [Direct.mate]
  have hrow : ∀ r ∈ (X.rotKNF F ws pa (y.1.idxOf (Direct.mate p) + 1) y).1.dropLast ++
      ((Direct.mate p) :: ((Direct.mate p).1,!(Direct.mate p).2) :: (X.rotKNF F ws pa (x.1.idxOf p) x).1.tail), r.1 ∈ es := by
    intro r hr
    rw [← row] at hr
    rcases List.mem_append.mp hr with h | h
    · exact hry r h
    · exact hrx r h
  have rc := NFRep.cap X fits pf hrow avoid (NFRep.row_eq row rt)
  have e2 : ((Direct.mate p).1,!(Direct.mate p).2) = p := by simp
  rw [e2] at rc
  exact rc

/-- **The cap of a ribbon with adjacent ends represents the function summed over the ribbon** (Section 14). -/
theorem NFRep.capLoopNF {cross : List ℕ} (fits : T.FuseFits X F ws cross) {word : ℕ → Word} {S : ℕ × ℕ × ℕ → Prop}
    {es : List ℕ} (pf : PortsFit ws cross pa word es) {p : ℕ × Bool} {x : List (ℕ × Bool) × NFPay K}
    {rest : List (ℕ × Bool)} (hR : x.1.rotate (x.1.idxOf p) = p :: Direct.mate p :: rest) (hx : ∀ q ∈ x.1, q.1 ∈ es)
    (avoid : ∀ r ∈ rest, r.1 ≠ p.1) {V : (ℕ → List ℕ) → K} (rx : T.NFRep X ws pa word S x.1 x.2 V) :
    T.NFRep X ws pa word S (X.capLoopNF F ws pa p x).1 (X.capLoopNF F ws pa p x).2
      (fun col => sumOver T.alphabet.dim (word p.1) (fun l => V (Function.update col p.1 l))) := by
  have rx' := NFRep.rotK fits pf (x.1.idxOf p) x hx rx
  have ex : (X.rotKNF F ws pa (x.1.idxOf p) x).1 = [] ++ p :: (p.1,!p.2) :: rest := by
    rw [rotKNF_fst,hR,List.nil_append]
  have hrx : ∀ r ∈ [] ++ p :: (p.1,!p.2) :: rest, r.1 ∈ es := by
    rw [← ex,rotKNF_fst]; exact fun q hq' => hx q ((List.rotate_perm _ _).subset hq')
  have rc := NFRep.cap X fits pf hrx (by simpa using avoid) (NFRep.row_eq ex rx')
  have e1 : (X.rotKNF F ws pa (x.1.idxOf p) x).1.drop 2 = rest := by rw [ex]; rfl
  simp only [FoldedExtraction.capLoopNF,e1]
  exact rc

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
