module

public import SymPlGH.Paper.Section14RecordPlusEvalWords
public import SymPlGH.Paper.Section14RecordPlusEvalIslandPass

/-!
# The tokens of an island core by one pass over its tree (Section 14.10)

The nodes of a tree with its strings by reference, in preorder, carry the index of their first written word
(`annotOf`, `annot_eq`). Read backwards, each node gives its piece of tokens (`islandPiece`): a product the coupon of
the split before its factors and the products after them, a strip the coupon of the strip and the identity of its first
word before its child and the identity of its second word and the products after it, a listed readout the tokens of
its leaf. The pass over the pieces (`islStep`) gives the tokens of the enlarged recursion of the tree read on its
strings (`foldl_islStep`, `islandBody_tokens`), and those of its island core (`islandCore_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The indices of the written words -/

/-- The number of written words of a node of a tree. -/
def gpWc (it : ℕ × (ℕ × Bool)) : ℕ := if it.1 = 2 then 3 else if it.1 = 3 then 2 else 0

/-- The nodes of a list with the index of their first written word, from `k` on. -/
def annotOf : ℕ → List (ℕ × (ℕ × Bool)) → List ((ℕ × (ℕ × Bool)) × ℕ)
  | _, [] => []
  | k, it :: l => (it, k) :: annotOf (k + gpWc it) l

theorem annotOf_append (k : ℕ) (l l' : List (ℕ × (ℕ × Bool))) :
    annotOf k (l ++ l') = annotOf k l ++ annotOf (k + (l.map gpWc).sum) l' := by
  induction l generalizing k with
  | nil => simp [annotOf]
  | cons it l ih => simp [annotOf, ih, Nat.add_assoc]

theorem sum_gpWc_items : ∀ g : GPTree, (g.items.map gpWc).sum = g.islandWords
  | .unit => rfl
  | .prod a b => by
      simp [GPTree.items, GPTree.islandWords, gpWc, sum_gpWc_items a, sum_gpWc_items b]
  | .strip y c => by
      simp [GPTree.items, GPTree.islandWords, gpWc, sum_gpWc_items c]
  | .dec _ => rfl

/-- The nodes of a tree in preorder with the index of their first written word. -/
def annot : ℕ → GPTree → List ((ℕ × (ℕ × Bool)) × ℕ)
  | k, .unit => [((0, (0, false)), k)]
  | k, .prod a b => ((1, (0, false)), k) :: (annot k a ++ annot (k + a.islandWords) b)
  | k, .strip y c => ((2, y), k) :: annot (k + 3) c
  | k, .dec l => [((3, (l, false)), k)]

theorem annot_eq : ∀ (g : GPTree) (k : ℕ), annot k g = annotOf k g.items
  | .unit, k => rfl
  | .prod a b, k => by
      simp only [annot, GPTree.items, annotOf, gpWc, Nat.add_zero, annotOf_append, sum_gpWc_items]
      rw [annot_eq a, annot_eq b]
      simp
  | .strip y c, k => by
      simp only [annot, GPTree.items, annotOf, gpWc]
      rw [annot_eq c]
      simp
  | .dec _, k => rfl

theorem annotOf_eq_mapIdx : ∀ (k : ℕ) (l : List (ℕ × (ℕ × Bool))),
    annotOf k l = l.mapIdx fun j it => (it, k + ((l.take j).map gpWc).sum)
  | _, [] => rfl
  | k, it :: l => by
      rw [annotOf, annotOf_eq_mapIdx (k + gpWc it) l, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, List.cons.injEq, true_and]
      apply List.ext_getElem (by simp)
      intro j h₁ h₂
      simp [Nat.add_assoc]

/-! ## The pieces of the tokens -/

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (lab : ℕ → ℕ) (Zw : ℕ → Word)

/-- The leaf of a listed readout on `Z` at the decoder coupon `d`, its words from the index `k` on. -/
def decLeaf (d : Fin S.coupons) (Z : Word) (k : ℕ) : CExpr S :=
  .comp (.tensor (.identity I.aV) (.tensor (.comp (.tensor (decoderExpr d I.a) (.identity I.aV))
      (.tensor (.identity (I.wp k)) (.tensor (.cap I.aV) (.identity I.empty)))) (.identity (I.a, false))))
    (.table (I.labDl Z) (I.wp (k + 1)) (I.wp k))

/-- **The piece of a node** at the index `k` of its first written word. -/
def islandPiece (it : ℕ × (ℕ × Bool)) (k : ℕ) : IPiece :=
  if it.1 = 1 then (1, [(2, I.labDp, I.leg, I.leg2)], [tensTok, compTok], none)
  else if it.1 = 2 then (2, [(2, I.labSl [], I.leg, I.wp (k + 2)), idTok (I.wp k)],
    [idTok (I.wp (k + 1)), tensTok, tensTok, compTok], none)
  else if it.1 = 3 then (3, [], [], (I.dec (lab it.2.1)).map fun d => (decLeaf I d (Zw it.2.1) k).tokens)
  else (0, [], [], none)

/-- **The pass over the nodes of a tree, read backwards, gives the tokens of its enlarged recursion**, when the labels
of the strips do not read their strings. -/
theorem foldl_islStep (word : ℕ → Word) (hSl : ∀ Y, I.labSl Y = I.labSl []) :
    ∀ (g : GPTree) (k : ℕ) (st : List (Option (List CToken))),
      ((annot k g).reverse.map fun p => islandPiece I lab Zw p.1 p.2).foldl islStep st =
        (islandBody I (g.toG word lab Zw) k).map CExpr.tokens :: st
  | .unit, k, st => by simp [annot, islandPiece, islStep, islandBody, GPTree.toG]
  | .dec l, k, st => by
      simp only [annot, List.reverse_singleton, List.map_singleton, List.foldl_cons, List.foldl_nil, islandPiece,
        islStep, islandBody, GPTree.toG]
      simp only [show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, Option.map_map]
      rfl
  | .strip y c, k, st => by
      have e : (annot k (.strip y c)).reverse = (annot (k + 3) c).reverse ++ [((2, y), k)] := by simp [annot]
      rw [e, List.map_append, List.foldl_append, foldl_islStep word hSl c (k + 3) st]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, islandPiece, islStep, GPTree.toG, islandBody]
      simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        Option.map_map]
      cases islandBody I (c.toG word lab Zw) (k + 3) <;> simp [CExpr.tokens, hSl]
  | .prod a b, k, st => by
      have e : (annot k (.prod a b)).reverse =
          (annot (k + a.islandWords) b).reverse ++ (annot k a).reverse ++ [((1, (0, false)), k)] := by simp [annot]
      rw [e, List.map_append, List.map_append, List.foldl_append, List.foldl_append,
        foldl_islStep word hSl b (k + a.islandWords) st, foldl_islStep word hSl a k]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil, islandPiece, islStep, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero, GPTree.toG]
      congr 1
      rw [islandBody, GPTree.islandWords_toG]
      cases islandBody I (a.toG word lab Zw) k <;> cases islandBody I (b.toG word lab Zw) (k + a.islandWords) <;>
        simp [combOpt, CExpr.tokens]

/-- **The tokens of the enlarged recursion of a tree** by the pass over its nodes. -/
theorem islandBody_tokens (word : ℕ → Word) (hSl : ∀ Y, I.labSl Y = I.labSl []) (g : GPTree) :
    (islandBody I (g.toG word lab Zw) 0).map CExpr.tokens =
      (((annotOf 0 g.items).reverse.map fun p => islandPiece I lab Zw p.1 p.2).foldl islStep []).getD 0 none := by
  rw [← annot_eq, foldl_islStep I lab Zw word hSl]
  rfl

/-- **The tokens of an island core**: the closure and the unit, then the enlarged recursion. -/
theorem islandCore_tokens (pN : ℕ × Bool) (g : GTree) :
    (islandCore I pN g).map CExpr.tokens = ((islandBody I g 0).map CExpr.tokens).map fun e =>
      [(2, I.labCl, pN, I.root), (2, I.labCu, I.root, I.leg)] ++ e ++ [compTok, compTok] := by
  unfold islandCore
  cases islandBody I g 0 <;> simp [CExpr.tokens]

end SymPlGH.Paper.Section14Record
