module

public import SymPlGH.Even.Direct.State
public import SymPlGH.Evaluation.Odd.Record.Flatten
public import SymPlGH.Evaluation.Summation.Marginal
public import SymPlGH.Evaluation.Odd.Record.Compiler

/-!
# The compressed record expression and its variables

Lemma 14.34 (the hierarchy, every word ribbon being one
line strand; lists at the occurrences of kind F, gates, host passages, transports and
junctions carrying the list `1`; one start variable per strand), Lemma 14.37 (words are reused, coefficients are
not; the positions are never expanded) and Lemma 14.34 (a variable for each strand start and one for each slot image
at every local occurrence).

The closed expression of a terminal state is kept over the word program: occurrences of kind F
(one coupon of the datum each), strand starts (one reader each), coupons of the fixed table of
list `1` between expanded words, identities, genuine cups and caps of words, composition and
tensor product (`CExpr`). Its expansion (`CExpr.expandVars`) is a plane expression over the datum,
read through an expansion of the letters and of the table coupons (`CompressedExpansion`); the
expansion also returns the coordinates, among the labels of the expanded expression, of the
variables of the compressed expression: the label of every occurrence and the slot of every
reader, in the order of the expression (`expandVars_sorted`, `expandVars_lt`). The selection of
these coordinates (`CExpr.selectOf`) is the map along which the record of the expansion is read
as a record on the variables of the text (`Summation.marginal`).

* `CouponClasses`, `MacroState.OccurrencesOnce`: the coupons of a drawing are occurrences of kind
  `F` on boundedly many letters or coupons of list `1` (Lemmas 14.24 and 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- Plane expressions over a record datum. -/
abbrev OExpr {n : ℕ} := @SymPlGH.Evaluation.Odd.Record.Expr n

variable {n : ℕ} (S : CouponSignature n)

/-- **The compressed record expression** over the word program (Lemma 14.34): `occ k` an occurrence of
kind `F`, one coupon of the datum, carrying the variable of its list; `read a` the start of a
strand on the letter `a`, carrying the variable of its position; `table label source target` a
coupon of the fixed table of list `1` between two port words (a passage, a host passage, a
transport, a junction); `identity`, `cup`, `cap` of a port word; composition (`comp f g` is `f` then `g`) and tensor product. -/
inductive CExpr where
  | occ (k : Fin S.coupons)
  | read (a : Fin n)
  | table (label : ℕ) (source target : ℕ × Bool)
  | identity (word : ℕ × Bool)
  | cup (word : ℕ × Bool)
  | cap (word : ℕ × Bool)
  | select (letters : List (Fin n))
  | comp (first second : CExpr)
  | tensor (left right : CExpr)

/-- The expansion of the letters and of the coupons of list `1` into the datum: the datum letter
of every letter of a word, the plane expression of every table coupon between two expanded
words, and the genuine cup `1 → W W^v` and cap `W^v W → 1` of an expanded word. -/
structure CompressedExpansion where
  letterOf : Letter → Fin n
  table : ℕ → (u v : Word) → Option (OExpr S (u.map letterOf) (v.map letterOf))
  cup : (w : Word) → Option (OExpr S [] ((w ++ WordNode.dualWord w).map letterOf))
  cap : (w : Word) → Option (OExpr S ((WordNode.dualWord w ++ w).map letterOf) [])

variable {S}

/-- Retype the source of an expression along an equality of words. -/
def castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) : OExpr S u' v := h ▸ e

/-- Casting the source does not change the arity. -/
@[simp] theorem arity_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    SymPlGH.Evaluation.Odd.Record.Expr.arity (castSource h e) = SymPlGH.Evaluation.Odd.Record.Expr.arity e := by
  subst h
  rfl

/-- **The port word** at an address of the word program: the expanded word, or its genuine dual
when the flag is set (as `portWord` reads the ports of a drawing node). -/
def portWordAt (ws : WordProgram) (p : ℕ × Bool) : Word :=
  if p.2 then WordNode.dualWord (ws.word p.1) else ws.word p.1

/-- The readers on every letter of a word: the tensor product of the reads of its letters. -/
def readsOn : (w : List (Fin n)) → SymPlGH.Evaluation.Odd.Record.Expr S w w
  | [] => SymPlGH.Evaluation.Odd.Record.Expr.id []
  | a :: w => castSource (by simp) (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read a) (readsOn w))

/-- The coordinates of the reader slots in the labels of `readsOn`. -/
def readsSlots : List (Fin n) → List ℕ
  | [] => []
  | _ :: w => 2 :: (readsSlots w).map (· + 3)

/-- There is one read slot per letter. -/
theorem length_readsSlots : ∀ w : List (Fin n), (readsSlots w).length = w.length
  | [] => rfl
  | _ :: w => by simp [readsSlots, length_readsSlots w]

/-- The read slots are increasing and below the arity of the reads. -/
theorem readsSlots_spec : ∀ w : List (Fin n), (readsSlots w).Pairwise (· < ·) ∧
    ∀ p ∈ readsSlots w, p < SymPlGH.Evaluation.Odd.Record.Expr.arity (readsOn (S := S) w)
  | [] => ⟨List.Pairwise.nil,fun _ h => absurd h List.not_mem_nil⟩
  | a :: w => by
      obtain ⟨sw,bw⟩ := readsSlots_spec w
      have ar : SymPlGH.Evaluation.Odd.Record.Expr.arity (readsOn (S := S) (a :: w)) =
          1 + 2 + SymPlGH.Evaluation.Odd.Record.Expr.arity (readsOn (S := S) w) := by
        simp [readsOn, SymPlGH.Evaluation.Odd.Record.Expr.arity]
      refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_,List.Pairwise.map _ (fun x y h => by omega) sw⟩,fun p hp => ?_⟩
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
        omega
      · rw [ar]
        rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
          have := bw x hx
          omega

namespace CExpr

variable (X : CompressedExpansion S) (ws : WordProgram)

/-- **The expansion with the coordinates of the variables**: the plane expression over the datum
(`none` if two composed words disagree or a table coupon has no expansion), and the coordinates,
among its labels in the order of `Expr.encode`, of the label of every occurrence and of the slot
of every reader. -/
def expandVars : CExpr S → Option ((Σ u v, OExpr S u v) × List ℕ)
  | occ k => some (⟨_,_,SymPlGH.Evaluation.Odd.Record.Expr.coupon k⟩,[0])
  | read a => some (⟨[a],[a],SymPlGH.Evaluation.Odd.Record.Expr.read a⟩,[1])
  | table l s t => (X.table l (portWordAt ws s) (portWordAt ws t)).map fun e => (⟨_,_,e⟩,[])
  | identity w => some (⟨_,_,SymPlGH.Evaluation.Odd.Record.Expr.id ((portWordAt ws w).map X.letterOf)⟩,[])
  | cup w => (X.cup (portWordAt ws w)).map fun e => (⟨_,_,e⟩,[])
  | cap w => (X.cap (portWordAt ws w)).map fun e => (⟨_,_,e⟩,[])
  | select ls => some (⟨ls,ls,readsOn ls⟩,readsSlots ls)
  | comp f g =>
      match expandVars f, expandVars g with
      | some (⟨u,v,e⟩,pf), some (⟨v',w,e'⟩,pg) =>
          if h : v' = v then
            some (⟨u,w,SymPlGH.Evaluation.Odd.Record.Expr.comp e (castSource h e')⟩,
              pf.map (· + 1) ++ pg.map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity e)))
          else none
      | _, _ => none
  | tensor f g =>
      match expandVars f, expandVars g with
      | some (⟨u,v,e⟩,pf), some (⟨u',v',e'⟩,pg) =>
          some (⟨u ++ u',v ++ v',SymPlGH.Evaluation.Odd.Record.Expr.tensor e e'⟩,pf.map (· + 1) ++ pg.map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity e)))
      | _, _ => none

/-- The expansion alone. -/
def expand (c : CExpr S) : Option (Σ u v, OExpr S u v) := (expandVars X ws c).map Prod.fst

/-- The coordinates of the variables alone. -/
def vars (c : CExpr S) : List ℕ := ((expandVars X ws c).map Prod.snd).getD []

private theorem pairwise_shift {pf pg : List ℕ} {a : ℕ} (hf : pf.Pairwise (· < ·))
    (hg : pg.Pairwise (· < ·)) (bound : ∀ p ∈ pf, p < a) :
    (pf.map (· + 1) ++ pg.map (· + (1 + a))).Pairwise (· < ·) := by
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · exact List.Pairwise.map _ (fun x y h => by omega) hf
  · exact List.Pairwise.map _ (fun x y h => by omega) hg
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := List.mem_map.mp hx
    obtain ⟨y',_,rfl⟩ := List.mem_map.mp hy
    have := bound x' hx'
    omega

/-- **The coordinates of the variables are increasing and are labels of the expansion.** -/
theorem expandVars_spec : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ},
    expandVars X ws c = some (E,ps) → ps.Pairwise (· < ·) ∧ ∀ p ∈ ps, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2
  | occ k, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.pairwise_singleton _ _,fun p hp => by
        rw [List.mem_singleton.mp hp]; simp [SymPlGH.Evaluation.Odd.Record.Expr.arity]⟩
  | read a, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨List.pairwise_singleton _ _,fun p hp => by
        rw [List.mem_singleton.mp hp]; simp [SymPlGH.Evaluation.Odd.Record.Expr.arity]⟩
  | table l s t, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      exact ⟨List.Pairwise.nil,fun _ hp => absurd hp List.not_mem_nil⟩
  | identity w, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_,rfl⟩ := h
      exact ⟨List.Pairwise.nil,fun _ hp => absurd hp List.not_mem_nil⟩
  | cup w, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      exact ⟨List.Pairwise.nil,fun _ hp => absurd hp List.not_mem_nil⟩
  | cap w, E, ps, h => by
      simp only [expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_,_,_,rfl⟩ := h
      exact ⟨List.Pairwise.nil,fun _ hp => absurd hp List.not_mem_nil⟩
  | select ls, E, ps, h => by
      simp only [expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact readsSlots_spec ls
  | comp f g, E, ps, h => by
      simp only [expandVars] at h
      split at h
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at h with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨sf,bf⟩ := expandVars_spec f hf
        obtain ⟨sg,bg⟩ := expandVars_spec g hg
        refine ⟨pairwise_shift sf sg bf,fun p hp => ?_⟩
        simp only [SymPlGH.Evaluation.Odd.Record.Expr.arity, arity_castSource]
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
          have := bf x hx
          dsimp only at this
          omega
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
          have := bg x hx
          dsimp only at this
          omega
      · exact absurd h (by simp)
  | tensor f g, E, ps, h => by
      simp only [expandVars] at h
      split at h
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨sf,bf⟩ := expandVars_spec f hf
        obtain ⟨sg,bg⟩ := expandVars_spec g hg
        refine ⟨pairwise_shift sf sg bf,fun p hp => ?_⟩
        simp only [SymPlGH.Evaluation.Odd.Record.Expr.arity]
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
          have := bf x hx
          dsimp only at this
          omega
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
          have := bg x hx
          dsimp only at this
          omega
      · exact absurd h (by simp)

/-- **The selection of the variables** among the labels of the expansion: the `j`-th variable of
the compressed expression is the `j`-th listed coordinate. -/
def selectOf {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ} (h : expandVars X ws c = some (E,ps)) :
    Fin ps.length ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) where
  toFun j := ⟨ps.get j,(expandVars_spec X ws c h).2 _ (List.get_mem ps j)⟩
  inj' a b same := by
    have values : ps.get a = ps.get b := congrArg Fin.val same
    exact (List.Nodup.get_inj_iff ((expandVars_spec X ws c h).1.imp ne_of_lt)).mp values

/-- The selection read off an expansion is the expanded position. -/
theorem selectOf_apply {c : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : expandVars X ws c = some (E,ps)) (j : Fin ps.length) :
    (selectOf X ws h j).val = ps.get j := rfl

end CExpr

/-! ## The coupons of a terminal drawing -/

/-- The classes of the coupons of the fixed table (Lemmas 14.24 and 14.34): occurrences of kind `F`,
and coupons of list `1` (passages, host passages, transports, junctions). -/
structure CouponClasses where
  occurrence : ℕ → Prop
  listOne : ℕ → Prop

/-- The words at the ports of every coupon of a recipe, with its label. -/
def recipeCoupons (ws : WordProgram) : Expr → List (ℕ × Word)
  | .coupon label s t => [(label,ws.word s ++ ws.word t)]
  | .identity _ => []
  | .cup _ => []
  | .cap _ => []
  | .comp f g => recipeCoupons ws f ++ recipeCoupons ws g
  | .tensor f g => recipeCoupons ws f ++ recipeCoupons ws g

/-! ## The record on the variables of the text -/

section Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation
open scoped BigOperators

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d)

/-- **The record on the variables of the text** (Lemma 14.34): the record on tuples of
the expansion `e`, summed over every label outside the selected coordinates (the edge labels and
the labels of the coupons of list `1`, which the consistent labellings determine, Lemma 14.34). -/
def compressedRecord (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity e)) : (Fin m → Fin d) → L.K :=
  marginal sel (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord code (R.recordOf laws e))

/-- **The record on the variables of the text sums to the value of the expansion** (Lemma 14.34;
`sum_marginal` with the record identity). -/
theorem sum_compressedRecord (readers : ∀ a, R.readerCount a ≤ d)
    (e : SymPlGH.Evaluation.Odd.Record.Expr R.signature [] []) {m : ℕ}
    (sel : Fin m ↪ Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity e)) :
    ∑ y, compressedRecord R laws code e sel y =
      SymPlGH.Evaluation.Odd.Record.Expr.value R.letterDim R.signatureMat e () () := by
  unfold compressedRecord
  rw [sum_marginal,SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord_sum code readers,R.recordOf_sum laws]

end Record

end SymPlGH.Record.Direct
