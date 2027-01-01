module

public import SymPlGH.Even.Direct.ReadLayers
public import SymPlGH.Even.Direct.Compile.CompileForced
public import SymPlGH.Even.Direct.Even.EvenRouteAdjoints
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# COPY of a strand on the letters of the strand

Theorem 14.1 (COPY of a physical strand, entry `1` exactly when all its legs
carry one colour), Lemma 14.7 (a COPY is of one physical strand), Lemma 14.34.

The unit state and the duplication of COPY are coupons only at the letters of the physical strands (a COPY coupon at
an old letter, the all-ones vector in its coordinates, is not actual). So COPY on a word is built from leaves given
only at the letters satisfying a predicate `P` (`copyFoldOn`): the unit state of the first leg, duplicated once for
every further leg. Its value is the COPY entry (`mapRep_copyFoldOn`); it keeps the selected parts when the leaves
do (`selNodes_copyFoldOn`); it is forced up to its reader layers when the leaves are (`forcedR_copyFoldOn`). Over the
even datum the leaves are coupons of the datum read at their output (`EvenDatumCore.copyDatumOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Generic

variable {n : ℕ} {S : CouponSignature n} (P : Fin n → Prop)
  (oneE : ∀ a : Fin n, P a → OExpr S [] [a]) (dupE : ∀ a b : Fin n, P a → P b → OExpr S [a] [a, b])

/-- COPY on the word `a :: W` of letters satisfying `P`: the unit state of `a`, its first leg duplicated once for
every letter of `W`. -/
def copyFoldAuxOn (a : Fin n) (ha : P a) : (W : List (Fin n)) → (∀ b ∈ W, P b) → OExpr S [] (a :: W)
  | [], _ => oneE a ha
  | b :: W, hW => SymPlGH.Evaluation.Odd.Record.Expr.comp
      (copyFoldAuxOn a ha W fun c hc => hW c (List.mem_cons_of_mem b hc))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [a]) (v := [a, b]) (u' := W) (v' := W)
        (dupE a b ha (hW b List.mem_cons_self)) (SymPlGH.Evaluation.Odd.Record.Expr.id W))

/-- **COPY on a word of letters satisfying `P`** (Theorem 14.1): the identity of the empty word, or `copyFoldAuxOn`. -/
def copyFoldOn : (W : List (Fin n)) → (∀ a ∈ W, P a) → OExpr S [] W
  | [], _ => SymPlGH.Evaluation.Odd.Record.Expr.id []
  | a :: W, hW => copyFoldAuxOn P oneE dupE a (hW a List.mem_cons_self) W
      fun b hb => hW b (List.mem_cons_of_mem a hb)

/-- **COPY on letters satisfying `P` keeps the selected parts when its leaves do** (Lemma 14.34). -/
theorem selNodes_copyFoldOn (carries : Fin S.coupons → Bool)
    (hone : ∀ a ha, Expr.SelNodes carries (oneE a ha)) (hdup : ∀ a b ha hb, Expr.SelNodes carries (dupE a b ha hb)) :
    ∀ (W : List (Fin n)) (hW : ∀ a ∈ W, P a), Expr.SelNodes carries (copyFoldOn P oneE dupE W hW)
  | [], _ => trivial
  | a :: W, hW => by
      have ha : P a := hW a List.mem_cons_self
      have aux : ∀ (W : List (Fin n)) (hW : ∀ b ∈ W, P b),
          Expr.SelNodes carries (copyFoldAuxOn P oneE dupE a ha W hW) := by
        intro W
        induction W with
        | nil => exact fun _ => hone a ha
        | cons b W ih => exact fun hW => Or.inr ⟨ih _, hdup a b ha _, trivial⟩
      exact aux W _

variable {K : Type} [CommRing K] {dim : Fin n → ℕ}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- Summing over the indices of a word headed by `a` sums over the first index first. -/
theorem copyOn_lsum_head (a : Fin n) (w : List (Fin n)) (H : List ℕ → K) :
    lsum dim (a :: w) H = ∑ i : Fin (dim a), lsum dim w (fun m => H (i.val :: m)) := by
  unfold lsum
  exact Fintype.sum_prod_type _

/-- **The COPY fold on letters satisfying `P` represents COPY** (Theorem 14.1): if the unit states have every entry `1`
and the duplications the entries `e_x ↦ e_x ⊗ e_x`, the fold on `a :: W` has the entry `1` exactly when all its
legs carry one colour. -/
theorem mapRep_copyFoldAuxOn (hone : ∀ a ha, MapRep dim mat (oneE a ha) fun _ _ => 1)
    (hdup : ∀ a b ha hb, MapRep dim mat (dupE a b ha hb) fun o i => if o = i ++ i then 1 else 0)
    (a : Fin n) (ha : P a) :
    ∀ (W : List (Fin n)) (hW : ∀ b ∈ W, P b), MapRep dim mat (copyFoldAuxOn P oneE dupE a ha W hW)
      fun o _ => if AllEqual o then 1 else 0
  | [], _ => by
      refine (hone a ha).congr fun yo yi => ?_
      rcases yo with ⟨x, ⟨⟩⟩
      simp [idxList, allEqual_single]
  | b :: W, hW => by
      have h₂ := mapRep_tensor (hdup a b ha (hW b List.mem_cons_self))
        (mapRep_id (S := S) (dim := dim) (mat := mat) W)
      have step := mapRep_comp (mapRep_copyFoldAuxOn hone hdup a ha W
        (fun c hc => hW c (List.mem_cons_of_mem b hc))) h₂
      refine step.congr fun yo yi => ?_
      rcases yo with ⟨x, y, yo⟩
      have e₁ : idxList dim ([a, b] ++ W) (x, y, yo) = x.val :: y.val :: idxList dim W yo := rfl
      simp only [e₁, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, List.take_succ_cons,
        List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [copyOn_lsum_head]
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
        List.nil_append, List.cons.injEq, and_true, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single x]
      · simp only [true_and]
        by_cases hxy : x.val = y.val
        · simp only [hxy, ↓reduceIte]
          rw [show (fun m => if idxList dim W yo = m then if AllEqual (y.val :: m) then (1 : K) else 0 else 0) =
              fun m => (if m = idxList dim W yo then 1 else 0) * (if AllEqual (y.val :: m) then (1 : K) else 0) from
            funext fun m => by by_cases h : m = idxList dim W yo <;> simp [h, eq_comm]]
          rw [lsum_delta (dim := dim) W yo]
          have : AllEqual (y.val :: y.val :: idxList dim W yo) ↔ AllEqual (y.val :: idxList dim W yo) := by
            rw [allEqual_pair_head]; simp
          by_cases hall : AllEqual (y.val :: idxList dim W yo)
          · simp [hall, this.mpr hall]
          · simp [hall, mt this.mp hall]
        · have hne : ¬ y.val = x.val := fun h => hxy h.symm
          simp only [hne, ↓reduceIte]
          unfold lsum
          have : ¬ AllEqual (x.val :: y.val :: idxList dim W yo) := fun h =>
            hxy ((allEqual_pair_head _ _ _).mp h).1
          simp [this]
      · intro z _ hz
        have : ¬ x.val = z.val := fun h => hz (Fin.ext h).symm
        simp only [this, false_and, ↓reduceIte]
        unfold lsum
        simp
      · intro h
        exact absurd (Finset.mem_univ _) h

/-- **The COPY fold on any word of letters satisfying `P` represents COPY** (Theorem 14.1). -/
theorem mapRep_copyFoldOn (hone : ∀ a ha, MapRep dim mat (oneE a ha) fun _ _ => 1)
    (hdup : ∀ a b ha hb, MapRep dim mat (dupE a b ha hb) fun o i => if o = i ++ i then 1 else 0) :
    ∀ (W : List (Fin n)) (hW : ∀ a ∈ W, P a), MapRep dim mat (copyFoldOn P oneE dupE W hW)
      fun o _ => if AllEqual o then 1 else 0
  | [], _ => by
      refine (mapRep_id (S := S) (dim := dim) (mat := mat) []).congr fun yo yi => ?_
      rcases yo with ⟨⟩
      rcases yi with ⟨⟩
      simp [idxList, AllEqual]
  | a :: W, hW => mapRep_copyFoldAuxOn P oneE dupE hone hdup a _ W _

/-- A coupon read at its output, cast to its words. -/
def couponRead (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u) (hout : S.output c = v) :
    OExpr S u v :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout (castSource hin
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) c))) (readsOn v)

/-- A coupon read represents the map of its coupon. -/
theorem mapRep_couponRead (c : Fin S.coupons) {u v : List (Fin n)} (hin : S.input c = u) (hout : S.output c = v)
    {G : List ℕ → List ℕ → K} (h : MapRep dim mat (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) c) G) :
    MapRep dim mat (couponRead c hin hout) G :=
  mapRep_comp_reads ((mapRep_castTarget hout _ G).mpr ((mapRep_castSource hin _ G).mpr h))

end Generic

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (P : Fin R.letters → Prop)
  (oneE : ∀ a : Fin R.letters, P a → OExpr R.signature [] [a])
  (dupE : ∀ a b : Fin R.letters, P a → P b → OExpr R.signature [a] [a, b])

end Forced

end SymPlGH.Record.Direct
