module

public import SymPlGH.Paper.Section14PlusRotDenBlocks

/-!
# Chains of parts (proof of Lemma 14.36, with Lemma 14.43)

A nonempty list of parts with their keys composes to a chain (`layChain`, with the keys `layKeys`), the first part first.
Agreement of two adjacent parts in a chain gives agreement of the chains (`deq_chain_pair`, `deq_chain_cons`), chains
compose by concatenation (`deq_chain_append`), and a chain beside units is the chain of its parts beside the units
(`deq_besideU_chain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The chain of a nonempty list of parts**, the first part first. -/
def layChain : CExpr S × List PlusVarKey → List (CExpr S × List PlusVarKey) → CExpr S
  | l, [] => l.1
  | l, l' :: ls => .comp l.1 (layChain l' ls)

/-- The keys of a chain. -/
def layKeys : CExpr S × List PlusVarKey → List (CExpr S × List PlusVarKey) → List PlusVarKey
  | l, [] => l.2
  | l, l' :: ls => l.2 ++ layKeys l' ls

variable (X ws) in
/-- **Every part of a list has fitting keys.** -/
def LayOk (ls : List (CExpr S × List PlusVarKey)) : Prop := ∀ l ∈ ls, KOk X ws l.1 l.2

theorem KOk.chain : ∀ (l : CExpr S × List PlusVarKey) (ls : List (CExpr S × List PlusVarKey)),
    KOk X ws l.1 l.2 → LayOk X ws ls → KOk X ws (layChain l ls) (layKeys l ls)
  | _, [], h, _ => h
  | _, l' :: ls, h, hs => KOk.comp h (KOk.chain l' ls (hs l' (by simp)) (fun m hm => hs m (by simp [hm])))

/-- **Agreement of the first two parts of a chain.** -/
theorem deq_chain_pair {a b a' b' : CExpr S × List PlusVarKey} (ls : List (CExpr S × List PlusVarKey))
    (h : DEq Dt X ws (.comp a.1 b.1) (a.2 ++ b.2) (.comp a'.1 b'.1) (a'.2 ++ b'.2)) (ha : KOk X ws a.1 a.2)
    (hb : KOk X ws b.1 b.2) (ha' : KOk X ws a'.1 a'.2) (hb' : KOk X ws b'.1 b'.2) :
    DEq Dt X ws (layChain a (b :: ls)) (layKeys a (b :: ls)) (layChain a' (b' :: ls)) (layKeys a' (b' :: ls)) := by
  cases ls with
  | nil => exact h
  | cons l ls =>
    show DEq Dt X ws (.comp a.1 (.comp b.1 (layChain l ls))) (a.2 ++ (b.2 ++ layKeys l ls))
      (.comp a'.1 (.comp b'.1 (layChain l ls))) (a'.2 ++ (b'.2 ++ layKeys l ls))
    have e1 := (deq_comp_assoc (Dt := Dt) a.1 b.1 (layChain l ls) a.2 b.2 (layKeys l ls) ha hb).symm
    have e2 := (deq_comp_assoc (Dt := Dt) a'.1 b'.1 (layChain l ls) a'.2 b'.2 (layKeys l ls) ha' hb')
    exact (e1.trans (deq_comp h (DEq.refl _ _) (ha.comp hb) (ha'.comp hb'))).trans e2

/-- **Agreement of the rest of a chain.** -/
theorem deq_chain_cons (a : CExpr S × List PlusVarKey) {l l' : CExpr S × List PlusVarKey}
    {ls ls' : List (CExpr S × List PlusVarKey)} (ha : KOk X ws a.1 a.2)
    (h : DEq Dt X ws (layChain l ls) (layKeys l ls) (layChain l' ls') (layKeys l' ls')) :
    DEq Dt X ws (layChain a (l :: ls)) (layKeys a (l :: ls)) (layChain a (l' :: ls')) (layKeys a (l' :: ls')) :=
  deq_comp (DEq.refl a.1 a.2) h ha ha

/-- **Agreement of the first part of a chain.** -/
theorem deq_chain_head {a a' : CExpr S × List PlusVarKey} (ls : List (CExpr S × List PlusVarKey))
    (h : DEq Dt X ws a.1 a.2 a'.1 a'.2) (ha : KOk X ws a.1 a.2) (ha' : KOk X ws a'.1 a'.2) :
    DEq Dt X ws (layChain a ls) (layKeys a ls) (layChain a' ls) (layKeys a' ls) := by
  cases ls with
  | nil => exact h
  | cons l ls => exact deq_comp h (DEq.refl _ _) ha ha'

/-- **Chains compose by concatenation.** -/
theorem deq_chain_append : ∀ (l : CExpr S × List PlusVarKey) (ls : List (CExpr S × List PlusVarKey))
    (m : CExpr S × List PlusVarKey) (ms : List (CExpr S × List PlusVarKey)), KOk X ws l.1 l.2 → LayOk X ws ls →
    DEq Dt X ws (.comp (layChain l ls) (layChain m ms)) (layKeys l ls ++ layKeys m ms) (layChain l (ls ++ m :: ms))
      (layKeys l (ls ++ m :: ms))
  | l, [], m, ms, _, _ => DEq.refl _ _
  | l, l' :: ls, m, ms, hl, hs => by
    have hl' : KOk X ws l'.1 l'.2 := hs l' (by simp)
    have hs' : LayOk X ws ls := fun x hx => hs x (by simp [hx])
    have e1 := deq_comp_assoc (Dt := Dt) l.1 (layChain l' ls) (layChain m ms) l.2 (layKeys l' ls) (layKeys m ms) hl
      (KOk.chain l' ls hl' hs')
    have e2 := deq_chain_append l' ls m ms hl' hs'
    exact e1.trans (deq_comp (DEq.refl l.1 l.2) e2 hl hl)

/-- **A chain beside units** is the chain of its parts beside the units. -/
theorem deq_besideU_chain {Ia Ib : CExpr S} {a b : List (Fin n)} (ha : UnitOn Dt X ws Ia a)
    (hb : UnitOn Dt X ws Ib b) : ∀ (l : CExpr S × List PlusVarKey) (ls : List (CExpr S × List PlusVarKey)),
    KOk X ws l.1 l.2 → LayOk X ws ls →
    DEq Dt X ws (besideU Ia (layChain l ls) Ib) (layKeys l ls)
      (layChain (besideU Ia l.1 Ib, l.2) (ls.map fun m => (besideU Ia m.1 Ib, m.2)))
      (layKeys (besideU Ia l.1 Ib, l.2) (ls.map fun m => (besideU Ia m.1 Ib, m.2)))
  | l, [], _, _ => DEq.refl _ _
  | l, l' :: ls, hl, hs => by
    have hl' : KOk X ws l'.1 l'.2 := hs l' (by simp)
    have hs' : LayOk X ws ls := fun x hx => hs x (by simp [hx])
    have e1 := deq_wb_comp ha hb hl (KOk.chain l' ls hl' hs')
    have e2 := deq_besideU_chain ha hb l' ls hl' hs'
    exact e1.trans (deq_comp (DEq.refl _ _) e2 (hl.wb ha hb) (hl.wb ha hb))

/-- **Agreement of two adjacent parts anywhere in a chain.** -/
theorem deq_chain_at : ∀ (h : CExpr S × List PlusVarKey) (pre : List (CExpr S × List PlusVarKey))
    {a b a' b' : CExpr S × List PlusVarKey} (post : List (CExpr S × List PlusVarKey)),
    KOk X ws h.1 h.2 → LayOk X ws pre →
    DEq Dt X ws (.comp a.1 b.1) (a.2 ++ b.2) (.comp a'.1 b'.1) (a'.2 ++ b'.2) → KOk X ws a.1 a.2 →
    KOk X ws b.1 b.2 → KOk X ws a'.1 a'.2 → KOk X ws b'.1 b'.2 →
    DEq Dt X ws (layChain h (pre ++ a :: b :: post)) (layKeys h (pre ++ a :: b :: post))
      (layChain h (pre ++ a' :: b' :: post)) (layKeys h (pre ++ a' :: b' :: post))
  | h, [], a, b, a', b', post, hh, _, e, ha, hb, ha', hb' =>
      deq_chain_cons h hh (deq_chain_pair post e ha hb ha' hb')
  | h, p :: pre, a, b, a', b', post, hh, hp, e, ha, hb, ha', hb' =>
      deq_chain_cons h hh (deq_chain_at p pre post (hp p (by simp)) (fun x hx => hp x (by simp [hx])) e ha hb ha' hb')

/-- **Agreement of one part anywhere in a chain.** -/
theorem deq_chain_at1 : ∀ (h : CExpr S × List PlusVarKey) (pre : List (CExpr S × List PlusVarKey))
    {a a' : CExpr S × List PlusVarKey} (post : List (CExpr S × List PlusVarKey)),
    KOk X ws h.1 h.2 → LayOk X ws pre → DEq Dt X ws a.1 a.2 a'.1 a'.2 → KOk X ws a.1 a.2 → KOk X ws a'.1 a'.2 →
    DEq Dt X ws (layChain h (pre ++ a :: post)) (layKeys h (pre ++ a :: post))
      (layChain h (pre ++ a' :: post)) (layKeys h (pre ++ a' :: post))
  | h, [], a, a', post, hh, _, e, ha, ha' => deq_chain_cons h hh (deq_chain_head post e ha ha')
  | h, p :: pre, a, a', post, hh, hp, e, ha, ha' =>
      deq_chain_cons h hh (deq_chain_at1 p pre post (hp p (by simp)) (fun x hx => hp x (by simp [hx])) e ha ha')

end SymPlGH.Paper.Section14Record
