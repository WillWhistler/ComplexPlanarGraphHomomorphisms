module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWord
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeaf
public import SymPlGH.Evaluation.Odd.Record.Even.EvenRestTables

/-!
# The blocks of bounded size as fixed tables

Lemma 14.37. An occurrence, a
reader, the empty identity, an occurrence read at its output and a table entry of kind F are read at data of bounded
size: the variables read, the twist, the input word (of the length of the input of the block) and the slots of the
oracle value. So their columns and outputs are fixed tables (`occTabProgram`, `rdTabProgram`, `ieTabProgram`, `orcTabProgram`, `kfTabProgram`),
exact on every key of bounded size; a table entry off the listed entries of kind F has no expansion, which is the
default of its table (`kfTabProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion Word readsOn)
open SymPlGH.Record.Direct.CompileProg (NB BB RB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Lists of bounded length -/

section Lists

variable {α : Type}

/-- **All lists of length at most `n`** with entries in `xs`. -/
def listsUpTo (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun a => (listsUpTo xs n).map (a :: ·)

/-- A list of length at most `n` with entries in `xs` is among the lists up to length `n` over `xs`. -/
theorem mem_listsUpTo (xs : List α) : ∀ (n : ℕ) (l : List α), l.length ≤ n → (∀ a ∈ l, a ∈ xs) →
    l ∈ listsUpTo xs n
  | 0, [], _, _ => by simp [listsUpTo]
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], _, _ => by simp [listsUpTo]
  | n + 1, a :: l, h, hx => by
      simp only [listsUpTo, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      exact ⟨a, hx a (by simp), l, mem_listsUpTo xs n l (by simp at h; omega)
        (fun b hb => hx b (by simp [hb])), rfl⟩

/-- Every entry of a selected word is in the list of slots. -/
theorem mem_slotsList_all (s : SelWord R) : ∀ a ∈ s, a ∈ MemoKey.slotsList (R := R) := fun a _ => mem_slotsList a

/-- Every entry of a list in `Fin d` is in `List.finRange d`. -/
theorem mem_finRange_all {d : ℕ} (l : List (Fin d)) : ∀ a ∈ l, a ∈ List.finRange d := fun a _ => List.mem_finRange a

/-- A fixed table off its keys is its default. -/
theorem table_run_of_not_mem {Key Value : Type} [BEq Key] [LawfulBEq Key] (keyBits : BitEncoding Key)
    (valueBits : BitEncoding Value) (keys : List Key) (value : Key → Value) (default : Value) (key : Key)
    (h : key ∉ keys) : (fixedFiniteValueTableProgram keyBits valueBits keys value default).run key = default := by
  rw [fixedFiniteValueTableProgram_run, List.idxOf_eq_length h]
  simp

end Lists

/-! ## The tables -/

section Tables

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (T : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature)

/-- The variables read at a block of one variable: none, or one of the `d` values. -/
def optVars (d : ℕ) : List (Option (Fin d)) := none :: (List.finRange d).map some

/-- Every optional variable is in the list of optional variables. -/
theorem mem_optVars (t : Option (Fin d)) : t ∈ optVars d := by
  cases t <;> simp [optVars]

/-- The encoding of the keys of the blocks of one variable. -/
abbrev oneKeyBits (d : ℕ) : BitEncoding (ℕ × Option (Fin d) × R.Perms × SelWord R) :=
  prodBitEncoding NB (prodBitEncoding (optionBitEncoding (finBitEncoding d)) (prodBitEncoding permsBits swBits))

/-- The keys of the blocks of one variable: a number below `n`, the variable read, the twist and an input of length
at most `m`. -/
def oneKeys (n m : ℕ) : List (ℕ × Option (Fin d) × R.Perms × SelWord R) :=
  (List.range n).flatMap fun k => (optVars d).flatMap fun t => MemoKey.permsList.flatMap fun h =>
    (listsUpTo MemoKey.slotsList m).map fun s => (k, t, h, s)

/-- A coupon below `n`, an optional variable, a label and a selected word of length at most `m` form a key of the
one-block table. -/
theorem mem_oneKeys {n m k : ℕ} (hk : k < n) (t : Option (Fin d)) (h : R.Perms) {s : SelWord R} (hs : s.length ≤ m) :
    (k, t, h, s) ∈ oneKeys (d := d) n m := by
  simp only [oneKeys, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, t, mem_optVars t, h, mem_permsList h, s,
    mem_listsUpTo _ m s hs (mem_slotsList_all s), rfl⟩

/-- **The column and output of an occurrence** at the variable read, the twist and the input. -/
def occVal (x : ℕ × Option (Fin d) × R.Perms × SelWord R) : (Fin M.blocks → T.Entry) × SelWord R :=
  if hk : x.1 < R.signature.coupons then
    (fun c => match x.2.1.bind (Expr.decodePerm code) with
      | some g => leaf (Expr.coupon (S := R.signature) ⟨x.1, hk⟩) g x.2.2.1 x.2.2.2 c
      | none => none,
     couponOut ⟨x.1, hk⟩ ((x.2.1.bind (Expr.decodePerm code)).getD 1) (SelWord.move x.2.2.1 x.2.2.2))
  else (noneCol T, [])

/-- **The column and output of a reader** at the variable read, the twist and the input. -/
def rdVal (x : ℕ × Option (Fin d) × R.Perms × SelWord R) : (Fin M.blocks → T.Entry) × SelWord R :=
  if ha : x.1 < R.letters then
    (fun c => match x.2.1 with
      | some t =>
          if ht : t.val < R.readerCount ⟨x.1, ha⟩ then
            leaf (Expr.read (S := R.signature) ⟨x.1, ha⟩) ((1 : R.Perms), ⟨t.val, ht⟩) x.2.2.1 x.2.2.2 c
          else none
      | none => none,
     match x.2.1 with
      | some t => if ht : t.val < R.readerCount ⟨x.1, ha⟩ then [⟨⟨x.1, ha⟩, ⟨t.val, ht⟩⟩] else []
      | none => [])
  else (noneCol T, [])

variable (mI : ℕ)

/-- The table of the occurrences, for inputs of length at most `mI`. -/
def occTabProgram : Program (ℕ × Option (Fin d) × R.Perms × SelWord R) ((Fin M.blocks → T.Entry) × SelWord R)
    (oneKeyBits d) (prodBitEncoding (colBits T LB) swBits) :=
  fixedFiniteValueTableProgram _ _ (oneKeys R.signature.coupons mI) (occVal code T couponOut leaf) (noneCol T, [])

/-- The table of the readers, for inputs of length at most one. -/
def rdTabProgram : Program (ℕ × Option (Fin d) × R.Perms × SelWord R) ((Fin M.blocks → T.Entry) × SelWord R)
    (oneKeyBits d) (prodBitEncoding (colBits T LB) swBits) :=
  fixedFiniteValueTableProgram _ _ (oneKeys R.letters 1) (rdVal T leaf) (noneCol T, [])

/-- The occurrence table returns the occurrence value at a key with an input word of length at most `mI`. -/
theorem occTabProgram_run (k : ℕ) (t : Option (Fin d)) (h : R.Perms) (s : SelWord R) (hs : s.length ≤ mI) :
    (occTabProgram code T LB couponOut leaf mI).run (k, t, h, s) = occVal code T couponOut leaf (k, t, h, s) := by
  by_cases hk : k < R.signature.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_oneKeys hk t h hs)
  · rw [occTabProgram, table_run_of_not_mem]
    · simp [occVal, hk]
    · intro hm
      simp only [oneKeys, List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨k', hk', _, _, _, _, _, _, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      omega

/-- The reader table returns the reader value at a key with an input word of length at most one. -/
theorem rdTabProgram_run (a : ℕ) (t : Option (Fin d)) (h : R.Perms) (s : SelWord R) (hs : s.length ≤ 1) :
    (rdTabProgram T LB leaf).run (a, t, h, s) = rdVal T leaf (a, t, h, s) := by
  by_cases ha : a < R.letters
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (mem_oneKeys ha t h hs)
  · rw [rdTabProgram, table_run_of_not_mem]
    · simp [rdVal, ha]
    · intro hm
      simp only [oneKeys, List.mem_flatMap, List.mem_map, List.mem_range] at hm
      obtain ⟨a', ha', _, _, _, _, _, _, he⟩ := hm
      simp only [Prod.mk.injEq] at he
      omega

/-- **The identity leaf of the empty word** at a twist. -/
def ieVal (h : R.Perms) : Fin M.blocks → T.Entry :=
  fun c => leaf (Expr.id ([] : List (Fin R.letters))) (1 : R.Perms) h [] c

/-- The table of the identity leaves of the empty word. -/
def ieTabProgram : Program R.Perms (Fin M.blocks → T.Entry) permsBits (colBits T LB) :=
  ofFiniteDomain permsBits (colBits T LB) (ieVal T leaf)

/-- The identity table returns the identity value at the twist. -/
@[simp] theorem ieTabProgram_run (h : R.Perms) : (ieTabProgram T LB leaf).run h = ieVal T leaf h := by
  simp [ieTabProgram]

/-! ### Occurrences read at their output -/

/-- The encoding of the keys of the occurrences read at their output. -/
abbrev orcKeyBits (d : ℕ) : BitEncoding (ℕ × List (Fin R.letters) × List (Fin d) × R.Perms × SelWord R) :=
  prodBitEncoding NB (prodBitEncoding (listBitEncoding (finBitEncoding R.letters))
    (prodBitEncoding (listBitEncoding (finBitEncoding d)) (prodBitEncoding permsBits swBits)))

/-- The keys of the occurrences read at their output: a coupon, a reader layer of at most `mO` letters, at most
`mO + 1` variables, the twist and an input of length at most `mI`. -/
def orcKeys (mO : ℕ) : List (ℕ × List (Fin R.letters) × List (Fin d) × R.Perms × SelWord R) :=
  (List.range R.signature.coupons).flatMap fun k => (listsUpTo (List.finRange R.letters) mO).flatMap fun ls =>
    (listsUpTo (List.finRange d) (mO + 1)).flatMap fun ys => MemoKey.permsList.flatMap fun h =>
      (listsUpTo MemoKey.slotsList mI).map fun s => (k, ls, ys, h, s)

/-- **The column of an occurrence read at its output** at its reader layer, its variables, the twist and the
input. -/
def orcVal (x : ℕ × List (Fin R.letters) × List (Fin d) × R.Perms × SelWord R) : Fin M.blocks → T.Entry :=
  if hk : x.1 < R.signature.coupons then
    fun c => leafC code hr ([] : SymPlGH.Record.Direct.WordProgram) (SelAlg.explicit R) T leaf X
      (.comp (.occ ⟨x.1, hk⟩) (.select x.2.1)) x.2.2.1 x.2.2.2.1 x.2.2.2.2 c
  else noneCol T

/-- The table of the occurrences read at their output. -/
def orcTabProgram (mO : ℕ) : Program (ℕ × List (Fin R.letters) × List (Fin d) × R.Perms × SelWord R)
    (Fin M.blocks → T.Entry) (orcKeyBits d) (colBits T LB) :=
  fixedFiniteValueTableProgram _ _ (orcKeys mI mO) (orcVal code hr T leaf X) (noneCol T)

/-- The combined occurrence and reader layer table returns its value at a key with a short layer, tuple and input
word. -/
theorem orcTabProgram_run (mO : ℕ) {k : ℕ} (hk : k < R.signature.coupons) {ls : List (Fin R.letters)} (hls : ls.length ≤ mO)
    {ys : List (Fin d)} (hys : ys.length ≤ mO + 1) (h : R.Perms) {s : SelWord R} (hs : s.length ≤ mI) :
    (orcTabProgram code hr T LB leaf X mI mO).run (k, ls, ys, h, s) = orcVal code hr T leaf X (k, ls, ys, h, s) := by
  refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
  simp only [orcKeys, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, hk, ls, mem_listsUpTo _ mO ls hls (mem_finRange_all ls), ys,
    mem_listsUpTo _ (mO + 1) ys hys (mem_finRange_all ys), h, mem_permsList h, s,
    mem_listsUpTo _ mI s hs (mem_slotsList_all s), rfl⟩

/-- **An occurrence read by a reader layer of another length has no entry.** -/
theorem leafC_occSel_none (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R) (k : Fin R.signature.coupons)
    (ls : List (Fin R.letters)) (hls : ls ≠ R.signature.output k) (y : List (Fin d)) (h : R.Perms) (σ : A.Sel)
    (col : Fin M.blocks) :
    leafC code hr ws A T leaf X (.comp (.occ k) (.select ls)) y h σ col = none := by
  unfold leafC
  simp [CExpr.expandVars, hls]

/-! ### Table entries of kind F -/

/-- The encoding of the keys of the table entries. -/
abbrev kfKeyBits (d : ℕ) : BitEncoding (ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R) :=
  prodBitEncoding NB (prodBitEncoding RB (prodBitEncoding RB (prodBitEncoding (listBitEncoding (finBitEncoding d))
    (prodBitEncoding permsBits swBits))))

/-- The encoding of the values of the table entries: the column, the output (when read) and the number of turn
slots. -/
abbrev kfValBits : BitEncoding ((Fin M.blocks → T.Entry) × Option (SelWord R) × ℕ) :=
  prodBitEncoding (colBits T LB) (prodBitEncoding (optionBitEncoding swBits) NB)

/-- **The column, output and turn slots of a table entry** at its label and port words, the slots of its oracle
value, the twist and the input. -/
def kfV (x : ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R) :
    (Fin M.blocks → T.Entry) × Option (SelWord R) × ℕ :=
  (fun c => kfVal laws X T couponOut carries leaf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 c,
   kfOut laws X couponOut x.1 x.2.1 x.2.2.1 x.2.2.2.1 (SelWord.move x.2.2.2.2.1 x.2.2.2.2.2),
   kfTurns X x.1 x.2.1 x.2.2.1)

variable (KFE : List (ℕ × Word × Word)) (KT K : ℕ)

/-- The keys of the table entries: a listed entry, slots of at most `KT` turns, the twist and an input of at most `K`
letters. -/
def kfKeys : List (ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R) :=
  KFE.flatMap fun e => (listsUpTo (List.finRange d) KT).flatMap fun τ => MemoKey.permsList.flatMap fun h =>
    (listsUpTo MemoKey.slotsList K).map fun s => (e.1, e.2.1, e.2.2, τ, h, s)

/-- The table of the table entries of kind F. -/
def kfTabProgram : Program (ℕ × Word × Word × List (Fin d) × R.Perms × SelWord R)
    ((Fin M.blocks → T.Entry) × Option (SelWord R) × ℕ) (kfKeyBits d) (kfValBits T LB) :=
  fixedFiniteValueTableProgram _ _ (kfKeys KFE KT K) (kfV (laws := laws) T couponOut carries leaf X) (noneCol T, none, 0)

/-- **The table of the table entries is exact**: on a listed entry at keys of bounded size, and off the listed
entries, where there is no expansion. -/
theorem kfTabProgram_run (l : ℕ) (u v : Word) (hKFE : ∀ e, X.table l u v = some e → (l, u, v) ∈ KFE)
    (τ : List (Fin d)) (hτ : τ.length ≤ KT) (h : R.Perms) (s : SelWord R) (hs : s.length ≤ K) :
    (kfTabProgram (laws := laws) T LB couponOut carries leaf X KFE KT K).run (l, u, v, τ, h, s) =
      kfV (laws := laws) T couponOut carries leaf X (l, u, v, τ, h, s) := by
  by_cases he : (l, u, v) ∈ KFE
  · refine fixedFiniteValueTableProgram_mem _ _ _ _ _ _ ?_
    simp only [kfKeys, List.mem_flatMap, List.mem_map]
    exact ⟨(l, u, v), he, τ, mem_listsUpTo _ KT τ hτ (mem_finRange_all τ), h, mem_permsList h, s,
      mem_listsUpTo _ K s hs (mem_slotsList_all s), rfl⟩
  · have hX : X.table l u v = none := by
      rcases hx : X.table l u v with _ | e
      · rfl
      · exact absurd (hKFE e hx) he
    rw [kfTabProgram, table_run_of_not_mem]
    · simp only [kfV, kfVal, kfOut, kfTurns, hX]
      rfl
    · intro hm
      simp only [kfKeys, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨e, he', _, _, _, _, _, _, hx⟩ := hm
      simp only [Prod.mk.injEq] at hx
      obtain ⟨h1, h2, h3, -⟩ := hx
      exact he (by rw [← h1, ← h2, ← h3]; exact he')

end Tables

end SymPlGH.Evaluation.Odd.Record.EvenProg
