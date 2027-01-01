module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLinePrograms
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Data.Fintype.Card

/-!
# Collecting the lines into neutral blocks

Lemma 17.9: the field occurrences of a compiled expression are cut into consecutive
blocks of trivial total charge, each of length at most the order of the charge group, by
following the prefix products: the first repeated prefix product closes the segment between its
two occurrences, whose product is trivial. When the total charge is trivial nothing remains. The
charge map `charge : LineLetter N → G` into a finite abelian group is a parameter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Geometry Strand

variable {N : ℕ} {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (charge : LineLetter N → G)

/-- The total charge of a line word. -/
def chargeOf (w : List (LineLetter N)) : G := (w.map charge).prod

/-- The state of the collector: the charge of the open segment, the open segment, the
charges of its prefixes, the closed blocks. -/
abbrev CollectState (N : ℕ) (G : Type) := G × List (LineLetter N) × List G × List (List (LineLetter N))

/-- One letter: extend the open segment, or close the segment after the earlier prefix with
the same charge. -/
def collectStep (st : CollectState N G) (x : LineLetter N) : CollectState N G :=
  let q := st.1 * charge x
  let i := st.2.2.1.idxOf q
  if i < st.2.2.1.length then
    (q, st.2.1.take i, st.2.2.1.take (i + 1), st.2.2.2 ++ [st.2.1.drop i ++ [x]])
  else (q, st.2.1 ++ [x], st.2.2.1 ++ [q], st.2.2.2)

/-- The initial state. -/
def collectInit : CollectState N G := (1, [], [1], [])

/-- **The collected blocks** of a list of line occurrences: none when the total charge is not
trivial. -/
def collectWords (occ : List (LineLetter N)) : Option (List (List (LineLetter N))) :=
  let st := occ.foldl (collectStep charge) collectInit
  if st.1 = 1 then some st.2.2.2 else none

/-- The invariant of the collector. -/
structure CollectInv (st : CollectState N G) : Prop where
  cur : st.1 = chargeOf charge st.2.1
  pre : st.2.2.1 = (List.range (st.2.1.length + 1)).map fun i => chargeOf charge (st.2.1.take i)
  nodup : st.2.2.1.Nodup
  blocks : ∀ b ∈ st.2.2.2, chargeOf charge b = 1 ∧ b.length ≤ Fintype.card G

/-- The initial collect state satisfies the invariant. -/
theorem collectInv_init : CollectInv charge (collectInit : CollectState N G) :=
  ⟨by simp [collectInit, chargeOf], by simp [collectInit, chargeOf], by simp [collectInit],
    by simp [collectInit]⟩

/-- The collect step preserves the invariant. -/
theorem collectStep_inv (st : CollectState N G) (h : CollectInv charge st) (x : LineLetter N) :
    CollectInv charge (collectStep charge st x) ∧
      ((collectStep charge st x).2.2.2.flatten ++ (collectStep charge st x).2.1).Perm
        (st.2.2.2.flatten ++ st.2.1 ++ [x]) := by
  obtain ⟨cur, p, pre, done⟩ := st
  obtain ⟨hcur, hpre, hnd, hbl⟩ := h
  simp only at hcur hpre hnd hbl
  have hlen : pre.length = p.length + 1 := by rw [hpre]; simp
  by_cases hi : pre.idxOf (cur * charge x) < pre.length
  · have hs : collectStep charge (cur, p, pre, done) x = (cur * charge x, p.take (pre.idxOf (cur * charge x)),
        pre.take (pre.idxOf (cur * charge x) + 1), done ++ [p.drop (pre.idxOf (cur * charge x)) ++ [x]]) :=
      ite_eq_left hi
    have hq : pre[pre.idxOf (cur * charge x)] = cur * charge x := List.getElem_idxOf hi
    rw [hs]
    generalize pre.idxOf (cur * charge x) = i at hi hq ⊢
    have hip : i ≤ p.length := by omega
    have hpi : pre[i] = chargeOf charge (p.take i) := by simp [hpre]
    have hsplit : chargeOf charge p = chargeOf charge (p.take i) * chargeOf charge (p.drop i) := by
      unfold chargeOf; rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    have hblock : chargeOf charge (p.drop i ++ [x]) = 1 := by
      have e : chargeOf charge (p.take i) * (chargeOf charge (p.drop i) * charge x) =
          chargeOf charge (p.take i) * 1 := by
        rw [mul_one, ← mul_assoc, ← hsplit, ← hcur, ← hpi, hq]
      have := mul_left_cancel e
      simpa [chargeOf, List.map_append, List.prod_append] using this
    have hcard : pre.length ≤ Fintype.card G := hnd.length_le_card
    refine ⟨⟨?_, ?_, hnd.sublist (List.take_sublist _ _), ?_⟩, ?_⟩
    · simp only; rw [← hpi, hq]
    · simp only [List.length_take, Nat.min_eq_left hip]
      rw [hpre, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
      apply List.map_congr_left
      intro j hj
      rw [List.take_take, Nat.min_eq_left (by simpa [Nat.lt_succ_iff] using hj)]
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hbl b hb
      · simp only [List.mem_singleton] at hb
        subst hb
        refine ⟨hblock, ?_⟩
        simp only [List.length_append, List.length_drop, List.length_singleton]
        omega
    · rw [List.perm_iff_count]
      intro a
      have hc : List.count a p = List.count a (p.take i) + List.count a (p.drop i) := by
        rw [← List.count_append, List.take_append_drop]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append]
      omega
  · have hq : cur * charge x ∉ pre := fun hm => hi (List.idxOf_lt_length_of_mem hm)
    have hs : collectStep charge (cur, p, pre, done) x =
        (cur * charge x, p ++ [x], pre ++ [cur * charge x], done) := ite_eq_right hi
    rw [hs]
    refine ⟨⟨?_, ?_, ?_, hbl⟩, ?_⟩
    · simp [hcur, chargeOf, List.map_append, List.prod_append]
    · simp only [List.length_append, List.length_singleton]
      rw [List.range_succ, List.map_append, hpre, List.map_singleton,
        List.take_of_length_le (by simp)]
      congr 1
      · apply List.map_congr_left
        intro j hj
        rw [List.take_append_of_le_length (by simpa [Nat.lt_succ_iff] using hj)]
      · simp [hcur, chargeOf, List.map_append, List.prod_append]
    · show (pre ++ [cur * charge x]).Nodup
      rw [← List.concat_eq_append]; exact hnd.concat hq
    · simp only [List.append_assoc]; exact List.Perm.refl _

/-- Folding the collect step preserves the invariant. -/
theorem collect_foldl : ∀ (occ : List (LineLetter N)) (st : CollectState N G), CollectInv charge st →
    CollectInv charge (occ.foldl (collectStep charge) st) ∧
      ((occ.foldl (collectStep charge) st).2.2.2.flatten ++ (occ.foldl (collectStep charge) st).2.1).Perm
        (st.2.2.2.flatten ++ st.2.1 ++ occ)
  | [], st, h => ⟨h, by simp⟩
  | x :: occ, st, h => by
    obtain ⟨h1, h2⟩ := collectStep_inv charge st h x
    obtain ⟨h3, h4⟩ := collect_foldl occ _ h1
    refine ⟨h3, h4.trans ?_⟩
    have := h2.append_right occ
    simpa only [List.append_assoc, List.singleton_append] using this

/-- A concatenation of blocks of trivial charge has trivial charge. -/
theorem chargeOf_flatten_blocks (D : List (List (LineLetter N)))
    (h : ∀ b ∈ D, chargeOf charge b = 1) : chargeOf charge D.flatten = 1 := by
  unfold chargeOf
  rw [List.map_flatten, List.prod_flatten, List.map_map]
  apply List.prod_eq_one
  intro y hy
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  exact h b hb

/-- The final state of the collector carries the total charge. -/
theorem collect_cur (occ : List (LineLetter N)) :
    (occ.foldl (collectStep charge) collectInit).1 = chargeOf charge occ := by
  obtain ⟨hinv, hperm⟩ := collect_foldl charge occ collectInit (collectInv_init charge)
  have e : chargeOf charge occ = chargeOf charge
      ((occ.foldl (collectStep charge) collectInit).2.2.2.flatten ++
        (occ.foldl (collectStep charge) collectInit).2.1) := by
    unfold chargeOf
    exact ((hperm.trans (by simp [collectInit])).map charge).prod_eq.symm
  rw [e, hinv.cur]
  unfold chargeOf
  rw [List.map_append, List.prod_append]
  have := chargeOf_flatten_blocks charge _ fun b hb => (hinv.blocks b hb).1
  unfold chargeOf at this
  rw [this, one_mul]

/-- **The collector fails exactly on a nontrivial total charge.** -/
theorem collectWords_eq_none_iff (occ : List (LineLetter N)) :
    collectWords charge occ = none ↔ chargeOf charge occ ≠ 1 := by
  unfold collectWords
  simp only [collect_cur]
  split_ifs with h <;> simp [h]

/-- **The collected blocks rearrange the occurrences.** -/
theorem collectWords_perm (occ : List (LineLetter N)) (bs : List (List (LineLetter N)))
    (h : collectWords charge occ = some bs) : bs.flatten.Perm occ := by
  unfold collectWords at h
  obtain ⟨hinv, hperm⟩ := collect_foldl charge occ collectInit (collectInv_init charge)
  set st := occ.foldl (collectStep charge) collectInit
  dsimp only at h
  split_ifs at h with h1
  cases h
  have hp : st.2.1 = [] := by
    have hnd := hinv.nodup
    have hpre := hinv.pre
    have hl : st.2.2.1.length = st.2.1.length + 1 := by rw [hpre]; simp
    have h0 : st.2.2.1[0]'(by omega) = 1 := by simp [hpre, chargeOf]
    have hk : st.2.2.1[st.2.1.length]'(by omega) = 1 := by
      simp only [hpre, List.getElem_map, List.getElem_range, List.take_length]
      rw [← hinv.cur, h1]
    have := (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp (h0.trans hk.symm)
    exact List.eq_nil_of_length_eq_zero this.symm
  simpa [hp, collectInit] using hperm

/-- **Every collected block has trivial charge and length at most the order of the group.** -/
theorem collectWords_blocks (occ : List (LineLetter N)) (bs : List (List (LineLetter N)))
    (h : collectWords charge occ = some bs) :
    ∀ b ∈ bs, chargeOf charge b = 1 ∧ b.length ≤ Fintype.card G := by
  unfold collectWords at h
  obtain ⟨hinv, -⟩ := collect_foldl charge occ collectInit (collectInv_init charge)
  dsimp only at h
  split_ifs at h
  cases h
  exact hinv.blocks

/-! ## Blocks -/

/-- **The blocks**: line words of trivial total charge and length at most the order of the
charge group. -/
abbrev LineBlock : Type := {w : List (LineLetter N) // chargeOf charge w = 1 ∧ w.length ≤ Fintype.card G}

/-- The collected blocks as blocks. -/
def collectBlocks (occ : List (LineLetter N)) : Option (List (LineBlock charge)) :=
  match h : collectWords charge occ with
  | none => none
  | some bs => some (bs.attach.map fun b => ⟨b.1, collectWords_blocks charge occ bs h b.1 b.2⟩)

/-- The collected blocks, forgetting the charge proofs, are the collected words. -/
theorem collectBlocks_map (occ : List (LineLetter N)) :
    (collectBlocks charge occ).map (List.map Subtype.val) = collectWords charge occ := by
  unfold collectBlocks
  split
  · rename_i h; rw [h]; rfl
  · rename_i bs h; simp [Function.comp_def, h]

/-- **The collector fails exactly on a nontrivial total charge** (blocks). -/
theorem collectBlocks_eq_none_iff (occ : List (LineLetter N)) :
    collectBlocks charge occ = none ↔ chargeOf charge occ ≠ 1 := by
  rw [← collectWords_eq_none_iff, ← collectBlocks_map, Option.map_eq_none_iff]

/-- **The collected blocks rearrange the occurrences** (blocks). -/
theorem collectBlocks_perm (occ : List (LineLetter N)) (bs : List (LineBlock charge))
    (h : collectBlocks charge occ = some bs) : (bs.flatMap Subtype.val).Perm occ := by
  have e := collectBlocks_map charge occ
  rw [h, Option.map_some] at e
  have := collectWords_perm charge occ _ e.symm
  rwa [List.flatMap_def]

/-! ## The program -/

variable (gBits : BitEncoding G)

/-- Bits of a line word. -/
abbrev wordBits (N : ℕ) : BitEncoding (List (LineLetter N)) := listBitEncoding (lineBits N)

/-- Bits of the collector state. -/
abbrev collectBits : BitEncoding (CollectState N G) :=
  prodBitEncoding gBits (prodBitEncoding (wordBits N) (prodBitEncoding (listBitEncoding gBits)
    (listBitEncoding (wordBits N))))

/-- The client of the collector fold. -/
def collectClient : Program (CollectState N G × LineLetter N) (CollectState N G)
    (prodBitEncoding (collectBits (N := N) gBits) (lineBits N)) (collectBits (N := N) gBits) := by
  let I := prodBitEncoding (collectBits (N := N) gBits) (lineBits N)
  let st := projectFirst (collectBits (N := N) gBits) (lineBits N)
  let x := projectSecond (collectBits (N := N) gBits) (lineBits N)
  let r1 := (projectSecond gBits _).comp st
  let r2 := (projectSecond (wordBits N) _).comp r1
  let cur := (projectFirst gBits _).comp st
  let p := (projectFirst (wordBits N) _).comp r1
  let pre := (projectFirst (listBitEncoding gBits) _).comp r2
  let done := (projectSecond (listBitEncoding gBits) (listBitEncoding (wordBits N))).comp r2
  let q := (ofFiniteDomain (prodBitEncoding gBits gBits) gBits (fun a : G × G => a.1 * a.2)).comp
    (cur.fanout ((ofFiniteDomain (lineBits N) gBits charge).comp x))
  let i := (firstIndexFramedList gBits).comp (q.fanout pre)
  let found : Program _ Bool I boolBitEncoding := lessThan.comp (i.fanout ((lengthFramedList gBits).comp pre))
  let cutP := (takeFramedList (lineBits N)).comp (i.fanout p)
  let cutPre := (takeFramedList gBits).comp ((successor.comp i).fanout pre)
  let blk := (appendFramedList (lineBits N)).comp (((dropVariableFramedList (lineBits N)).comp (i.fanout p)).fanout
    ((singletonFramedList (lineBits N)).comp x))
  let done1 := (appendFramedList (wordBits N)).comp (done.fanout ((singletonFramedList (wordBits N)).comp blk))
  let extP := (appendFramedList (lineBits N)).comp (p.fanout ((singletonFramedList (lineBits N)).comp x))
  let extPre := (appendFramedList gBits).comp (pre.fanout ((singletonFramedList gBits).comp q))
  exact q.fanout (((selectByBool (wordBits N)).comp (found.fanout (cutP.fanout extP))).fanout
    (((selectByBool (listBitEncoding gBits)).comp (found.fanout (cutPre.fanout extPre))).fanout
      ((selectByBool (listBitEncoding (wordBits N))).comp (found.fanout (done1.fanout done)))))

/-- The collect client performs one collect step. -/
theorem collectClient_run (st : CollectState N G) (x : LineLetter N) :
    (collectClient charge gBits).run (st, x) = collectStep charge st x := by
  obtain ⟨cur, p, pre, done⟩ := st
  simp only [collectClient, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, firstIndexFramedList_run, lessThan_run, lengthFramedList_run, takeFramedList_run,
    successor_run, dropVariableFramedList_run, singletonFramedList_run, appendFramedList_run,
    selectByBool_run, collectStep]
  by_cases hi : pre.idxOf (cur * charge x) < pre.length <;> simp [hi]

/-- Iterating the collect client folds the collect step. -/
theorem collectClient_iterate (initial : CollectState N G) (consumed : List (LineLetter N)) :
    stateAfter (collectClient charge gBits).run initial consumed = consumed.foldl (collectStep charge) initial := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons s rest ih =>
    simp only [stateAfter, List.foldl_cons] at ih ⊢
    rw [collectClient_run]; exact ih _

/-- The counts of the collector state after `k` letters from `st₀`. -/
structure CollectGrowth (st₀ : CollectState N G) (k : ℕ) (st : CollectState N G) : Prop where
  letters : st.2.1.length + st.2.2.2.flatten.length = st₀.2.1.length + st₀.2.2.2.flatten.length + k
  blocks : st.2.2.2.length ≤ st₀.2.2.2.length + k
  pre : st.2.2.1.length ≤ st₀.2.2.1.length + k

/-- The collect step grows the state boundedly. -/
theorem collectGrowth_step {st₀ st : CollectState N G} {k : ℕ} (h : CollectGrowth st₀ k st)
    (x : LineLetter N) : CollectGrowth st₀ (k + 1) (collectStep charge st x) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨cur, p, pre, done⟩ := st
  simp only at h1 h2 h3
  unfold collectStep
  dsimp only
  split_ifs with hi
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [List.length_take, List.length_append, List.length_drop,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
        List.length_nil]
    · have := List.idxOf_le_length (a := cur * charge x) (l := pre)
      omega
    · omega
    · omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [List.length_append, List.length_singleton] <;> omega

/-- Folding the collect step grows the state boundedly. -/
theorem collectGrowth_foldl (st₀ : CollectState N G) : ∀ (xs : List (LineLetter N)) (st : CollectState N G)
    (k : ℕ), CollectGrowth st₀ k st → CollectGrowth st₀ (k + xs.length) (xs.foldl (collectStep charge) st)
  | [], _, _, h => h
  | x :: rest, st, k, h => by
    have := collectGrowth_foldl st₀ rest _ _ (collectGrowth_step charge h x)
    simp only [List.foldl_cons, List.length_cons]
    rwa [show k + (rest.length + 1) = k + 1 + rest.length by omega]

/-- The length of a flattened list is at most its encoded size. -/
theorem flatten_length_le_size {α : Type} (enc : BitEncoding α) :
    ∀ D : List (List α), D.flatten.length ≤ (listBitEncoding (listBitEncoding enc)).size D
  | [] => by simp
  | b :: D => by
    have ih := flatten_length_le_size enc D
    have hb := length_le_listSize enc b
    rw [listBitEncoding_size, tokenCount_eq] at ih ⊢
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons]
    omega

/-- A size bound for a nested list from a bound on its entries. -/
theorem nestedSize_le {α : Type} (enc : BitEncoding α) (K : ℕ) (hK : ∀ a, enc.size a ≤ K) :
    ∀ D : List (List α), (listBitEncoding (listBitEncoding enc)).size D ≤
      4 * (K + 1) * D.flatten.length + 6 * D.length + 2
  | [] => by simp [listBitEncoding_size, tokenCount_eq]
  | b :: D => by
    have ih := nestedSize_le enc K hK D
    have hb := listSize_le_const enc b K (fun a _ => hK a)
    rw [listBitEncoding_size, tokenCount_eq] at ih ⊢
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- A bound on the sizes of the line letters. -/
def letterSizeBound (N : ℕ) : ℕ := Finset.univ.sup fun a : LineLetter N => (lineBits N).size a

/-- A bound on the sizes of the charges. -/
def chargeSizeBound : ℕ := Finset.univ.sup fun g : G => gBits.size g

/-- The size of a line letter is bounded. -/
theorem letterSize_le (a : LineLetter N) : (lineBits N).size a ≤ letterSizeBound N :=
  Finset.le_sup (f := fun a : LineLetter N => (lineBits N).size a) (Finset.mem_univ a)

/-- The size of a charge is bounded. -/
theorem chargeSize_le (g : G) : gBits.size g ≤ chargeSizeBound gBits :=
  Finset.le_sup (f := fun g : G => gBits.size g) (Finset.mem_univ g)

/-- An arithmetic bound used for the collect state size. -/
theorem collectSize_arith (Kl Kg sc sp spre sd P R F D : ℕ) (hc : sc ≤ Kg)
    (hp : sp ≤ 2 * (P * (Kl + 1) + 1)) (hpre : spre ≤ 2 * (R * (Kg + 1) + 1))
    (hd : sd ≤ 4 * (Kl + 1) * F + 6 * D + 2) :
    2 * sc + 1 + (2 * sp + 1 + (2 * spre + 1 + sd)) ≤ 13 * (Kl + Kg + 2) * (P + F + D + R + 1) := by
  nlinarith [Nat.zero_le (Kl * P), Nat.zero_le (Kl * F), Nat.zero_le (Kl * D), Nat.zero_le (Kl * R),
    Nat.zero_le (Kg * P), Nat.zero_le (Kg * F), Nat.zero_le (Kg * D), Nat.zero_le (Kg * R)]

/-- The size of a collect state is bounded. -/
theorem collectStateSize_le (st : CollectState N G) :
    (collectBits (N := N) gBits).size st ≤ 13 * (letterSizeBound N + chargeSizeBound gBits + 2) *
      (st.2.1.length + st.2.2.2.flatten.length + st.2.2.2.length + st.2.2.1.length + 1) := by
  obtain ⟨cur, p, pre, done⟩ := st
  simp only [collectBits, prodBitEncoding_size]
  exact collectSize_arith _ _ _ _ _ _ _ _ _ _ (chargeSize_le gBits cur)
    (listSize_le_const (lineBits N) p (letterSizeBound N) (fun a _ => letterSize_le a))
    (listSize_le_const gBits pre (chargeSizeBound gBits) (fun g _ => chargeSize_le gBits g))
    (nestedSize_le (lineBits N) (letterSizeBound N) letterSize_le done)

/-- The intermediate collect states have polynomially bounded size. -/
theorem collect_prefixBound :
    IntermediateStateSizeBound (collectBits (N := N) gBits) (lineBits N) (collectClient charge gBits).run
      (monomialMajorant (52 * (letterSizeBound N + chargeSizeBound gBits + 2)) 1) := by
  intro initial entries consumed remaining hsplit
  rw [collectClient_iterate]
  have hg := collectGrowth_foldl charge initial consumed initial 0 ⟨by omega, by omega, by omega⟩
  rw [zero_add] at hg
  have hs := collectStateSize_le gBits (consumed.foldl (collectStep charge) initial)
  obtain ⟨h1, h2, h3⟩ := hg
  set M := letterSizeBound N + chargeSizeBound gBits + 2
  obtain ⟨cur, p, pre, done⟩ := initial
  have hk : consumed.length ≤ (listBitEncoding (lineBits N)).size entries := by
    have h1 := length_le_listSize (lineBits N) entries
    have h2 : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have a1 : p.length ≤ (wordBits N).size p := length_le_listSize (lineBits N) p
  have a2 := length_le_listSize gBits pre
  have a3 : done.length ≤ (listBitEncoding (wordBits N)).size done := length_le_listSize (wordBits N) done
  have a4 : done.flatten.length ≤ (listBitEncoding (wordBits N)).size done :=
    flatten_length_le_size (lineBits N) done
  have hi : (collectBits (N := N) gBits).size (cur, p, pre, done) = 2 * gBits.size cur + 1 +
      (2 * (wordBits N).size p + 1 + (2 * (listBitEncoding gBits).size pre + 1 +
        (listBitEncoding (wordBits N)).size done)) := by
    simp only [collectBits, prodBitEncoding_size]
  rw [monomialMajorant_eval, pow_one, show (inputEncoding (collectBits (N := N) gBits) (lineBits N)).size
    ((cur, p, pre, done), entries) = 2 * (collectBits (N := N) gBits).size (cur, p, pre, done) + 1 +
      (listBitEncoding (lineBits N)).size entries from prodBitEncoding_size _ _ _, hi]
  simp only at h1 h2 h3
  refine hs.trans ?_
  rw [show 52 * M = 13 * M * 4 by ring, mul_assoc (13 * M)]
  apply Nat.mul_le_mul_left
  omega

/-- **The collector program.** -/
def collectProgram : Program (List (LineLetter N)) (Option (List (List (LineLetter N))))
    (wordBits N) (optionBitEncoding (listBitEncoding (wordBits N))) := by
  let fold := threadedListFold (collectBits (N := N) gBits) (lineBits N) (collectClient charge gBits) _ 1
    (collect_prefixBound charge gBits)
  let st := fold.comp ((constant (wordBits N) (collectBits (N := N) gBits) collectInit).fanout
    (Program.identity (wordBits N)))
  let cur := (projectFirst gBits _).comp st
  let done := (projectSecond (listBitEncoding gBits) (listBitEncoding (wordBits N))).comp
    ((projectSecond (wordBits N) _).comp ((projectSecond gBits _).comp st))
  exact (selectByBool (optionBitEncoding (listBitEncoding (wordBits N)))).comp
    (((ofFiniteDomain gBits boolBitEncoding (fun g : G => decide (g = 1))).comp cur).fanout
      ((optionSome (listBitEncoding (wordBits N))).comp done |>.fanout
        (constant (wordBits N) (optionBitEncoding (listBitEncoding (wordBits N))) none)))

/-- The collect program computes the collected words. -/
theorem collectProgram_run (occ : List (LineLetter N)) :
    (collectProgram charge gBits).run occ = collectWords charge occ := by
  simp only [collectProgram, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    threadedListFold_run, foldWords_eq_stateAfter, collectClient_iterate, projectFirst_run,
    projectSecond_run, selectByBool_run, ofFiniteDomain_run, optionSome_run, collectWords]
  split_ifs with h <;> simp_all

end SymPlGH.Evaluation.Ordinary.TypedRecord
