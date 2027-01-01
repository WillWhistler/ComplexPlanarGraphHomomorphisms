module

public import SymPlGH.Even.Direct.OrbitKeysRecords

/-!
# The nodes of the keys written record by record

Lemma 14.34 (the words are references to earlier words, of polynomial size; a complete turn repeated `k` times
reconstructed at once).

The keys of the values of the reconstruction are written as a pair of nodes per record (`recStep`): an isolated
interval reads the port places of the owner below the length of its target and fresh intervals of copies of letters
above it (`isoLower`), its other half for a reversed band the first half reversed in the orientation of the code
(`isoPart`); a moved interval is a subword of the word so far, reversed for a reversed band and read in the other
orientation for an odd code; a batch repeats its block by doubling, alternating with the block in the other orientation
for an odd code of the winner (`altRep`). With the sources reading the port places and the copies of the letters, the
pair of the word reads the keys of the values after every record (`recStep_ok`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-! ## Alternating blocks -/

/-- **The blocks of an image winner**: from the first power, alternating for an odd code. -/
theorem flatMap_range_alt (Z : List (ℕ × Bool)) (b : Bool) : ∀ k : ℕ,
    (List.range k).flatMap (fun j => flipKeys (b && (j + 1) % 2 == 1) Z) =
      if b then (List.replicate (k / 2) (flipKeys true Z ++ Z)).flatten ++ (if k % 2 = 1 then flipKeys true Z else [])
      else (List.replicate k Z).flatten
  | 0 => by cases b <;> simp
  | k + 1 => by
      rw [List.range_succ, List.flatMap_append, flatMap_range_alt Z b k, List.flatMap_singleton]
      cases b
      · simp [List.replicate_succ', List.flatten_append]
      · simp only [↓reduceIte, Bool.true_and]
        by_cases hk : k % 2 = 1
        · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
          have h2 : ¬ (k + 1) % 2 = 1 := by omega
          have h3 : ((k + 1) % 2 == 1) = false := by simpa using h2
          rw [h1, List.replicate_succ', List.flatten_append, ite_eq_left hk, ite_eq_right h2, h3]
          simp
        · have h1 : (k + 1) / 2 = k / 2 := by omega
          have h2 : (k + 1) % 2 = 1 := by omega
          have h3 : ((k + 1) % 2 == 1) = true := by simpa using h2
          rw [h1, ite_eq_right hk, ite_eq_left h2, h3]
          simp

/-- **The blocks of a source winner**: from the highest power, alternating for an odd code. -/
theorem flatMap_range_rev_alt (Z : List (ℕ × Bool)) (b : Bool) : ∀ k : ℕ,
    (List.range k).reverse.flatMap (fun j => flipKeys (b && j % 2 == 1) Z) =
      if b then (if k % 2 = 1 then Z else []) ++ (List.replicate (k / 2) (flipKeys true Z ++ Z)).flatten
      else (List.replicate k Z).flatten
  | 0 => by cases b <;> simp
  | k + 1 => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons,
        flatMap_range_rev_alt Z b k]
      cases b
      · simp [List.replicate_succ]
      · simp only [↓reduceIte, Bool.true_and]
        by_cases hk : k % 2 = 1
        · have h1 : (k + 1) / 2 = k / 2 + 1 := by omega
          have h2 : ¬ (k + 1) % 2 = 1 := by omega
          have h3 : (k % 2 == 1) = true := by simpa using hk
          rw [h1, List.replicate_succ, List.flatten_cons, ite_eq_left hk, ite_eq_right h2, h3]
          simp
        · have h1 : (k + 1) / 2 = k / 2 := by omega
          have h2 : (k + 1) % 2 = 1 := by omega
          have h3 : (k % 2 == 1) = false := by simpa using hk
          rw [h1, ite_eq_right hk, ite_eq_left h2, h3]
          simp

/-! ## The intervals of copies -/

/-- **The intervals of copies of the letters `lo ≤ i < hi`** of the words of a list of blocks `(address, number of
letters before, length)`, word by word. -/
def repIvs (blocks : List (ℕ × ℕ × ℕ)) (lo hi : ℕ) : List (ℕ × ℕ × ℕ) :=
  blocks.filterMap fun b => if max lo b.2.1 < min hi (b.2.1 + b.2.2) then
    some (b.1, max lo b.2.1 - b.2.1, min hi (b.2.1 + b.2.2) - max lo b.2.1) else none

/-- The number of copies of a list of intervals. -/
def repLen (reps : List (ℕ × ℕ × ℕ)) : ℕ := (reps.map fun r => r.2.2).sum

/-- The repetition length of a concatenation is the sum of the repetition lengths. -/
theorem repLen_append (a b : List (ℕ × ℕ × ℕ)) : repLen (a ++ b) = repLen a + repLen b := by
  simp [repLen]

/-! ## The nodes of a record -/

/-- **The state of the reconstruction of the keys**: the nodes, the intervals of copies, the length of the word and the
pair of its keys. -/
abbrev KSt := List KNode × List (ℕ × ℕ × ℕ) × ℕ × (ℕ × ℕ)

/-- **The keys of the coordinates `P₀ ≤ μ < P₀ + h`**: the port places of the owner from `pb` below `L`, fresh
intervals of copies of letters above. -/
def isoLower (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (ns : List KNode) (reps : List (ℕ × ℕ × ℕ)) (P₀ h : ℕ) :
    (List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) :=
  let np := min h (L - P₀)
  let ivs := repIvs blocks (P₀ + np - L) (P₀ + h - L)
  let a := pairSub ns (0, 1) (pb + P₀) np
  let b := pairSub a.1 (2, 3) (repLen reps) (repLen ivs)
  let c := pairCat b.1 a.2 b.2
  ((c.1, reps ++ ivs), c.2)

/-- **The keys of an isolated interval**: the least coordinates, and for a reversed band their first half reversed, in
the other orientation for an odd code. -/
def isoPart (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (ns : List KNode) (reps : List (ℕ × ℕ × ℕ))
    (P₀ w : ℕ) (ρ : Bool) (f : ℕ) : (List KNode × List (ℕ × ℕ × ℕ)) × (ℕ × ℕ) :=
  let lo := isoLower pb L blocks ns reps P₀ (if ρ then (w + 1) / 2 else w)
  if ρ then
    let s := pairSub lo.1.1 lo.2 0 (w / 2)
    let rv := pairRev s.1 (pairFlip (bits f) s.2)
    let c := pairCat rv.1 lo.2 rv.2
    ((c.1, lo.1.2), c.2)
  else lo

/-- **A slice of a pair**: a subword, reversed when flagged. -/
def slicePair (ns : List KNode) (root : ℕ × ℕ) (s l : ℕ) (ρ : Bool) : List KNode × (ℕ × ℕ) :=
  if ρ then pairRev (pairSub ns root s l).1 (pairSub ns root s l).2 else pairSub ns root s l

/-- One slice of a batch of a source winner, appended to the block. -/
def sliceStep (bits : ℕ → Bool) (root : ℕ × ℕ) (acc : List KNode × (ℕ × ℕ)) (x : ℕ × ℕ × Bool × ℕ) :
    List KNode × (ℕ × ℕ) :=
  pairCat (slicePair acc.1 root x.1 x.2.1 x.2.2.1).1 acc.2
    (pairFlip (bits x.2.2.2) (slicePair acc.1 root x.1 x.2.1 x.2.2.1).2)

/-- **A block repeated `k` times**, alternating with the block in the other orientation for an odd code: the odd block
first (`lead`) or last. -/
def altRep (ns : List KNode) (Z : ℕ × ℕ) (k : ℕ) (b lead : Bool) : List KNode × (ℕ × ℕ) :=
  if b then
    let y := pairCat ns (pairFlip true Z) Z
    let r := pairRep y.1 y.2 (k / 2)
    if k % 2 = 1 then (if lead then pairCat r.1 Z r.2 else pairCat r.1 r.2 (pairFlip true Z)) else r
  else pairRep ns Z k

/-- **One record of the reconstruction of the keys**, for an owner with its port places from `pb`, the length `L` of
its target, the blocks of its words and the parities of the codes. -/
def recStep (pb L : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (st : KSt) : CRecord ℕ → KSt
  | .iso w ρ f =>
      let pt := isoPart pb L blocks bits st.1 st.2.1 st.2.2.1 w ρ f
      let rt := pairCat pt.1.1 st.2.2.2 pt.2
      (rt.1, pt.1.2, st.2.2.1 + w, rt.2)
  | .move l s ρ f =>
      let rv := slicePair st.1 st.2.2.2 s l ρ
      let rt := pairCat rv.1 st.2.2.2 (pairFlip (bits f) rv.2)
      (rt.1, st.2.1, st.2.2.1 + min l (st.2.2.1 - s), rt.2)
  | .batch k t sl img =>
      if img then
        let tot := (sl.map fun x => x.2.1).sum
        let sb := pairSub st.1 st.2.2.2 (st.2.2.1 - tot) tot
        let pt := altRep sb.1 sb.2 k (bits t) false
        let rt := pairCat pt.1 st.2.2.2 pt.2
        (rt.1, st.2.1, st.2.2.1 + k * min tot st.2.2.1, rt.2)
      else
        let z := sl.foldl (sliceStep bits st.2.2.2) (pairEmpty st.1)
        let pt := altRep z.1 z.2 k (bits t) true
        let rt := pairCat pt.1 st.2.2.2 pt.2
        (rt.1, st.2.1, st.2.2.1 + k * (sl.map fun x => min x.2.1 (st.2.2.1 - x.1)).sum, rt.2)

/-! ## The nodes of a record read the keys -/

section Correct

variable {P Rk : List (ℕ × Bool)}

/-- An admissible pair stays admissible in an extension. -/
theorem PairOK.mono {ns ns' : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (h : PairOK P Rk ns x X)
    (he : ∃ e, ns' = ns ++ e) : PairOK P Rk ns' x X := by
  obtain ⟨e, rfl⟩ := he
  exact h.append e

/-- Extension of lists is transitive. -/
theorem ext_trans {a b c : List KNode} (h1 : ∃ e, b = a ++ e) (h2 : ∃ e, c = b ++ e) : ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, by simp⟩

/-- The concatenation pair extends the node list. -/
theorem pairCat_ext (ns : List KNode) (x y : ℕ × ℕ) : ∃ e, (pairCat ns x y).1 = ns ++ e := push2_ext _ _ _

/-- The sub pair extends the node list. -/
theorem pairSub_ext (ns : List KNode) (x : ℕ × ℕ) (k n : ℕ) : ∃ e, (pairSub ns x k n).1 = ns ++ e :=
  push2_ext _ _ _

/-- The dual pair extends the node list. -/
theorem pairRev_ext (ns : List KNode) (x : ℕ × ℕ) : ∃ e, (pairRev ns x).1 = ns ++ e := push2_ext _ _ _

/-- The empty pair extends the node list. -/
theorem pairEmpty_ext (ns : List KNode) : ∃ e, (pairEmpty ns).1 = ns ++ e := push2_ext _ _ _

/-- The slice pair of an admissible root reads the slice of its keys and extends the node list. -/
theorem slicePair_ok {ns : List KNode} {root : ℕ × ℕ} {X : List (ℕ × Bool)} (hX : PairOK P Rk ns root X)
    (s l : ℕ) (ρ : Bool) :
    PairOK P Rk (slicePair ns root s l ρ).1 (slicePair ns root s l ρ).2 (sliceV X s l ρ) ∧
      ∃ e, (slicePair ns root s l ρ).1 = ns ++ e := by
  have hsb := pairSub_ok hX s l
  cases ρ
  · exact ⟨by simpa [slicePair, sliceV] using hsb, pairSub_ext _ _ _ _⟩
  · exact ⟨by simpa [slicePair, sliceV] using pairRev_ok hsb, ext_trans (pairSub_ext _ _ _ _) (pairRev_ext _ _)⟩

/-- Folding the slice step keeps the pair reading the sliced keys. -/
theorem sliceStep_ok (bits : ℕ → Bool) {root : ℕ × ℕ} {X : List (ℕ × Bool)} :
    ∀ (sl : List (ℕ × ℕ × Bool × ℕ)) (acc : List KNode × (ℕ × ℕ)) (A : List (ℕ × Bool)),
      PairOK P Rk acc.1 root X → PairOK P Rk acc.1 acc.2 A →
      PairOK P Rk (sl.foldl (sliceStep bits root) acc).1 (sl.foldl (sliceStep bits root) acc).2
        (A ++ sl.flatMap fun x => flipKeys (bits x.2.2.2) (sliceV X x.1 x.2.1 x.2.2.1)) ∧
        ∃ e, (sl.foldl (sliceStep bits root) acc).1 = acc.1 ++ e
  | [], acc, A, _, hA => ⟨by simpa using hA, [], by simp⟩
  | x :: sl, acc, A, hX, hA => by
      obtain ⟨hs, hse⟩ := slicePair_ok hX x.1 x.2.1 x.2.2.1
      have hc : PairOK P Rk (sliceStep bits root acc x).1 (sliceStep bits root acc x).2
          (A ++ flipKeys (bits x.2.2.2) (sliceV X x.1 x.2.1 x.2.2.1)) :=
        pairCat_ok (hA.mono hse) (hs.flip (bits x.2.2.2))
      have hce : ∃ e, (sliceStep bits root acc x).1 = acc.1 ++ e := ext_trans hse (pairCat_ext _ _ _)
      obtain ⟨h1, h2⟩ := sliceStep_ok bits sl (sliceStep bits root acc x) _ (hX.mono hce) hc
      refine ⟨?_, ext_trans hce h2⟩
      rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
      exact h1

/-- The alternating repetition of an admissible pair reads the repeated keys. -/
theorem altRep_ok {ns : List KNode} {Z : ℕ × ℕ} {ZW : List (ℕ × Bool)} (hZ : PairOK P Rk ns Z ZW) (k : ℕ)
    (b lead : Bool) :
    PairOK P Rk (altRep ns Z k b lead).1 (altRep ns Z k b lead).2
      (if b then (if lead = true ∧ k % 2 = 1 then ZW else []) ++
          (List.replicate (k / 2) (flipKeys true ZW ++ ZW)).flatten ++
          (if lead = false ∧ k % 2 = 1 then flipKeys true ZW else [])
        else (List.replicate k ZW).flatten) ∧ ∃ e, (altRep ns Z k b lead).1 = ns ++ e := by
  cases b
  · simpa [altRep] using pairRep_ok hZ k
  · have hy := pairCat_ok (hZ.flip true) hZ
    have hye := pairCat_ext ns (pairFlip true Z) Z
    obtain ⟨hr, hre⟩ := pairRep_ok hy (k / 2)
    have hre' := ext_trans hye hre
    simp only [altRep, ↓reduceIte]
    by_cases hk : k % 2 = 1
    · simp only [hk, ↓reduceIte, and_true]
      cases lead
      · have hc := pairCat_ok hr ((hZ.flip true).mono hre')
        exact ⟨by simpa using hc, ext_trans hre' (pairCat_ext _ _ _)⟩
      · have hc := pairCat_ok (hZ.mono hre') hr
        exact ⟨by simpa using hc, ext_trans hre' (pairCat_ext _ _ _)⟩
    · simp only [hk, ↓reduceIte, and_false]
      exact ⟨by simpa using hr, hre'⟩

/-- The keys of the coordinates from `P₀`: the ports below `L`, then the letters above, as one list. -/
theorem range_split (g : ℕ → ℕ × Bool) (P₀ h L : ℕ) :
    (List.range (min h (L - P₀))).map (fun i => g (P₀ + i)) ++
        (List.range (P₀ + h - L - (P₀ + min h (L - P₀) - L))).map (fun i => g (L + (P₀ + min h (L - P₀) - L) + i)) =
      (List.range h).map fun i => g (P₀ + i) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hih : i < h := by simpa using h2
  by_cases hi : i < min h (L - P₀)
  · rw [List.getElem_append_left (by simpa using hi)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    omega

/-- The keys of a reversed isolated interval: its least coordinates, then their first half reversed in the
orientation of the code. -/
theorem iso_rev_keys (g : ℕ → ℕ × Bool) (P₀ w : ℕ) (b : Bool) :
    (List.range ((w + 1) / 2)).map (fun i => g (P₀ + i)) ++
        (flipKeys b ((((List.range ((w + 1) / 2)).map fun i => g (P₀ + i)).drop 0).take (w / 2))).reverse =
      (List.range w).map fun o => if true = true ∧ w - 1 - o < o then flipKey b (g (P₀ + (w - 1 - o)))
        else g (P₀ + o) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hiw : i < w := by simpa using h2
  by_cases hi : i < (w + 1) / 2
  · rw [List.getElem_append_left (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range, true_and]
    rw [ite_eq_right (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.drop_zero, flipKeys_eq_map, List.getElem_reverse, List.getElem_map, List.getElem_take,
      List.getElem_range, List.length_map, List.length_take, List.length_range, true_and]
    rw [ite_eq_left (by omega)]
    congr 2
    omega

end Correct

end SymPlGH.Record.Direct.OrbitKeys
