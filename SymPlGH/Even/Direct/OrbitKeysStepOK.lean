module

public import SymPlGH.Even.Direct.OrbitKeysStep

/-!
# The nodes of a record read the keys of its values

See Lemma 14.34.

With the sources reading the port places of an owner below the length of its target and the intervals of copies
reading the copies of its letters (`SrcFacts`), the reconstruction of the keys keeps its invariant record by record
(`recStep_ok`): the sources in place, the pair of the word reading the keys of the values so far, the length of the
word and the number of copies so far (`KInv`). An isolated interval needs its least coordinates below the length of
the target and the number of letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

/-- **The facts of the sources for an owner**: its port places from `pb` are the keys of the coordinates below `L`; the
intervals of copies of the letters `lo ≤ i < hi ≤ N` read the keys of the coordinates `L + i`, as many as they count;
reading intervals of copies is additive. -/
structure SrcFacts (P : List (ℕ × Bool)) (pb L N : ℕ) (blocks : List (ℕ × ℕ × ℕ)) (kA : ℕ → ℕ × Bool)
    (rk : List (ℕ × ℕ × ℕ) → List (ℕ × Bool)) : Prop where
  ports : ∀ i < L, P[pb + i]? = some (kA i)
  reps : ∀ lo hi, hi ≤ N → rk (repIvs blocks lo hi) = (List.range (hi - lo)).map fun i => kA (L + lo + i)
  count : ∀ lo hi, hi ≤ N → repLen (repIvs blocks lo hi) = hi - lo
  add : ∀ a b, rk (a ++ b) = rk a ++ rk b
  nil : rk [] = []

/-- **The invariant of the reconstruction of the keys**: the sources in place, the pair of the word reading the keys of
its values, the length of the word, and the copies so far as many as they count. -/
structure KInv (P Rk : List (ℕ × Bool)) (kA : ℕ → ℕ × Bool) (rk : List (ℕ × ℕ × ℕ) → List (ℕ × Bool)) (st : KSt)
    (u : List (ℕ × Bool)) : Prop where
  ports : PairOK P Rk st.1 (0, 1) P
  repsSrc : PairOK P Rk st.1 (2, 3) Rk
  root : PairOK P Rk st.1 st.2.2.2 (u.map (keyOfVal kA))
  len : st.2.2.1 = u.length
  count : (rk st.2.1).length = repLen st.2.1

variable {P Rk : List (ℕ × Bool)} {pb L N : ℕ} {blocks : List (ℕ × ℕ × ℕ)} {kA : ℕ → ℕ × Bool}
  {rk : List (ℕ × ℕ × ℕ) → List (ℕ × Bool)}

/-- The repetition intervals of an empty range are empty. -/
theorem repIvs_self (blocks : List (ℕ × ℕ × ℕ)) (lo : ℕ) : repIvs blocks lo lo = [] := by
  unfold repIvs
  rw [List.filterMap_eq_nil_iff]
  intro b _
  rw [ite_eq_right_iff]
  intro h
  omega

/-- A slice of the ports is the list of their keys. -/
theorem ports_take (hp : ∀ i < L, P[pb + i]? = some (kA i)) {P₀ np : ℕ} (h : np ≤ L - P₀) :
    (P.drop (pb + P₀)).take np = (List.range np).map fun i => kA (P₀ + i) := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < np
  · rw [ite_eq_left hi, show pb + P₀ + i = pb + (P₀ + i) by omega, hp _ (by omega)]
    simp [hi]
  · rw [ite_eq_right hi]
    simp [hi]

/-- The keys read from the intervals of copies of a slice of the letters. -/
theorem rk_repIvs (hS : SrcFacts P pb L N blocks kA rk) {P₀ h : ℕ} (hlow : ∀ o < h, P₀ + o < L + N) :
    rk (repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L)) =
        (List.range (P₀ + h - L - (P₀ + min h (L - P₀) - L))).map
          (fun i => kA (L + (P₀ + min h (L - P₀) - L) + i)) ∧
      repLen (repIvs blocks (P₀ + min h (L - P₀) - L) (P₀ + h - L)) =
        P₀ + h - L - (P₀ + min h (L - P₀) - L) := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    simp only [Nat.zero_min, Nat.add_zero, repIvs_self, hS.nil, Nat.sub_self, List.range_zero, List.map_nil, repLen,
      List.map_nil, List.sum_nil, and_self]
  · have hN : P₀ + h - L ≤ N := by have := hlow (h - 1) (by omega); omega
    exact ⟨hS.reps _ _ hN, hS.count _ _ hN⟩

/-- **The keys of the coordinates `P₀ ≤ μ < P₀ + h`** read by `isoLower`, with the copies appended. -/
theorem isoLower_ok (hS : SrcFacts P pb L N blocks kA rk) {ns : List KNode} {reps : List (ℕ × ℕ × ℕ)} {P₀ h : ℕ}
    (hpo : PairOK P Rk ns (0, 1) P) (hro : PairOK P Rk ns (2, 3) Rk) (hcnt : (rk reps).length = repLen reps)
    (hlow : ∀ o < h, P₀ + o < L + N) (hRk : ∃ rest, Rk = rk (isoLower pb L blocks ns reps P₀ h).1.2 ++ rest) :
    PairOK P Rk (isoLower pb L blocks ns reps P₀ h).1.1 (isoLower pb L blocks ns reps P₀ h).2
        ((List.range h).map fun i => kA (P₀ + i)) ∧
      (∃ e, (isoLower pb L blocks ns reps P₀ h).1.2 = reps ++ e) ∧
      (rk (isoLower pb L blocks ns reps P₀ h).1.2).length = repLen (isoLower pb L blocks ns reps P₀ h).1.2 ∧
      ∃ e, (isoLower pb L blocks ns reps P₀ h).1.1 = ns ++ e := by
  obtain ⟨hrk, hcount⟩ := rk_repIvs hS hlow
  simp only [isoLower] at hRk ⊢
  set np := min h (L - P₀) with hnp
  set ivs := repIvs blocks (P₀ + np - L) (P₀ + h - L) with hivs
  obtain ⟨rest, hrest⟩ := hRk
  rw [hS.add] at hrest
  have ha := pairSub_ok hpo (pb + P₀) np
  rw [ports_take hS.ports (Nat.min_le_right _ _)] at ha
  have hae := pairSub_ext ns (0, 1) (pb + P₀) np
  have hb := pairSub_ok (hro.mono hae) (repLen reps) (repLen ivs)
  have hlen : (rk ivs).length = repLen ivs := by rw [hrk, hcount]; simp
  have hword : (Rk.drop (repLen reps)).take (repLen ivs) = rk ivs := by
    rw [hrest, List.append_assoc, List.drop_left' hcnt, List.take_left' hlen]
  rw [hword, hrk] at hb
  have hbe := pairSub_ext (pairSub ns (0, 1) (pb + P₀) np).1 (2, 3) (repLen reps) (repLen ivs)
  have hc := pairCat_ok (ha.mono hbe) hb
  rw [range_split] at hc
  refine ⟨hc, ⟨ivs, rfl⟩, ?_, ext_trans hae (ext_trans hbe (pairCat_ext _ _ _))⟩
  rw [hS.add, List.length_append, hcnt, hlen, repLen_append]

/-- **The keys of an isolated interval** read by `isoPart`. -/
theorem isoPart_ok (hS : SrcFacts P pb L N blocks kA rk) (bits : ℕ → Bool) {ns : List KNode}
    {reps : List (ℕ × ℕ × ℕ)} {P₀ w : ℕ} {ρ : Bool} {f : ℕ}
    (hpo : PairOK P Rk ns (0, 1) P) (hro : PairOK P Rk ns (2, 3) Rk) (hcnt : (rk reps).length = repLen reps)
    (hlow : ∀ o < (if ρ then (w + 1) / 2 else w), P₀ + o < L + N)
    (hRk : ∃ rest, Rk = rk (isoPart pb L blocks bits ns reps P₀ w ρ f).1.2 ++ rest) :
    PairOK P Rk (isoPart pb L blocks bits ns reps P₀ w ρ f).1.1 (isoPart pb L blocks bits ns reps P₀ w ρ f).2
        ((List.range w).map fun o => if ρ = true ∧ w - 1 - o < o then flipKey (bits f) (kA (P₀ + (w - 1 - o)))
          else kA (P₀ + o)) ∧
      (∃ e, (isoPart pb L blocks bits ns reps P₀ w ρ f).1.2 = reps ++ e) ∧
      (rk (isoPart pb L blocks bits ns reps P₀ w ρ f).1.2).length =
        repLen (isoPart pb L blocks bits ns reps P₀ w ρ f).1.2 ∧
      ∃ e, (isoPart pb L blocks bits ns reps P₀ w ρ f).1.1 = ns ++ e := by
  cases ρ
  · simp only [isoPart, Bool.false_eq_true, ↓reduceIte] at hlow hRk ⊢
    obtain ⟨h1, h2, h3, h4⟩ := isoLower_ok hS hpo hro hcnt hlow hRk
    exact ⟨by simpa using h1, h2, h3, h4⟩
  · simp only [isoPart, ↓reduceIte] at hlow hRk ⊢
    obtain ⟨h1, h2, h3, h4⟩ := isoLower_ok hS hpo hro hcnt hlow hRk
    set lo := isoLower pb L blocks ns reps P₀ ((w + 1) / 2) with hlo
    have hs := pairSub_ok h1 0 (w / 2)
    have hse := pairSub_ext lo.1.1 lo.2 0 (w / 2)
    have hr := pairRev_ok (hs.flip (bits f))
    have hre := pairRev_ext (pairSub lo.1.1 lo.2 0 (w / 2)).1 (pairFlip (bits f) (pairSub lo.1.1 lo.2 0 (w / 2)).2)
    have hc := pairCat_ok (h1.mono (ext_trans hse hre)) hr
    rw [iso_rev_keys] at hc
    exact ⟨by simpa using hc, h2, h3, ext_trans h4 (ext_trans hse (ext_trans hre (pairCat_ext _ _ _)))⟩

/-- A slice of values has length the minimum of `l` and the number of values after `s`. -/
theorem length_sliceV {α : Type} (u : List α) (s l : ℕ) (ρ : Bool) :
    (sliceV u s l ρ).length = min l (u.length - s) := by
  unfold sliceV
  cases ρ <;> simp
/-- The key invariant stays valid in an extension of the node list. -/
theorem KInv.mono' {st : KSt} {u : List (ℕ × Bool)} (hI : KInv P Rk kA rk st u) {ns : List KNode}
    (he : ∃ e, ns = st.1 ++ e) :
    PairOK P Rk ns (0, 1) P ∧ PairOK P Rk ns (2, 3) Rk ∧ PairOK P Rk ns st.2.2.2 (u.map (keyOfVal kA)) :=
  ⟨hI.ports.mono he, hI.repsSrc.mono he, hI.root.mono he⟩


variable (fp : List (FnNode Bool))

/-- **An isolated interval keeps the invariant.** -/
theorem recStep_iso_ok (hS : SrcFacts P pb L N blocks kA rk) {st : KSt} {u : List (ℕ × Bool)}
    (hI : KInv P Rk kA rk st u) (w : ℕ) (ρ : Bool) (f : ℕ)
    (hlow : ∀ o < (if ρ then (w + 1) / 2 else w), u.length + o < L + N)
    (hRk : ∃ rest, Rk = rk (recStep pb L blocks (bitOf fp) st (.iso w ρ f)).2.1 ++ rest) :
    KInv P Rk kA rk (recStep pb L blocks (bitOf fp) st (.iso w ρ f))
        (cexpandG (seedWriter seed0) u ((CRecord.iso w ρ f).map (codeV fp))) ∧
      (∃ e, (recStep pb L blocks (bitOf fp) st (.iso w ρ f)).2.1 = st.2.1 ++ e) ∧
      ∃ e, (recStep pb L blocks (bitOf fp) st (.iso w ρ f)).1 = st.1 ++ e := by
  have hP0 := hI.len
  simp only [recStep] at hRk ⊢
  obtain ⟨h1, h2, h3, h4⟩ := isoPart_ok hS (bitOf fp) (P₀ := st.2.2.1) hI.ports hI.repsSrc hI.count
    (by rw [hP0]; exact hlow) hRk
  set pt := isoPart pb L blocks (bitOf fp) st.1 st.2.1 st.2.2.1 w ρ f with hpt
  have he := ext_trans h4 (pairCat_ext pt.1.1 st.2.2.2 pt.2)
  have hr := pairCat_ok (hI.root.mono h4) h1
  refine ⟨⟨hI.ports.mono he, hI.repsSrc.mono he, ?_, ?_, h3⟩, h2, he⟩
  · rw [cexpandG, List.map_append, map_keyOfVal_iso, ← hP0]
    exact hr
  · rw [cexpandG, List.length_append, hP0]
    simp [CRecord.map, valPartG, length_seedWriter]

/-- **A moved interval keeps the invariant.** -/
theorem recStep_move_ok {st : KSt} {u : List (ℕ × Bool)} (hI : KInv P Rk kA rk st u) (l s : ℕ) (ρ : Bool) (f : ℕ) :
    KInv P Rk kA rk (recStep pb L blocks (bitOf fp) st (.move l s ρ f))
        (cexpandG (seedWriter seed0) u ((CRecord.move l s ρ f).map (codeV fp))) ∧
      (∃ e, (recStep pb L blocks (bitOf fp) st (.move l s ρ f)).2.1 = st.2.1 ++ e) ∧
      ∃ e, (recStep pb L blocks (bitOf fp) st (.move l s ρ f)).1 = st.1 ++ e := by
  have hP0 := hI.len
  simp only [recStep]
  obtain ⟨hs, hse⟩ := slicePair_ok hI.root s l ρ
  set rv := slicePair st.1 st.2.2.2 s l ρ with hrv
  have he := ext_trans hse (pairCat_ext rv.1 st.2.2.2 (pairFlip (bitOf fp f) rv.2))
  have hr := pairCat_ok (hI.root.mono hse) (hs.flip (bitOf fp f))
  refine ⟨⟨hI.ports.mono he, hI.repsSrc.mono he, ?_, ?_, hI.count⟩, ⟨[], by simp⟩, he⟩
  · rw [cexpandG, List.map_append, map_keyOfVal_move]
    exact hr
  · rw [cexpandG, List.length_append, hP0]
    simp [CRecord.map, valPartG, length_sliceV]

/-- **A batch of an image winner keeps the invariant.** -/
theorem recStep_img_ok {st : KSt} {u : List (ℕ × Bool)} (hI : KInv P Rk kA rk st u) (k t : ℕ)
    (sl : List (ℕ × ℕ × Bool × ℕ)) :
    KInv P Rk kA rk (recStep pb L blocks (bitOf fp) st (.batch k t sl true))
        (cexpandG (seedWriter seed0) u ((CRecord.batch k t sl true).map (codeV fp))) ∧
      (∃ e, (recStep pb L blocks (bitOf fp) st (.batch k t sl true)).2.1 = st.2.1 ++ e) ∧
      ∃ e, (recStep pb L blocks (bitOf fp) st (.batch k t sl true)).1 = st.1 ++ e := by
  have hP0 := hI.len
  simp only [recStep, ↓reduceIte]
  set tot := (sl.map fun x => x.2.1).sum with htot
  have hs := pairSub_ok hI.root (st.2.2.1 - tot) tot
  have hse := pairSub_ext st.1 st.2.2.2 (st.2.2.1 - tot) tot
  have hS' : ((u.map (keyOfVal kA)).drop (st.2.2.1 - tot)).take tot = (u.map (keyOfVal kA)).drop (u.length - tot) := by
    rw [hP0]
    exact List.take_of_length_le (by simp; omega)
  rw [hS'] at hs
  obtain ⟨ha, hae⟩ := altRep_ok hs k (bitOf fp t) false
  set pt := altRep (pairSub st.1 st.2.2.2 (st.2.2.1 - tot) tot).1 (pairSub st.1 st.2.2.2 (st.2.2.1 - tot) tot).2 k
    (bitOf fp t) false with hpt
  have he := ext_trans hse (ext_trans hae (pairCat_ext pt.1 st.2.2.2 pt.2))
  have hr := pairCat_ok (hI.root.mono (ext_trans hse hae)) ha
  refine ⟨⟨hI.ports.mono he, hI.repsSrc.mono he, ?_, ?_, hI.count⟩, ⟨[], by simp⟩, he⟩
  · rw [cexpandG, List.map_append, map_keyOfVal_batch_img, flatMap_range_alt]
    simpa using hr
  · rw [cexpandG, List.length_append, hP0]
    simp only [CRecord.map, valPartG, batchPart, ↓reduceIte, List.length_flatMap, List.length_map, List.length_drop,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, List.map_map, Function.comp_def]
    congr 1
    congr 1
    omega

/-- **A batch of a source winner keeps the invariant.** -/
theorem recStep_src_ok {st : KSt} {u : List (ℕ × Bool)} (hI : KInv P Rk kA rk st u) (k t : ℕ)
    (sl : List (ℕ × ℕ × Bool × ℕ)) :
    KInv P Rk kA rk (recStep pb L blocks (bitOf fp) st (.batch k t sl false))
        (cexpandG (seedWriter seed0) u ((CRecord.batch k t sl false).map (codeV fp))) ∧
      (∃ e, (recStep pb L blocks (bitOf fp) st (.batch k t sl false)).2.1 = st.2.1 ++ e) ∧
      ∃ e, (recStep pb L blocks (bitOf fp) st (.batch k t sl false)).1 = st.1 ++ e := by
  have hP0 := hI.len
  simp only [recStep, Bool.false_eq_true, ↓reduceIte]
  have hE := pairEmpty_ok (P := P) (Rk := Rk) st.1
  have hEe := pairEmpty_ext st.1
  obtain ⟨hz, hze⟩ := sliceStep_ok (bitOf fp) sl (pairEmpty st.1) [] (hI.root.mono hEe) hE
  rw [List.nil_append] at hz
  obtain ⟨ha, hae⟩ := altRep_ok hz k (bitOf fp t) true
  set pt := altRep (sl.foldl (sliceStep (bitOf fp) st.2.2.2) (pairEmpty st.1)).1
    (sl.foldl (sliceStep (bitOf fp) st.2.2.2) (pairEmpty st.1)).2 k (bitOf fp t) true with hpt
  have he := ext_trans hEe (ext_trans hze (ext_trans hae (pairCat_ext pt.1 st.2.2.2 pt.2)))
  have hr := pairCat_ok (hI.root.mono (ext_trans hEe (ext_trans hze hae))) ha
  refine ⟨⟨hI.ports.mono he, hI.repsSrc.mono he, ?_, ?_, hI.count⟩, ⟨[], by simp⟩, he⟩
  · rw [cexpandG, List.map_append, map_keyOfVal_batch_src, flatMap_range_rev_alt]
    simpa using hr
  · rw [cexpandG, List.length_append, hP0]
    simp only [CRecord.map, valPartG, batchPart, Bool.false_eq_true, ↓reduceIte, List.length_flatMap,
      List.length_map, length_sliceV, List.length_reverse, List.length_range,
      List.map_const', List.sum_replicate, smul_eq_mul, List.flatMap_map]

/-- **One record keeps the invariant of the reconstruction of the keys**, an isolated interval with its least
coordinates below the length of the target and the number of letters. -/
theorem recStep_ok (hS : SrcFacts P pb L N blocks kA rk) {st : KSt} {u : List (ℕ × Bool)}
    (hI : KInv P Rk kA rk st u) (r : CRecord ℕ)
    (hlow : ∀ w ρ f, r = .iso w ρ f → ∀ o < (if ρ then (w + 1) / 2 else w), u.length + o < L + N)
    (hRk : ∃ rest, Rk = rk (recStep pb L blocks (bitOf fp) st r).2.1 ++ rest) :
    KInv P Rk kA rk (recStep pb L blocks (bitOf fp) st r) (cexpandG (seedWriter seed0) u (r.map (codeV fp))) ∧
      (∃ e, (recStep pb L blocks (bitOf fp) st r).2.1 = st.2.1 ++ e) ∧
      ∃ e, (recStep pb L blocks (bitOf fp) st r).1 = st.1 ++ e := by
  cases r with
  | iso w ρ f => exact recStep_iso_ok fp hS hI w ρ f (hlow w ρ f rfl) hRk
  | move l s ρ f => exact recStep_move_ok fp hI l s ρ f
  | batch k t sl img =>
      cases img
      · exact recStep_src_ok fp hI k t sl
      · exact recStep_img_ok fp hI k t sl

/-- **The intervals of copies only grow.** -/
theorem recStep_reps_ext (bits : ℕ → Bool) (st : KSt) (r : CRecord ℕ) :
    ∃ e, (recStep pb L blocks bits st r).2.1 = st.2.1 ++ e := by
  cases r with
  | iso w ρ f =>
      refine ⟨repIvs blocks (st.2.2.1 + min (if ρ then (w + 1) / 2 else w) (L - st.2.2.1) - L)
        (st.2.2.1 + (if ρ then (w + 1) / 2 else w) - L), ?_⟩
      cases ρ <;> simp [recStep, isoPart, isoLower]
  | move l s ρ f => exact ⟨[], by simp [recStep]⟩
  | batch k t sl img => cases img <;> exact ⟨[], by simp [recStep]⟩

/-- Folding the record step extends the representatives. -/
theorem recFold_reps_ext (bits : ℕ → Bool) : ∀ (rs : List (CRecord ℕ)) (st : KSt),
    ∃ e, (rs.foldl (recStep pb L blocks bits) st).2.1 = st.2.1 ++ e
  | [], st => ⟨[], by simp⟩
  | r :: rs, st => by
      obtain ⟨e1, h1⟩ := recStep_reps_ext (pb := pb) (L := L) (blocks := blocks) bits st r
      obtain ⟨e2, h2⟩ := recFold_reps_ext bits rs (recStep pb L blocks bits st r)
      exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

/-- **The records keep the invariant of the reconstruction of the keys**, every isolated interval with its least
coordinates below the length of the target and the number of letters. -/
theorem recFold_ok (hS : SrcFacts P pb L N blocks kA rk) :
    ∀ (rs : List (CRecord ℕ)) (st : KSt) (u : List (ℕ × Bool)), KInv P Rk kA rk st u →
      (∀ i, ∀ w ρ f, rs[i]? = some (.iso w ρ f) → ∀ o < (if ρ then (w + 1) / 2 else w),
        (((rs.take i).map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u).length + o < L + N) →
      (∃ rest, Rk = rk (rs.foldl (recStep pb L blocks (bitOf fp)) st).2.1 ++ rest) →
      KInv P Rk kA rk (rs.foldl (recStep pb L blocks (bitOf fp)) st)
          ((rs.map (CRecord.map (codeV fp))).foldl (cexpandG (seedWriter seed0)) u) ∧
        ∃ e, (rs.foldl (recStep pb L blocks (bitOf fp)) st).1 = st.1 ++ e
  | [], st, u, hI, _, _ => ⟨hI, [], by simp⟩
  | r :: rs, st, u, hI, hlow, hRk => by
      obtain ⟨e, he⟩ := recFold_reps_ext (pb := pb) (L := L) (blocks := blocks) (bitOf fp) rs
        (recStep pb L blocks (bitOf fp) st r)
      have hRk1 : ∃ rest, Rk = rk (recStep pb L blocks (bitOf fp) st r).2.1 ++ rest := by
        obtain ⟨rest, hrest⟩ := hRk
        refine ⟨rk e ++ rest, ?_⟩
        rw [hrest, List.foldl_cons, he, hS.add, List.append_assoc]
      obtain ⟨hI1, -, hn1⟩ := recStep_ok fp hS hI r (fun w ρ f hr o ho => by
        have := hlow 0 w ρ f (by simp [hr]) o ho
        simpa using this) hRk1
      obtain ⟨hI2, hn2⟩ := recFold_ok hS rs _ _ hI1 (fun i w ρ f hi o ho => by
        have := hlow (i + 1) w ρ f (by simpa using hi) o ho
        simpa [List.take_succ_cons] using this) (by simpa using hRk)
      refine ⟨by simpa using hI2, ext_trans hn1 hn2⟩

end SymPlGH.Record.Direct.OrbitKeys
