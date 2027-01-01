module

public import SymPlGH.Even.Direct.TrackCarriedLeaves
public import SymPlGH.Even.Direct.Cut.CutStartsProgram

/-!
# The positions carried by the leaves of an owner from numbers

Lemmas 14.24, 14.34 and 14.36. Under the flags of the route a leaf of an owner
recipe carries few positions, read off numbers and letter keys (`leafCarriedK`, `passCarriedS_leafK`): a table of list
`1` carries the last letter of its source when it is the transport (it reads its old current, Lemma 14.24) and the
first
letter of its target when its first output starts a strand read by the text; an occurrence carries the letters of its
source and of its target but the leg of a decoder; a cap carries the letter of every cut twice, the second time turned.
Every carried letter is the decorated letter of its letter key (`keyRef`). The members of these positions are read at
the ends of the same letters (`leafReadsK`, `passCarriedReads_leafK`). Over the leaves of an owner, the positions come
leaf by leaf, every leaf from the number of variables of the leaves before it (`passCarriedS_ownerK`,
`passCarriedReads_ownerK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- **The decorated letter of a letter key**: its node, from its first position, in its orientation. -/
def keyRef (k : ℕ × Bool × Bool) : ℕ × ℕ × Bool := (k.1, 0, k.2.1)

/-- The decorated letter of a letter key, turned. -/
def keyRefT (k : ℕ × Bool × Bool) : ℕ × ℕ × Bool := (k.1, 0, !k.2.1)

/-! ## The forms -/

section Forms

variable (listOne : ℕ → Bool) (tl : ℕ) (hf : ℕ → Bool) (occK : ℕ → ℕ → ℕ → Option (ℕ × Bool)) (len : ℕ → ℕ)
  (cutsW : ℕ → List ℕ) (lk : ℕ × ℕ → ℕ × Bool × Bool) (Bo : ℕ)

/-- The positions below `n`, listed below the bound `Bo`. -/
def rangeBelow (n : ℕ) : List ℕ := (List.range Bo).filter fun i => decide (i < n)

/-- **The positions carried by a leaf from numbers**, the variables counted from `o`: at a table of list `1` the last
letter of the source of the transport, then the first letter of the target when its first output is read (`hf`); at
an occurrence (`occK`: the length of the input word of its coupon and whether it is a decoder with a leg) the letters
of its source, then those of its target but the leg, after the variable of the coupon, the positions listed below the
bound `Bo` on the words of the occurrences; at a cap the letter of every cut (`cutsW`), then the same letter
turned. -/
def leafCarriedK : Recipe → ℕ → List ((ℕ × ℕ × Bool) × ℕ)
  | .coupon l s t, o =>
      if listOne l then
        (if l = tl ∧ 0 < len s then [(keyRef (lk (s, len s - 1)), o)] else []) ++
          if hf l = true ∧ 0 < len t then [(keyRef (lk (t, 0)), o + if l = tl then 1 else 0)] else []
      else match occK l s t with
        | some nb => (rangeBelow Bo (len s)).map (fun i => (keyRef (lk (s, i)), o + i)) ++
            (rangeBelow Bo (if nb.2 then len t - 1 else len t)).map fun j => (keyRef (lk (t, j)), o + nb.1 + 1 + j)
        | none => []
  | .identity _, _ => []
  | .cup _, _ => []
  | .cap w, o => (cutsW w).zipIdx.flatMap fun ci =>
      [(keyRef (lk (w, ci.1)), o + ci.2), (keyRefT (lk (w, ci.1)), o + ci.2)]
  | .comp _ _, _ => []
  | .tensor _ _, _ => []

/-- **The members read by the positions carried by a leaf, from numbers**: the ends of the same letters as
`leafCarriedK`, the source letters at their first ends and the target letters at their second ends, both ends of a cut
letter. -/
def leafReadsK : Recipe → List MemberRead
  | .coupon l s t =>
      if listOne l then
        (if l = tl ∧ 0 < len s then [MemberRead.at (.own (s, len s - 1) false) .one] else []) ++
          if hf l = true ∧ 0 < len t then [MemberRead.at (.own (t, 0) true) .one] else []
      else match occK l s t with
        | some nb => (rangeBelow Bo (len s)).map (fun i => MemberRead.at (.own (s, i) false) .one) ++
            (rangeBelow Bo (if nb.2 then len t - 1 else len t)).map fun j => MemberRead.at (.own (t, j) true) .one
        | none => []
  | .identity _ => []
  | .cup _ => []
  | .cap w => (cutsW w).flatMap fun i => [MemberRead.at (.own (w, i) false) .one, MemberRead.at (.own (w, i) true) .one]
  | .comp _ _ => []
  | .tensor _ _ => []

end Forms

/-! ## Lists -/

section Lists

/-- Filtering the range by an indicator of `c` gives `[c]` or nothing. -/
theorem filter_range_single (c : ℕ) (f : ℕ → Bool) :
    ∀ n, (∀ j < n, f j = decide (j = c)) → (List.range n).filter f = if c < n then [c] else []
  | 0, _ => by simp
  | n + 1, h => by
      rw [List.range_succ, List.filter_append, filter_range_single c f n fun j hj => h j (by omega)]
      simp only [List.filter_cons, List.filter_nil, h n (by omega)]
      by_cases hc : c < n
      · have h1 : c < n + 1 := by omega
        have h2 : ¬n = c := by omega
        simp [hc, h1, h2]
      · by_cases hn : n = c
        · subst hn
          simp
        · have h1 : ¬c < n + 1 := by omega
          simp [hc, hn, h1]

/-- Filtering the range by a false predicate gives nothing. -/
theorem filter_range_false (f : ℕ → Bool) (n : ℕ) (h : ∀ j < n, f j = false) : (List.range n).filter f = [] :=
  List.filter_eq_nil_iff.mpr fun j hj => by simp [h j (List.mem_range.mp hj)]

/-- **The positions carried by the readers of flagged segments, one by one.** -/
theorem freshS_eq (base : ℕ) (segsT : List (ℕ × Bool × Bool × ℕ)) (fresh : ℕ → Bool) :
    freshS base segsT fresh = ((List.range segsT.length).filter fresh).mapIdx fun i j =>
      (((segsT.getD j (0, false, false, 0)).1, 0, (segsT.getD j (0, false, false, 0)).2.1), base + i) := by
  rw [← freshCarried_snd [] base segsT (List.replicate segsT.length .one) fresh (by simp), freshCarried_eq,
    List.length_replicate, Nat.min_self]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- Unit references equal to a mapped range have the length of the range. -/
theorem unitRefs_length {l : List (ℕ × Bool × Bool × ℕ)} {n : ℕ} {g : ℕ → ℕ × ℕ × Bool}
    (h : unitRefs l = (List.range n).map g) : l.length = n := by
  simpa [unitRefs] using congrArg List.length h

/-- Unit references equal to a mapped range have the given entries. -/
theorem unitRefs_getD {l : List (ℕ × Bool × Bool × ℕ)} {n : ℕ} {g : ℕ → ℕ × ℕ × Bool}
    (h : unitRefs l = (List.range n).map g) {j : ℕ} (hj : j < n) :
    ((l.getD j (0, false, false, 0)).1, 0, (l.getD j (0, false, false, 0)).2.1) = g j := by
  have hl := unitRefs_length h
  have e := congrArg (fun m => m[j]?) h
  simp only [unitRefs, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem (show j < l.length by omega),
    Option.map_some, Option.some.injEq] at e
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact e

/-- Indexing a mapped range from `o` is mapping with shifted indices. -/
theorem mapIdx_map_range {β : Type} (g : ℕ → β) (n o : ℕ) :
    ((List.range n).map g).mapIdx (fun j x => (x, o + j)) = (List.range n).map fun i => (g i, o + i) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp

/-- Dropping the last entry of a mapped range is the mapped shorter range. -/
theorem dropLast_range_map {β : Type} (g : ℕ → β) (n : ℕ) :
    ((List.range n).map g).dropLast = (List.range (n - 1)).map g :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem_dropLast]

end Lists

/-! ## The flags of the route -/

section Flags

variable {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) {tl : ℕ}
  {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- The fresh flag of a segment of the route at an index `j` in range is set exactly when `j = 0`
    and the head is fresh. -/
theorem segFresh_route (hNT : NT.freshFlags = routeFreshFlags tl coreOf chartL) (l s t j : ℕ)
    (hj : j < (segs t).length) : segFresh NT segs l s t j = (decide (j = 0) && headFresh tl coreOf chartL l) := by
  rw [segFresh, segFlags, hNT, getD_routeFreshFlags]
  simp [hj]

/-- The input fresh flag of a segment of the route at an index `j` in range is set exactly when `l`
    is the transport label and `j` is the last index. -/
theorem segInFresh_route (hIn : NT.inFlags = routeInFlags tl) (l s t j : ℕ) (hj : j < (segs s).length) :
    segInFresh NT segs l s t j = (decide (l = tl) && decide (j + 1 = (segs s).length)) := by
  rw [segInFresh, segInFlags, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp only [Option.map_some, Option.getD_some, hIn]
  by_cases hl : l = tl
  · rw [getD_routeInFlags tl l _ _ j hl hj]
    simp [hl]
  · simp [routeInFlags, hl]

/-- **The fresh outputs of a table under the flags of the route**: its first segment, when its first output is read. -/
theorem freshS_fresh_route (hNT : NT.freshFlags = routeFreshFlags tl coreOf chartL) (base l s t : ℕ) :
    freshS base (segs t) (segFresh NT segs l s t) =
      if headFresh tl coreOf chartL l = true ∧ 0 < (segs t).length then
        [((((segs t).getD 0 (0, false, false, 0)).1, 0, ((segs t).getD 0 (0, false, false, 0)).2.1), base)]
      else [] := by
  rw [freshS_eq]
  by_cases hh : headFresh tl coreOf chartL l = true
  · rw [filter_range_single 0 _ _ fun j hj => by rw [segFresh_route NT segs hNT l s t j hj, hh, Bool.and_true]]
    by_cases h0 : 0 < (segs t).length <;> simp [h0, hh]
  · rw [filter_range_false _ _ fun j hj => by rw [segFresh_route NT segs hNT l s t j hj]; simp [hh]]
    simp [hh]

/-- **The read inputs of a table under the flags of the route**: the last segment of the source of the transport. -/
theorem freshS_in_route (hIn : NT.inFlags = routeInFlags tl) (base l s t : ℕ) :
    freshS base (segs s) (segInFresh NT segs l s t) =
      if l = tl ∧ 0 < (segs s).length then
        [((((segs s).getD ((segs s).length - 1) (0, false, false, 0)).1, 0,
          ((segs s).getD ((segs s).length - 1) (0, false, false, 0)).2.1), base)]
      else [] := by
  rw [freshS_eq]
  by_cases hl : l = tl
  · rw [filter_range_single ((segs s).length - 1) _ _ fun j hj => by
      rw [segInFresh_route NT segs hIn l s t j hj]
      simp only [hl, decide_true, Bool.true_and]
      exact decide_eq_decide.mpr (by omega)]
    by_cases h0 : 0 < (segs s).length
    · have h1 : (segs s).length - 1 < (segs s).length := by omega
      simp [h1, hl, h0]
    · have h1 : ¬(segs s).length - 1 < (segs s).length := by omega
      simp [h1, hl, h0]
  · rw [filter_range_false _ _ fun j hj => by rw [segInFresh_route NT segs hIn l s t j hj]; simp [hl]]
    simp [hl]

/-- The read members of the fresh outputs of a table under the flags of the route. -/
theorem filter_fresh_route (hNT : NT.freshFlags = routeFreshFlags tl coreOf chartL) (l s t : ℕ) :
    (List.range (segs t).length).filter (fun j => segFresh NT segs l s t j) =
      if headFresh tl coreOf chartL l = true ∧ 0 < (segs t).length then [0] else [] := by
  by_cases hh : headFresh tl coreOf chartL l = true
  · rw [filter_range_single 0 _ _ fun j hj => by rw [segFresh_route NT segs hNT l s t j hj, hh, Bool.and_true]]
    by_cases h0 : 0 < (segs t).length <;> simp [h0, hh]
  · rw [filter_range_false _ _ fun j hj => by rw [segFresh_route NT segs hNT l s t j hj]; simp [hh]]
    simp [hh]

/-- The read members of the read inputs of a table under the flags of the route. -/
theorem filter_in_route (hIn : NT.inFlags = routeInFlags tl) (l s t : ℕ) :
    (List.range (segs s).length).filter (fun j => segInFresh NT segs l s t j) =
      if l = tl ∧ 0 < (segs s).length then [(segs s).length - 1] else [] := by
  by_cases hl : l = tl
  · rw [filter_range_single ((segs s).length - 1) _ _ fun j hj => by
      rw [segInFresh_route NT segs hIn l s t j hj]
      simp only [hl, decide_true, Bool.true_and]
      exact decide_eq_decide.mpr (by omega)]
    by_cases h0 : 0 < (segs s).length
    · have h1 : (segs s).length - 1 < (segs s).length := by omega
      simp [h1, hl, h0]
    · have h1 : ¬(segs s).length - 1 < (segs s).length := by omega
      simp [h1, hl, h0]
  · rw [filter_range_false _ _ fun j hj => by rw [segInFresh_route NT segs hIn l s t j hj]; simp [hl]]
    simp [hl]

variable (ws : WordProgram)

/-- **A table off the transport reads no input** under the flags of the route. -/
theorem inReadOf_route_none (hIn : NT.inFlags = routeInFlags tl) {l s t : ℕ} (hl : l ≠ tl) :
    inReadOf NT ws l s t = none := by
  have hany : (pieceInFlags NT ws l s t).any id = false := by
    simp [pieceInFlags, hIn, routeInFlags, hl]
  unfold inReadOf
  cases freshReadOf NT ws l s t with
  | none => rfl
  | some _ => simp [hany]

/-- **The transport reads one variable at its input** under the flags of the route: its old current. -/
theorem inVars_route (hIn : NT.inFlags = routeInFlags tl) {l s t : ℕ} (hl : l = tl)
    (hsome : (inReadOf NT ws l s t).isSome) : inVars NT ws l s t = 1 := by
  obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨-, hany, htl⟩ := inReadOf_some hri
  have hpl : (pieceInFlags NT ws l s t).length = (spinePieces ws s).length := by simp [pieceInFlags]
  have hv : inVars NT ws l s t = nVars ri := by simp [inVars, hri]
  rw [hv, nVars_freshRead NT.readLetter ws _ _ ri hpl htl, length_freshOffsets, List.length_map]
  have hpos : 0 < (spinePieces ws s).length := by
    rw [← hpl]
    rcases h : pieceInFlags NT ws l s t with _ | ⟨x, xs⟩
    · rw [h] at hany
      simp at hany
    · simp
  rw [filter_range_single ((spinePieces ws s).length - 1) _ _ fun j hj => by
    have e : (pieceInFlags NT ws l s t).getD j false =
        (NT.inFlags l (spinePieces ws s).length (spinePieces ws t).length).getD j false := by
      rw [pieceInFlags, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    rw [e, hIn, getD_routeInFlags tl l _ _ j hl hj]
    exact decide_eq_decide.mpr (by omega)]
  have h1 : (spinePieces ws s).length - 1 < (spinePieces ws s).length := by omega
  simp [h1]

/-- The variables of the readers of the read inputs of a table under the flags of the route: one at the transport. -/
theorem inVars_route_eq (hIn : NT.inFlags = routeInFlags tl) {l s t : ℕ}
    (hTL : l = tl → (inReadOf NT ws l s t).isSome) : inVars NT ws l s t = if l = tl then 1 else 0 := by
  by_cases hl : l = tl
  · rw [ite_eq_left hl, inVars_route NT ws hIn hl (hTL hl)]
  · rw [ite_eq_right hl, inVars_of_none (inReadOf_route_none NT ws hIn hl)]

end Flags

/-! ## The leaves -/

section Leaf

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) {tl : ℕ}
  {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool} (listOne : ℕ → Bool) (hf : ℕ → Bool)
  (occK : ℕ → ℕ → ℕ → Option (ℕ × Bool)) (len : ℕ → ℕ) (cutsW : ℕ → List ℕ) (lk : ℕ × ℕ → ℕ × Bool × Bool)
  (Bo : ℕ)

/-- **The positions carried by a leaf are read off numbers and letter keys** (Lemmas 14.24, 14.34 and 14.36), under the
flags of the route: the segments of its words are their letters with their keys, the transport reads its input, the
occurrences are those of the words, and the cuts are the letters `cutsW` of the cap word. -/
theorem passCarriedS_leafK (hNT : NT.freshFlags = routeFreshFlags tl coreOf chartL)
    (hIn : NT.inFlags = routeInFlags tl) (hL : ∀ l, listOne l = NT.listOne l)
    (hhf : ∀ l, hf l = headFresh tl coreOf chartL l) {r e : Recipe} (he : e ∈ leavesOf r)
    (hseg : ∀ a ∈ e.addresses, unitRefs (segs (ra a)) = (List.range (len a)).map fun i => keyRef (lk (a, i)))
    (hTL : ∀ l s t, e = .coupon l s t → NT.listOne l = true → l = tl → (inReadOf NT ws l (ra s) (ra t)).isSome)
    (hocc : ∀ l s t, e = .coupon l s t → NT.listOne l = false → occK l s t =
      (NT.occOf l (ws.word (ra s)) (ws.word (ra t))).map fun k =>
        ((R.signature.input k).length, (decoderLeg NT ws l (ra t) k).isSome))
    (hbo : ∀ l s t, e = .coupon l s t → NT.listOne l = false →
      (NT.occOf l (ws.word (ra s)) (ws.word (ra t))).isSome → len s ≤ Bo ∧ len t ≤ Bo)
    (hcut : ∀ w, e = .cap w → (cutsAt w).map Prod.fst = cutsW w ∧ ∀ c ∈ cutsAt w, c.1 < len w) (o : ℕ) :
    passCarriedS NT ws ra cutsAt segs e o = leafCarriedK listOne tl hf occK len cutsW lk Bo e o := by
  cases e with
  | coupon l s t =>
      have hs := hseg s (by simp [Expr.addresses])
      have ht := hseg t (by simp [Expr.addresses])
      have hls := unitRefs_length hs
      have hlt := unitRefs_length ht
      by_cases h1 : NT.listOne l = true
      · have h1' : listOne l = true := (hL l).trans h1
        simp only [passCarriedS, leafCarriedK, h1, h1', ↓reduceIte]
        rw [inVars_route_eq NT ws hIn (hTL l s t rfl h1), freshS_fresh_route NT segs hNT, hlt, ← hhf]
        congr 1
        · by_cases hl : l = tl
          · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp (hTL l s t rfl h1 hl)
            rw [hri]
            simp only []
            rw [freshS_in_route NT segs hIn, hls]
            by_cases h0 : 0 < len s
            · rw [ite_eq_left ⟨hl, h0⟩, ite_eq_left ⟨hl, h0⟩, unitRefs_getD hs (by omega)]
            · rw [ite_eq_right (fun h => h0 h.2), ite_eq_right (fun h => h0 h.2)]
          · rw [inReadOf_route_none NT ws hIn hl, ite_eq_right (fun h => hl h.1)]
        · by_cases h0 : hf l = true ∧ 0 < len t
          · rw [ite_eq_left h0, ite_eq_left h0, unitRefs_getD ht h0.2]
          · rw [ite_eq_right h0, ite_eq_right h0]
      · have h1f : NT.listOne l = false := by simpa using h1
        have h1' : listOne l = false := (hL l).trans h1f
        simp only [passCarriedS, leafCarriedK, h1f, h1', Bool.false_eq_true, ↓reduceIte]
        rw [hocc l s t rfl h1f]
        cases hk : NT.occOf l (ws.word (ra s)) (ws.word (ra t)) with
        | none => rfl
        | some k =>
            obtain ⟨hbs, hbt⟩ := hbo l s t rfl h1f (by rw [hk]; rfl)
            simp only [Option.map_some, rangeBelow]
            rw [filter_range_lt hbs, hs, mapIdx_map_range]
            congr 1
            cases hd : decoderLeg NT ws l (ra t) k with
            | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                rw [filter_range_lt hbt, ht, mapIdx_map_range]
            | some _ =>
                simp only [Option.isSome_some, ↓reduceIte]
                rw [filter_range_lt (by omega), show unitRefs (segs (ra t)).dropLast = (unitRefs (segs (ra t))).dropLast
                  from List.map_dropLast, ht, dropLast_range_map, mapIdx_map_range]
  | identity _ => rfl
  | cup _ => rfl
  | cap w =>
      obtain ⟨hc1, hc2⟩ := hcut w rfl
      have hw := hseg w (by simp [Expr.addresses])
      simp only [passCarriedS, leafCarriedK]
      rw [← hc1, List.zipIdx_map, List.flatMap_map]
      refine List.flatMap_congr fun ci hci => ?_
      have hlt : ci.1.1 < len w := hc2 ci.1 (List.fst_mem_of_mem_zipIdx hci)
      have hg := unitRefs_getD hw hlt
      simp only [Prod.map_fst, Prod.map_snd, id_eq]
      rw [hg]
      have h1 : ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1 = (lk (w, ci.1.1)).1 :=
        congrArg Prod.fst hg
      have h2 : ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 = (lk (w, ci.1.1)).2.1 :=
        congrArg (fun x => x.2.2) hg
      rw [h1, h2]
      rfl
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

/-- **The members of a layer of one-letter segments**: one per segment, at the end `b` of its letter. -/
theorem layerReads_range (Dd : ReplayDeco) (p : MacroState) (w a : ℕ) (b : Bool) (n : ℕ)
    (hn : n ≤ (Dd.segsAt p a).length) (hu : ∀ σ ∈ Dd.segsAt p a, (Dd.prog p).len σ.1 = 1) :
    layerReads Dd p w a b n = (List.range n).map fun j => MemberRead.at (.own (w, j) b) .one := by
  unfold layerReads
  rw [layerReads_unit Dd p w b _ 0 fun σ hσ => hu σ (List.mem_of_mem_take hσ), List.length_take,
    Nat.min_eq_left hn, ← List.range_eq_range']

/-- **The members read by the positions carried by a leaf are read off numbers** (Lemmas 14.24 and 14.36), under the
flags of the route: the segments of its words are one letter each, as many as `len`, the transport reads its input,
the occurrences are those of the words, and the cuts are the letters `cutsW` of the cap word. -/
theorem passCarriedReads_leafK (Dd : ReplayDeco) (p : MacroState)
    (hNT : NT.freshFlags = routeFreshFlags tl coreOf chartL)
    (hIn : NT.inFlags = routeInFlags tl) (hL : ∀ l, listOne l = NT.listOne l)
    (hhf : ∀ l, hf l = headFresh tl coreOf chartL l) {r e : Recipe} (he : e ∈ leavesOf r)
    (hlen : ∀ a ∈ e.addresses, (Dd.segsAt p (Dd.raOf p a)).length = len a)
    (hunit : ∀ a ∈ e.addresses, ∀ σ ∈ Dd.segsAt p (Dd.raOf p a), (Dd.prog p).len σ.1 = 1)
    (hTL : ∀ l s t, e = .coupon l s t → NT.listOne l = true → l = tl →
      (inReadOf NT (Dd.words p) l (Dd.raOf p s) (Dd.raOf p t)).isSome)
    (hocc : ∀ l s t, e = .coupon l s t → NT.listOne l = false → occK l s t =
      (NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t))).map fun k =>
        ((R.signature.input k).length, (decoderLeg NT (Dd.words p) l (Dd.raOf p t) k).isSome))
    (hbo : ∀ l s t, e = .coupon l s t → NT.listOne l = false →
      (NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t))).isSome →
        len s ≤ Bo ∧ len t ≤ Bo)
    (hcut : ∀ w, e = .cap w → (Dd.cutsAt p w).map Prod.fst = cutsW w) :
    passCarriedReads NT Dd p e = leafReadsK listOne tl hf occK len cutsW Bo e := by
  cases e with
  | coupon l s t =>
      have hls := hlen s (by simp [Expr.addresses])
      have hlt := hlen t (by simp [Expr.addresses])
      by_cases h1 : NT.listOne l = true
      · have h1' : listOne l = true := (hL l).trans h1
        simp only [passCarriedReads, leafReadsK, h1, h1', ↓reduceIte]
        rw [filter_fresh_route NT (Dd.segsAt p) hNT, hlt, ← hhf]
        congr 1
        · by_cases hl : l = tl
          · obtain ⟨ri, hri⟩ := Option.isSome_iff_exists.mp (hTL l s t rfl h1 hl)
            rw [hri]
            simp only []
            rw [filter_in_route NT (Dd.segsAt p) hIn, hls]
            by_cases h0 : 0 < len s
            · rw [ite_eq_left ⟨hl, h0⟩, ite_eq_left ⟨hl, h0⟩]
              rfl
            · rw [ite_eq_right (fun h => h0 h.2), ite_eq_right (fun h => h0 h.2)]
              rfl
          · rw [inReadOf_route_none NT (Dd.words p) hIn hl, ite_eq_right (fun h => hl h.1)]
        · by_cases h0 : hf l = true ∧ 0 < len t
          · rw [ite_eq_left h0, ite_eq_left h0]
            rfl
          · rw [ite_eq_right h0, ite_eq_right h0]
            rfl
      · have h1f : NT.listOne l = false := by simpa using h1
        have h1' : listOne l = false := (hL l).trans h1f
        simp only [passCarriedReads, leafReadsK, h1f, h1', Bool.false_eq_true, ↓reduceIte]
        rw [hocc l s t rfl h1f]
        have hus := hunit s (by simp [Expr.addresses])
        have hut := hunit t (by simp [Expr.addresses])
        cases hk : NT.occOf l ((Dd.words p).word (Dd.raOf p s)) ((Dd.words p).word (Dd.raOf p t)) with
        | none => rfl
        | some k =>
            obtain ⟨hbs, hbt⟩ := hbo l s t rfl h1f (by rw [hk]; rfl)
            simp only [Option.map_some, rangeBelow]
            rw [layerReads_range Dd p s _ false _ le_rfl hus, hls, filter_range_lt hbs]
            congr 1
            cases hd : decoderLeg NT (Dd.words p) l (Dd.raOf p t) k with
            | none =>
                simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                rw [layerReads_range Dd p t _ true _ le_rfl hut, hlt, filter_range_lt hbt]
            | some _ =>
                simp only [Option.isSome_some, ↓reduceIte]
                rw [layerReads_range Dd p t _ true _ (Nat.sub_le _ _) hut, hlt, filter_range_lt (by omega)]
  | identity _ => rfl
  | cup _ => rfl
  | cap w =>
      simp only [passCarriedReads, leafReadsK]
      rw [← hcut w rfl, List.flatMap_map]
  | comp f g => exact absurd he not_comp_mem_leavesOf
  | tensor f g => exact absurd he not_tensor_mem_leavesOf

end Leaf

/-! ## The owners -/

section Owner

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (tl : ℕ)
  (listOne : ℕ → Bool) (hf : ℕ → Bool) (occK : ℕ → ℕ → ℕ → Option (ℕ × Bool)) (len : ℕ → ℕ)
  (cutsW : ℕ → List ℕ) (lk : ℕ × ℕ → ℕ × Bool × Bool) (Bo : ℕ)

/-- **The positions carried by an owner recipe from numbers**, leaf by leaf, every leaf from the number of variables
of the expressions of the leaves before it, when every leaf carries its positions from numbers. -/
theorem passCarriedS_ownerK (r : Recipe)
    (h : ∀ e ∈ leavesOf r, ∀ o,
      passCarriedS NT ws ra cutsAt segs e o = leafCarriedK listOne tl hf occK len cutsW lk Bo e o) (o : ℕ) :
    passCarriedS NT ws ra cutsAt segs r o =
      (withOffs (fun e => nVars (recipeC NT ws ra cutsAt e)) (leavesOf r) o).flatMap fun eo =>
        leafCarriedK listOne tl hf occK len cutsW lk Bo eo.1 eo.2 := by
  rw [passCarriedS_leaves]
  exact List.flatMap_congr fun eo heo => h eo.1 (fst_mem_withOffs heo) eo.2

/-- **The members read by the positions carried by an owner recipe from numbers**, leaf by leaf. -/
theorem passCarriedReads_ownerK (Dd : ReplayDeco) (p : MacroState) (r : Recipe)
    (h : ∀ e ∈ leavesOf r, passCarriedReads NT Dd p e = leafReadsK listOne tl hf occK len cutsW Bo e) :
    passCarriedReads NT Dd p r = (leavesOf r).flatMap (leafReadsK listOne tl hf occK len cutsW Bo) := by
  rw [passCarriedReads_leaves]
  exact List.flatMap_congr h

end Owner

end CutGraph

end SymPlGH.Record.Direct
