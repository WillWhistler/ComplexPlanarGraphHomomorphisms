module

public import SymPlGH.Paper.RealHadamard.PrefixSumsTransferPairingWeight

/-!
# Colour lists and recoded words, in polynomial time

For Lemma 49.4: the recoding, with Theorem 48.2. Every colour of a shore has a record: its
grid word, the `q + 1` digits of its core label and the `l + r + 1` digits of its index in its
class (`colourRecord`); distinct colours have distinct records. The records of the colours of a
shore form a fixed table (`recordTable`).

From the colour lists of a colouring (left vertices, then right vertices, in vertex order) and the
two reading orders, the recoded word is assembled from the records of the colours
(`encodeLists`, `encodeLists_flatRecords`). Conversely, the record of every vertex is read off a
recoded word at the positions of the vertex in the three stages, and its colour is the position of
the record in the table of its shore (`decodeLists`, `decodeLists_sortedCode`). Both maps are
structured programs (`sortedEncodeProgram`, `sortedDecodeProgram`), given programs for the two orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

variable {l r e q : ℕ}

/-! ### Records of colours -/

section Records

variable {n : ℕ}

/-- The record of a colour: its grid word, the digits of its core label and the `bI` digits of its
index in its class. -/
def colourRecord (S : ShoreLabels n e q) (bI : ℕ) (x : Fin n) : List Bool :=
  List.ofFn (S.word x) ++ (digits (q + 1) (S.label x) ++ digits bI (S.index x))

/-- The records of all colours of a shore, in colour order. -/
def recordTable (S : ShoreLabels n e q) (bI : ℕ) : List (List Bool) := List.ofFn (colourRecord S bI)

theorem colourRecord_injective (S : ShoreLabels n e q) {bI : ℕ} (hn : n < 2 ^ bI) :
    Function.Injective (colourRecord S bI) := by
  intro x y h
  unfold colourRecord at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp)
  have hq : ∀ z : Fin n, (S.label z : ℕ) < 2 ^ (q + 1) := fun z =>
    lt_of_lt_of_le (S.label z).2 ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hi : ∀ z : Fin n, S.index z < 2 ^ bI := fun z => (fibreIndex_lt S.key z).trans hn
  exact S.eq_of_eq (List.ofFn_inj.mp h1) (Fin.ext (digits_injective (hq x) (hq y) h3))
    (digits_injective (hi x) (hi y) h4)

theorem idxOf_recordTable (S : ShoreLabels n e q) {bI : ℕ} (hn : n < 2 ^ bI) (x : Fin n) :
    (recordTable S bI).idxOf (colourRecord S bI x) = x.val := by
  have hnd : (recordTable S bI).Nodup := List.nodup_ofFn.mpr (colourRecord_injective S hn)
  have hx : x.val < (recordTable S bI).length := by simp [recordTable]
  have := hnd.idxOf_getElem x.val hx
  simpa [recordTable] using this

theorem getD_recordTable (S : ShoreLabels n e q) (bI : ℕ) (x : Fin n) :
    (recordTable S bI)[x.val]?.getD [] = colourRecord S bI x := by
  simp [recordTable]

end Records

/-! ### Flat records -/

/-- The records of the vertices of a colouring given by its colour lists: the left vertices, then
the right vertices. -/
def flatRecords (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (bI : ℕ) (cl cr : List ℕ) :
    List (List Bool) :=
  cl.map (fun c => (recordTable SL bI)[c]?.getD []) ++ cr.map (fun c => (recordTable SR bI)[c]?.getD [])

theorem flatInfo_eq_getElem {α : Type} {nL nR : ℕ} (f : Fin nL → α) (g : Fin nR → α) (d : α) {v : ℕ}
    (hv : v < nL + nR) :
    flatInfo f g d v = (List.ofFn f ++ List.ofFn g)[v]'(by simpa using hv) := by
  by_cases h : v < nL
  · have := flatInfo_left f g d ⟨v, h⟩
    simp only at this
    rw [this, List.getElem_append_left (by simpa using h)]
    simp
  · have := flatInfo_right f g d ⟨v - nL, by omega⟩
    simp only [show nL + (v - nL) = v by omega] at this
    rw [this, List.getElem_append_right (by simpa using h)]
    simp

theorem flatRecords_colourList (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (bI : ℕ) {nL nR : ℕ}
    (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) :
    flatRecords SL SR bI (Witnesses.colourList σL) (Witnesses.colourList σR) =
      (List.range (nL + nR)).map
        (flatInfo (fun i => colourRecord SL bI (σL i)) (fun j => colourRecord SR bI (σR j)) []) := by
  have h1 : flatRecords SL SR bI (Witnesses.colourList σL) (Witnesses.colourList σR) =
      List.ofFn (fun i => colourRecord SL bI (σL i)) ++ List.ofFn (fun j => colourRecord SR bI (σR j)) := by
    simp only [flatRecords, Witnesses.colourList, List.map_ofFn, Function.comp_def, getD_recordTable]
  rw [h1]
  refine List.ext_getElem (by simp) fun v hv1 hv2 => ?_
  rw [List.getElem_map, List.getElem_range, flatInfo_eq_getElem _ _ _ (by simpa using hv2)]

/-- **The record of a vertex** of a colouring: the word, the label digits and the index digits of
its colour. -/
theorem flatInfo_colourRecord (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (bI : ℕ) {nL nR : ℕ}
    (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) {v : ℕ} (hv : v < nL + nR) :
    flatInfo (fun i => colourRecord SL bI (σL i)) (fun j => colourRecord SR bI (σR j)) [] v =
      List.ofFn (flatInfo (fun i => SL.word (σL i)) (fun j => SR.word (σR j)) (fun _ => false) v) ++
        (digits (q + 1) (flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0 v) ++
          digits bI (flatInfo (fun i => SL.index (σL i)) (fun j => SR.index (σR j)) 0 v)) := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin (nL + nR), w.val = v := ⟨⟨v, hv⟩, rfl⟩
  induction w using Fin.addCases with
  | left i =>
    simp only [Fin.val_castAdd, flatInfo_left]
    rfl
  | right j =>
    simp only [Fin.val_natAdd, flatInfo_right]
    rfl

/-! ### Encoding -/

/-- **The recoded word from the records of the vertices**: the word bits axis by axis in the order
`orderW`, the label digits in the order `orderC`, then the index digits in vertex order. -/
def encodeLists (e q : ℕ) (orderW orderC : List ℕ) (R : List (List Bool)) : List Bool :=
  ((List.finRange e).flatMap fun ν => orderW.map fun v => (R[v]?.getD [])[ν.val]?.getD false) ++
    orderC.flatMap (fun v => ((R[v]?.getD []).drop e).take (q + 1)) ++
      R.flatMap (fun x => x.drop (e + (q + 1)))

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {N v : ℕ} (hv : v < N) :
    ((List.range N).map f)[v]?.getD d = f v := by
  simp [hv]

/-- **Encoding the colour lists of a colouring gives its recoded word**, when both orders list
vertices only. -/
theorem encodeLists_flatRecords (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    {orderW orderC : List ℕ} (hW : ∀ v ∈ orderW, v < nL + nR) (hC : ∀ v ∈ orderC, v < nL + nR)
    (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) :
    encodeLists e q orderW orderC
        (flatRecords SL SR (l + r + 1) (Witnesses.colourList σL) (Witnesses.colourList σR)) =
      sortedCode SL SR orderW orderC σL σR := by
  rw [flatRecords_colourList]
  unfold encodeLists sortedCode
  rw [recodeWord_eq]
  unfold wordPart labelPart indexPart
  congr 1
  · congr 1
    · refine List.flatMap_congr fun ν _ => List.map_congr_left fun v hv => ?_
      rw [getD_map_range _ _ (hW v hv), flatInfo_colourRecord SL SR _ σL σR (hW v hv),
        List.getElem?_append_left (by simp)]
      simp
    · refine List.flatMap_congr fun v hv => ?_
      rw [getD_map_range _ _ (hC v hv), flatInfo_colourRecord SL SR _ σL σR (hC v hv),
        List.drop_left' (by simp), List.take_left' (by simp)]
  · rw [List.flatMap_map]
    refine List.flatMap_congr fun v hv => ?_
    rw [flatInfo_colourRecord SL SR _ σL σR (List.mem_range.mp hv),
      ← List.drop_drop, List.drop_left' (by simp), List.drop_left' (by simp)]

/-! ### Decoding -/

/-- The record of vertex `v` read off a node `u`: the word bit of every axis at the position of `v`
in `orderW`, the label block at the position of `v` in `orderC`, and the index block of `v`. -/
def decodeKey (e q bI N : ℕ) (orderW orderC : List ℕ) (u : List Bool) (v : ℕ) : List Bool :=
  List.ofFn (fun ν : Fin e => u[ν.val * N + orderW.idxOf v]?.getD false) ++
    ((u.drop (e * N + orderC.idxOf v * (q + 1))).take (q + 1) ++
      (u.drop (e * N + N * (q + 1) + v * bI)).take bI)

/-- **The colour lists read off a node**: the position of the record of every vertex in the table
of its shore. -/
def decodeLists (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (nL nR : ℕ) (orderW orderC : List ℕ)
    (u : List Bool) : List ℕ × List ℕ :=
  ((List.range nL).map fun v =>
      (recordTable SL (l + r + 1)).idxOf (decodeKey e q (l + r + 1) (nL + nR) orderW orderC u v),
    (List.range nR).map fun j =>
      (recordTable SR (l + r + 1)).idxOf (decodeKey e q (l + r + 1) (nL + nR) orderW orderC u (nL + j)))

theorem decodeKey_sortedCode (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    {orderW orderC : List ℕ} (hW : orderW.Perm (List.range (nL + nR)))
    (hC : orderC.Perm (List.range (nL + nR))) (σL : Fin nL → Fin l) (σR : Fin nR → Fin r)
    {v : ℕ} (hv : v < nL + nR) :
    decodeKey e q (l + r + 1) (nL + nR) orderW orderC (sortedCode SL SR orderW orderC σL σR) v =
      flatInfo (fun i => colourRecord SL (l + r + 1) (σL i))
        (fun j => colourRecord SR (l + r + 1) (σR j)) [] v := by
  rw [flatInfo_colourRecord SL SR _ σL σR hv]
  unfold decodeKey sortedCode
  rw [recodeWord_eq, List.append_assoc]
  set N := nL + nR with hN
  have hlW : orderW.length = N := by rw [hW.length_eq, List.length_range]
  have hlC : orderC.length = N := by rw [hC.length_eq, List.length_range]
  set wv := flatInfo (fun i => SL.word (σL i)) (fun j => SR.word (σR j)) (fun _ => false) with hwv
  set lv := flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0 with hlv
  set iv := flatInfo (fun i => SL.index (σL i)) (fun j => SR.index (σR j)) 0 with hiv
  have hWl := length_wordPart hlW wv
  have hLl := length_labelPart hlC (bC := q + 1) lv
  have hIl := length_indexPart N (l + r + 1) iv
  have hpW := idxOf_lt_of_perm hW hv
  have hpC := idxOf_lt_of_perm hC hv
  congr 1
  · refine List.ofFn_inj.mpr (funext fun ν => ?_)
    have hk : ν.val * N + orderW.idxOf v < e * N := by
      have : ν.val * N + N ≤ e * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ν.2
      omega
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some,
      getElem_wordPart hlW wv ν _ hpW, List.getElem_idxOf]
  · congr 1
    · rw [← List.drop_drop, List.drop_left' hWl]
      change chunkOf (q + 1) (labelPart (q + 1) orderC lv ++ indexPart N (l + r + 1) iv)
        (orderC.idxOf v) = _
      rw [← chunkOf_of_prefix (List.prefix_append _ _) (by rw [hLl]; exact Nat.mul_le_mul_right _ hpC)]
      unfold labelPart
      rw [chunkOf_flatMap (fun v => digits (q + 1) (lv v)) (fun v => length_digits _ _) orderC _
        (by omega), List.getElem_idxOf]
    · rw [← List.drop_drop, ← List.drop_drop, List.drop_left' hWl, List.drop_left' hLl]
      change chunkOf (l + r + 1) (indexPart N (l + r + 1) iv) v = _
      unfold indexPart
      rw [chunkOf_flatMap (fun v => digits (l + r + 1) (iv v)) (fun v => length_digits _ _) _ _
        (by simpa using hv), List.getElem_range]

/-- **Decoding the recoded word of a colouring gives its colour lists**, when both orders list
every vertex once. -/
theorem decodeLists_sortedCode (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    {orderW orderC : List ℕ} (hW : orderW.Perm (List.range (nL + nR)))
    (hC : orderC.Perm (List.range (nL + nR))) (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) :
    decodeLists SL SR nL nR orderW orderC (sortedCode SL SR orderW orderC σL σR) =
      (Witnesses.colourList σL, Witnesses.colourList σR) := by
  have hl : l < 2 ^ (l + r + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  have hr : r < 2 ^ (l + r + 1) := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) (by omega))
  refine Prod.ext (List.ext_getElem (by simp [decodeLists, Witnesses.colourList]) fun i h1 h2 => ?_)
    (List.ext_getElem (by simp [decodeLists, Witnesses.colourList]) fun j h1 h2 => ?_)
  · have hi : i < nL := by simpa [Witnesses.colourList] using h2
    simp only [decodeLists, List.getElem_map, List.getElem_range, Witnesses.colourList,
      List.getElem_ofFn]
    rw [decodeKey_sortedCode SL SR hW hC σL σR (by omega)]
    have := flatInfo_left (fun i => colourRecord SL (l + r + 1) (σL i))
      (fun j => colourRecord SR (l + r + 1) (σR j)) [] ⟨i, hi⟩
    simp only at this
    rw [this, idxOf_recordTable SL hl]
  · have hj : j < nR := by simpa [Witnesses.colourList] using h2
    simp only [decodeLists, List.getElem_map, List.getElem_range, Witnesses.colourList,
      List.getElem_ofFn]
    rw [decodeKey_sortedCode SL SR hW hC σL σR (by omega)]
    have := flatInfo_right (fun i => colourRecord SL (l + r + 1) (σL i))
      (fun j => colourRecord SR (l + r + 1) (σR j)) [] ⟨j, hj⟩
    simp only at this
    rw [this, idxOf_recordTable SR hr]

/-! ### The programs -/

abbrev PrefixSumsTransferPairingCode.Nb := natBitEncoding
open PrefixSumsTransferPairingCode
abbrev PrefixSumsTransferPairingCode.Bb := boolBitEncoding
abbrev PrefixSumsTransferPairingCode.Ub := unaryNatBitEncoding
abbrev Lb {α : Type} (a : BitEncoding α) := listBitEncoding a
abbrev PrefixSumsTransferPairingCode.Pb {α β : Type} (a : BitEncoding α) (b : BitEncoding β) := prodBitEncoding a b

/-- Looking a colour up in a fixed table of records. -/
def recordLookup (T : List (List Bool)) : Program ℕ (List Bool) Nb (Lb Bb) :=
  (selectFramedListGetD (Lb Bb) []).comp ((Program.identity Nb).fanout (constant Nb (Lb (Lb Bb)) T))

theorem recordLookup_run (T : List (List Bool)) (c : ℕ) : (recordLookup T).run c = T[c]?.getD [] := rfl

section Programs

variable (SL : ShoreLabels l e q) (SR : ShoreLabels r e q)
  (oW oC : Program PlaneInput (List ℕ) publicInputBits (Lb Nb))

/-- **The encoding program**: from an input and a native witness, the recoded word of its colour
lists in the orders computed by `oW` and `oC`, with the same rank. -/
def sortedEncodeProgram :
    Program (PlaneInput × ((List ℕ × List ℕ) × ℕ)) (List Bool × ℕ)
      (Pb publicInputBits sortedWitnessBits) Witnesses.witnessBits := by
  let IE := Pb publicInputBits sortedWitnessBits
  let RB := Lb (Lb Bb)
  let gP := projectFirst publicInputBits sortedWitnessBits
  let wP := projectSecond publicInputBits sortedWitnessBits
  let lists := (projectFirst (Pb (Lb Nb) (Lb Nb)) Nb).comp wP
  let rk := (projectSecond (Pb (Lb Nb) (Lb Nb)) Nb).comp wP
  let cl := (projectFirst (Lb Nb) (Lb Nb)).comp lists
  let cr := (projectSecond (Lb Nb) (Lb Nb)).comp lists
  let R : Program _ (List (List Bool)) IE RB := (appendFramedList (Lb Bb)).comp
    (((mapFramedList (recordLookup (recordTable SL (l + r + 1)))).comp cl).fanout
      ((mapFramedList (recordLookup (recordTable SR (l + r + 1)))).comp cr))
  let recAt : Program (ℕ × List (List Bool)) (List Bool) (Pb Nb RB) (Lb Bb) :=
    selectFramedListGetD (Lb Bb) []
  let bitClient (ν : ℕ) : Program (ℕ × List (List Bool)) Bool (Pb Nb RB) Bb :=
    (selectFramedListGetD Bb false).comp ((constant (Pb Nb RB) Nb ν).fanout recAt)
  let row (ν : ℕ) : Program _ (List Bool) IE (Lb Bb) :=
    (mapFramedList (bitClient ν)).comp ((attachRetainedToFramedList Nb RB).comp ((oW.comp gP).fanout R))
  let part1 := (flattenFramedList Bb).comp
    (listFixedPrograms IE (Lb Bb) ((List.finRange e).map fun ν => row ν.val))
  let labClient : Program (ℕ × List (List Bool)) (List Bool) (Pb Nb RB) (Lb Bb) :=
    (takeFramedList Bb).comp ((constant (Pb Nb RB) Nb (q + 1)).fanout
      ((dropVariableFramedList Bb).comp ((constant (Pb Nb RB) Nb e).fanout recAt)))
  let part2 := (flattenFramedList Bb).comp ((mapFramedList labClient).comp
    ((attachRetainedToFramedList Nb RB).comp ((oC.comp gP).fanout R)))
  let idxClient : Program (List Bool) (List Bool) (Lb Bb) (Lb Bb) :=
    (dropVariableFramedList Bb).comp ((constant (Lb Bb) Nb (e + (q + 1))).fanout
      (Program.identity (Lb Bb)))
  let part3 := (flattenFramedList Bb).comp ((mapFramedList idxClient).comp R)
  let code := (appendFramedList Bb).comp (((appendFramedList Bb).comp (part1.fanout part2)).fanout part3)
  exact code.fanout rk

theorem sortedEncodeProgram_run (g : PlaneInput) (cl cr : List ℕ) (k : ℕ) :
    (sortedEncodeProgram SL SR oW oC).run (g, ((cl, cr), k)) =
      (encodeLists e q (oW.run g) (oC.run g) (flatRecords SL SR (l + r + 1) cl cr), k) := by
  simp only [sortedEncodeProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, appendFramedList_run, flattenFramedList_run, listFixedPrograms_run,
    mapFramedList_run, attachRetainedToFramedList_run, selectFramedListGetD_run, constant_run,
    takeFramedList_run, dropVariableFramedList_run,
    List.map_map, encodeLists, flatRecords, List.flatMap, Function.comp_def]
  rfl

/-- **The decoding program**: from an input and a node with a rank, the colour lists read off the
node in the orders computed by `oW` and `oC`, with the same rank. -/
def sortedDecodeProgram :
    Program (PlaneInput × (List Bool × ℕ)) ((List ℕ × List ℕ) × ℕ)
      (Pb publicInputBits Witnesses.witnessBits) sortedWitnessBits := by
  let IE := Pb publicInputBits Witnesses.witnessBits
  let CE := Pb (Lb Bb) (Pb (Lb Nb) (Pb (Lb Nb) Nb))
  let gP := projectFirst publicInputBits Witnesses.witnessBits
  let wP := projectSecond publicInputBits Witnesses.witnessBits
  let uP := (projectFirst (Lb Bb) Nb).comp wP
  let rP := (projectSecond (Lb Bb) Nb).comp wP
  let rows := OneClassIsingGrid.unaryDegreeRowsProgram.comp gP
  let leftRows := (projectFirst (Lb Ub) (Lb Ub)).comp rows
  let rightRows := (projectSecond (Lb Ub) (Lb Ub)).comp rows
  let nLb := (lengthFramedList Ub).comp leftRows
  let nRb := (lengthFramedList Ub).comp rightRows
  let nLu := (framedListLengthUnary Ub).comp leftRows
  let nRu := (framedListLengthUnary Ub).comp rightRows
  let ctx : Program _ (List Bool × (List ℕ × (List ℕ × ℕ))) IE CE :=
    uP.fanout ((oW.comp gP).fanout ((oC.comp gP).fanout (add.comp (nLb.fanout nRb))))
  let KE := Pb Nb CE
  let vP := projectFirst Nb CE
  let cP := projectSecond Nb CE
  let uu := (projectFirst (Lb Bb) (Pb (Lb Nb) (Pb (Lb Nb) Nb))).comp cP
  let rest := (projectSecond (Lb Bb) (Pb (Lb Nb) (Pb (Lb Nb) Nb))).comp cP
  let ow := (projectFirst (Lb Nb) (Pb (Lb Nb) Nb)).comp rest
  let rest2 := (projectSecond (Lb Nb) (Pb (Lb Nb) Nb)).comp rest
  let oc := (projectFirst (Lb Nb) Nb).comp rest2
  let nn := (projectSecond (Lb Nb) Nb).comp rest2
  let eN := multiplication.comp ((constant KE Nb e).fanout nn)
  let bitAt (ν : ℕ) : Program _ Bool KE Bb := (selectFramedListGetD Bb false).comp
    ((add.comp ((multiplication.comp ((constant KE Nb ν).fanout nn)).fanout
      ((firstIndexFramedList Nb).comp (vP.fanout ow)))).fanout uu)
  let wbits := listFixedPrograms KE Bb ((List.finRange e).map fun ν => bitAt ν.val)
  let labOff := add.comp (eN.fanout (multiplication.comp (((firstIndexFramedList Nb).comp
    (vP.fanout oc)).fanout (constant KE Nb (q + 1)))))
  let lab := (takeFramedList Bb).comp ((constant KE Nb (q + 1)).fanout
    ((dropVariableFramedList Bb).comp (labOff.fanout uu)))
  let idxOff := add.comp ((add.comp (eN.fanout (multiplication.comp (nn.fanout
    (constant KE Nb (q + 1)))))).fanout (multiplication.comp (vP.fanout (constant KE Nb (l + r + 1)))))
  let idx := (takeFramedList Bb).comp ((constant KE Nb (l + r + 1)).fanout
    ((dropVariableFramedList Bb).comp (idxOff.fanout uu)))
  let key := (appendFramedList Bb).comp (wbits.fanout ((appendFramedList Bb).comp (lab.fanout idx)))
  let colourL := (firstIndexFramedList (Lb Bb)).comp
    (key.fanout (constant KE (Lb (Lb Bb)) (recordTable SL (l + r + 1))))
  let colourR := (firstIndexFramedList (Lb Bb)).comp
    (key.fanout (constant KE (Lb (Lb Bb)) (recordTable SR (l + r + 1))))
  let shift : Program (ℕ × (ℕ × _)) (ℕ × _) (Pb Nb (Pb Nb CE)) KE :=
    (add.comp (((projectFirst Nb CE).comp (projectSecond Nb (Pb Nb CE))).fanout
      (projectFirst Nb (Pb Nb CE)))).fanout ((projectSecond Nb CE).comp (projectSecond Nb (Pb Nb CE)))
  let cl := (mapFramedList colourL).comp ((attachRetainedToFramedList Nb CE).comp
    ((unaryRange.comp nLu).fanout ctx))
  let cr := (mapFramedList (colourR.comp shift)).comp ((attachRetainedToFramedList Nb (Pb Nb CE)).comp
    ((unaryRange.comp nRu).fanout (nLb.fanout ctx)))
  exact (cl.fanout cr).fanout rP

theorem sortedDecodeProgram_run (g : PlaneInput) (u : List Bool) (k : ℕ) :
    (sortedDecodeProgram SL SR oW oC).run (g, (u, k)) =
      (decodeLists SL SR g.val.leftVertices g.val.rightVertices (oW.run g) (oC.run g) u, k) := by
  simp only [sortedDecodeProgram, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, appendFramedList_run, listFixedPrograms_run, mapFramedList_run,
    attachRetainedToFramedList_run, selectFramedListGetD_run, constant_run, takeFramedList_run,
    dropVariableFramedList_run, firstIndexFramedList_run, multiplication_run, add_run,
    lengthFramedList_run, framedListLengthUnary_run, unaryRange_run,
    OneClassIsingGrid.unaryDegreeRowsProgram_run, List.map_map, decodeLists,
    decodeKey, Function.comp_def, List.ofFn_eq_map, List.length_map, List.length_finRange]

end Programs

end SymPlGH.Paper.RealHadamard
