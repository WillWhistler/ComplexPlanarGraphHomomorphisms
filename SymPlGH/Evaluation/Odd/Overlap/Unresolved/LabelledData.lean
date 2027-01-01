module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledRead
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.EvaluationStatements

/-!
# Coordinate words of letter assignments on labelled sites

See Lemma 10.8 and Theorem 15.22.

For a spinor list in terminal form, a labelled site type `f` has coordinates
`coord f a ∈ (ZMod M)^{rank f}`, padded by zeros to the common width `R` (`labVec`). A letter
assignment `y` of a word of labelled sites is the assignment `labEncode` of `ZMod M` values to the
`|u| R` coordinate variables, and the fixed key tables decode it back (`decode_labEncode`,
`labEncode_decode`). Hence the sum of the integrand read at all coordinate assignments is the
overlap (`sum_readValue_eq_overlap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (ExactFieldPresentation)
open Koszul
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors)

/-- `nf.modulus` is nonzero. -/
instance labModulusNeZero : NeZero nf.modulus := ⟨nf.modulus_pos.ne'⟩

/-- The common width of the coordinate vectors. -/
def labWidth : ℕ := Finset.univ.sup nf.rank

/-- Each site rank is at most the label width. -/
theorem rank_le_labWidth (f : Fin S.types) : nf.rank f ≤ labWidth nf :=
  Finset.le_sup (f := nf.rank) (Finset.mem_univ f)

/-- The coordinate vector of a letter, padded by zeros to the common width. -/
def labVec (f : Fin S.types) (a : ℕ) : Fin (labWidth nf) → ZMod nf.modulus :=
  fun i => if h : i.val < nf.rank f then nf.coord f a ⟨i.val, h⟩ else 0

/-- The padded coordinates of a letter as natural numbers. -/
def labVecList (f : Fin S.types) (a : ℕ) : List ℕ := List.ofFn fun i => (labVec nf f a i).val

/-- The key table of a site type: the padded coordinates of its letters. -/
def labKeys (f : Fin S.types) : List (List ℕ) := (List.range (S.spin f)).map (labVecList nf f)

/-- The parity bits of the letters of a site type. -/
def labBits (S : SiteAlphabet) (f : Fin S.types) : List Bool :=
  (List.range (S.spin f)).map fun a => zbit (S.parity f a)

/-- The valid letter lists of the sites of a spinor. -/
def labCKeys (spinors : SpinorList L S) (k : Fin spinors.size) : List (List ℕ) :=
  (Factor.validLists (spinors.sites k)).toList

/-- The coordinates of a spinor at its valid letter lists. -/
def labVals (spinors : SpinorList L S) (k : Fin spinors.size) : List L.K :=
  (labCKeys spinors k).map (spinors.coeff k)

/-- The conjugated coordinates of a spinor at its valid letter lists. -/
def labCVals (spinors : SpinorList L S) (conj : L.K →+* L.K) (k : Fin spinors.size) : List L.K :=
  (labCKeys spinors k).map fun ℓ => conj (spinors.coeff k ℓ)

/-- Every site of the word is labelled. -/
def AllLabelled (u : List (Fin S.types)) : Prop := ∀ f ∈ u, nf.paired f = false

/-- The labelled coordinate list determines the spin at an unpaired type. -/
theorem labVecList_injective {f : Fin S.types} (hf : nf.paired f = false) {a b : ℕ}
    (ha : a < S.spin f) (hb : b < S.spin f) (h : labVecList nf f a = labVecList nf f b) : a = b := by
  apply nf.coord_injective f hf a b ha hb
  funext i
  have hi : i.val < labWidth nf := lt_of_lt_of_le i.isLt (rank_le_labWidth nf f)
  have := congrArg (fun l : List ℕ => l[i.val]?) h
  simp only [labVecList, List.getElem?_ofFn] at this
  simp only [hi, ↓reduceDIte, Option.some.injEq] at this
  have e := ZMod.val_injective _ this
  simpa [labVec, i.isLt] using e

/-- The labelled keys of an unpaired type are distinct. -/
theorem labKeys_nodup {f : Fin S.types} (hf : nf.paired f = false) : (labKeys nf f).Nodup := by
  unfold labKeys
  refine List.Nodup.map_on ?_ List.nodup_range
  intro a ha b hb h
  exact labVecList_injective nf hf (List.mem_range.mp ha) (List.mem_range.mp hb) h

/-- On an unpaired site, the label key list indexes the letter `a` at position `a`. -/
theorem idxOf_labKeys {f : Fin S.types} (hf : nf.paired f = false) {a : ℕ} (ha : a < S.spin f) :
    (labKeys nf f).idxOf (labVecList nf f a) = a := by
  have hlen : a < (labKeys nf f).length := by simp [labKeys, ha]
  have he : (labKeys nf f)[a] = labVecList nf f a := by simp [labKeys]
  rw [← he]
  exact (labKeys_nodup nf hf).idxOf_getElem _ _

/-! ### Encoding letter assignments -/

/-- The labelled width is positive when there is an index. -/
theorem width_pos_of_lt {u : List (Fin S.types)} (idx : Fin (u.length * labWidth nf)) : 0 < labWidth nf := by
  apply Nat.pos_of_ne_zero
  intro h
  have h2 : u.length * labWidth nf = 0 := by rw [h, Nat.mul_zero]
  exact absurd idx.isLt (by omega)

/-- The site of a labelled index lies in the word. -/
theorem div_lt_length {u : List (Fin S.types)} (idx : Fin (u.length * labWidth nf)) :
    idx.val / labWidth nf < u.length :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))

/-- **The coordinate assignment of a letter assignment.** -/
def labEncode (u : List (Fin S.types)) (y : List ℕ) : Fin (u.length * labWidth nf) → ZMod nf.modulus :=
  fun idx => labVec nf (u[idx.val / labWidth nf]'(div_lt_length nf idx)) (y.getD (idx.val / labWidth nf) 0)
    ⟨idx.val % labWidth nf, Nat.mod_lt _ (width_pos_of_lt nf idx)⟩

/-- The word of a coordinate assignment. -/
def labWord {n : ℕ} (a : Fin n → ZMod nf.modulus) : List ℕ := List.ofFn fun i => (a i).val

/-- The slices of the label word are the coordinate blocks. -/
theorem slice_labWord {u : List (Fin S.types)} (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    {p : ℕ} (hp : p < u.length) :
    slice (labWidth nf) p (labWord nf a) =
      List.ofFn fun i : Fin (labWidth nf) => (a ⟨p * labWidth nf + i.val, by
        have := i.isLt
        calc p * labWidth nf + i.val < p * labWidth nf + labWidth nf := by omega
          _ = (p + 1) * labWidth nf := by ring
          _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp⟩).val := by
  apply List.ext_getElem
  · simp [slice]
  · intro i h1 h2
    have hi : i < labWidth nf := by simpa [slice] using h1
    have hlt : p * labWidth nf + i < u.length * labWidth nf := by
      calc p * labWidth nf + i < p * labWidth nf + labWidth nf := by omega
        _ = (p + 1) * labWidth nf := by ring
        _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp
    simp [slice, labWord, List.getD_eq_getElem?_getD, hlt]

/-- The slice of the labelled encoding at a site is the coordinate list of its letter. -/
theorem slice_labEncode {u : List (Fin S.types)} (y : List ℕ) {p : ℕ} (hp : p < u.length) :
    slice (labWidth nf) p (labWord nf (labEncode nf u y)) = labVecList nf u[p] (y.getD p 0) := by
  rw [slice_labWord nf _ hp]
  unfold labVecList
  congr 1
  funext i
  unfold labEncode
  have hR : 0 < labWidth nf := by have := i.isLt; omega
  have h1 : (p * labWidth nf + i.val) / labWidth nf = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have h2 : (p * labWidth nf + i.val) % labWidth nf = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp only [h1, h2]

/-- The decoded letter at `p` is the index of the slice at `p` in the label keys. -/
theorem getD_decodeLetters (u : List (Fin S.types)) (word : List ℕ) {p : ℕ} (hp : p < u.length) :
    (decodeLetters (labWidth nf) (labKeys nf) u word).getD p 0 =
      (labKeys nf u[p]).idxOf (slice (labWidth nf) p word) := by
  unfold decodeLetters
  rw [List.getD_eq_getElem _ _ (by simp [length_enumPos, hp])]
  simp [enumPos]

/-- Decoding a labelled word gives one letter per site. -/
theorem length_decodeLetters (u : List (Fin S.types)) (word : List ℕ) :
    (decodeLetters (labWidth nf) (labKeys nf) u word).length = u.length := by
  simp [decodeLetters, length_enumPos]

/-- **Decoding the encoding of a valid letter assignment gives it back.** -/
theorem decode_labEncode {u : List (Fin S.types)} (hu : AllLabelled nf u) {y : List ℕ}
    (hy : y ∈ Factor.validLists u) :
    decodeLetters (labWidth nf) (labKeys nf) u (labWord nf (labEncode nf u y)) = y := by
  have hm := (Factor.mem_validLists u y).mp hy
  apply List.ext_getElem
  · rw [length_decodeLetters, hm.1]
  · intro p h1 h2
    have hp : p < u.length := by rwa [length_decodeLetters] at h1
    have e := getD_decodeLetters nf u (labWord nf (labEncode nf u y)) hp
    rw [List.getD_eq_getElem _ _ h1] at e
    rw [e, slice_labEncode nf y hp, List.getD_eq_getElem _ _ h2]
    exact idxOf_labKeys nf (hu _ (List.getElem_mem hp)) (hm.2 p h2 hp)

/-- The validity flag holds exactly when every letter is below the spin of its site. -/
theorem lettersValid_iff (u : List (Fin S.types)) (y : List ℕ) :
    lettersValid u y = true ↔ ∀ p (hp : p < u.length), y.getD p 0 < S.spin u[p] := by
  unfold lettersValid
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have := h (p, u[p]) (mem_enumPos.mpr ⟨hp, rfl⟩)
    simpa using this
  · intro h e he
    obtain ⟨h1, h2⟩ := mem_enumPos.mp he
    have := h e.1 h1
    rw [h2] at this
    simpa using this

/-- Decoded letters passing the validity flag are a valid assignment. -/
theorem decode_mem_validLists (u : List (Fin S.types)) (word : List ℕ)
    (hv : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u word) = true) :
    decodeLetters (labWidth nf) (labKeys nf) u word ∈ Factor.validLists u := by
  rw [Factor.mem_validLists]
  refine ⟨length_decodeLetters nf u word, fun j hj ht => ?_⟩
  have := (lettersValid_iff u _).mp hv j ht
  rwa [List.getD_eq_getElem _ _ hj] at this

/-- **Encoding the decoded letters of a valid coordinate assignment gives it back.** -/
theorem labEncode_decode {u : List (Fin S.types)} (hu : AllLabelled nf u)
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    (hv : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = true) :
    labEncode nf u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = a := by
  funext idx
  have hR := width_pos_of_lt nf idx
  set p := idx.val / labWidth nf
  set i := idx.val % labWidth nf
  have hp : p < u.length := div_lt_length nf idx
  have hi : i < labWidth nf := Nat.mod_lt _ hR
  have hidx : p * labWidth nf + i = idx.val := by
    have := Nat.div_add_mod idx.val (labWidth nf)
    simp only [p, i]; rw [Nat.mul_comm]; exact this
  have hval := (lettersValid_iff u _).mp hv p hp
  rw [getD_decodeLetters nf u _ hp] at hval
  have hkey : labVecList nf u[p] ((labKeys nf u[p]).idxOf (slice (labWidth nf) p (labWord nf a))) =
      slice (labWidth nf) p (labWord nf a) := by
    have hlt : (labKeys nf u[p]).idxOf (slice (labWidth nf) p (labWord nf a)) < (labKeys nf u[p]).length := by
      simpa [labKeys] using hval
    have hmem := List.idxOf_lt_length_iff.mp hlt
    obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hmem
    rw [← hbe, idxOf_labKeys nf (hu _ (List.getElem_mem hp)) (List.mem_range.mp hb)]
  have key2 : ∀ Y : ℕ, labVecList nf u[p] Y = slice (labWidth nf) p (labWord nf a) →
      labVec nf u[p] Y ⟨i, hi⟩ = a idx := by
    intro Y hY
    rw [slice_labWord nf a hp] at hY
    have hc := congrArg (fun l : List ℕ => l[i]?) hY
    simp only [labVecList, List.getElem?_ofFn, hi, ↓reduceDIte, Option.some.injEq] at hc
    apply ZMod.val_injective
    rw [hc]
    congr 2
    exact Fin.ext hidx
  have := key2 _ hkey
  unfold labEncode
  rw [getD_decodeLetters nf u _ hp]
  exact this

/-! ### The integrand read at a coordinate word -/

/-- The table product equals the product of the block values when every block reads a listed key. -/
theorem tableProduct_eq {m : ℕ} {K : Type} [CommRing K] (ckeys : Fin m → List (List ℕ))
    (vals : Fin m → List K) (g : Fin m → List ℕ → K)
    (hvals : ∀ k, vals k = (ckeys k).map (g k)) (bl : List (Block m)) (y : List ℕ)
    (hmem : ∀ β ∈ bl, β.2.map (fun p => y.getD p 0) ∈ ckeys β.1) :
    tableProduct ckeys vals bl y = (bl.map fun β => g β.1 (β.2.map fun p => y.getD p 0)).prod := by
  unfold tableProduct
  congr 1
  apply List.map_congr_left
  intro β hβ
  have hm := hmem β hβ
  have hlt := List.idxOf_lt_length_iff.mpr hm
  rw [hvals, List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp [List.getElem_idxOf]

variable (conj : L.K →+* L.K)

/-- Every valid list of a spinor's sites is one of its keys. -/
theorem mem_labCKeys {k : Fin spinors.size} {ℓ : List ℕ}
    (h : ℓ ∈ Factor.validLists (spinors.sites k)) : ℓ ∈ labCKeys spinors k :=
  Finset.mem_toList.mpr h

/-- **The integrand read at a valid word.** -/
theorem readValue_of_valid {u : List (Fin S.types)} {A B : List (Block spinors.size)}
    (hv : OverlapValid spinors (u, A, B)) (word : List ℕ)
    (hval : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u word) = true) :
    readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
        (labCVals spinors conj) (u, A, B) word =
      conj (productValueL spinors u B (decodeLetters (labWidth nf) (labKeys nf) u word)) *
        productValueL spinors u A (decodeLetters (labWidth nf) (labKeys nf) u word) := by
  set y := decodeLetters (labWidth nf) (labKeys nf) u word
  have hy : y ∈ Factor.validLists u := decode_mem_validLists nf u word hval
  have hq : ∀ p, p < u.length → boolFlipBit ((parityList (labBits S) u y).getD p false) = parL u y p := by
    intro p hp
    have hyp := (lettersValid_iff u y).mp hval p hp
    unfold parityList
    rw [List.getD_eq_getElem _ _ (by simp [length_enumPos, hp])]
    simp only [List.getElem_map, enumPos, List.getElem_mapIdx]
    rw [List.getD_eq_getElem?_getD] at hyp
    simp [labBits, List.getElem?_range hyp, parL, hp, boolFlipBit_zbit, List.getD_eq_getElem?_getD]
  have hkz : ∀ X : List (Block spinors.size), BlocksCover spinors u X →
      kz (fun p => boolFlipBit ((parityList (labBits S) u y).getD p false)) (positions X) =
        kz (parL u y) (positions X) :=
    fun X cov => Koszul.kz_congr fun p hp => hq p ((cov.2 p).mp hp)
  have hmem : ∀ X : List (Block spinors.size), BlocksCover spinors u X →
      ∀ β ∈ X, β.2.map (fun p => y.getD p 0) ∈ labCKeys spinors β.1 :=
    fun X cov β hβ => mem_labCKeys (letters_mem_fits hy (cov.1.2 β hβ))
  unfold readValue
  simp only
  rw [show decodeLetters (labWidth nf) (labKeys nf) u word = y from rfl]
  simp only [hval, ↓reduceIte]
  rw [hkz A hv.1, hkz B hv.2,
    tableProduct_eq (labCKeys spinors) (labVals spinors) spinors.coeff (fun _ => rfl) A y (hmem A hv.1),
    tableProduct_eq (labCKeys spinors) (labCVals spinors conj) (fun k ℓ => conj (spinors.coeff k ℓ))
      (fun _ => rfl) B y (hmem B hv.2)]
  unfold productValueL
  rw [map_mul, signOf_conj, map_list_prod, List.map_map]
  rfl

/-- **The sum of the integrand read at all coordinate assignments is the overlap.** -/
theorem sum_readValue_eq_overlap {u : List (Fin S.types)} {A B : List (Block spinors.size)}
    (hv : OverlapValid spinors (u, A, B)) (hu : AllLabelled nf u) :
    ∑ a : Fin (u.length * labWidth nf) → ZMod nf.modulus,
        readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
          (labCVals spinors conj) (u, A, B) (labWord nf a) =
      overlapValue spinors conj (u, A, B) := by
  classical
  rw [overlapValue_eq_sum_lists]
  set D := fun a : Fin (u.length * labWidth nf) → ZMod nf.modulus =>
    decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)
  have hsplit : ∀ a, readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
      (labCVals spinors conj) (u, A, B) (labWord nf a) =
        if lettersValid u (D a) then conj (productValueL spinors u B (D a)) *
          productValueL spinors u A (D a) else 0 := by
    intro a
    by_cases h : lettersValid u (D a) = true
    · simp only [h, ↓reduceIte]; exact readValue_of_valid nf conj hv _ h
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      unfold readValue
      have h' : lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = false := by
        simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
  simp_rw [hsplit]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' D (labEncode nf u) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact decode_mem_validLists nf u _ (Finset.mem_filter.mp ha).2
  · intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf (labEncode nf u y))) = true
    rw [decode_labEncode nf hu hy, lettersValid_iff]
    intro p hp
    have hm := (Factor.mem_validLists u y).mp hy
    rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact hp)]
    exact hm.2 p (by rw [hm.1]; exact hp) hp
  · intro a ha
    exact labEncode_decode nf hu a (Finset.mem_filter.mp ha).2
  · intro y hy
    exact decode_labEncode nf hu hy
  · intro a _
    rfl

end SymPlGH.Evaluation.Odd.Overlap
