module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledSupport

/-!
# The support of the labelled integrand on the whole word

See Lemma 10.8.

The coordinates of a block in a coordinate assignment of the word (`blockSlice`) are those of its
positions. The fixed local rows of every block, placed at its positions (`labSystemRows`), cut out
exactly the assignments whose blocks all lie in their supports (`labSystem_solution_iff`), and these
are exactly the assignments where the integrand is nonzero (`readValue_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Bridge SymPlGH.Bridge.FiniteNetworkCyclicSmith SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (ExactFieldPresentation)
open Koszul
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors)

/-- The local rows of a spinor (unsatisfiable rows for a spinor on paired sites). -/
def labRows (k : Fin spinors.size) : List NumericRow :=
  open Classical in
  if hk : ∀ f ∈ spinors.sites k, nf.paired f = false then Classical.choose (exists_labRows nf k hk)
    else [([], 1)]

/-- The labelled rows of a spinor are valid and their solutions are its support. -/
theorem labRows_spec (k : Fin spinors.size) (hk : ∀ f ∈ spinors.sites k, nf.paired f = false) :
    (∀ row ∈ labRows nf k, RowValid nf.modulus ((spinors.sites k).length * labWidth nf) row) ∧
      ∀ v : Fin ((spinors.sites k).length * labWidth nf) → ZMod nf.modulus,
        SystemSolution nf.modulus ((spinors.sites k).length * labWidth nf, labRows nf k)
          (List.ofFn fun i => (v i).val) ↔ v ∈ labSupp nf k := by
  rw [labRows, dite_eq_left_of_eq_true (eq_true hk)]
  exact Classical.choose_spec (exists_labRows nf k hk)

/-- The local rows with each local index split into (site, coordinate). -/
def labRowTab (k : Fin spinors.size) : List (List ((ℕ × ℕ) × ℕ) × ℕ) :=
  (labRows nf k).map fun row => (row.1.map fun t => ((t.1 / labWidth nf, t.1 % labWidth nf), t.2), row.2)

/-- A local row placed at the positions of a block. -/
def placeRow (R : ℕ) (ps : List ℕ) (row : List ((ℕ × ℕ) × ℕ) × ℕ) : NumericRow :=
  (row.1.map fun t => (ps.getD t.1.1 0 * R + t.1.2, t.2), row.2)

/-- **The rows of all blocks of the two lists, placed at their positions.** -/
def labSystemRows {m : ℕ} (rowTab : Fin m → List (List ((ℕ × ℕ) × ℕ) × ℕ)) (R : ℕ)
    (A B : List (Block m)) : List NumericRow :=
  (A ++ B).flatMap fun β => (rowTab β.1).map (placeRow R β.2)

/-- A coordinate assignment extended by zero. -/
def extA {n : ℕ} (a : Fin n → ZMod nf.modulus) : ℕ → ZMod nf.modulus :=
  fun i => if h : i < n then a ⟨i, h⟩ else 0

/-- **The coordinates of a block** in a coordinate assignment of the word. -/
def blockSlice {n : ℕ} (ps : List ℕ) (s : ℕ) :
    (Fin n → ZMod nf.modulus) →+ (Fin (s * labWidth nf) → ZMod nf.modulus) where
  toFun a idx := extA nf a (ps.getD (idx.val / labWidth nf) 0 * labWidth nf + idx.val % labWidth nf)
  map_zero' := by funext idx; simp [extA]
  map_add' a b := by
    funext idx
    simp only [extA, Pi.add_apply]
    split_ifs <;> simp

/-- The value of a placed row at a vector is the value of the row at the block slice. -/
theorem placeRow_value {n : ℕ} (a : Fin n → ZMod nf.modulus) (ps : List ℕ) (s : ℕ)
    (row : NumericRow) (hrow : ∀ t ∈ row.1, t.1 < s * labWidth nf) :
    linearRowValue nf.modulus (labWord nf a)
        (placeRow (labWidth nf) ps (row.1.map fun t => ((t.1 / labWidth nf, t.1 % labWidth nf), t.2), row.2)).1 =
      linearRowValue nf.modulus (List.ofFn fun i => (blockSlice nf ps s a i).val) row.1 := by
  unfold linearRowValue placeRow
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply]
  congr 1
  have hlt := hrow t ht
  rw [List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some, blockSlice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extA, labWord,
    List.getElem?_ofFn]
  split_ifs with h <;> simp

/-- The labelled word of a coordinate vector has entries below the modulus. -/
theorem labWord_canonical {n : ℕ} (a : Fin n → ZMod nf.modulus) : ∀ x ∈ labWord nf a, x < nf.modulus := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ZMod.val_lt _

/-- The labelled word of a vector of length `n` has length `n`. -/
theorem length_labWord {n : ℕ} (a : Fin n → ZMod nf.modulus) : (labWord nf a).length = n := by
  simp [labWord]

section Global

variable {u : List (Fin S.types)} {A B : List (Block spinors.size)}

/-- The positions of a block of a valid overlap lie in the word. -/
theorem block_positions_lt (hv : OverlapValid spinors (u, A, B)) {β : Block spinors.size}
    (hβ : β ∈ A ++ B) {j : ℕ} (hj : j < (spinors.sites β.1).length) :
    β.2.getD j 0 < u.length ∧ j < β.2.length := by
  have hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some := by
    rcases List.mem_append.mp hβ with h | h
    · exact hv.1.1.2 β h
    · exact hv.2.1.2 β h
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  have hj' : j < β.2.length := by omega
  refine ⟨?_, hj'⟩
  rw [List.getD_eq_getElem _ _ hj']
  have hmem : β.2[j] ∈ positions (A ++ B) := List.mem_flatMap.mpr ⟨β, hβ, List.getElem_mem hj'⟩
  unfold positions at hmem
  rw [List.flatMap_append, List.mem_append] at hmem
  rcases hmem with h | h
  · exact (hv.1.2 _).mp h
  · exact (hv.2.2 _).mp h

/-- The placed index of a block coordinate lies in the coordinate range of the word. -/
theorem placed_index_lt (hv : OverlapValid spinors (u, A, B)) {β : Block spinors.size}
    (hβ : β ∈ A ++ B) {idx : ℕ} (hidx : idx < (spinors.sites β.1).length * labWidth nf) :
    β.2.getD (idx / labWidth nf) 0 * labWidth nf + idx % labWidth nf < u.length * labWidth nf := by
  have hR : 0 < labWidth nf := by
    apply Nat.pos_of_ne_zero; intro h; rw [h, Nat.mul_zero] at hidx; omega
  have hj : idx / labWidth nf < (spinors.sites β.1).length :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hidx (Nat.mul_comm _ _))
  have hp := (block_positions_lt hv hβ hj).1
  have hi := Nat.mod_lt idx hR
  calc β.2.getD (idx / labWidth nf) 0 * labWidth nf + idx % labWidth nf
      < β.2.getD (idx / labWidth nf) 0 * labWidth nf + labWidth nf := by omega
    _ = (β.2.getD (idx / labWidth nf) 0 + 1) * labWidth nf := by ring
    _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp

/-- **The placed rows cut out the assignments whose blocks lie in their supports.** -/
theorem labSystem_solution_iff (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus) :
    SystemSolution nf.modulus (u.length * labWidth nf, labSystemRows (labRowTab nf) (labWidth nf) A B)
        (labWord nf a) ↔
      ∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1 := by
  have hspec := fun (β : Block spinors.size) (hβ : β ∈ A ++ B) => labRows_spec nf β.1 (hl β hβ)
  have hval : ∀ β ∈ A ++ B, ∀ r ∈ labRows nf β.1,
      linearRowValue nf.modulus (labWord nf a) (placeRow (labWidth nf) β.2
          (r.1.map fun t => ((t.1 / labWidth nf, t.1 % labWidth nf), t.2), r.2)).1 =
        linearRowValue nf.modulus
          (List.ofFn fun i => (blockSlice nf β.2 (spinors.sites β.1).length a i).val) r.1 :=
    fun β hβ r hr => placeRow_value nf a β.2 _ r fun t ht => ((hspec β hβ).1 r hr).2 t ht |>.1
  rw [FiniteNetworkCyclicSmith.systemSolution_iff_linearRows]
  constructor
  · rintro ⟨_, _, _, hrows⟩ β hβ
    rw [← (hspec β hβ).2, FiniteNetworkCyclicSmith.systemSolution_iff_linearRows]
    refine ⟨⟨nf.modulus_pos, (hspec β hβ).1⟩, by simp, ?_, ?_⟩
    · intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact ZMod.val_lt _
    · intro r hr
      rw [← hval β hβ r hr]
      apply hrows
      exact List.mem_flatMap.mpr ⟨β, hβ, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩⟩
  · intro hall
    refine ⟨⟨nf.modulus_pos, ?_⟩, length_labWord nf a, labWord_canonical nf a, ?_⟩
    · intro row hrow
      obtain ⟨β, hβ, hrow⟩ := List.mem_flatMap.mp hrow
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      have hrv := (hspec β hβ).1 r hr
      refine ⟨hrv.1, ?_⟩
      intro t ht
      simp only [placeRow, List.map_map, List.mem_map, Function.comp_apply] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact ⟨placed_index_lt nf hv hβ (hrv.2 t' ht').1, (hrv.2 t' ht').2⟩
    · intro row hrow
      obtain ⟨β, hβ, hrow⟩ := List.mem_flatMap.mp hrow
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      rw [hval β hβ r hr]
      have hloc := (hspec β hβ).2 _ |>.mpr (hall β hβ)
      rw [FiniteNetworkCyclicSmith.systemSolution_iff_linearRows] at hloc
      exact hloc.2.2.2 r hr

/-- Every site of a valid overlap with labelled blocks is labelled. -/
theorem allLabelled_of (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B)) :
    AllLabelled nf u := by
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hf
  have hmem := (hv.1.2 p).mpr hp
  obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp hmem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpβ
  have hfit := hv.1.1.2 β hβ
  have e := congrArg (fun l => l[j]?) hfit
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some] at e
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  rw [List.getElem?_eq_getElem (by omega : j < (spinors.sites β.1).length), Option.map_some,
    Option.some.injEq, List.getElem?_eq_getElem hp, Option.some.injEq] at e
  rw [e]
  exact hl β (List.mem_append_left _ hβ) _ (List.getElem_mem _)

/-- Entries of the labelled encoding of an assignment. -/
theorem labEncode_apply {u : List (Fin S.types)} (y : List ℕ) (idx : Fin (u.length * labWidth nf))
    {p i : ℕ} (hp : p < u.length) (hi : i < labWidth nf) (h : idx.val = p * labWidth nf + i) :
    labEncode nf u y idx = labVec nf u[p] (y.getD p 0) ⟨i, hi⟩ := by
  have hR : 0 < labWidth nf := by omega
  have h1 : idx.val / labWidth nf = p := by
    rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hi, Nat.zero_add]
  have h2 : idx.val % labWidth nf = i := by
    rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  unfold labEncode
  simp only [h1, h2]

/-- The block slice of the labelled encoding is the labelled encoding of the block letters. -/
theorem blockSlice_labEncode (hv : OverlapValid spinors (u, A, B)) {β : Block spinors.size}
    (hβ : β ∈ A ++ B) (y : List ℕ) :
    blockSlice nf β.2 (spinors.sites β.1).length (labEncode nf u y) =
      labEncode nf (spinors.sites β.1) (β.2.map fun p => y.getD p 0) := by
  have hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some := by
    rcases List.mem_append.mp hβ with h | h
    · exact hv.1.1.2 β h
    · exact hv.2.1.2 β h
  funext idx
  have hR : 0 < labWidth nf := by
    apply Nat.pos_of_ne_zero; intro h0
    have h2 : (spinors.sites β.1).length * labWidth nf = 0 := by rw [h0, Nat.mul_zero]
    have := idx.isLt; omega
  have hj : idx.val / labWidth nf < (spinors.sites β.1).length :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
  obtain ⟨hp, hj'⟩ := block_positions_lt hv hβ hj
  have hlt := placed_index_lt nf hv hβ idx.isLt
  have hi := Nat.mod_lt idx.val hR
  have hidx : idx.val = idx.val / labWidth nf * labWidth nf + idx.val % labWidth nf :=
    (Nat.div_add_mod' idx.val (labWidth nf)).symm
  rw [labEncode_apply nf _ idx hj hi hidx]
  simp only [blockSlice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extA, hlt, ↓reduceDIte]
  rw [labEncode_apply nf y _ hp hi rfl]
  have htype : u[β.2.getD (idx.val / labWidth nf) 0] = (spinors.sites β.1)[idx.val / labWidth nf] := by
    have e := congrArg (fun l => l[idx.val / labWidth nf]?) hfit
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
      Option.map_some, Option.some.injEq] at e
    simp only [List.getD_eq_getElem _ _ hj'] at hp ⊢
    rw [List.getElem?_eq_getElem hp, Option.some.injEq] at e
    exact e
  rw [htype]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']

/-- Each block of a valid overlap fits its word. -/
theorem fit_of_mem (hv : OverlapValid spinors (u, A, B)) {β : Block spinors.size} (hβ : β ∈ A ++ B) :
    β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some := by
  rcases List.mem_append.mp hβ with h | h
  · exact hv.1.1.2 β h
  · exact hv.2.1.2 β h

/-- The decoded letters are valid when the blocks of the first list lie in their supports. -/
theorem valid_of_supports (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus)
    (hall : ∀ β ∈ A, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1) :
    lettersValid u (decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)) = true := by
  rw [lettersValid_iff]
  intro p hp
  rw [getD_decodeLetters nf u _ hp]
  obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp ((hv.1.2 p).mpr hp)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpβ
  have hβ' : β ∈ A ++ B := List.mem_append_left _ hβ
  have hfit := fit_of_mem hv hβ'
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  have hjs : j < (spinors.sites β.1).length := by omega
  have htype : u[β.2[j]] = (spinors.sites β.1)[j] := by
    have e := congrArg (fun l => l[j]?) hfit
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hjs,
      Option.map_some, Option.some.injEq, List.getElem?_eq_getElem hp] at e
    exact e
  obtain ⟨ℓ, hℓ, he, _⟩ := hall β hβ
  have hslice : ∀ i : Fin (labWidth nf),
      (a ⟨β.2[j] * labWidth nf + i.val, by
        calc β.2[j] * labWidth nf + i.val < β.2[j] * labWidth nf + labWidth nf := by have := i.isLt; omega
          _ = (β.2[j] + 1) * labWidth nf := by ring
          _ ≤ u.length * labWidth nf := Nat.mul_le_mul_right _ hp⟩) =
        labVec nf (spinors.sites β.1)[j] (ℓ.getD j 0) i := by
    intro i
    have hR : 0 < labWidth nf := by have := i.isLt; omega
    have h1 := congrFun (siteSlice_labEncode nf (spinors.sites β.1) ℓ ⟨j, hjs⟩) i
    rw [he] at h1
    refine Eq.trans ?_ h1
    have hidx := block_index_lt (⟨j, hjs⟩ : Fin (spinors.sites β.1).length) i
    have hlt := placed_index_lt nf hv hβ' hidx
    have hd : (j * labWidth nf + i.val) / labWidth nf = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hm : (j * labWidth nf + i.val) % labWidth nf = i.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    simp only [siteSlice, blockSlice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, extA, hlt, ↓reduceDIte]
    congr 2
    simp only [hd, hm, List.getD_eq_getElem _ _ hj]
  have hkey : slice (labWidth nf) β.2[j] (labWord nf a) = labVecList nf u[β.2[j]] (ℓ.getD j 0) := by
    rw [slice_labWord nf a hp, labVecList, htype]
    congr 1
    funext i
    rw [hslice i]
  rw [hkey, idxOf_labKeys nf (allLabelled_of nf hv hl _ (List.getElem_mem hp))]
  · rw [htype]
    have hm := (Factor.mem_validLists _ ℓ).mp hℓ
    rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact hjs)]
    exact hm.2 j (by rw [hm.1]; exact hjs) hjs
  · rw [htype]
    have hm := (Factor.mem_validLists _ ℓ).mp hℓ
    rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact hjs)]
    exact hm.2 j (by rw [hm.1]; exact hjs) hjs

/-- The labelled encoding is injective on valid assignments of labelled words. -/
theorem labEncode_inj {ts : List (Fin S.types)} (hts : AllLabelled nf ts) {ℓ ℓ' : List ℕ}
    (hℓ : ℓ ∈ Factor.validLists ts) (hℓ' : ℓ' ∈ Factor.validLists ts)
    (h : labEncode nf ts ℓ = labEncode nf ts ℓ') : ℓ = ℓ' := by
  rw [← decode_labEncode nf hts hℓ, ← decode_labEncode nf hts hℓ', h]

/-- The product value is nonzero exactly when every block coefficient is nonzero. -/
theorem productValueL_ne_zero_iff (X : List (Block spinors.size)) (y : List ℕ) :
    productValueL spinors u X y ≠ 0 ↔ ∀ β ∈ X, spinors.coeff β.1 (β.2.map fun p => y.getD p 0) ≠ 0 := by
  unfold productValueL
  have hs : signOf L (kz (parL u y) (positions X)) ≠ 0 := by
    unfold signOf; split_ifs <;> simp
  rw [mul_ne_zero_iff, and_iff_right hs, Ne, List.prod_eq_zero_iff]
  simp

variable (conj : L.K →+* L.K)

/-- **The integrand is nonzero exactly when every block lies in its support.** -/
theorem readValue_ne_zero_iff (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (a : Fin (u.length * labWidth nf) → ZMod nf.modulus) :
    readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
        (labCVals spinors conj) (u, A, B) (labWord nf a) ≠ 0 ↔
      ∀ β ∈ A ++ B, blockSlice nf β.2 (spinors.sites β.1).length a ∈ labSupp nf β.1 := by
  have hu := allLabelled_of nf hv hl
  set y := decodeLetters (labWidth nf) (labKeys nf) u (labWord nf a)
  have hconj : ∀ z : L.K, conj z ≠ 0 ↔ z ≠ 0 := fun z => by
    rw [Ne, Ne, map_eq_zero_iff conj conj.injective]
  constructor
  · intro hne
    have hval : lettersValid u y = true := by
      by_contra h
      apply hne
      unfold readValue
      have h' : lettersValid u y = false := by simpa using h
      simp only [y] at h'
      simp only [h', Bool.false_eq_true, ↓reduceIte]
    have hy := decode_mem_validLists nf u _ hval
    rw [readValue_of_valid nf conj hv _ hval, mul_ne_zero_iff, hconj] at hne
    have hA := (productValueL_ne_zero_iff A y).mp hne.2
    have hB := (productValueL_ne_zero_iff B y).mp hne.1
    have ha : a = labEncode nf u y := (labEncode_decode nf hu a hval).symm
    intro β hβ
    rw [ha, blockSlice_labEncode nf hv hβ]
    refine ⟨_, letters_mem_fits hy (fit_of_mem hv hβ), rfl, ?_⟩
    rcases List.mem_append.mp hβ with h | h
    · exact hA β h
    · exact hB β h
  · intro hall
    have hval := valid_of_supports nf hv hl a fun β hβ => hall β (List.mem_append_left _ hβ)
    have hy := decode_mem_validLists nf u _ hval
    have ha : a = labEncode nf u y := (labEncode_decode nf hu a hval).symm
    have hcoef : ∀ β ∈ A ++ B, spinors.coeff β.1 (β.2.map fun p => y.getD p 0) ≠ 0 := by
      intro β hβ
      obtain ⟨ℓ, hℓ, he, hne⟩ := hall β hβ
      rw [ha, blockSlice_labEncode nf hv hβ] at he
      have hts : AllLabelled nf (spinors.sites β.1) := fun f hf => hl β hβ f hf
      have := labEncode_inj nf hts hℓ (letters_mem_fits hy (fit_of_mem hv hβ)) he
      rw [← this]; exact hne
    rw [readValue_of_valid nf conj hv _ hval, mul_ne_zero_iff, hconj]
    exact ⟨(productValueL_ne_zero_iff B y).mpr fun β hβ => hcoef β (List.mem_append_right _ hβ),
      (productValueL_ne_zero_iff A y).mpr fun β hβ => hcoef β (List.mem_append_left _ hβ)⟩

end Global


end SymPlGH.Evaluation.Odd.Overlap
