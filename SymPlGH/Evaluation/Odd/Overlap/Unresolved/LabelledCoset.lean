module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledData

/-!
# The coordinate cosets of labelled blocks

See Lemma 10.8 and Theorem 15.22.

For a list of labelled site types `ts`, the padded coordinate vectors of the letter lists form a
subgroup `labW ts` of `(ZMod M)^{|ts| R}` (`mem_labW_iff`). The compaction `labCompact ts` sends the
padded vector of a letter list to its concatenated coordinates `concatCoords` (`labCompact_labEncode`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors)

/-! ### The padded coordinate group of a site type -/

/-- The attained coordinates of an unpaired type are closed under sums and negatives. -/
theorem exists_coord_eq {f : Fin S.types} (hf : nf.paired f = false) (v : Fin (nf.rank f) → ZMod nf.modulus)
    (hv : ∃ a, a < S.spin f ∧ nf.coord f a = v) {w : Fin (nf.rank f) → ZMod nf.modulus}
    (hw : ∃ a, a < S.spin f ∧ nf.coord f a = w) :
    (∃ a, a < S.spin f ∧ nf.coord f a = v + w) ∧ (∃ a, a < S.spin f ∧ nf.coord f a = -v) := by
  obtain ⟨G, hG⟩ := nf.coord_subgroup f hf
  have h1 := (hG v).mpr hv
  have h2 := (hG w).mpr hw
  exact ⟨(hG _).mp (G.add_mem h1 h2), (hG _).mp (G.neg_mem h1)⟩

/-- The zero coordinate is attained at every unpaired type. -/
theorem exists_coord_zero {f : Fin S.types} (hf : nf.paired f = false) :
    ∃ a, a < S.spin f ∧ nf.coord f a = 0 := by
  obtain ⟨G, hG⟩ := nf.coord_subgroup f hf
  exact (hG 0).mp G.zero_mem

/-- The padded coordinate vectors of the letters of a labelled site type. -/
def labPadG (f : Fin S.types) (hf : nf.paired f = false) :
    AddSubgroup (Fin (labWidth nf) → ZMod nf.modulus) where
  carrier := {w | ∃ a, a < S.spin f ∧ labVec nf f a = w}
  zero_mem' := by
    obtain ⟨a, ha, h0⟩ := exists_coord_zero nf hf
    refine ⟨a, ha, ?_⟩
    funext i
    simp [labVec, h0]
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨⟨c, hc, he⟩, -⟩ := exists_coord_eq nf hf _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨c, hc, ?_⟩
    funext i
    simp only [labVec, Pi.add_apply]
    split_ifs with h
    · rw [he]; rfl
    · simp
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨-, ⟨c, hc, he⟩⟩ := exists_coord_eq nf hf _ ⟨a, ha, rfl⟩ ⟨a, ha, rfl⟩
    refine ⟨c, hc, ?_⟩
    funext i
    simp only [labVec, Pi.neg_apply]
    split_ifs with h
    · rw [he]; rfl
    · simp

/-! ### The padded coordinate group of a list of site types -/

/-- The block index `j R + i` lies below `s R`. -/
theorem block_index_lt {R s : ℕ} (j : Fin s) (i : Fin R) : j.val * R + i.val < s * R := by
  have := j.isLt; have := i.isLt
  calc j.val * R + i.val < j.val * R + R := by omega
    _ = (j.val + 1) * R := by ring
    _ ≤ s * R := Nat.mul_le_mul_right _ (by omega)

/-- The `R` coordinates of site `j` of a padded vector. -/
def siteSlice {s : ℕ} (v : Fin (s * labWidth nf) → ZMod nf.modulus) (j : Fin s) :
    Fin (labWidth nf) → ZMod nf.modulus :=
  fun i => v ⟨j.val * labWidth nf + i.val, block_index_lt j i⟩

/-- **The padded coordinate vectors of the letter lists of labelled site types.** -/
def labW (ts : List (Fin S.types)) (hts : ∀ f ∈ ts, nf.paired f = false) :
    AddSubgroup (Fin (ts.length * labWidth nf) → ZMod nf.modulus) where
  carrier := {v | ∀ j : Fin ts.length, siteSlice nf v j ∈ labPadG nf ts[j] (hts _ (List.getElem_mem _))}
  zero_mem' := fun j => by
    have : siteSlice nf (0 : Fin (ts.length * labWidth nf) → ZMod nf.modulus) j = 0 := rfl
    rw [this]; exact AddSubgroup.zero_mem _
  add_mem' := fun {a b} ha hb j => by
    have : siteSlice nf (a + b) j = siteSlice nf a j + siteSlice nf b j := rfl
    rw [this]; exact AddSubgroup.add_mem _ (ha j) (hb j)
  neg_mem' := fun {a} ha j => by
    have : siteSlice nf (-a) j = -siteSlice nf a j := rfl
    rw [this]; exact AddSubgroup.neg_mem _ (ha j)

/-- The site slice of the labelled encoding at `j` is the label vector of the letter at `j`. -/
theorem siteSlice_labEncode (ts : List (Fin S.types)) (ℓ : List ℕ) (j : Fin ts.length) :
    siteSlice nf (labEncode nf ts ℓ) j = labVec nf ts[j] (ℓ.getD j 0) := by
  funext i
  unfold siteSlice labEncode
  have hR : 0 < labWidth nf := by have := i.isLt; omega
  have h1 : (j.val * labWidth nf + i.val) / labWidth nf = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have h2 : (j.val * labWidth nf + i.val) % labWidth nf = i.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  simp only [h1, h2]
  rfl

/-- Coordinate vectors agreeing on every site slice are equal. -/
theorem eq_of_siteSlice {s : ℕ} {v w : Fin (s * labWidth nf) → ZMod nf.modulus}
    (h : ∀ j, siteSlice nf v j = siteSlice nf w j) : v = w := by
  funext idx
  have hR : 0 < labWidth nf := by
    apply Nat.pos_of_ne_zero; intro h0
    have h2 : s * labWidth nf = 0 := by rw [h0, Nat.mul_zero]
    have := idx.isLt; omega
  have hj : idx.val / labWidth nf < s := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
  have := congrFun (h ⟨idx.val / labWidth nf, hj⟩) ⟨idx.val % labWidth nf, Nat.mod_lt _ hR⟩
  unfold siteSlice at this
  have e : idx.val / labWidth nf * labWidth nf + idx.val % labWidth nf = idx.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  simp only [e] at this
  exact this

/-- **Membership in `labW` is being the encoding of a valid letter list.** -/
theorem mem_labW_iff (ts : List (Fin S.types)) (hts : ∀ f ∈ ts, nf.paired f = false)
    (v : Fin (ts.length * labWidth nf) → ZMod nf.modulus) :
    v ∈ labW nf ts hts ↔ ∃ ℓ ∈ Factor.validLists ts, labEncode nf ts ℓ = v := by
  constructor
  · intro hv
    choose a ha hav using hv
    refine ⟨List.ofFn a, ?_, ?_⟩
    · rw [Factor.mem_validLists]
      refine ⟨by simp, fun j hj ht => ?_⟩
      simpa using ha ⟨j, ht⟩
    · apply eq_of_siteSlice nf
      intro j
      rw [siteSlice_labEncode, ← hav j]
      simp [List.getD_eq_getElem?_getD]
  · rintro ⟨ℓ, hℓ, rfl⟩ j
    rw [siteSlice_labEncode]
    have hm := (Factor.mem_validLists ts ℓ).mp hℓ
    have hj : j.val < ℓ.length := by rw [hm.1]; exact j.isLt
    refine ⟨ℓ.getD j 0, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact hm.2 j hj j.isLt

/-! ### Compaction to the concatenated coordinates -/

/-- The concatenated coordinates of a padded vector given on `ℕ`. -/
def labCompactN : List (Fin S.types) → (ℕ → ZMod nf.modulus) → ℕ → ZMod nf.modulus
  | [], _ => fun _ => 0
  | f :: fs, v => fun i => if i < nf.rank f then v i else labCompactN fs (fun k => v (k + labWidth nf)) (i - nf.rank f)

/-- The compact labelled coordinates are additive. -/
theorem labCompactN_add : ∀ (ts : List (Fin S.types)) (v w : ℕ → ZMod nf.modulus),
    labCompactN nf ts (v + w) = labCompactN nf ts v + labCompactN nf ts w
  | [], _, _ => by funext i; simp [labCompactN]
  | f :: fs, v, w => by
    funext i
    simp only [labCompactN, Pi.add_apply]
    split_ifs
    · rfl
    · have := labCompactN_add fs (fun k => v (k + labWidth nf)) (fun k => w (k + labWidth nf))
      exact congrFun this _

/-- A vector on `Fin (s R)` extended by zero to `ℕ`. -/
def extN {s : ℕ} (v : Fin (s * labWidth nf) → ZMod nf.modulus) : ℕ → ZMod nf.modulus :=
  fun i => if h : i < s * labWidth nf then v ⟨i, h⟩ else 0

/-- **The compaction of a padded vector.** -/
def labCompact (ts : List (Fin S.types)) :
    (Fin (ts.length * labWidth nf) → ZMod nf.modulus) →+ (ℕ → ZMod nf.modulus) where
  toFun v := labCompactN nf ts (extN nf v)
  map_zero' := by
    have : extN nf (0 : Fin (ts.length * labWidth nf) → ZMod nf.modulus) = 0 := by
      funext i; simp [extN]
    rw [this]
    have h := labCompactN_add nf ts 0 0
    simp only [add_zero] at h
    exact (add_eq_left.mp h.symm)
  map_add' v w := by
    have : extN nf (v + w) = extN nf v + extN nf w := by
      funext i; simp only [extN, Pi.add_apply]; split_ifs <;> simp
    simp only [this, labCompactN_add]

/-- The compact labelled coordinates of an encoded vector are the concatenated coordinates of the
    letters. -/
theorem labCompactN_encode : ∀ (ts : List (Fin S.types)) (ℓ : List ℕ), ℓ.length = ts.length →
    ∀ (v : ℕ → ZMod nf.modulus),
      (∀ j (hj : j < ts.length) (i : ℕ) (hi : i < labWidth nf),
        v (j * labWidth nf + i) = labVec nf ts[j] (ℓ.getD j 0) ⟨i, hi⟩) →
      labCompactN nf ts v = concatCoords nf.rank nf.coord ts ℓ
  | [], [], _, _, _ => by funext i; simp [labCompactN, concatCoords]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | f :: fs, a :: as, hlen, v, hv => by
    funext i
    simp only [labCompactN, concatCoords]
    by_cases hi : i < nf.rank f
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have := hv 0 (by simp) i (lt_of_lt_of_le hi (rank_le_labWidth nf f))
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, List.getD_cons_zero] at this
      rw [this]
      simp [labVec, hi]
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have ih := labCompactN_encode fs as (by simpa using hlen) (fun k => v (k + labWidth nf))
        (fun j hj i hi' => by
          have := hv (j + 1) (by simp; omega) i hi'
          simp only [List.getElem_cons_succ, List.getD_cons_succ] at this
          rw [← this]; congr 1; ring)
      rw [ih]

/-- **The compaction of the encoding of a letter list is its concatenated coordinates.** -/
theorem labCompact_labEncode (ts : List (Fin S.types)) (ℓ : List ℕ) (hℓ : ℓ.length = ts.length) :
    labCompact nf ts (labEncode nf ts ℓ) = concatCoords nf.rank nf.coord ts ℓ := by
  apply labCompactN_encode nf ts ℓ hℓ
  intro j hj i hi
  have hlt := block_index_lt (⟨j, hj⟩ : Fin ts.length) (⟨i, hi⟩ : Fin (labWidth nf))
  simp only [extN, hlt, ↓reduceDIte]
  have := congrFun (siteSlice_labEncode nf ts ℓ ⟨j, hj⟩) ⟨i, hi⟩
  exact this

end SymPlGH.Evaluation.Odd.Overlap
