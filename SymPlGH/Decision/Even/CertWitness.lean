module

public import SymPlGH.Decision.Even.CertReads
public import SymPlGH.Decision.Even.CertTestLink

/-!
# The slots of the augmented shape filled by lists: sizes and literals

See Section 42. The slots of the augmented shape come in four regions: the old slots,
the list slots (`keys.length · wid` of them, the slot `base + z · wid + m` of the size of the `z`-th
reached type), the coefficient slots (`1 × 1`) and the unit columns. An assignment `fillA A v a` with
boxed old matrices and list vectors boxed to the sizes of their types is boxed in every slot
(`fillA_boxed`), and its unit columns are the literal unit columns (`fillA_lits`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.RealTest

variable {s : Shape} {lay : EvenLayout}

/-- The augmented slot at list index `z, m` has the sizes of key `z` and no literal. -/
theorem evenAug_getD_list {z m : ℕ} (hz : z < (keys s lay).length) (hm : m < wid s lay) :
    (evenAug s lay).mats.getD (base s + z * wid s lay + m) (0, 0, none) =
      (rowsK s lay ((keys s lay).getD z default), colsK s lay ((keys s lay).getD z default), none) := by
  have hlt : z * wid s lay + m < (listMats s lay).length := by
    rw [matsLen_listMats]; nlinarith
  rw [evenAug_mats, base, Nat.add_assoc, List.append_assoc, List.append_assoc, getD_append_right,
    getD_append_left _ _ _ hlt, listMats,
    getD_flatMap_replicate _ _ _ _ default hz hm]

/-- The augmented shape has the slots up to the third base index and the unit slots. -/
theorem evenAug_mats_length : (evenAug s lay).mats.length = base3 s lay + (lay.P + lay.P * lay.P) := by
  rw [evenAug_mats, List.length_append, length_prefix3]
  simp [unitMats]

/-- Past the augmented slots there is no slot. -/
theorem evenAug_getD_beyond {k : ℕ} (hk : base3 s lay + (lay.P + lay.P * lay.P) ≤ k) :
    (evenAug s lay).mats.getD k (0, 0, none) = (0, 0, none) :=
  List.getD_eq_default _ _ (by rw [evenAug_mats_length]; exact hk)

/-- The division of a slot of a region of width `w` into its block and its place. -/
theorem div_mod_region {b k n w : ℕ} (hk1 : b ≤ k) (hk2 : k < b + n * w) :
    ∃ q r, q < n ∧ r < w ∧ k = b + q * w + r := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hk2; omega
    · exact h
  refine ⟨(k - b) / w, (k - b) % w, ?_, Nat.mod_lt _ hw, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hw]; omega
  · rw [Nat.add_assoc, Nat.div_add_mod']; omega

/-- The quotient of an offset index by the width is its row. -/
theorem decode_div {b q r w : ℕ} (hr : r < w) : (b + q * w + r - b) / w = q := by
  rw [show b + q * w + r - b = r + q * w by omega, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt hr, zero_add]

/-- The remainder of an offset index by the width is its column. -/
theorem decode_mod {b q r w : ℕ} (hr : r < w) : (b + q * w + r - b) % w = r := by
  rw [show b + q * w + r - b = r + q * w by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

variable {A : ℕ → FM} {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ}

/-- The `1 × 1` matrix of a scalar is boxed at `1 × 1`. -/
theorem boxed_cM (x : ℂ) : Boxed 1 1 (cM x) := by
  intro i j h
  simp only [cM]
  split_ifs with h'
  · exact absurd ⟨by omega, by omega⟩ h
  · rfl

/-- The unit column `x` of length `n` is boxed at `n × 1`. -/
theorem boxed_unitCol (n x : ℕ) : Boxed n 1 (unitCol n x) := by
  intro i j h
  simp only [unitCol]
  split_ifs with h'
  · exact absurd ⟨h'.2.1, by omega⟩ h
  · rfl

/-- **Every slot of the filled assignment is boxed.** -/
theorem fillA_boxed (hb : ∀ k, Boxed (s.rows k) (s.cols k) (A k))
    (hv : ∀ t ∈ keys s lay, ∀ m < nOf s lay t, Boxed (rowsK s lay t) (colsK s lay t) (v t m)) (k : ℕ) :
    Boxed ((evenAug s lay).rows k) ((evenAug s lay).cols k) (fillA s lay A v a k) := by
  by_cases h1 : k < base s
  · rw [fill_old h1, evenAug_rows_old s lay h1, evenAug_cols_old s lay h1]; exact hb k
  by_cases h2 : k < base2 s lay
  · obtain ⟨z, m, hz, hm, rfl⟩ := div_mod_region (Nat.le_of_not_lt h1) (by unfold base2 at h2; exact h2)
    rw [Shape.rows, Shape.cols, evenAug_getD_list hz hm]
    simp only [fillA, h1, h2, ↓reduceIte, decode_div hm, decode_mod hm]
    split_ifs with h3
    · exact hv _ (List.getD_eq_getElem _ _ hz ▸ List.getElem_mem hz) _ h3
    · intro _ _ _; rfl
  by_cases h3 : k < base3 s lay
  · obtain ⟨z, m, hz, hm, rfl⟩ := div_mod_region (Nat.le_of_not_lt h2) (by unfold base3 at h3; exact h3)
    have hr := evenAug_rows_coefSlot s lay hz hm
    have hc := evenAug_cols_coefSlot s lay hz hm
    unfold coefSlot at hr hc
    rw [hr, hc]
    simp only [fillA, h1, h2, h3, ↓reduceIte]
    exact boxed_cM _
  by_cases h4 : k < base3 s lay + lay.P
  · have hx : k - base3 s lay < lay.P := by omega
    have hk : k = unitP s lay (k - base3 s lay) := by unfold unitP; omega
    rw [Shape.rows, Shape.cols, hk, evenAug_getD_unitP s lay hx, ← hk]
    simp only [fillA, h1, h2, h3, h4, ↓reduceIte]
    exact boxed_unitCol _ _
  by_cases h5 : k < base3 s lay + (lay.P + lay.P * lay.P)
  · have hx : k - base3 s lay - lay.P < lay.P * lay.P := by omega
    have hk : k = unitPP s lay (k - base3 s lay - lay.P) := by unfold unitPP; omega
    rw [Shape.rows, Shape.cols, hk, evenAug_getD_unitPP s lay hx, ← hk]
    simp only [fillA, h1, h2, h3, h4, ↓reduceIte]
    exact boxed_unitCol _ _
  · rw [Shape.rows, Shape.cols, evenAug_getD_beyond (Nat.le_of_not_lt h5)]
    simp only [fillA, h1, h2, h3, h4, ↓reduceIte]
    intro i j _
    simp only [unitCol]
    split_ifs with h6
    · omega
    · rfl

/-- Every literal entry of the unit column is well defined and has the value of the unit column. -/
theorem lnum_unitLit {n x i : ℕ} (hi : i < n) (L : List ℝ) :
    NumC.Good (envOf L) (Shape.lnum (unitLit n x) i 0) ∧
      unitCol n x i 0 = NumC.val (envOf L) (Shape.lnum (unitLit n x) i 0) := by
  simp only [Shape.lnum, unitLit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.getElem?_cons_zero, unitCol]
  by_cases hix : i = x
  · subst hix
    simp [NumC.Good, NumC.val, CP.eval_int, hi]
  · simp [hix, NumC.Good, NumC.val, CP.eval_int]

/-- **The literal slots of the filled assignment.** -/
theorem fillA_lits {L : List ℝ} (hl : s.Lits L A) : (evenAug s lay).Lits L (fillA s lay A v a) := by
  intro k lit hlit i hi j hj
  by_cases h1 : k < base s
  · rw [Shape.litOf, evenAug_getD_old s lay h1] at hlit
    rw [evenAug_rows_old s lay h1] at hi
    rw [evenAug_cols_old s lay h1] at hj
    rw [fill_old h1]
    exact hl k lit hlit i hi j hj
  by_cases h2 : k < base2 s lay
  · obtain ⟨z, m, hz, hm, rfl⟩ := div_mod_region (Nat.le_of_not_lt h1) (by unfold base2 at h2; exact h2)
    rw [Shape.litOf, evenAug_getD_list hz hm] at hlit
    simp at hlit
  by_cases h3 : k < base3 s lay
  · obtain ⟨z, m, hz, hm, rfl⟩ := div_mod_region (Nat.le_of_not_lt h2) (by unfold base3 at h3; exact h3)
    have := evenAug_getD_coefSlot s lay hz hm
    unfold coefSlot at this
    rw [Shape.litOf, this] at hlit
    simp at hlit
  by_cases h4 : k < base3 s lay + lay.P
  · have hx : k - base3 s lay < lay.P := by omega
    have hk : k = unitP s lay (k - base3 s lay) := by unfold unitP; omega
    have hg := evenAug_getD_unitP s lay hx
    rw [← hk] at hg
    rw [Shape.litOf, hg] at hlit
    cases hlit
    rw [Shape.rows, hg] at hi
    rw [Shape.cols, hg] at hj
    obtain rfl : j = 0 := by simp at hj; omega
    simp only [fillA, h1, h2, h3, h4, ↓reduceIte]
    exact lnum_unitLit hi L
  by_cases h5 : k < base3 s lay + (lay.P + lay.P * lay.P)
  · have hx : k - base3 s lay - lay.P < lay.P * lay.P := by omega
    have hk : k = unitPP s lay (k - base3 s lay - lay.P) := by unfold unitPP; omega
    have hg := evenAug_getD_unitPP s lay hx
    rw [← hk] at hg
    rw [Shape.litOf, hg] at hlit
    cases hlit
    rw [Shape.rows, hg] at hi
    rw [Shape.cols, hg] at hj
    obtain rfl : j = 0 := by simp at hj; omega
    simp only [fillA, h1, h2, h3, h4, ↓reduceIte]
    exact lnum_unitLit hi L
  · rw [Shape.litOf, evenAug_getD_beyond (Nat.le_of_not_lt h5)] at hlit
    simp at hlit

end SymPlGH.Decision.Even.Cert
