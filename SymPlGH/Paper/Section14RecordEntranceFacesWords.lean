module

public import SymPlGH.Paper.Section14RecordSeedMap
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The strings of the nodes of the program of `D₀` (Lemma 14.21)

At a site of half-degree `m` whose nodes start at `o`, the node `o` is the readout string (the dual of the wire type
of the readout), the nodes `o + j` (`1 ≤ j ≤ m`) are the class wires `W_{s,m,j}` and the nodes `o + m + j` their
duals; after the sites come the class wires `W_{s,1}` of the two shores and their duals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows
open scoped BigOperators

/-! ## Sums of blocks -/

theorem ef_sum_take_succ_idxOf {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    ((l.take (l.idxOf a + 1)).map f).sum = ((l.take (l.idxOf a)).map f).sum + f a := by
  have hi : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  rw [List.take_succ, List.map_append, List.sum_append, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  simp

theorem ef_sum_take_mono {α : Type} (l : List α) (f : α → ℕ) {i j : ℕ} (h : i ≤ j) :
    ((l.take i).map f).sum ≤ ((l.take j).map f).sum := by
  have : l.take i = (l.take j).take i := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  conv_rhs => rw [← List.take_append_drop i (l.take j), List.map_append, List.sum_append]
  omega

theorem ef_sum_blocks_take_add_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    ((l.take (l.idxOf a)).map f).sum + f a ≤ (l.map f).sum := by
  rw [← ef_sum_take_succ_idxOf l f ha]
  conv_rhs => rw [← List.take_append_drop (l.idxOf a + 1) l, List.map_append, List.sum_append]
  omega

theorem ef_sum_take_idxOf_disjoint {α : Type} [BEq α] [LawfulBEq α] (l : List α) (f : α → ℕ) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) :
    ((l.take (l.idxOf a)).map f).sum + f a ≤ ((l.take (l.idxOf b)).map f).sum ∨
      ((l.take (l.idxOf b)).map f).sum + f b ≤ ((l.take (l.idxOf a)).map f).sum := by
  have hia : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  have hib : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hne : l.idxOf a ≠ l.idxOf b := fun h => hab ((List.idxOf_inj ha).mp h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · left; rw [← ef_sum_take_succ_idxOf l f ha]; exact ef_sum_take_mono l f h
  · right; rw [← ef_sum_take_succ_idxOf l f hb]; exact ef_sum_take_mono l f h

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (x : Input D)

attribute [local irreducible] rotP pairP halfDegree siteBlacks

/-! ## The shaded darts of a site -/

theorem ef_rotBack_val (d : IDart x) : rotBack x d.val = ((rotP x)⁻¹ d).val := by
  unfold rotBack rotP
  rw [dif_pos d.isLt, Equiv.Perm.inv_def]

theorem ef_rotBack_iterate (k : ℕ) (d : IDart x) : (rotBack x)^[k] d.val = (((rotP x)⁻¹ ^ k) d).val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, ef_rotBack_val, pow_succ', Equiv.Perm.mul_apply]

theorem ef_siteDarts_eq (v : PublicExteriorSite (seedGraph x)) :
    siteDarts x v = (List.range (halfDegree x v)).map fun k => (((rotP x)⁻¹ ^ (2 * k)) (firstBlack x v)).val := by
  have e : (siteBlacks x v).headD 0 = (firstBlack x v).val := rfl
  unfold siteDarts
  rw [e]
  exact List.map_congr_left fun k _ => ef_rotBack_iterate x (2 * k) (firstBlack x v)

theorem ef_icol_rot_inv_pow_two_mul (k : ℕ) (d : IDart x) : icol x (((rotP x)⁻¹ ^ (2 * k)) d) = icol x d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ', Equiv.Perm.mul_apply, icol_rot_inv, pow_succ',
      Equiv.Perm.mul_apply, icol_rot_inv, Bool.not_not, ih]

/-- **Every shaded dart of a site is among its listed shaded darts.** -/
theorem ef_mem_siteDarts (e : IDart x) (he : icol x e = true) : e.val ∈ siteDarts x (ihost x e) := by
  obtain ⟨sd, hsd⟩ := dartAt_surjective x e
  have hv : ihost x e = sd.1 := by rw [← hsd]; exact host_dartAt x sd
  have hj : sd.2.val < 2 * halfDegree x sd.1 := sd.2.isLt
  have he' : e = ((rotP x)⁻¹ ^ sd.2.val) (rotP x (firstBlack x sd.1)) := by rw [← hsd, dartAt_eq]; rfl
  rw [hv, ef_siteDarts_eq, List.mem_map]
  generalize sd.2.val = j at hj he'
  generalize sd.1 = v at hj he' hv
  cases j with
  | zero =>
    rw [he', pow_zero, Equiv.Perm.one_apply, icol_rot, firstBlack_col] at he
    exact absurd he (by decide)
  | succ j =>
    have he'' : e = ((rotP x)⁻¹ ^ j) (firstBlack x v) := by
      rw [he', pow_succ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (rotP x)⁻¹ (rotP x) (firstBlack x v),
        inv_mul_cancel, Equiv.Perm.one_apply]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact ⟨k, List.mem_range.mpr (by omega), by rw [he'']⟩
    · exfalso
      rw [he'', pow_succ', Equiv.Perm.mul_apply, icol_rot_inv, ef_icol_rot_inv_pow_two_mul, firstBlack_col] at he
      exact absurd he (by decide)

theorem ef_dartSite_eq (d : IDart x) : dartSite x d = ihost x d := rfl

theorem ef_sectorIndex_eq (d : IDart x) : sectorIndex x d = (siteDarts x (ihost x d)).idxOf ((rotP x)⁻¹ d).val := by
  unfold sectorIndex rotP
  rw [Equiv.Perm.inv_def]
  rfl

theorem ef_mem_siteDarts_rot_inv (d : IDart x) (hd : icol x d = false) :
    ((rotP x)⁻¹ d).val ∈ siteDarts x (ihost x d) := by
  have h := ef_mem_siteDarts x ((rotP x)⁻¹ d) (by rw [icol_rot_inv, hd]; rfl)
  rwa [ihost_rot_inv] at h

/-- **The index of the sector of an unshaded dart is less than the half-degree of its site.** -/
theorem ef_sectorIndex_lt (d : IDart x) (hd : icol x d = false) : sectorIndex x d < halfDegree x (ihost x d) := by
  rw [ef_sectorIndex_eq, ← length_siteDarts x (ihost x d)]
  exact List.idxOf_lt_length_iff.mpr (ef_mem_siteDarts_rot_inv x d hd)

/-- **Two unshaded darts of one site with the same sector index are equal.** -/
theorem ef_sectorIndex_inj {d d' : IDart x} (hd : icol x d = false) (hd' : icol x d' = false)
    (hs : ihost x d = ihost x d') (hi : sectorIndex x d = sectorIndex x d') : d = d' := by
  rw [ef_sectorIndex_eq, ef_sectorIndex_eq, hs] at hi
  have m1 := ef_mem_siteDarts_rot_inv x d hd
  rw [hs] at m1
  have : (rotP x)⁻¹ d = (rotP x)⁻¹ d' := Fin.ext ((List.idxOf_inj m1).mp hi)
  exact (rotP x)⁻¹.injective this

/-! ## The blocks of the program -/

/-- **The blocks of the program nodes of the sites**, `nodesPerSite m` nodes at a site of half-degree `m`. -/
def ef_blocksTotal : ℕ := ((seedSites x).map fun u => nodesPerSite (halfDegree x u)).sum

/-- **The program nodes of a site lie in the blocks.** -/
theorem ef_siteOffset_add_le (v : PublicExteriorSite (seedGraph x)) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ ef_blocksTotal x :=
  ef_sum_blocks_take_add_le _ (fun u => nodesPerSite (halfDegree x u)) (mem_seedSites x v)

/-- **The program nodes of distinct sites are disjoint blocks.** -/
theorem ef_siteOffset_disjoint {v w : PublicExteriorSite (seedGraph x)} (h : v ≠ w) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ siteOffset x w ∨
      siteOffset x w + nodesPerSite (halfDegree x w) ≤ siteOffset x v :=
  ef_sum_take_idxOf_disjoint _ (fun u => nodesPerSite (halfDegree x u)) (mem_seedSites x v) (mem_seedSites x w) h

/-- A key in the blocks of two sites: the sites are equal. -/
theorem ef_site_eq_of_key {v w : PublicExteriorSite (seedGraph x)} {κ : ℕ} (h1 : siteOffset x v ≤ κ)
    (h2 : κ < siteOffset x v + halfDegree x v) (h3 : siteOffset x w ≤ κ) (h4 : κ < siteOffset x w + halfDegree x w) :
    v = w := by
  by_contra h
  rcases ef_siteOffset_disjoint x h with h | h <;> unfold nodesPerSite at h <;> omega

end Instance


/-! ## The string of a node -/

theorem efWord_at (ws : WordProgram) (i : ℕ) (hi : i < ws.length) :
    ws.word i = ws[i].read fun j => WordProgram.word (ws.take i) j := by
  have e : ws = ws.take i ++ (ws[i] :: ws.drop (i + 1)) := by simp
  conv_lhs => rw [e]
  unfold WordProgram.word WordProgram.reads
  rw [WordProgram.readsFrom_append, WordProgram.readsFrom]
  obtain ⟨more, hm⟩ := WordProgram.readsFrom_prefix
    (WordProgram.readsFrom [] (ws.take i) ++ [ws[i].read fun j => (WordProgram.readsFrom [] (ws.take i)).getD j []])
    (ws.drop (i + 1))
  rw [hm]
  have hl : (WordProgram.readsFrom [] (ws.take i)).length = i := by
    rw [WordProgram.length_readsFrom]; simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hl]

theorem efWord_letter (ws : WordProgram) (i : ℕ) (hi : i < ws.length) (a : ℕ) (b : Bool)
    (h : ws[i] = .letter a b) : ws.word i = [(a, b)] := by
  rw [efWord_at ws i hi, h]; rfl

theorem efWord_dual (ws : WordProgram) (i : ℕ) (hi : i < ws.length) (q : ℕ) (hq : q < i) (h : ws[i] = .dual q) :
    ws.word i = WordNode.dualWord (ws.word q) := by
  rw [efWord_at ws i hi, h]
  show WordNode.dualWord (WordProgram.word (ws.take i) q) = _
  congr 1
  conv_rhs => rw [← List.take_append_drop i ws]
  rw [WordProgram.word_append _ _ (by simp; omega)]

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)


theorem efProgram_eq : (entranceAt C x wt).program = (seedSites x).flatMap fun v =>
      siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v) := rfl

theorem efLength_flatMap (l : List (PublicExteriorSite (seedGraph x))) :
    (l.flatMap fun v => siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v)
      (siteOffset x v)).length = (l.map fun u => nodesPerSite (halfDegree x u)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [List.flatMap_cons, ih, length_siteProgram]

theorem efSiteOffset_split {v : PublicExteriorSite (seedGraph x)} {pre post : List (PublicExteriorSite (seedGraph x))}
    (h : seedSites x = pre ++ v :: post) : siteOffset x v = (pre.map fun u => nodesPerSite (halfDegree x u)).sum := by
  have hv : v ∉ pre := by
    intro hm
    have hn := seedSites_nodup x
    rw [h] at hn
    exact (List.nodup_append.mp hn).2.2 v hm v (by simp) rfl
  unfold siteOffset
  rw [h, List.idxOf_append, if_neg hv, List.idxOf_cons_self, Nat.zero_add, List.take_left' rfl]

theorem efProgram_site (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    (entranceAt C x wt).program[siteOffset x v + j]? =
      (siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v))[j]? := by
  rw [efProgram_eq]
  obtain ⟨pre, post, h⟩ := List.append_of_mem (mem_seedSites x v)
  have hj' : j < (siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v)).length := by
    rw [length_siteProgram]; exact hj
  have hs : ((seedSites x).flatMap fun v => siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v)
      (siteOffset x v)) = ((pre ++ v :: post).flatMap fun v => siteProgram C (shoreSide v) (C.readoutWire (wt v))
      (halfDegree x v) (siteOffset x v)) := by rw [← h]
  have ho := efSiteOffset_split x h
  rw [hs, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  rw [List.getElem?_append_left (by simp only [List.length_append]; rw [efLength_flatMap, ← ho]; omega)]
  rw [List.getElem?_append_right (by rw [efLength_flatMap, ← ho]; omega), efLength_flatMap, ← ho,
    Nat.add_sub_cancel_left]

/-- **The program node of a site at a position.** -/
theorem efProgram_node (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    (entranceAt C x wt).program[siteOffset x v + j]? =
      some (siteNode C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v) j) := by
  rw [efProgram_site C x wt v j hj, getElem?_siteProgram _ _ _ _ _ _ hj]

theorem efWord_of_get (i : ℕ) (nd : WordNode ℕ ℕ) (h : (entranceAt C x wt).program[i]? = some nd) : ∃ hi : i < (entranceAt C x wt).program.length, (entranceAt C x wt).program[i] = nd := by
  have hi : i < (entranceAt C x wt).program.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  exact ⟨hi, by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h⟩

/-- **The readout string of a site.** -/
theorem efWord_readout (v : PublicExteriorSite (seedGraph x)) :
    (entranceAt C x wt).program.word (siteOffset x v) = [(C.readoutWire (wt v), true)] := by
  have := efProgram_node C x wt v 0 (by unfold nodesPerSite; omega)
  rw [Nat.add_zero, siteNode, if_pos rfl] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  exact efWord_letter _ _ hi _ _ hg

/-- **The class wires of a site.** -/
theorem efWord_class (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + j) = [(C.classWire (shoreSide v) (halfDegree x v) j, false)] := by
  have := efProgram_node C x wt v j (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_pos h2] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  exact efWord_letter _ _ hi _ _ hg

/-- **The duals of the class wires of a site.** -/
theorem efWord_classDual (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (halfDegree x v + j)) = [(C.classWire (shoreSide v) (halfDegree x v) j, true)] := by
  have := efProgram_node C x wt v (halfDegree x v + j) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show halfDegree x v + j - halfDegree x v = j by omega] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  rw [efWord_dual _ _ hi _ (by omega) hg, efWord_class C x wt v j h1 h2]
  rfl

/-- **The wires `W_{s,1}` kept by the split boxes of a site**: the leaf of the sector `k`, `1 ≤ k < m`. -/
theorem efWord_kept (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (2 * halfDegree x v + k)) =
      [(C.classWire (shoreSide v) 1 1, false)] := by
  have := efProgram_node C x wt v (2 * halfDegree x v + k) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  exact efWord_letter _ _ hi _ _ hg

/-- **The duals of the wires `W_{s,1}` kept by the split boxes of a site.** -/
theorem efWord_keptDual (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (3 * halfDegree x v - 1 + k)) =
      [(C.classWire (shoreSide v) 1 1, true)] := by
  have := efProgram_node C x wt v (3 * halfDegree x v - 1 + k) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 3 * halfDegree x v - 1 + k + 1 - halfDegree x v = 2 * halfDegree x v + k by omega] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  rw [efWord_dual _ _ hi _ (by omega) hg, efWord_kept C x wt v k h1 h2]
  rfl

/-- **The second dual of the class wire of the first corner** at a site of half-degree at least two. -/
theorem efWord_firstDual (v : PublicExteriorSite (seedGraph x)) (h2 : 2 ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (2 * halfDegree x v + 1 + 2 * (halfDegree x v - 1))) =
      [(C.classWire (shoreSide v) (halfDegree x v) 1, true)] := by
  have := efProgram_node C x wt v (2 * halfDegree x v + 1 + 2 * (halfDegree x v - 1)) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
  obtain ⟨hi, hg⟩ := efWord_of_get C x wt _ _ this
  rw [efWord_dual _ _ hi _ (by omega) hg, efWord_class C x wt v 1 le_rfl (by omega)]
  rfl

/-- **The leaf of the wire `W_{s,1}` of a sector** (at the first corner, the class wire of the second corner). -/
theorem efWord_keepNode (hC : EntranceClassWires C) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) :
    (entranceAt C x wt).program.word (keepNode (halfDegree x v) (siteOffset x v) k) =
      [(C.classWire (shoreSide v) 1 1, false)] := by
  unfold keepNode
  split_ifs with h0
  · rw [efWord_class C x wt v 1 le_rfl (by omega), hC]
  · rw [Nat.add_assoc, efWord_kept C x wt v k (by omega) hk]

/-- **The dual of the leaf of the wire `W_{s,1}` of a sector**: its incidence leg. -/
theorem efWord_keepDual (hC : EntranceClassWires C) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) :
    (entranceAt C x wt).program.word (keepDual (halfDegree x v) (siteOffset x v) k) =
      [(C.classWire (shoreSide v) 1 1, true)] := by
  unfold keepDual
  split_ifs with h0 h2
  · rw [efWord_firstDual C x wt v h2, hC]
  · rw [Nat.add_assoc, efWord_classDual C x wt v 1 le_rfl (by omega), hC]
  · rw [show siteOffset x v + 3 * halfDegree x v - 1 + k = siteOffset x v + (3 * halfDegree x v - 1 + k) by omega,
      efWord_keptDual C x wt v k (by omega) hk]

end Instance

end SymPlGH.Paper.Section14Record
