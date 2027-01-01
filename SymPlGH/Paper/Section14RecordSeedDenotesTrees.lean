module

public import SymPlGH.Paper.Section14RecordSeedDenotesDarts
public import SymPlGH.Paper.Section14RecordEntranceUInv
public import SymPlGH.Even.Direct.OwnerCopies

/-!
# The trees of the open state of the entrance (Lemma 14.21)

The legs of the record of `D₀` are named by the legs of the seed state (`entNaming`): the leg `i` of the near side of
the crossing with key `o + j` of a site with first program node `o` is the leg `i` of the first side of the strip on
the black corner `b_j`, that of its far side the leg `i` of the second side, and the leg `i` of the readout leaf with
key `o` the leg `i` of the decoder of the vertex. With the class wires of the kit read on the strings of the strips
and the readouts on the decoders (`EntranceTreeKit`), the tree of the record at a site of half-degree at least two is
the root tree of the unmarked seed state (`toCTree_siteTree`), and at a site of half-degree one the readout leaf is
the decoder of its root tree, cleaned.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon)

attribute [local irreducible] halfDegree siteBlacks

/-- **The class wires and the readouts of the kit at the entrance**: the string of the strip on the corner `b_j` of a
site is the class wire of the program, the decoder of its vertex coupon reads the dual of the readout wire, and the
listed readout of its weight code is the decoder. -/
structure EntranceTreeKit : Prop where
  str_eq : ∀ v j, 1 ≤ j → j ≤ halfDegree x v →
    (instSeedMap x).stripWord EK vcp v j = [(C.classWire (shoreSide v) (halfDegree x v) j, false)]
  dec_eq : ∀ v, Kt.decWord (shoreSide v) (vcp v).dec = [(C.readoutWire (wt v), true)]
  readout_eq : ∀ v, C.readout (wt v) = (vcp v).dec

/-! ## The darts of a site -/

theorem rotBack_val (d : IDart x) : rotBack x d.val = ((rotP x)⁻¹ d).val := by
  unfold rotBack
  rw [dif_pos d.isLt]
  rfl

theorem rotBack_iter : ∀ (k : ℕ) (d : IDart x), (rotBack x)^[k] d.val = ((((rotP x)⁻¹) ^ k) d).val
  | 0, d => rfl
  | k + 1, d => by
    rw [Function.iterate_succ_apply, rotBack_val, rotBack_iter k, pow_succ, Equiv.Perm.mul_apply]

theorem getElem_siteDarts (v : PublicExteriorSite (seedGraph x)) {k : ℕ} (hk : k < (siteDarts x v).length) :
    (siteDarts x v)[k] = ((((rotP x)⁻¹) ^ (2 * k)) (firstBlack x v)).val := by
  simp only [siteDarts, List.getElem_map, List.getElem_range]
  exact rotBack_iter x (2 * k) (firstBlack x v)

theorem sdart_stripDart (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < halfDegree x v) :
    sdart x ((instSeedMap x).stripDart v j) = ((rotP x)⁻¹ ^ (2 * j)) (iroot x v) := by
  have h2 : ((instSeedMap x).stripDart v j).2.val = 2 * j :=
    (instSeedMap x).stripDart_val v (by rw [instSeedMap_half]; exact hj)
  refine (instDart_apply x _).trans ((dartAt_eq x _).trans ?_)
  exact congrArg (fun k => (((rotP x)⁻¹) ^ k) (iroot x v)) h2

theorem pow_inv_rot (k : ℕ) (d : IDart x) : (rotP x)⁻¹ ((((rotP x)⁻¹) ^ k) (rotP x d)) = (((rotP x)⁻¹) ^ k) d := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_succ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (rotP x)⁻¹,
    inv_mul_cancel, Equiv.Perm.one_apply]

/-- **The name of the corner leaf of a strip** is the shaded dart of the record plus `2`. -/
theorem instCn_stripDart (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < halfDegree x v) :
    instCn x ((instSeedMap x).stripDart v j) = (siteDarts x v)[j]'(by rw [length_siteDarts]; exact hj) + 2 := by
  unfold instCn
  rw [sdart_stripDart x v hj, getElem_siteDarts, iroot, pow_inv_rot]

/-! ## The naming of the legs -/

theorem sum_take_le_of_lt (g : PublicExteriorSite (seedGraph x) → ℕ) (l : List (PublicExteriorSite (seedGraph x)))
    {i k : ℕ} (hik : i < k) (hk : k ≤ l.length) :
    ((l.take i).map g).sum + g (l[i]'(by omega)) ≤ ((l.take k).map g).sum := by
  have h1 : ((l.take (i + 1)).map g).sum = ((l.take i).map g).sum + g (l[i]'(by omega)) := by
    rw [List.take_succ, List.getElem?_eq_getElem (by omega), List.map_append, List.sum_append]
    simp
  have h2 : ((l.take (i + 1)).map g).sum ≤ ((l.take k).map g).sum := by
    have e : (l.take k).take (i + 1) = l.take (i + 1) := by rw [List.take_take, Nat.min_eq_left (by omega)]
    obtain ⟨t, ht⟩ : ∃ t, l.take k = l.take (i + 1) ++ t :=
      ⟨(l.take k).drop (i + 1), by rw [← e, List.take_append_drop]⟩
    rw [ht, List.map_append, List.sum_append]
    omega
  omega

theorem siteOffset_disj {v w : PublicExteriorSite (seedGraph x)} (h : v ≠ w) :
    siteOffset x v + nodesPerSite (halfDegree x v) ≤ siteOffset x w ∨
      siteOffset x w + nodesPerSite (halfDegree x w) ≤ siteOffset x v := by
  have hv := List.idxOf_lt_length_of_mem (mem_seedSites x v)
  have hw := List.idxOf_lt_length_of_mem (mem_seedSites x w)
  have gv : (seedSites x)[(seedSites x).idxOf v] = v := List.getElem_idxOf hv
  have gw : (seedSites x)[(seedSites x).idxOf w] = w := List.getElem_idxOf hw
  have hne : (seedSites x).idxOf v ≠ (seedSites x).idxOf w := fun e =>
    h ((List.idxOf_inj (mem_seedSites x v)).mp e)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · left
    have := sum_take_le_of_lt x (fun u => nodesPerSite (halfDegree x u)) (seedSites x) hl hw.le
    rw [gv] at this
    exact this
  · right
    have := sum_take_le_of_lt x (fun u => nodesPerSite (halfDegree x u)) (seedSites x) hl hv.le
    rw [gw] at this
    exact this

/-- The name of a leg at the `j`-th program node of a site. -/
def nameAt (v : PublicExteriorSite (seedGraph x)) (j side i : ℕ) : ℕ :=
  if side = readSide then (instSeedMap x).nm ((instSeedMap x).root v) i
  else if side = nearSide then (instSeedMap x).nm ((instSeedMap x).stripDart v j) i
  else (instSeedMap x).nm ((instSeedMap x).stripDart v j) (((instSeedMap x).stripWord EK vcp v j).length + i)

/-- **The naming of the legs of the record of `D₀`** by the legs of the seed state. -/
def entNaming : Naming := fun key side i =>
  if h : ∃ v, siteOffset x v ≤ key ∧ key < siteOffset x v + nodesPerSite (halfDegree x v) then
    nameAt x EK vcp h.choose (key - siteOffset x h.choose) side i
  else 0

theorem entNaming_at (v : PublicExteriorSite (seedGraph x)) {j : ℕ} (hj : j < nodesPerSite (halfDegree x v))
    (side i : ℕ) :
    entNaming x EK vcp (siteOffset x v + j) side i = nameAt x EK vcp v j side i := by
  have h : ∃ w, siteOffset x w ≤ siteOffset x v + j ∧
      siteOffset x v + j < siteOffset x w + nodesPerSite (halfDegree x w) := ⟨v, by omega, by omega⟩
  unfold entNaming
  rw [dif_pos h]
  have hw := h.choose_spec
  have e : h.choose = v := by
    by_contra hne
    rcases siteOffset_disj x hne with h' | h' <;> omega
  rw [e, Nat.add_sub_cancel_left]

/-! ## The trees -/

theorem RForest.toCForest_ofList (ws : WordProgram) (nm : Naming) :
    ∀ ts : List RTree, (RForest.ofList ts).toCForest ws nm = CForest.ofList (ts.map fun t => t.toCTree ws nm)
  | [] => rfl
  | t :: ts => by
    simp only [RForest.ofList, RForest.toCForest, List.map_cons, CForest.ofList, RForest.toCForest_ofList ws nm ts]

/-- An entry of a list of lists flattened, at the offset of the sum of the lengths before it. -/
theorem getElem?_flatMap_offset {α β : Type} [BEq α] [LawfulBEq α] (f : α → List β) (g : α → ℕ)
    (hg : ∀ a, (f a).length = g a) : ∀ (l : List α) (v : α), v ∈ l → ∀ j, j < g v →
      (l.flatMap f)[((l.take (l.idxOf v)).map g).sum + j]? = (f v)[j]?
  | [], _, h, _, _ => absurd h (List.not_mem_nil)
  | a :: l, v, h, j, hj => by
    by_cases hav : a = v
    · subst hav
      rw [List.idxOf_cons_self, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (by rw [hg]; exact hj)]
    · have hv : v ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm hav)
      rw [List.idxOf_cons_ne _ hav, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        Nat.add_assoc, List.getElem?_append_right (by rw [hg]; omega), hg, Nat.add_sub_cancel_left]
      exact getElem?_flatMap_offset f g hg l v hv j hj


/-- **The program nodes of a site** are written from its first program node. -/
theorem entrance_program_at (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    (entranceAt C x wt).program[siteOffset x v + j]? =
      (siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v))[j]? := by
  have h := getElem?_flatMap_offset (fun u => siteProgram C (shoreSide u) (C.readoutWire (wt u)) (halfDegree x u)
    (siteOffset x u)) (fun u => nodesPerSite (halfDegree x u)) (fun u => length_siteProgram _ _ _ _ _) (seedSites x) v
    (mem_seedSites x v) j hj
  have h' : ((seedSites x).flatMap fun u => siteProgram C (shoreSide u) (C.readoutWire (wt u))
      (halfDegree x u) (siteOffset x u))[siteOffset x v + j]? =
      (siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v))[j]? := h
  exact h'

theorem word_at_letter (p : ℕ) (a : ℕ) (b : Bool) (h : (entranceAt C x wt).program[p]? = some (.letter a b)) : (entranceAt C x wt).program.word p = [(a, b)] := by
  rw [WordProgram.word_of_getElem? _ h]
  rfl

/-- **The class wires of a site are leaves.** -/
theorem word_site_class (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + j) = [(C.classWire (shoreSide v) (halfDegree x v) j, false)] := by
  refine word_at_letter C x wt _ _ _ ?_
  rw [entrance_program_at C x wt v j (by unfold nodesPerSite; omega)]
  rw [getElem?_siteProgram _ _ _ _ _ _ (by unfold nodesPerSite; omega), siteNode, if_neg (by omega),
    if_pos h2]

theorem word_site_readout (v : PublicExteriorSite (seedGraph x)) :
    (entranceAt C x wt).program.word (siteOffset x v) = [(C.readoutWire (wt v), true)] := by
  refine word_at_letter C x wt _ _ _ ?_
  have := entrance_program_at C x wt v 0 (by unfold nodesPerSite; omega)
  rw [Nat.add_zero] at this
  rw [this]
  rw [getElem?_siteProgram _ _ _ _ _ _ (by unfold nodesPerSite; omega), siteNode, if_pos rfl]

variable {C x wt EK vcp}

/-- **The strip of a crossing is the strip of the seed.** -/
theorem toCTree_crossing (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x)) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j < halfDegree x v) :
    (RTree.crossing (siteOffset x v + j) (siteOffset x v + j) true
        (.corner ((siteDarts x v)[j]'(by rw [length_siteDarts]; exact h2) + 2))).toCTree (entranceAt C x wt).program (entNaming x EK vcp) =
      CTree.strip (WordNode.dualWord ((instSeedMap x).stripWord EK vcp v j)) ((instSeedMap x).stripA EK vcp v j)
        ((instSeedMap x).stripB EK vcp v j) (.leaf (instCn x ((instSeedMap x).stripDart v j))) := by
  have hw : (entranceAt C x wt).program.word (siteOffset x v + j) = (instSeedMap x).stripWord EK vcp v j := by
    rw [word_site_class C x wt v j h1 h2.le, hT.str_eq v j h1 h2.le]
  simp only [RTree.toCTree, crossWord, ↓reduceIte, hw, instCn_stripDart x v h2]
  congr 1
  · unfold names SeedMap.stripA
    rw [dualWord_length]
    refine List.map_congr_left fun i _ => ?_
    rw [entNaming_at x EK vcp v (by unfold nodesPerSite; omega)]
    simp [nameAt, readSide, nearSide]
  · unfold names SeedMap.stripB
    rw [dualWord_length]
    refine List.map_congr_left fun i _ => ?_
    rw [entNaming_at x EK vcp v (by unfold nodesPerSite; omega)]
    simp [nameAt, readSide, nearSide, farSide]

/-- **The readout leaf is the decoder of the seed.** -/
theorem toCTree_readout (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x)) :
    (RTree.readout (siteOffset x v) (C.readout (wt v)) (siteOffset x v) 0).toCTree (entranceAt C x wt).program (entNaming x EK vcp) =
      CTree.decoder (vcp v).dec ((instSeedMap x).decLegs Kt vcp v) := by
  simp only [RTree.toCTree, peel, readoutC, word_site_readout, hT.readout_eq v]
  congr 1
  unfold names SeedMap.decLegs
  rw [instSeedMap_shore, hT.dec_eq v]
  refine List.map_congr_left fun i _ => ?_
  have := entNaming_at x EK vcp v (j := 0) (by unfold nodesPerSite; omega) readSide (0 + i)
  rw [Nat.add_zero] at this
  rw [this]
  simp [nameAt]

end Instance

end SymPlGH.Paper.Section14Record
