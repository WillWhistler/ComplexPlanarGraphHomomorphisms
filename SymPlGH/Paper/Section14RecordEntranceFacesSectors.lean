module

public import SymPlGH.Paper.Section14RecordEntranceFacesValues
public import SymPlGH.Paper.Section14RecordEntranceFacesWords
public import SymPlGH.Paper.Section14RecordSeedEntranceValue

/-!
# The sectors of the faces of `D₀` (Lemma 14.21)

The sector of an unshaded corner of the record of `D₀` (`sectorTree`) is the content of the corner of the seed state
at its incidence leg and its legs (`SeedMap.content`), and the pair of sectors at the two ends of an edge
(`pairTree`) is the map of the pair of corners of the seed state (`SeedMap.pairMap`). This rests on the boxes of the
entrance at the kit (`EntranceFaceKit`): the strings of the seed state are the class wires of the record, one letter
each, the readouts are the wire types of the readouts, and the box `w_f` of a weight, the split box of the corner
`i` of a vertex and the box `ed` of an edge are, at their legs, the box `B_f` of the vertex, the junction `J` of the
grade of the corner and the box of an edge of the seed state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Index lists of one, two and three letters -/

theorem valid_nil_iff_sectors {dim : ℕ → ℕ} {l : List ℕ} : Valid dim [] l ↔ l = [] := by
  simp [Valid, List.forall₂_nil_left_iff]

theorem valid_cons_iff {dim : ℕ → ℕ} {A : Letter} {W : Word} {l : List ℕ} :
    Valid dim (A :: W) l ↔ ∃ i u, i < dim A.1 ∧ Valid dim W u ∧ l = i :: u := by
  simp only [Valid, List.forall₂_cons_left_iff]

theorem valid_cons {dim : ℕ → ℕ} {A : Letter} {W : Word} {i : ℕ} {u : List ℕ} (h : i < dim A.1)
    (hu : Valid dim W u) : Valid dim (A :: W) (i :: u) := List.Forall₂.cons h hu

theorem valid_append_split' {dim : ℕ → ℕ} {U V : Word} {m : List ℕ} (vm : Valid dim (U ++ V) m) :
    Valid dim U (m.take U.length) ∧ Valid dim V (m.drop U.length) := ⟨vm.take_append, vm.drop_append⟩

theorem valid_nil' {dim : ℕ → ℕ} : Valid dim [] [] := List.Forall₂.nil

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon) (K : RecordKit)

attribute [local irreducible] rotP pairP halfDegree

set_option quotPrecheck false in
local notation "𝒲" => (entranceAt C x wt).program
local notation "𝕊" => instSeedMap x

/-! ## The boxes of the entrance at the kit -/

/-- **The incidence letter of a sector** of the shore `s`: the dual of the class wire `W_{s,1}`. -/
def incLetter (s : Bool) : Letter := (C.classWire s 1 1, true)

/-- The legs of the box `w_f` at a vertex of the shore `s`, half-degree `m` and readout wire `w`: `W_{s,m}^∨ Z^∨`. -/
def wboxWord (s : Bool) (m w : ℕ) : Word := [(C.classWire s m m, true), (w, true)]

/-- The legs of the split box of the corner `i` of a vertex of the shore `s` and half-degree `m`:
`W_{s,m,i} W_{s,1}^∨ W_{s,m,i-1}^∨`. -/
def splitWord (s : Bool) (m i : ℕ) : Word :=
  [(C.classWire s m i, false), incLetter C s, (C.classWire s m (i - 1), true)]

/-- The legs of the box of an edge: `W_{R,1} W_{L,1}`. -/
def edgeWord : Word := [(C.classWire true 1 1, false), (C.classWire false 1 1, false)]

/-- **The boxes of the entrance at the kit** (Lemma 14.21): the dimensions of the record kit are those of the open
kit; the strings of the seed state are the class wires of the record, one letter each (`W_{s,1}` at the incidences,
`W_{s,m,j}` on the strip of the corner `j`); the readout string of a vertex is the dual of the wire type of its
readout; and at their legs (every valid index list) the box `w_f` of the weight of a vertex is the box `B_f` of its
vertex coupon, the split box of the corner `i ≥ 2` of a vertex is the junction `J` of the grade of the corner, and the
box `ed` is the box of an edge; the class wire that crosses the leg of the second corner is `W_{s,1}`. -/
structure EntranceFaceKit : Prop where
  dim : K.A.dim = Kt.dim
  classWires : EntranceClassWires C
  strOne : ∀ s, EK.str s 1 = [(C.classWire s 1 1, false)]
  strip : ∀ v j, 1 ≤ j → j ≤ halfDegree x v →
    (𝕊).stripWord EK vcp v j = [(C.classWire (shoreSide v) (halfDegree x v) j, false)]
  dec : ∀ v, Kt.decWord (shoreSide v) (vcp v).dec = [(C.readoutWire (wt v), true)]
  wbox : ∀ v y, Valid Kt.dim (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v))) y →
    K.A.coupon (C.wbox (wt v)) [] (wboxWord C (shoreSide v) (halfDegree x v) (C.readoutWire (wt v))) y [] =
      (vcp v).B y
  split : ∀ v i, 2 ≤ i → i ≤ halfDegree x v → ∀ y, Valid Kt.dim (splitWord C (shoreSide v) (halfDegree x v) i) y →
    K.A.coupon (C.split (shoreSide v) i) [] (splitWord C (shoreSide v) (halfDegree x v) i) y [] =
      EK.jn (shoreSide v) ((𝕊).gr EK vcp v i) y
  edge : ∀ y, Valid Kt.dim (edgeWord C) y → K.A.coupon C.edgeBox [] (edgeWord C) y [] = EK.edge y

theorem efLength_sectorItems (o m k : ℕ) : (sectorItems o m k).length =
    (if 1 ≤ k then 1 else 0) + (if k + 1 = m then 1 else 0) + (if k + 1 < m then 1 else 0) := by
  unfold sectorItems; split_ifs <;> simp

theorem gr_half (v : PublicExteriorSite (seedGraph x)) : (𝕊).gr EK vcp v (halfDegree x v) = (vcp v).grade := by
  unfold SeedMap.gr
  rw [show (𝕊).half v = halfDegree x v from rfl, Nat.sub_self]
  rfl

variable {C x wt EK vcp K}

theorem length_stripWord (hK : EntranceFaceKit C x wt EK vcp K) (v : PublicExteriorSite (seedGraph x)) (j : ℕ)
    (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) : ((𝕊).stripWord EK vcp v j).length = 1 := by
  rw [hK.strip v j h1 h2]; rfl

/-- **The letters of the legs of the corner `c_{k+1}`** of a vertex. -/
theorem cornerLetters (hK : EntranceFaceKit C x wt EK vcp K) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) :
    ((𝕊).cornerLegs EK vcp v (k + 1)).map ((𝕊).ltr EK vcp) =
      (if k = 0 then [] else [(C.classWire (shoreSide v) (halfDegree x v) k, true)]) ++
        (if k + 1 = halfDegree x v then [(C.readoutWire (wt v), true)]
          else [(C.classWire (shoreSide v) (halfDegree x v) (k + 1), false)]) := by
  unfold SeedMap.cornerLegs
  rw [List.map_append]
  congr 1
  · by_cases h0 : k = 0
    · simp [h0]
    · rw [if_neg (by omega), if_neg h0, Nat.add_sub_cancel,
        (𝕊).ltr_stripB EK vcp v (by omega) (show k < (𝕊).half v from hk), hK.strip v k (by omega) (by omega)]
      rfl
  · by_cases h1 : k + 1 = halfDegree x v
    · rw [if_pos (show k + 1 = (𝕊).half v from h1), if_pos h1, (𝕊).ltr_decLegs EK vcp v]
      exact hK.dec v
    · rw [if_neg (show ¬ k + 1 = (𝕊).half v from h1), if_neg h1,
        (𝕊).ltr_stripA EK vcp v (by omega) (show k + 1 < (𝕊).half v by
          show k + 1 < halfDegree x v; omega), hK.strip v (k + 1) (by omega) (by omega)]

theorem length_cornerLegs (hK : EntranceFaceKit C x wt EK vcp K) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) :
    ((𝕊).cornerLegs EK vcp v (k + 1)).length = (sectorItems (siteOffset x v) (halfDegree x v) k).length := by
  have := congrArg List.length (cornerLetters hK v k hk)
  rw [List.length_map] at this
  rw [this, efLength_sectorItems]
  split_ifs <;> simp <;> omega

/-! ## The value of a sector -/

/-- **The sector of the corner `c_{k+1}` is the content of the corner** of the seed state, at its incidence index
`a` and the indices `l` of its legs. -/
theorem sector_val (hK : EntranceFaceKit C x wt EK vcp K) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) (a : ℕ) (ha : a < Kt.dim (C.classWire (shoreSide v) 1 1)) (l : List ℕ)
    (hl : Valid Kt.dim (((𝕊).cornerLegs EK vcp v (k + 1)).map ((𝕊).ltr EK vcp)) l) :
    ((sectorTree C (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).efVal K 𝒲).f (a :: l) [] =
      (𝕊).content EK vcp v (k + 1) l [a] := by
  rw [cornerLetters hK v k hk] at hl
  have hhalf : (𝕊).half v = halfDegree x v := rfl
  have hsh : (𝕊).shore v = shoreSide v := rfl
  unfold SeedMap.content
  rw [hhalf, hsh]
  unfold sectorTree sectorTreeN
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have wc := fun j (h1 : 1 ≤ j) (h2 : j ≤ m) => efWord_class C x wt v j h1 h2
  have wcd := fun j (h1 : 1 ≤ j) (h2 : j ≤ m) => efWord_classDual C x wt v j h1 h2
  have wo := efWord_readout C x wt v
  have wi : (entranceAt C x wt).program.word (keepDual (halfDegree x v) (siteOffset x v) k) =
      [(C.classWire (shoreSide v) 1 1, true)] := efWord_keepDual C x wt hK.classWires v k hk
  rw [← hm, ← ho] at wc wcd
  rw [← ho] at wo
  by_cases h1 : m = 1
  · -- a vertex of half-degree one: the box `w_f`
    have hk0 : k = 0 := by omega
    subst hk0
    rw [if_pos h1, if_pos h1.symm, if_pos rfl]
    simp only [if_pos rfl, h1, if_pos (show (0 : ℕ) + 1 = 1 from rfl), List.nil_append] at hl
    obtain ⟨r, u, hr, hu, rfl⟩ := valid_cons_iff.mp hl
    rw [valid_nil_iff_sectors.mp hu]
    rw [valT_node]
    simp only [ENode.value, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have w2 := wcd 1 le_rfl (by omega)
    rw [h1] at w2
    rw [w2, wo]
    have := hK.wbox v [a, r] (by
      unfold wboxWord
      rw [← hm, h1]
      exact valid_cons ha (valid_cons hr valid_nil'))
    unfold wboxWord at this
    rw [← hm, h1] at this
    simpa using this
  · rw [if_neg h1]
    by_cases h0 : k = 0
    · -- the first corner: the cup of `W_{s,1}`
      subst h0
      rw [if_pos rfl, if_neg (by omega), if_pos rfl]
      rw [valT_node]
      simp only [ENode.value, NVal.cupOf]
      rw [wi]
      simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.reverse_singleton, true_and, List.reverse_cons, List.reverse_nil, List.nil_append]
      by_cases e : l = [a]
      · subst e; simp
      · rw [if_neg e, if_neg (fun h => e h.symm)]
    · rw [if_neg h0]
      by_cases h2 : k + 1 < m
      · -- a middle corner: the split box, its first leg rotated to the end
        rw [if_pos h2, if_neg (by omega), if_neg (by omega)]
        simp only [if_neg h0, if_neg (show ¬ k + 1 = m by omega), List.singleton_append] at hl
        obtain ⟨z, u, hz, hu, rfl⟩ := valid_cons_iff.mp hl
        obtain ⟨y, u', hy, hu', rfl⟩ := valid_cons_iff.mp hu
        rw [valid_nil_iff_sectors.mp hu']
        rw [valT_rot, valT_node]
        simp only [ENode.value, NVal.rotateOut, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [show o + k + 1 = o + (k + 1) by omega, show o + m + k = o + (m + k) by omega,
          wc (k + 1) (by omega) (by omega), wi, wcd k (by omega) (by omega)]
        have hs := length_stripWord hK v k (by omega) (by omega)
        unfold SeedMap.stripB
        simp only [List.length_map, List.length_range, hs]
        have := hK.split v (k + 1) (by omega) (by omega) [y, a, z] (by
          unfold splitWord incLetter
          rw [← hm]
          exact valid_cons hy (valid_cons ha (valid_cons (by simpa using hz) valid_nil')))
        unfold splitWord incLetter at this
        rw [← hm, show k + 1 - 1 = k by omega] at this
        simpa [hs] using this
      · -- the last corner: the split box closed against the box `w_f`
        have hkm : k + 1 = m := by omega
        rw [if_neg h2, if_pos hkm, if_neg (by omega)]
        simp only [if_neg h0, if_pos hkm, List.singleton_append] at hl
        obtain ⟨z, u, hz, hu, rfl⟩ := valid_cons_iff.mp hl
        obtain ⟨r, u', hr, hu', rfl⟩ := valid_cons_iff.mp hu
        rw [valid_nil_iff_sectors.mp hu']
        rw [valT_close, valT_juxt, valT_rot, valT_node, valT_node]
        simp only [ENode.value, NVal.closeOut, NVal.tensor, NVal.rotateOut, legWord, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        rw [show o + 2 * m - 1 = o + (m + (m - 1)) by omega, show o + 2 * m = o + (m + m) by omega,
          wc m (by omega) le_rfl, wcd (m - 1) (by omega) (by omega), wcd m (by omega) le_rfl, wo, wi]
        have hs := length_stripWord hK v (m - 1) (by omega) (by omega)
        unfold SeedMap.stripB
        rw [show k + 1 - 1 = m - 1 by omega]
        simp only [List.length_map, List.length_range, hs]
        have hstr : EK.str (shoreSide v) (vcp v).grade = [(C.classWire (shoreSide v) m m, false)] := by
          have := hK.strip v m (by omega) le_rfl
          unfold SeedMap.stripWord at this
          rw [gr_half] at this
          exact this
        rw [hstr, hK.dim]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, sumOver, List.length_cons,
          List.length_nil, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
          List.singleton_append, List.reverse_singleton]
        refine Finset.sum_congr rfl fun t _ => ?_
        have e1 := hK.split v m (by omega) le_rfl [t.val, a, z] (by
          unfold splitWord incLetter
          rw [← hm]
          exact valid_cons t.isLt (valid_cons ha (valid_cons (by rw [show m - 1 = k by omega]; simpa using hz) valid_nil')))
        have e2 := hK.wbox v [t.val, r] (by
          unfold wboxWord
          rw [← hm]
          exact valid_cons t.isLt (valid_cons hr valid_nil'))
        unfold splitWord incLetter at e1
        unfold wboxWord at e2
        rw [← hm, gr_half] at e1
        rw [← hm] at e2
        try simp only [List.cons_append, List.nil_append] at e1 e2 ⊢
        rw [e1, e2]
        ring

/-! ## The strings of a sector -/

/-- **The letters of the legs of a sector after its incidence leg**, at a vertex of the shore `s`, readout wire `w`
and half-degree `m`, in the sector `k`. -/
def sectorT (C : EntranceCodes) (s : Bool) (w m k : ℕ) : Word :=
  if m = 1 then [(w, true)]
  else if k = 0 then [(C.classWire s 1 1, false)]
  else if k + 1 < m then [(C.classWire s m k, true), (C.classWire s m (k + 1), false)]
  else [(C.classWire s m (m - 1), true), (w, true)]

/-- **The strings of a sector**: no input, and as output the incidence letter followed by the letters of its
legs. -/
theorem sector_word (hC : EntranceClassWires C) (v : PublicExteriorSite (seedGraph x)) (k : ℕ)
    (hk : k < halfDegree x v) :
    ((sectorTree C (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).efVal K 𝒲).src = [] ∧
      ((sectorTree C (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).efVal K 𝒲).tgt =
        incLetter C (shoreSide v) :: sectorT C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) k := by
  unfold sectorTree sectorTreeN sectorT
  set m := halfDegree x v with hm
  set o := siteOffset x v with ho
  have wc := fun j (h1 : 1 ≤ j) (h2 : j ≤ m) => efWord_class C x wt v j h1 h2
  have wcd := fun j (h1 : 1 ≤ j) (h2 : j ≤ m) => efWord_classDual C x wt v j h1 h2
  have wo := efWord_readout C x wt v
  have wi : (entranceAt C x wt).program.word (keepDual (halfDegree x v) (siteOffset x v) k) =
      [(C.classWire (shoreSide v) 1 1, true)] := efWord_keepDual C x wt hC v k hk
  rw [← hm, ← ho] at wc wcd
  rw [← ho] at wo
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    subst hk0
    simp only [if_pos h1]
    refine ⟨rfl, ?_⟩
    rw [valT_node]
    simp only [ENode.value, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have w2 := wcd 1 le_rfl (by omega)
    rw [h1] at w2
    rw [w2, wo]
    rfl
  · simp only [if_neg h1]
    by_cases h0 : k = 0
    · subst h0
      simp only [if_true]
      refine ⟨rfl, ?_⟩
      rw [valT_node]
      simp only [ENode.value, NVal.cupOf]
      rw [wi]
      rfl
    · simp only [if_neg h0]
      by_cases h2 : k + 1 < m
      · simp only [if_pos h2]
        refine ⟨rfl, ?_⟩
        rw [valT_rot, valT_node]
        simp only [ENode.value, NVal.rotateOut, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [show o + k + 1 = o + (k + 1) by omega, show o + m + k = o + (m + k) by omega,
          wc (k + 1) (by omega) (by omega), wi, wcd k (by omega) (by omega)]
        rfl
      · simp only [if_neg h2]
        refine ⟨rfl, ?_⟩
        rw [valT_close, valT_juxt, valT_rot, valT_node, valT_node]
        simp only [ENode.value, NVal.closeOut, NVal.tensor, NVal.rotateOut, legWord, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        rw [show o + 2 * m - 1 = o + (m + (m - 1)) by omega, show o + 2 * m = o + (m + m) by omega,
          wc m (by omega) le_rfl, wcd (m - 1) (by omega) (by omega), wcd m (by omega) le_rfl, wo, wi]
        rfl

theorem length_sectorT (C : EntranceCodes) (s : Bool) (w o m k : ℕ) (hk : k < m) :
    (sectorT C s w m k).length = (sectorItems o m k).length := by
  rw [efLength_sectorItems]
  unfold sectorT
  split_ifs <;> (try simp) <;> omega

/-- **The strings of a sector**: no input, and as output the incidence letter followed by one letter for each item of
its dart. -/
theorem sector_tgt (hC : EntranceClassWires C) (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    ((sectorTree C (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).efVal K 𝒲).src = [] ∧
      ∃ T, ((sectorTree C (shoreSide v) (wt v) (halfDegree x v) (siteOffset x v) k).efVal K 𝒲).tgt =
        incLetter C (shoreSide v) :: T ∧ T.length = (sectorItems (siteOffset x v) (halfDegree x v) k).length :=
  ⟨(sector_word hC v k hk).1, _, (sector_word hC v k hk).2, length_sectorT C _ _ _ _ _ hk⟩

/-! ## The value of a pair of sectors -/

theorem cornerIdx_odd (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h : 2 * k + 1 < 2 * (𝕊).half v) :
    (𝕊).cornerIdx ⟨v, ⟨2 * k + 1, h⟩⟩ = k + 1 := by
  unfold SeedMap.cornerIdx; simp only; omega

theorem legsOf_odd (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h : 2 * k + 1 < 2 * (𝕊).half v) :
    (𝕊).legsOf EK vcp ⟨v, ⟨2 * k + 1, h⟩⟩ = (𝕊).cornerLegs EK vcp v (k + 1) := by
  unfold SeedMap.legsOf
  rw [if_pos (by simp only; omega), cornerIdx_odd]

theorem dartTree_eq (d : IDart x) : dartTree C x wt d = sectorTree C (shoreSide (ihost x d)) (wt (ihost x d))
    (halfDegree x (ihost x d)) (siteOffset x (ihost x d)) (sectorIndex x d) := rfl

/-- The leaf of the wire `W_{s,1}` of the sector of an unshaded dart. -/
theorem efWord_dartKeep (hC : EntranceClassWires C) (d : IDart x) (hd : icol x d = false) :
    (entranceAt C x wt).program.word (dartKeep x d) = [(C.classWire (shoreSide (ihost x d)) 1 1, false)] :=
  efWord_keepNode C x wt hC (ihost x d) _ (ef_sectorIndex_lt x d hd)

theorem dartItems_eq (d : IDart x) :
    dartItems x d = sectorItems (siteOffset x (ihost x d)) (halfDegree x (ihost x d)) (sectorIndex x d) := rfl

/-- **The strings of a pair of sectors**: no input, and one output letter for each item of the two darts. -/
theorem pair_src_len (hC : EntranceClassWires C) (dR dL : IDart x) (hdR : icol x dR = false) (hdL : icol x dL = false) :
    ((pairTree C x wt dR dL).efVal K 𝒲).src = [] ∧
      ((pairTree C x wt dR dL).efVal K 𝒲).tgt.length = (dartItems x dR).length + (dartItems x dL).length := by
  obtain ⟨sR, TR, eR, lTR⟩ := sector_tgt (C := C) (wt := wt) (K := K) hC (ihost x dR) (sectorIndex x dR)
    (ef_sectorIndex_lt x dR hdR)
  obtain ⟨sL, TL, eL, lTL⟩ := sector_tgt (C := C) (wt := wt) (K := K) hC (ihost x dL) (sectorIndex x dL)
    (ef_sectorIndex_lt x dL hdL)
  rw [← dartTree_eq] at sR eR sL eL
  rw [← dartItems_eq] at lTR lTL
  unfold pairTree pairTreeN
  rw [valT_close, valT_juxt, valT_rot, valT_close, valT_juxt, valT_rot, valT_node]
  refine ⟨?_, ?_⟩
  · simp [NVal.closeOut, NVal.tensor, NVal.rotateOut, ENode.value, legWord, sR, sL]
  · simp only [NVal.closeOut, NVal.tensor, NVal.rotateOut, ENode.value, legWord, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, eR, eL, efWord_dartKeep hC dR hdR, efWord_dartKeep hC dL hdL, List.length_append, List.length_take,
      List.length_drop, List.length_cons, List.length_nil, lTR, lTL]
    omega

variable (C wt) in
/-- The letters of the legs of the sector of an unshaded dart after its incidence leg. -/
def dartT (d : IDart x) : Word :=
  sectorT C (shoreSide (ihost x d)) (C.readoutWire (wt (ihost x d))) (halfDegree x (ihost x d)) (sectorIndex x d)

/-- **The strings of a pair of sectors**: the letters of the legs of the right sector, then those of the left one. -/
theorem pair_word (hC : EntranceClassWires C) (dR dL : IDart x) (hdR : icol x dR = false) (hdL : icol x dL = false)
    (hR : shoreSide (ihost x dR) = true) (hL : shoreSide (ihost x dL) = false) :
    ((pairTree C x wt dR dL).efVal K 𝒲).tgt = dartT C wt dR ++ dartT C wt dL := by
  have hkR := ef_sectorIndex_lt x dR hdR
  obtain ⟨-, eR⟩ := sector_word (C := C) (wt := wt) (K := K) hC (ihost x dR) (sectorIndex x dR) hkR
  obtain ⟨-, eL⟩ := sector_word (C := C) (wt := wt) (K := K) hC (ihost x dL) (sectorIndex x dL)
    (ef_sectorIndex_lt x dL hdL)
  rw [← dartTree_eq] at eR eL
  have lR := length_sectorT C (shoreSide (ihost x dR)) (C.readoutWire (wt (ihost x dR))) (siteOffset x (ihost x dR))
    _ _ hkR
  rw [← dartItems_eq] at lR
  have kR := efWord_dartKeep (C := C) (wt := wt) hC dR hdR
  have kL := efWord_dartKeep (C := C) (wt := wt) hC dL hdL
  rw [hR] at kR eR
  rw [hL] at kL eL
  unfold dartT
  rw [hR, hL]
  rw [hR] at lR
  unfold pairTree pairTreeN
  rw [valT_close, valT_juxt, valT_rot, valT_close, valT_juxt, valT_rot, valT_node]
  simp only [NVal.closeOut, NVal.tensor, NVal.rotateOut, ENode.value, legWord, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, eR, eL, kR, kL, List.length_cons, List.length_nil, incLetter]
  generalize sectorT C true (C.readoutWire (wt (ihost x dR))) (halfDegree x (ihost x dR)) (sectorIndex x dR) = TR at lR ⊢
  generalize sectorT C false (C.readoutWire (wt (ihost x dL))) (halfDegree x (ihost x dL)) (sectorIndex x dL) = TL
  rw [← lR]
  simp [List.take_append_of_le_length, List.drop_append_of_le_length]

/-- **The pair of sectors at the two ends of an edge is the map of the pair of corners** of the seed state, the
corner of the right shore first. -/
theorem pair_val (hK : EntranceFaceKit C x wt EK vcp K) (dR dL : IDart x) (hdR : icol x dR = false)
    (hdL : icol x dL = false) (hR : shoreSide (ihost x dR) = true) (hL : shoreSide (ihost x dL) = false)
    (lR lL : List ℕ)
    (vlR : Valid Kt.dim (((𝕊).cornerLegs EK vcp (ihost x dR) (sectorIndex x dR + 1)).map ((𝕊).ltr EK vcp)) lR)
    (vlL : Valid Kt.dim (((𝕊).cornerLegs EK vcp (ihost x dL) (sectorIndex x dL + 1)).map ((𝕊).ltr EK vcp)) lL)
    (h₁ : 2 * sectorIndex x dR + 1 < 2 * (𝕊).half (ihost x dR))
    (h₂ : 2 * sectorIndex x dL + 1 < 2 * (𝕊).half (ihost x dL)) :
    ((pairTree C x wt dR dL).efVal K 𝒲).f (lR ++ lL) [] =
      (𝕊).pairMap EK vcp ⟨ihost x dR, ⟨2 * sectorIndex x dR + 1, h₁⟩⟩
        ⟨ihost x dL, ⟨2 * sectorIndex x dL + 1, h₂⟩⟩ (lR ++ lL) := by
  have hkR := ef_sectorIndex_lt x dR hdR
  have hkL := ef_sectorIndex_lt x dL hdL
  obtain ⟨sR, TR, eR, lTR⟩ := sector_tgt (C := C) (wt := wt) (K := K) hK.classWires (ihost x dR) (sectorIndex x dR) hkR
  obtain ⟨sL, TL, eL, lTL⟩ := sector_tgt (C := C) (wt := wt) (K := K) hK.classWires (ihost x dL) (sectorIndex x dL) hkL
  rw [← dartTree_eq] at sR eR sL eL
  rw [← dartItems_eq] at lTR lTL
  have llR : lR.length = (dartItems x dR).length := by
    have := List.Forall₂.length_eq vlR
    rw [List.length_map, length_cornerLegs hK _ _ hkR] at this
    rw [dartItems_eq]; omega
  have lLR : ((𝕊).legsOf EK vcp ⟨ihost x dR, ⟨2 * sectorIndex x dR + 1, h₁⟩⟩).length = lR.length := by
    rw [legsOf_odd, length_cornerLegs hK _ _ hkR, llR, dartItems_eq]
  have svR := sector_val hK (ihost x dR) (sectorIndex x dR) hkR
  have svL := sector_val hK (ihost x dL) (sectorIndex x dL) hkL
  rw [← dartTree_eq, hR] at svR
  rw [← dartTree_eq, hL] at svL
  unfold SeedMap.pairMap
  rw [lLR, cornerIdx_odd, cornerIdx_odd, List.take_left' rfl, List.drop_left' rfl, hK.strOne, hK.strOne]
  unfold pairTree pairTreeN
  rw [valT_close, valT_juxt, valT_rot, valT_close, valT_juxt, valT_rot, valT_node]
  set VR := (dartTree C x wt dR).efVal K 𝒲
  set VL := (dartTree C x wt dL).efVal K 𝒲
  have kR := efWord_dartKeep (C := C) (wt := wt) hK.classWires dR hdR
  have kL := efWord_dartKeep (C := C) (wt := wt) hK.classWires dL hdL
  rw [hR] at kR
  rw [hL] at kL
  have hE : ((ENode.fixed C.edgeBox [] [dartKeep x dR, dartKeep x dL]).value K 𝒲 fun _ => NVal.unit) =
      ⟨[], edgeWord C, K.A.coupon C.edgeBox [] (edgeWord C)⟩ := by
    simp only [ENode.value, legWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, kR, kL]
    rfl
  rw [hE]
  rw [hR] at eR
  rw [hL] at eL
  set c := K.A.coupon C.edgeBox [] (edgeWord C)
  set nR := (dartItems x dR).length
  have wR : ((entranceAt C x wt).program.word (dartKeep x dR)).length = 1 := by rw [kR]; rfl
  have wL : ((entranceAt C x wt).program.word (dartKeep x dL)).length = 1 := by rw [kL]; rfl
  rw [wR, wL]
  set E : NVal := ⟨[], edgeWord C, c⟩
  set J1 := (NVal.rotateOut 1 E).tensor VR
  have tJ1 : J1.tgt = [(C.classWire false 1 1, false), (C.classWire true 1 1, false),
      (C.classWire true 1 1, true)] ++ TR := by
    show (edgeWord C).drop 1 ++ (edgeWord C).take 1 ++ VR.tgt = _
    rw [eR]; rfl
  set C1 := NVal.closeOut K.A.dim 1 1 J1
  have tC1 : C1.tgt = (C.classWire false 1 1, false) :: TR := by
    show J1.tgt.take 1 ++ J1.tgt.drop (1 + 2 * 1) = _
    rw [tJ1]; rfl
  have fC1 : ∀ b, C1.f (b :: lR) [] = ∑ i : Fin (Kt.dim (C.classWire true 1 1)),
      c [i.val, b] [] * VR.f (i.val :: lR) [] := by
    intro b
    show sumOver K.A.dim ((J1.tgt.drop 1).take 1) (fun u => J1.f ((b :: lR).take 1 ++ u ++ u.reverse ++
      (b :: lR).drop 1) []) = _
    rw [tJ1, hK.dim]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append, sumOver]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (NVal.rotateOut 1 E).f (List.take 2 (b :: i.val :: i.val :: lR)) (List.take 0 []) *
      VR.f (List.drop 2 (b :: i.val :: i.val :: lR)) (List.drop 0 []) = _
    simp [NVal.rotateOut, E, edgeWord]
  set R1 := NVal.rotateOut 1 C1
  have tR1 : R1.tgt = TR ++ [(C.classWire false 1 1, false)] := by
    show C1.tgt.drop 1 ++ C1.tgt.take 1 = _
    rw [tC1]; rfl
  have fR1 : ∀ b, R1.f (lR ++ [b]) [] = C1.f (b :: lR) [] := by
    intro b
    show C1.f ((lR ++ [b]).drop (C1.tgt.length - 1) ++ (lR ++ [b]).take (C1.tgt.length - 1)) [] = _
    rw [tC1, List.length_cons, Nat.add_sub_cancel, lTR, ← llR, List.drop_left' rfl, List.take_left' rfl]
    rfl
  set J2 := R1.tensor VL
  have tJ2 : J2.tgt = TR ++ ([(C.classWire false 1 1, false), (C.classWire false 1 1, true)] ++ TL) := by
    show R1.tgt ++ VL.tgt = _
    rw [tR1, eL]; simp [incLetter]
  have hsrcR1 : R1.src = [] := by
    show C1.src = []
    show J1.src = []
    show E.src ++ VR.src = []
    rw [sR]; rfl
  show sumOver K.A.dim ((J2.tgt.drop nR).take 1) (fun u => J2.f ((lR ++ lL).take nR ++ u ++ u.reverse ++
    (lR ++ lL).drop nR) []) = _
  have hTl : TR.length = lR.length := by rw [lTR, llR]
  rw [tJ2, show nR = TR.length from lTR.symm, List.drop_left' rfl, hTl, List.take_left' rfl,
    List.drop_left' rfl, hK.dim]
  simp only [List.cons_append, List.take_succ_cons, List.take_zero, sumOver, List.nil_append,
    List.singleton_append, List.append_assoc, List.reverse_singleton]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tensor_f_nil _ _ hsrcR1, tR1, List.length_append, lTR, ← llR, List.length_singleton]
  rw [show lR ++ b.val :: b.val :: lL = (lR ++ [b.val]) ++ (b.val :: lL) by simp,
    List.take_left' (by simp), List.drop_left' (by simp), fR1, fC1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have va : Valid Kt.dim (edgeWord C) [a.val, b.val] := valid_cons a.isLt (valid_cons b.isLt valid_nil')
  rw [svR a.val a.isLt lR vlR, svL b.val b.isLt lL vlL, show c [a.val, b.val] [] = EK.edge [a.val, b.val] from hK.edge _ va]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.length_cons,
    List.length_nil]
  try ring

end Instance

end SymPlGH.Paper.Section14Record
