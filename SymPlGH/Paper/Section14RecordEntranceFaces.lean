module

public import SymPlGH.Paper.Section14RecordEntranceFacesSectors
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The faces of the record of `D₀` (Lemma 14.21)

The unshaded faces of the record of the diagram `D₀` are the faces of its open state (`entranceState`): the first face
of the record is the outer face, and the others are the inner white faces in the order of the seed map
(`entrance_faces`). For each face:

* the corner of the seed state at which the walk turns before an unshaded dart `d` is the white corner
  `c_{k+1} = (v, 2k + 1)` of the site `v` of `d`, `k` the index of its sector (`kappa_eq`), and its legs are the legs
  of the items of `d` (`legs_sector`), with the legs named as in the seed state (`EntranceNames`, `entranceNaming`);
* the reading of the face is the reading of the record, rotated by one item at the outer face (where the reading of
  the outer region starts after the mark, and there is none);
* the content of the face is the region map of its corners: along the walk the shores alternate, so that the pairs of
  sectors of the record, the right shore first, are the pairs of corners of the seed state, and each pair of sectors
  is the map of its pair of corners (`pair_val`); at the outer face both carry the fixed scalars of the entrance.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Lists -/

theorem forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {A : List α} {B : List β}, A.map f = B.map g → List.Forall₂ (fun a b => f a = g b) A B
  | [], [], _ => .nil
  | a :: A, b :: B, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem forall₂_and_right {α β : Type} {Rl : α → β → Prop} {Q : β → Prop} :
    ∀ {A : List α} {B : List β}, List.Forall₂ Rl A B → (∀ b ∈ B, Q b) → List.Forall₂ (fun a b => Rl a b ∧ Q b) A B
  | [], [], .nil, _ => .nil
  | _ :: _, b :: _, .cons h t, hq => .cons ⟨h, hq b (by simp)⟩ (forall₂_and_right t fun b' hb' => hq b' (by simp [hb']))

/-- **A listed cycle, rotated back by one and moved by the permutation**, is the cycle. -/
theorem IsCycleList.map_rotate_back {α : Type} {p : Equiv.Perm α} {l : List α} (h : IsCycleList p l) :
    (l.rotate (l.length - 1)).map p = l := by
  have hn := h.length_pos
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_rotate, h.2.2 _ (Nat.mod_lt _ hn)]
  have e : ((i + (l.length - 1)) % l.length + 1) % l.length = i := by
    rw [IsCycleList.mod_succ_add, show i + (l.length - 1 + 1) = i + l.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h2]
  simp only [e]

theorem scaleOuter_outerMap {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c : ℂ) (l : List ℕ) :
    (st.scaleOuter c).outerMap l = c * st.outerMap l := rfl

theorem ustate_outerMap {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
    (vcp : V → VCoupon) (cn : SM.D → ℕ) : (SM.ustate EK vcp cn).outerMap = SM.uouterMap EK vcp := rfl

theorem scaleOuter_ltr {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c : ℂ) :
    (st.scaleOuter c).ltr = st.ltr := rfl

theorem ustate_ltr {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
    (vcp : V → VCoupon) (cn : SM.D → ℕ) : (SM.ustate EK vcp cn).ltr = SM.ltr EK vcp := rfl

theorem scaleOuter_whites {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (c : ℂ) :
    (st.scaleOuter c).whites = st.whites := rfl

theorem ustate_whites {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
    (vcp : V → VCoupon) (cn : SM.D → ℕ) :
    (SM.ustate EK vcp cn).whites = SM.whites.map fun ds => ⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩ := rfl

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon) (K : RecordKit)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

set_option quotPrecheck false in
local notation "𝒲" => (entranceAt C x wt).program
local notation "𝕊" => instSeedMap x

/-! ## The names of the legs -/

/-- **The legs of the record named as in the seed state**: the `i`-th leg of the readout of a site (key `o`, the
first node of the site) is the `i`-th name at the root dart of the site; the near and the far side of the crossing on
the leg of the corner `j` (key `o + j`) are the names of the two sides of the strip on the black corner `b_j` (the
first side on the string, the second, after its one letter, on the dual string). -/
def EntranceNames (nm : Naming) : Prop :=
  ∀ v : PublicExteriorSite (seedGraph x), (∀ i, nm (siteOffset x v) readSide i = (𝕊).nm ((𝕊).root v) i) ∧
    ∀ j, 1 ≤ j → j < halfDegree x v → ∀ i,
      nm (siteOffset x v + j) nearSide i = (𝕊).nm ((𝕊).stripDart v j) i ∧
        nm (siteOffset x v + j) farSide i = (𝕊).nm ((𝕊).stripDart v j) (1 + i)

open Classical in
/-- **The naming of the legs of the record of `D₀`**: at a key in the block of a site, the names of the seed state. -/
def entranceNaming : Naming := fun κ s i =>
  if h : ∃ v, siteOffset x v ≤ κ ∧ κ < siteOffset x v + halfDegree x v then
    if κ = siteOffset x (Classical.choose h) then (𝕊).nm ((𝕊).root (Classical.choose h)) i
    else (𝕊).nm ((𝕊).stripDart (Classical.choose h) (κ - siteOffset x (Classical.choose h)))
      (if s = farSide then 1 + i else i)
  else 0

theorem entranceNaming_eq (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < halfDegree x v) (sd i : ℕ) :
    entranceNaming x (siteOffset x v + j) sd i = if j = 0 then (𝕊).nm ((𝕊).root v) i
      else (𝕊).nm ((𝕊).stripDart v j) (if sd = farSide then 1 + i else i) := by
  have h : ∃ w, siteOffset x w ≤ siteOffset x v + j ∧ siteOffset x v + j < siteOffset x w + halfDegree x w :=
    ⟨v, by omega, by omega⟩
  have e : Classical.choose h = v := by
    have hc := Classical.choose_spec h
    exact ef_site_eq_of_key x hc.1 hc.2 (by omega) (by omega)
  unfold entranceNaming
  rw [dif_pos h]
  simp only [e]
  by_cases h0 : j = 0
  · subst h0; simp
  · rw [if_neg (by omega), if_neg h0, Nat.add_sub_cancel_left]

theorem entranceNaming_names : EntranceNames x (entranceNaming x) := by
  intro v
  have hm := halfDegree_pos x v
  refine ⟨fun i => ?_, fun j h1 h2 i => ?_⟩
  · have := entranceNaming_eq x v 0 (by omega) readSide i
    simpa using this
  · simp only [entranceNaming_eq x v j h2, if_neg (show j ≠ 0 by omega)]
    simp [nearSide, farSide]

/-! ## The corner before an unshaded dart -/

/-- The corner of the seed state at which the walk turns before a dart: `left⁻¹` of the dart. -/
def kappa (d : IDart x) : (𝕊).D := (sdart x).symm ((rotP x)⁻¹ d)

theorem kappa_bound (d : IDart x) (hd : icol x d = false) :
    2 * sectorIndex x d + 1 < 2 * (𝕊).half (ihost x d) := by
  have := ef_sectorIndex_lt x d hd
  show 2 * sectorIndex x d + 1 < 2 * halfDegree x (ihost x d)
  omega

theorem kappa_aux (d : IDart x) (hd : icol x d = false) :
    (((rotP x)⁻¹ ^ (2 * sectorIndex x d)) (firstBlack x (ihost x d))).val = ((rotP x)⁻¹ d).val := by
  have hm := ef_mem_siteDarts_rot_inv x d hd
  have hk := ef_sectorIndex_lt x d hd
  have h2 := List.idxOf_lt_length_iff.mpr hm
  have hq : (siteDarts x (ihost x d))[(siteDarts x (ihost x d)).idxOf ((rotP x)⁻¹ d).val]? =
      some ((rotP x)⁻¹ d).val := by rw [List.getElem?_eq_getElem h2, List.getElem_idxOf h2]
  rw [← ef_sectorIndex_eq, ef_siteDarts_eq, List.getElem?_map, List.getElem?_range hk] at hq
  exact Option.some.inj hq

/-- **The corner before an unshaded dart** `d` is the white corner `(v, 2k + 1)` of its site `v`, `k` the index of
its sector. -/
theorem kappa_eq (d : IDart x) (hd : icol x d = false) :
    kappa x d = ⟨ihost x d, ⟨2 * sectorIndex x d + 1, kappa_bound x d hd⟩⟩ := by
  unfold kappa
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [← kappa_aux x d hd]
  have e1 : sdart x ⟨ihost x d, ⟨2 * sectorIndex x d + 1, kappa_bound x d hd⟩⟩ =
      dartAt x ⟨ihost x d, ⟨2 * sectorIndex x d + 1, kappa_bound x d hd⟩⟩ := instDart_apply x _
  rw [e1, dartAt_eq]
  have e3 : ((rotP x)⁻¹ ^ (2 * sectorIndex x d + 1)) (iroot x (ihost x d)) =
      ((rotP x)⁻¹ ^ (2 * sectorIndex x d)) (firstBlack x (ihost x d)) := by
    rw [pow_succ, Equiv.Perm.mul_apply]
    unfold iroot
    simp
  rw [e3]

variable {C x wt EK vcp K}

/-- **The legs of the corner `c_{k+1}` are the legs of the items of its sector.** -/
theorem corner_readingLegs (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm)
    (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    (𝕊).cornerLegs EK vcp v (k + 1) = readingLegs 𝒲 nm (sectorItems (siteOffset x v) (halfDegree x v) k) := by
  obtain ⟨hr, hc⟩ := hnm v
  have hB : 1 ≤ k → (𝕊).stripB EK vcp v k = [(𝕊).nm ((𝕊).stripDart v k) 1] := by
    intro h1
    unfold SeedMap.stripB
    rw [length_stripWord hK v k h1 (by omega)]
    rfl
  have hA : k + 1 < halfDegree x v → (𝕊).stripA EK vcp v (k + 1) = [(𝕊).nm ((𝕊).stripDart v (k + 1)) 0] := by
    intro h1
    unfold SeedMap.stripA
    rw [length_stripWord hK v (k + 1) (by omega) (by omega)]
    rfl
  have hD : (𝕊).decLegs Kt vcp v = [(𝕊).nm ((𝕊).root v) 0] := by
    unfold SeedMap.decLegs
    rw [show (𝕊).shore v = shoreSide v from rfl, hK.dec v]
    rfl
  have lF : 1 ≤ k → RItem.legs 𝒲 nm ⟨siteOffset x v + k, some true, siteOffset x v + k⟩ =
      [(𝕊).nm ((𝕊).stripDart v k) 1] := by
    intro h1
    unfold RItem.legs names
    rw [efWord_class C x wt v k h1 (by omega)]
    simp only [RItem.sideCode, List.length_singleton, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [(hc k h1 hk 0).2]
  have lN : k + 1 < halfDegree x v → RItem.legs 𝒲 nm ⟨siteOffset x v + (k + 1), some false,
      siteOffset x v + (k + 1)⟩ = [(𝕊).nm ((𝕊).stripDart v (k + 1)) 0] := by
    intro h1
    unfold RItem.legs names
    rw [efWord_class C x wt v (k + 1) (by omega) (by omega)]
    simp only [RItem.sideCode, List.length_singleton, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [(hc (k + 1) (by omega) h1 0).1]
  have lR : RItem.legs 𝒲 nm ⟨siteOffset x v, none, siteOffset x v⟩ = [(𝕊).nm ((𝕊).root v) 0] := by
    unfold RItem.legs names
    rw [efWord_readout C x wt v]
    simp only [RItem.sideCode, List.length_singleton, List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
    rw [hr 0]
  have c1 : (if k + 1 = 1 then [] else (𝕊).stripB EK vcp v (k + 1 - 1)) =
      (if 1 ≤ k then [(⟨siteOffset x v + k, some true, siteOffset x v + k⟩ : RItem)] else []).flatMap
        (RItem.legs 𝒲 nm) := by
    by_cases h0 : k = 0
    · rw [if_pos (by omega), if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, hB (by omega), List.flatMap_cons,
        List.flatMap_nil, List.append_nil, lF (by omega)]
  have c2 : (if k + 1 = halfDegree x v then (𝕊).decLegs Kt vcp v else (𝕊).stripA EK vcp v (k + 1)) =
      (if k + 1 = halfDegree x v then [(⟨siteOffset x v, none, siteOffset x v⟩ : RItem)] else []).flatMap
        (RItem.legs 𝒲 nm) ++
      (if k + 1 < halfDegree x v then [(⟨siteOffset x v + (k + 1), some false, siteOffset x v + (k + 1)⟩ : RItem)]
        else []).flatMap (RItem.legs 𝒲 nm) := by
    by_cases h1 : k + 1 = halfDegree x v
    · rw [if_pos h1, if_pos h1, if_neg (by omega), hD, List.flatMap_cons, List.flatMap_nil, List.append_nil, lR]
      rfl
    · rw [if_neg h1, if_neg h1, if_pos (by omega), hA (by omega), List.flatMap_cons, List.flatMap_nil,
        List.append_nil, lN (by omega)]
      rfl
  unfold SeedMap.cornerLegs sectorItems readingLegs
  rw [show (𝕊).half v = halfDegree x v from rfl, c1, c2, List.flatMap_append, List.flatMap_append,
    List.append_assoc]

/-- **The legs of the corner before an unshaded dart are the legs of the items of the dart.** -/
theorem legs_sector (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) (d : IDart x)
    (hd : icol x d = false) : (𝕊).legsOf EK vcp (kappa x d) = readingLegs 𝒲 nm (dartItems x d) := by
  rw [kappa_eq x d hd, legsOf_odd]
  unfold dartItems
  rw [ef_dartSite_eq]
  exact corner_readingLegs hK hnm _ _ (ef_sectorIndex_lt x d hd)

variable (x)

/-! ## The walk of an unshaded face -/

theorem shore_facePerm_pow (d : IDart x) : ∀ i : ℕ,
    shoreSide (ihost x (((facePerm x) ^ i) d)) = if i % 2 = 0 then shoreSide (ihost x d) else !shoreSide (ihost x d)
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, facePerm_eq, Equiv.Perm.mul_apply, shore_face, ← facePerm_eq,
      shore_facePerm_pow d i]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Bool.not_not]

theorem even_length_faceWalk (d : IDart x) : (faceWalk x d).length % 2 = 0 := by
  have hl : (faceWalk x d).length = Function.minimalPeriod (facePerm x) d := by simp [faceWalk]
  have h := shore_facePerm_pow x d (Function.minimalPeriod (facePerm x) d)
  rw [pow_minimalPeriod] at h
  rw [hl]
  by_contra hc
  rw [if_neg hc] at h
  cases e : shoreSide (ihost x d) <;> rw [e] at h <;> simp at h

theorem getElem_faceWalk (d : IDart x) (i : ℕ) (hi : i < (faceWalk x d).length) :
    (faceWalk x d)[i] = ((facePerm x) ^ i) d := by
  simp [faceWalk]

/-- **Darts taken two at a time, the right shore first.** -/
def RLPairs : List (IDart x) → Prop
  | [] => True
  | [_] => False
  | a :: b :: l => shoreSide (ihost x a) = true ∧ shoreSide (ihost x b) = false ∧ RLPairs l

theorem rlPairs_of : ∀ L : List (IDart x), L.length % 2 = 0 →
    (∀ i (hi : i < L.length), shoreSide (ihost x L[i]) = decide (i % 2 = 0)) → RLPairs x L
  | [], _, _ => trivial
  | [_], h, _ => by simp at h
  | a :: b :: l, h, hs => by
    refine ⟨hs 0 (by simp), hs 1 (by simp), rlPairs_of l (by simp at h; omega) ?_⟩
    intro i hi
    have := hs (i + 2) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    rw [this]
    simp only [decide_eq_decide]
    omega

/-- **Against the walk of a face from a dart of the left shore, the darts come in pairs, the right shore first.** -/
theorem rlPairs_reverse (d : IDart x) (hd : shoreSide (ihost x d) = false) : RLPairs x (faceWalk x d).reverse := by
  have he := even_length_faceWalk x d
  refine rlPairs_of x _ (by simpa using he) fun i hi => ?_
  rw [List.getElem_reverse, getElem_faceWalk, shore_facePerm_pow, hd]
  simp only [List.length_reverse] at hi
  split_ifs with h
  · simp only [Bool.false_eq, decide_eq_false_iff_not]; omega
  · simp only [Bool.not_false, Bool.true_eq, decide_eq_true_eq]; omega

theorem icol_faceWalk (d : IDart x) (hd : icol x d = false) : ∀ e ∈ faceWalk x d, icol x e = false := by
  intro e he
  simp only [faceWalk, List.mem_map] at he
  obtain ⟨k, -, rfl⟩ := he
  rw [icol_facePerm_pow, hd]

variable {x}

/-! ## The content of a face -/

/-- **The region map of the corners of pairs of darts is the content of the pairs of sectors.** -/
theorem region_pairs (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) :
    ∀ u : List (IDart x), RLPairs x u → (∀ d ∈ u, icol x d = false) → ∀ l : List ℕ,
      Valid Kt.dim ((u.flatMap fun d => (𝕊).legsOf EK vcp (kappa x d)).map ((𝕊).ltr EK vcp)) l →
      (𝕊).regionOf EK vcp (u.map (kappa x)) l = prodChunks ((pairTrees C x wt u).map fun t => t.efVal K 𝒲) l
  | [], _, _, _, _ => by simp [SeedMap.regionOf, pairTrees, prodChunks]
  | [_], h, _, _, _ => h.elim
  | dR :: dL :: rest, ⟨hR, hL, hrest⟩, hcol, l, hv => by
    have hdR := hcol dR (by simp)
    have hdL := hcol dL (by simp)
    obtain ⟨-, hlen⟩ := pair_src_len (C := C) (wt := wt) (K := K) hK.classWires dR dL hdR hdL
    have lA : ((𝕊).legsOf EK vcp (kappa x dR)).length = (dartItems x dR).length := by
      rw [kappa_eq x dR hdR, legsOf_odd, length_cornerLegs hK _ _ (ef_sectorIndex_lt x dR hdR)]; rfl
    have lB : ((𝕊).legsOf EK vcp (kappa x dL)).length = (dartItems x dL).length := by
      rw [kappa_eq x dL hdL, legsOf_odd, length_cornerLegs hK _ _ (ef_sectorIndex_lt x dL hdL)]; rfl
    simp only [List.map_cons, SeedMap.regionOf, pairTrees, prodChunks]
    rw [hlen, lA, lB]
    simp only [List.flatMap_cons, List.map_append, ← List.append_assoc] at hv
    have v12 := valid_append_split' hv
    rw [List.length_append, List.length_map, List.length_map, lA, lB] at v12
    congr 1
    · -- the pair
      have vp := v12.1
      have vR := (valid_append_split' vp).1
      have vL := (valid_append_split' vp).2
      rw [List.length_map, lA] at vR vL
      rw [← List.take_append_drop (dartItems x dR).length (l.take _)]
      rw [kappa_eq x dR hdR, legsOf_odd] at vR
      rw [kappa_eq x dL hdL, legsOf_odd] at vL
      rw [kappa_eq x dR hdR, kappa_eq x dL hdL]
      exact (pair_val hK dR dL hdR hdL hR hL _ _ vR vL _ _).symm
    · exact region_pairs hK hnm rest hrest (fun d hd => hcol d (by simp [hd])) _ v12.2

/-! ## The trees of the faces refer to nothing at their leaves -/

variable (C wt) in
theorem plain_sectorTree (s : Bool) (key m o k : ℕ) : (sectorTree C s key m o k).Plain := by
  unfold sectorTree sectorTreeN
  split_ifs <;> first | rfl | exact ⟨rfl, rfl⟩

variable (C wt) in
theorem plain_pairTree (dR dL : IDart x) : (pairTree C x wt dR dL).Plain :=
  ⟨⟨rfl, plain_sectorTree C _ _ _ _ _⟩, plain_sectorTree C _ _ _ _ _⟩

variable (C wt) in
theorem plain_pairTrees : ∀ u : List (IDart x), ∀ t ∈ pairTrees C x wt u, t.Plain
  | dR :: dL :: l => by
    intro t ht
    simp only [pairTrees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact plain_pairTree C wt dR dL
    · exact plain_pairTrees l t ht
  | [] => by simp [pairTrees]
  | [_] => by simp [pairTrees]

variable (C wt) in
theorem plain_faceTree (d : IDart x) : (faceTree C x wt d).Plain := by
  unfold faceTree juxtAll
  cases h : pairTrees C x wt (faceWalk x d).reverse with
  | nil => rfl
  | cons t ts =>
    have hp := plain_pairTrees C wt (faceWalk x d).reverse
    rw [h] at hp
    exact plain_foldl_juxt ts t (hp t (by simp)) fun u hu => hp u (by simp [hu])

/-! ## The value of the content of a face -/

theorem pairTrees_src (hC : EntranceClassWires C) : ∀ u : List (IDart x), RLPairs x u → (∀ d ∈ u, icol x d = false) →
    ∀ t ∈ pairTrees C x wt u, (t.efVal K 𝒲).src = []
  | dR :: dL :: l, ⟨hR, hL, hl⟩, hcol => by
    intro t ht
    simp only [pairTrees, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (pair_src_len (C := C) (wt := wt) (K := K) hC dR dL (hcol dR (by simp)) (hcol dL (by simp))).1
    · exact pairTrees_src hC l hl (fun d hd => hcol d (by simp [hd])) t ht
  | [], _, _ => by simp [pairTrees]
  | [_], h, _ => h.elim

theorem faceWalk_ne_nil (d : IDart x) : faceWalk x d ≠ [] := by
  have := minimalPeriod_pos' (facePerm x) d
  intro h
  have hl : (faceWalk x d).length = Function.minimalPeriod (facePerm x) d := by simp [faceWalk]
  rw [h] at hl
  simp at hl
  omega

theorem pairTrees_tgt_sum (hK : EntranceFaceKit C x wt EK vcp K) : ∀ u : List (IDart x), RLPairs x u →
    (∀ d ∈ u, icol x d = false) →
    ((pairTrees C x wt u).map fun t => (t.efVal K 𝒲).tgt.length).sum =
      (u.flatMap fun d => (𝕊).legsOf EK vcp (kappa x d)).length
  | dR :: dL :: rest, ⟨_, _, hrest⟩, hcol => by
    have hdR := hcol dR (by simp)
    have hdL := hcol dL (by simp)
    obtain ⟨-, hlen⟩ := pair_src_len (C := C) (wt := wt) (K := K) hK.classWires dR dL hdR hdL
    have lA : ((𝕊).legsOf EK vcp (kappa x dR)).length = (dartItems x dR).length := by
      rw [kappa_eq x dR hdR, legsOf_odd, length_cornerLegs hK _ _ (ef_sectorIndex_lt x dR hdR)]; rfl
    have lB : ((𝕊).legsOf EK vcp (kappa x dL)).length = (dartItems x dL).length := by
      rw [kappa_eq x dL hdL, legsOf_odd, length_cornerLegs hK _ _ (ef_sectorIndex_lt x dL hdL)]; rfl
    simp only [pairTrees, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [hlen, lA, lB, pairTrees_tgt_sum hK rest hrest (fun d hd => hcol d (by simp [hd]))]
    omega
  | [], _, _ => by simp [pairTrees]
  | [_], h, _ => h.elim

/-- **The content of a face, at the legs of its reading, is the region map of its corners** against the walk. -/
theorem faceTree_val (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) (d : IDart x)
    (hd : icol x d = false) (hL : shoreSide (ihost x d) = false) (l : List ℕ)
    (hv : Valid Kt.dim (((faceWalk x d).reverse.flatMap fun e => (𝕊).legsOf EK vcp (kappa x e)).map
      ((𝕊).ltr EK vcp)) l) :
    ((faceTree C x wt d).efVal K 𝒲).f l [] = (𝕊).regionOf EK vcp ((faceWalk x d).reverse.map (kappa x)) l := by
  have hp := rlPairs_reverse x d hL
  have hc : ∀ e ∈ (faceWalk x d).reverse, icol x e = false := fun e he =>
    icol_faceWalk x d hd e (List.mem_reverse.mp he)
  rw [region_pairs hK hnm _ hp hc l hv]
  have hs := pairTrees_src (C := C) (wt := wt) (K := K) hK.classWires _ hp hc
  unfold faceTree juxtAll
  cases h : pairTrees C x wt (faceWalk x d).reverse with
  | nil =>
    exfalso
    have hne : (faceWalk x d).reverse ≠ [] := by simpa using faceWalk_ne_nil d
    revert h hp
    generalize (faceWalk x d).reverse = u at hne
    rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
    · exact absurd rfl hne
    · intro hp; exact hp.elim
    · intro _ h; simp [pairTrees] at h
  | cons t ts =>
    rw [h] at hs
    have hsum := pairTrees_tgt_sum hK _ hp hc
    rw [h] at hsum
    refine valT_foldl_juxt K 𝒲 ts t (hs t (by simp)) (fun u hu => hs u (by simp [hu])) l ?_
    have := List.Forall₂.length_eq hv
    rw [List.length_map] at this
    rw [List.map_cons] at hsum ⊢
    omega

/-! ## The corners and the reading of a face -/

theorem right_sdart_symm (c : IDart x) : (𝕊).right ((sdart x).symm c) = kappa x (facePerm x c) := by
  apply (sdart x).injective
  have := sdart_right x ((sdart x).symm c)
  rw [show (𝕊).S.right ((sdart x).symm c) = (𝕊).right ((sdart x).symm c) from rfl, Equiv.apply_symm_apply] at this
  rw [this]
  unfold kappa
  rw [Equiv.apply_symm_apply, facePerm_eq, Equiv.Perm.mul_apply]
  simp

theorem isCycleList_faceWalk (d : IDart x) : IsCycleList (facePerm x) (faceWalk x d) := by
  rw [faceWalk_eq]; exact isCycleList_orbitList _ _

/-- **The corners read by a face of the seed state** are the corners before its darts, against the walk. -/
theorem readCorners_faceList (d : IDart x) :
    (𝕊).readCorners (faceList' x d) = (faceWalk x d).reverse.map (kappa x) := by
  unfold SeedMap.readCorners faceList'
  rw [List.length_map, ← List.map_rotate, List.map_reverse, List.map_map, List.map_reverse]
  congr 1
  have e : ((𝕊).right ∘ (sdart x).symm) = kappa x ∘ facePerm x := funext fun c => right_sdart_symm c
  rw [e, ← List.map_map, IsCycleList.map_rotate_back (isCycleList_faceWalk d)]

theorem flatMap_kappa (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm)
    (L : List (IDart x)) (hL : ∀ e ∈ L, icol x e = false) :
    (L.map (kappa x)).flatMap ((𝕊).legsOf EK vcp) = L.flatMap fun e => readingLegs 𝒲 nm (dartItems x e) := by
  rw [List.flatMap_map]
  exact List.flatMap_congr fun e he => legs_sector hK hnm e (hL e he)

theorem readingLegs_face (d : IDart x) (root : ℕ) {nm : Naming} :
    readingLegs 𝒲 nm (Record.faceReading ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x), root)) =
      (faceWalk x d).reverse.flatMap fun e => readingLegs 𝒲 nm (dartItems x e) := by
  unfold Record.faceReading
  simp only
  rw [readingLegs_flatten, List.map_reverse, List.map_map, List.flatMap_def, List.map_reverse]
  rfl

theorem dartsOf_sdart : ∀ L : List (IDart x), dartsOf (sdart x) (L.map Fin.val) = L.map (sdart x).symm
  | [] => rfl
  | a :: L => by
    have := dartsOf_sdart L
    unfold dartsOf at this ⊢
    simp only [List.map_cons, List.filterMap_cons, dif_pos a.isLt, Fin.eta, this]

theorem map_snd_zip' {α β γ : Type} (g : β → γ) : ∀ (A : List α) (B : List β), A.length = B.length →
    (A.zip B).map (fun pr => g pr.2) = B.map g
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq, true_and]
    exact map_snd_zip' g A B (by simpa using h)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## A face of the record is a face of the open state -/

/-- **The entries of a face**: at every dart, the legs of the corner where the walk turned before it are the legs of
its items. -/
theorem entries_face (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) (d : IDart x)
    (hd : icol x d = false) :
    List.Forall₂ (fun (ww : (𝕊).D × (𝕊).D) (its : List RItem) =>
        (entranceState C x wt EK vcp K).frame.dc.entry ww.1 ww.2 = (readingLegs 𝒲 nm its).map Sum.inl)
      ((dartsOf (sdart x) ((faceWalk x d).map Fin.val)).zip
        ((dartsOf (sdart x) ((faceWalk x d).map Fin.val)).rotate
          ((dartsOf (sdart x) ((faceWalk x d).map Fin.val)).length - 1)))
      ((faceWalk x d).map (dartItems x)) := by
  rw [dartsOf_sdart]
  apply forall₂_of_map_eq (f := fun (ww : (𝕊).D × (𝕊).D) => (entranceState C x wt EK vcp K).frame.dc.entry ww.1 ww.2)
    (g := fun its => (readingLegs 𝒲 nm its).map Sum.inl)
  have he : ∀ y y' : (𝕊).D, (entranceState C x wt EK vcp K).frame.dc.entry y y' =
      ((𝕊).legsOf EK vcp ((𝕊).right y')).map Sum.inl := fun _ _ => rfl
  simp only [he]
  rw [map_snd_zip' (fun y' => ((𝕊).legsOf EK vcp ((𝕊).right y')).map Sum.inl) _ _ (by simp)]
  rw [List.length_map, ← List.map_rotate, List.map_map, List.map_map]
  calc _ = ((faceWalk x d).rotate ((faceWalk x d).length - 1)).map
          (fun c => ((𝕊).legsOf EK vcp (kappa x (facePerm x c))).map Sum.inl) :=
        List.map_congr_left fun c _ => by simp only [Function.comp_apply, right_sdart_symm]
    _ = (((faceWalk x d).rotate ((faceWalk x d).length - 1)).map (facePerm x)).map
          (fun e => ((𝕊).legsOf EK vcp (kappa x e)).map Sum.inl) := by rw [List.map_map]; rfl
    _ = (faceWalk x d).map (fun e => ((𝕊).legsOf EK vcp (kappa x e)).map Sum.inl) := by
        rw [IsCycleList.map_rotate_back (isCycleList_faceWalk d)]
    _ = _ := List.map_congr_left fun e he' => by
        simp only [Function.comp_apply]
        rw [legs_sector hK hnm e (icol_faceWalk x d hd e he')]

/-- **The reading of a face of the open state** is the reading of the record's face. -/
theorem reading_face (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) (d : IDart x)
    (hd : icol x d = false) (root : ℕ) :
    ((𝕊).readCorners (faceList' x d)).flatMap ((𝕊).usegOf EK vcp) =
      (readingLegs 𝒲 nm (Record.faceReading ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x),
        root))).map Sum.inl := by
  rw [SeedMap.uflatMap_eq, readCorners_faceList, flatMap_kappa hK hnm _
    (fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he)), readingLegs_face]

/-- The letters of the legs of the reading of a face, as legs of corners of the seed state. -/
theorem valid_face (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) (d : IDart x)
    (hd : icol x d = false) (root : ℕ) (l : List ℕ)
    (hv : Valid K.A.dim ((readingLegs 𝒲 nm (Record.faceReading ((faceWalk x d).map Fin.val,
      (faceWalk x d).map (dartItems x), root))).map ((𝕊).ltr EK vcp)) l) :
    Valid Kt.dim (((faceWalk x d).reverse.flatMap fun e => (𝕊).legsOf EK vcp (kappa x e)).map
      ((𝕊).ltr EK vcp)) l := by
  rw [← hK.dim]
  rw [readingLegs_face, ← flatMap_kappa hK hnm _ (fun e he => icol_faceWalk x d hd e (List.mem_reverse.mp he)),
    List.flatMap_map] at hv
  exact hv

/-! ## The faces of the record -/

variable (C wt) in
/-- **The faces written from an address**: each face lists its walk, the items of its darts and the root of its
content, written at its place in the expressions. -/
theorem facesFrom_layout : ∀ (base : ℕ) (ds : List (IDart x)),
    List.Forall₂ (fun f d => ∃ pre post, (facesFrom C x wt base ds []).2 =
        pre ++ ((faceTree C x wt d).emit (base + pre.length)).1 ++ post ∧
        f = ((faceWalk x d).map Fin.val, (faceWalk x d).map (dartItems x),
          ((faceTree C x wt d).emit (base + pre.length)).2))
      (facesFrom C x wt base ds []).1 ds
  | _, [] => by simp [facesFrom]
  | base, d :: ds => by
    have ih := facesFrom_layout (base + ((faceTree C x wt d).emit base).1.length) ds
    simp only [facesFrom, List.headD_nil]
    refine .cons ⟨[], (facesFrom C x wt (base + ((faceTree C x wt d).emit base).1.length) ds []).2, by simp,
      by simp⟩ (ih.imp ?_)
    rintro f e ⟨pre, post, h1, h2⟩
    refine ⟨((faceTree C x wt d).emit base).1 ++ pre, post, ?_, ?_⟩
    · rw [h1, List.length_append, ← Nat.add_assoc]; simp
    · rw [h2, List.length_append, ← Nat.add_assoc]

theorem start_props {d : IDart x} (h : d ∈ faceStarts x) : icol x d = false ∧ shoreSide (ihost x d) = false := by
  rw [faceStarts_eq, mem_starts] at h
  exact ⟨h.1, (atLeft_iff x d).mp h.2.1⟩

/-- **The faces of the record of `D₀` are the faces of its open state** (Lemma 14.21): the first face of the record is
the outer face, the only piece of the outer region, and the other faces are the inner white faces in their order,
each listed from its first dart with its reading and content. -/
theorem entrance_faces (hK : EntranceFaceKit C x wt EK vcp K) {nm : Naming} (hnm : EntranceNames x nm) :
    ∃ outer inner, (entranceAt C x wt).faces = outer :: inner ∧
      (∃ ds₀, (entranceState C x wt EK vcp K).pieces = [.face ds₀] ∧
        FaceMatch K (entranceAt C x wt) nm (sdart x) (entranceState C x wt EK vcp K).frame.dc.entry
          (entranceState C x wt EK vcp K).ltr outer ds₀ (entranceState C x wt EK vcp K).outerMap
          (entranceState C x wt EK vcp K).frame.outerReading) ∧
      ∃ ws : List (WRec (𝕊).D), ws.Perm (entranceState C x wt EK vcp K).whites ∧
        List.Forall₂ (fun f (w : WRec (𝕊).D) =>
          FaceMatch K (entranceAt C x wt) nm (sdart x) (entranceState C x wt EK vcp K).frame.dc.entry
            (entranceState C x wt EK vcp K).ltr f w.ds w.R
            ((entranceState C x wt EK vcp K).frame.dc.reading w.ds)) inner ws := by
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  set t₀ := withScalars (faceTree C x wt d₀) (entranceScalars C x wt) with ht₀
  have hout : outerTree C x wt = [t₀] := by unfold outerTree; rw [hS]; rfl
  set rest := facesFrom C x wt (0 + (t₀.emit 0).1.length) ds [] with hrest
  have hfaces : (entranceAt C x wt).faces = ((faceWalk x d₀).map Fin.val, (faceWalk x d₀).map (dartItems x),
      (t₀.emit 0).2) :: rest.1 := by
    show (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).1 = _
    rw [hout, hS]; rfl
  have hexprs : (entranceAt C x wt).exprs = (t₀.emit 0).1 ++ rest.2 := by
    show (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).2 = _
    rw [hout, hS]; rfl
  have h₀ := start_props (show d₀ ∈ faceStarts x by rw [hS]; simp)
  refine ⟨_, rest.1, hfaces, ⟨(𝕊).outer, rfl, ?_⟩, (entranceState C x wt EK vcp K).whites, List.Perm.refl _, ?_⟩
  · -- the outer face
    refine ⟨entries_face hK hnm d₀ h₀.1, 0, 1, ?_, ?_, ?_⟩
    · rw [List.rotate_zero, dartsOf_sdart, outer_eq x hS]; rfl
    · show ((𝕊).ustate EK vcp (instCn x)).frame.outerReading = _
      rw [SeedMap.uouterReading_eq, outer_eq x hS, reading_face hK hnm d₀ h₀.1]
    · intro l hv
      unfold entranceState at hv ⊢
      rw [scaleOuter_ltr, ustate_ltr] at hv
      rw [scaleOuter_outerMap, ustate_outerMap]
      unfold SeedMap.uouterMap
      rw [SeedMap.rotate_one_back, outer_eq x hS, readCorners_faceList]
      unfold contentMap
      have hn := nodeValue_emit K (entranceAt C x wt) [] rest.2 t₀ (by rw [hexprs]; simp)
        (plain_withScalars _ _ (plain_faceTree C wt d₀))
      simp only [List.length_nil] at hn
      dsimp only
      rw [hn, ht₀, valT_withScalars, faceTree_val hK hnm d₀ h₀.1 h₀.2 l (valid_face hK hnm d₀ h₀.1 _ l hv)]
      unfold entranceScale
      rfl
  · -- the inner faces
    have hw : (entranceState C x wt EK vcp K).whites =
        (𝕊).whites.map fun w => ⟨w, (𝕊).regionOf EK vcp ((𝕊).readCorners w)⟩ :=
      (scaleOuter_whites _ _).trans (ustate_whites _ _ _ _)
    have hw2 : (𝕊).whites = ds.map (faceList' x) := by rw [whites_eq, hS]; rfl
    rw [hw2] at hw
    rw [hw, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine (forall₂_and_right (facesFrom_layout C wt _ ds) (Q := fun d => d ∈ ds) fun _ h => h).imp ?_
    rintro f d ⟨⟨pre, post, h1, rfl⟩, hd⟩
    have hd' := start_props (show d ∈ faceStarts x by rw [hS]; exact List.mem_cons_of_mem _ hd)
    refine ⟨entries_face hK hnm d hd'.1, 0, 0, ?_, ?_, ?_⟩
    · rw [List.rotate_zero, dartsOf_sdart]; rfl
    · show ((𝕊).ustate EK vcp (instCn x)).deco.reading (faceList' x d) = _
      rw [SeedMap.ureading_eq, List.rotate_zero, reading_face hK hnm d hd'.1]
    · intro l hv
      unfold entranceState at hv
      rw [scaleOuter_ltr, ustate_ltr] at hv
      rw [List.rotate_zero, readCorners_faceList]
      unfold contentMap
      rw [show 0 + (t₀.emit 0).1.length + pre.length = ((t₀.emit 0).1 ++ pre).length by simp]
      rw [nodeValue_emit K (entranceAt C x wt) ((t₀.emit 0).1 ++ pre) post (faceTree C x wt d)
        (by rw [hexprs, h1]; simp) (plain_faceTree C wt d)]
      exact (faceTree_val hK hnm d hd'.1 hd'.2 l (valid_face hK hnm d hd'.1 _ l hv)).symm

/-- **The faces of the record of `D₀`** at the weight codes `w` (Lemma 14.21). -/
theorem entrance_faces' (w : Bool → List ℕ → ℕ → ℕ) (hK : EntranceFaceKit C x (siteWeight x w) EK vcp K)
    {nm : Naming} (hnm : EntranceNames x nm) :
    ∃ outer inner, (entrance C x w).faces = outer :: inner ∧
      (∃ ds₀, (entranceState C x (siteWeight x w) EK vcp K).pieces = [.face ds₀] ∧
        FaceMatch K (entrance C x w) nm (sdart x) (entranceState C x (siteWeight x w) EK vcp K).frame.dc.entry
          (entranceState C x (siteWeight x w) EK vcp K).ltr outer ds₀
          (entranceState C x (siteWeight x w) EK vcp K).outerMap
          (entranceState C x (siteWeight x w) EK vcp K).frame.outerReading) ∧
      ∃ ws : List (WRec (𝕊).D), ws.Perm (entranceState C x (siteWeight x w) EK vcp K).whites ∧
        List.Forall₂ (fun f (w' : WRec (𝕊).D) =>
          FaceMatch K (entrance C x w) nm (sdart x) (entranceState C x (siteWeight x w) EK vcp K).frame.dc.entry
            (entranceState C x (siteWeight x w) EK vcp K).ltr f w'.ds w'.R
            ((entranceState C x (siteWeight x w) EK vcp K).frame.dc.reading w'.ds)) inner ws :=
  entrance_faces hK hnm

end Instance

end SymPlGH.Paper.Section14Record
