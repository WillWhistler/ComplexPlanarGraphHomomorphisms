module

public import SymPlGH.Paper.Section14RecordSeedState

/-!
# The value of the unmarked seed state (Lemma 14.21)

The unmarked seed state (`SeedMap.ustate`) has no fringes and no marks, so a face listed by its darts reads the legs of
the corners `right w` against the walk (`SeedMap.ureading_eq`). Without a mark the outer region reads the outer face
rotated by one item (`SeedMap.uouterReading_eq`), and its map reads its legs rotated back, so the outer face is read
like an inner white face. Read from a corner of `R`, its corners come in pairs; with the pairs
of the inner white faces they are **the pairs of the unmarked seed** (`SeedMap.uallPairs`), a corner of `R` and then a
corner of `L` across an `R → L` edge, covering the white corners once (`SeedMap.uallPairs_corners`), their first corners
the black darts of `R` (`SeedMap.uallPairs_fst`).

The root tree of a vertex without marks has the legs of the root tree with marks, and at the colour `p` of its root it
is the root tree with marks read at colours that put the marks at `p` (`SeedMap.uval_tree`): its sum over the legs
against the contents of the white corners is the chain of the vertex (`SeedMap.usum_vertex`). The sum over the legs,
then over the named incidences and the colours of the black corners, gives the value of the unmarked seed state: the
constant of the seed times the colour sum of the seed map (`SeedMap.uvalue_ustate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon) (cn : SM.D → ℕ)

/-! ### The readings -/

theorem itemLegs_map_inl (l : List ℕ) : itemLegs (l.map Sum.inl) = l := by
  simp [itemLegs, List.filterMap_map, Function.comp_def]

/-- The legs of the contents of a corner without marks. -/
theorem itemLegs_usegOf (d : SM.D) : itemLegs (SM.usegOf EK vcp d) = SM.legsOf EK vcp d :=
  itemLegs_map_inl _

theorem uflatMap_eq (cs : List SM.D) :
    cs.flatMap (SM.usegOf EK vcp) = (cs.flatMap (SM.legsOf EK vcp)).map Sum.inl := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatMap_cons, List.map_append, ih, usegOf]

theorem itemLegs_uflatMap (cs : List SM.D) :
    itemLegs (cs.flatMap (SM.usegOf EK vcp)) = cs.flatMap (SM.legsOf EK vcp) := by
  rw [SM.uflatMap_eq EK vcp, itemLegs_map_inl]

/-- The entries of a run of darts of a face of the unmarked seed state. -/
theorem uchain_eq (prev : SM.D) : ∀ L : List SM.D,
    (SM.ustate EK vcp cn).deco.chain prev L =
      (((prev :: L).dropLast.reverse).map SM.right).flatMap (SM.usegOf EK vcp)
  | [] => by simp [Deco.chain]
  | w :: ws => by
      rw [Deco.chain, uchain_eq w ws]
      simp only [Deco.entry, Deco.fringeLegs, OState.deco, ustate, List.flatMap_nil, List.map_nil, List.nil_append]
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil w ws), List.reverse_cons, List.map_append,
        List.flatMap_append]
      simp [SeedMap.S]

/-- **The reading of a face of the unmarked seed state**: the legs of the corners `right w`, against the walk, from the
dart before the last. -/
theorem ureading_eq (ds : List SM.D) :
    (SM.ustate EK vcp cn).deco.reading ds = (SM.readCorners ds).flatMap (SM.usegOf EK vcp) := by
  unfold Deco.reading readCorners
  cases h : ds.getLast? with
  | none =>
      have : ds = [] := List.getLast?_eq_none_iff.mp h
      subst this
      simp
  | some g =>
      simp only
      rw [SM.uchain_eq EK vcp cn g ds, dropLast_cons_getLast ds g h]

theorem rotate_one_back {α : Type} : ∀ X : List α, (X.rotate 1).rotate ((X.rotate 1).length - 1) = X
  | [] => rfl
  | a :: t => by
      rw [List.length_rotate, List.rotate_rotate, List.length_cons, Nat.add_sub_cancel,
        show 1 + t.length = (a :: t).length by simp [Nat.add_comm], List.rotate_length]

theorem ustate_pieces : (SM.ustate EK vcp cn).pieces = [.face SM.outer] := rfl

/-- **The outer region without marks** is read from just after the reading of the outer face: the reading rotated by
one item. -/
theorem uouterReading_eq :
    (SM.ustate EK vcp cn).frame.outerReading =
      ((SM.readCorners SM.outer).flatMap (SM.usegOf EK vcp)).rotate 1 := by
  simp only [Frame.outerReading, OState.frame, SM.ustate_pieces EK vcp cn, Deco.pieceReading]
  rw [SM.ureading_eq EK vcp cn, SM.uflatMap_eq EK vcp]
  unfold afterMark
  have hn : (Sum.inr markOne : Item) ∉ ((SM.readCorners SM.outer).flatMap (SM.legsOf EK vcp)).map Sum.inl := by
    simp
  rw [List.idxOf_eq_length hn, ← List.rotate_mod, List.length_map]
  rcases Nat.lt_or_ge 1 ((SM.readCorners SM.outer).flatMap (SM.legsOf EK vcp)).length with h | h
  · rw [Nat.add_mod_left, Nat.mod_eq_of_lt h]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · rw [List.length_eq_zero_iff.mp h]; simp
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
      rw [ha]; simp

/-- **The map of the outer region without marks, read on the outer reading**, is the region map of the corners of the
outer face read on their legs. -/
theorem uouterVal_eq (κ ℓ : ℕ → ℕ) :
    (SM.ustate EK vcp cn).frame.outerVal Kt κ ℓ =
      SM.regionOf EK vcp (SM.readCorners SM.outer)
        (((SM.readCorners SM.outer).flatMap (SM.legsOf EK vcp)).map ℓ) := by
  show ((SM.ustate EK vcp cn).pieces.map fun P => pieceVal Kt P κ ℓ).prod *
    (SM.ustate EK vcp cn).outerMap ((itemLegs (SM.ustate EK vcp cn).frame.outerReading).map ℓ) = _
  rw [SM.uouterReading_eq EK vcp cn, SM.uflatMap_eq EK vcp, ← List.map_rotate, itemLegs_map_inl]
  simp only [ustate, List.map_cons, List.map_nil, pieceVal, List.prod_cons, List.prod_nil, mul_one, one_mul,
    uouterMap]
  congr 1
  rw [List.map_rotate]
  exact rotate_one_back _

/-! ### The pairs of the unmarked seed -/

/-- **All the pairs of the unmarked seed**: those of the inner white faces and of the outer face, every face read from
the corner before its first dart. -/
def uallPairs : List (SM.D × SM.D) :=
  SM.whites.flatMap (fun ds => SM.cornerPairs (SM.readCorners ds)) ++ SM.cornerPairs (SM.readCorners SM.outer)

theorem rootBlack_of_ugood (hG : SM.UGood) : ∀ v, SM.colour (SM.S.left (SM.root v)) = true := by
  intro v
  exact hG.records.rootBlack (SM.root v, SM.rest v) (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr
    (Finset.mem_univ v), rfl⟩)

/-- **The pairs of the unmarked seed**: a corner of `R` and then a corner of `L`, both white corners, the second the
corner after the first. -/
theorem uallPairs_shape (hG : SM.UGood) : ∀ pr ∈ SM.uallPairs, pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧
    SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false ∧ pr.2 = SM.psi pr.1 := by
  have hrb := SM.rootBlack_of_ugood hG
  have key : ∀ (cs : List SM.D) (hc : IsCycleList SM.psi cs), SM.shore ((cs[0]'hc.length_pos).1) = true →
      (∀ y ∈ cs, SM.colour (SM.right y) = false) → ∀ pr ∈ SM.cornerPairs cs,
        pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧ SM.shore pr.1.1 = true ∧ SM.shore pr.2.1 = false ∧
          pr.2 = SM.psi pr.1 := by
    intro cs hc h0 hw pr hpr
    obtain ⟨h1, h2⟩ := SM.mem_cornerPairs hpr
    obtain ⟨hs1, hs2⟩ := SM.cornerPairs_shores cs (SM.shores_of_head hc h0) pr hpr
    exact ⟨odd_of_white hrb (hw _ h1), odd_of_white hrb (hw _ h2), hs1, hs2,
      SM.cornerPairs_path (SM.path_of_cycle hc) pr hpr⟩
  intro pr hpr
  simp only [uallPairs, List.mem_append, List.mem_flatMap] at hpr
  rcases hpr with ⟨ds, hds, hpr⟩ | hpr
  · obtain ⟨hcyc, hwhite⟩ := hG.records.whiteCycle ds hds
    obtain ⟨w, ws, hdw, hw⟩ := hG.whiteStart ds hds
    exact key _ (SM.readCorners_cycle hcyc) (SM.readCorners_head hcyc w ws hdw hw)
      (fun y hy => hwhite _ (SM.mem_readCorners hy)) pr hpr
  · obtain ⟨hcyc, hwhite⟩ := hG.records.outerCycle SM.outer (List.mem_singleton_self _)
    obtain ⟨w, ws, hdw, hw⟩ := hG.outerStart
    exact key _ (SM.readCorners_cycle hcyc) (SM.readCorners_head hcyc w ws hdw hw)
      (fun y hy => hwhite _ (SM.mem_readCorners hy)) pr hpr

/-- **The pairs of the unmarked seed cover the white corners once.** -/
theorem uallPairs_corners (hG : SM.UGood) :
    (SM.uallPairs.flatMap fun pr => [pr.1, pr.2]).Perm SM.whiteCorners := by
  have hrb := SM.rootBlack_of_ugood hG
  have hflat : (SM.uallPairs.flatMap fun pr => [pr.1, pr.2]) =
      SM.whites.flatMap SM.readCorners ++ SM.readCorners SM.outer := by
    simp only [uallPairs, List.flatMap_append, List.flatMap_assoc]
    congr 1
    · refine List.flatMap_congr fun ds hds => ?_
      have hc := SM.readCorners_cycle (hG.records.whiteCycle ds hds).1
      exact SM.cornerPairs_flatten _ (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi)
    · have hc := SM.readCorners_cycle (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1
      exact SM.cornerPairs_flatten _ (hc.even_length (sh := fun y : SM.D => SM.shore y.1) SM.shore_psi)
  rw [hflat]
  have hperm : (SM.whites.flatMap SM.readCorners ++ SM.readCorners SM.outer).Perm
      ((SM.whites ++ [SM.outer]).flatten.map SM.right) := by
    have e : (SM.whites ++ [SM.outer]).flatten.map SM.right =
        SM.whites.flatMap (fun ds => ds.map SM.right) ++ SM.outer.map SM.right := by
      simp [List.flatten_append, List.map_flatten, List.flatMap_def]
    rw [e]
    exact (List.Perm.flatMap_left _ fun ds _ => SM.readCorners_perm ds).append (SM.readCorners_perm _)
  refine hperm.trans ?_
  have hnd₁ : ((SM.whites ++ [SM.outer]).flatten.map SM.right).Nodup := by
    refine (List.Nodup.map SM.right.injective ?_)
    have := hG.records.faceNodup
    rw [List.append_assoc, List.flatten_append] at this
    exact (List.nodup_append.mp this).2.1
  refine (List.perm_ext_iff_of_nodup hnd₁ SM.whiteCorners_nodup).mpr fun y => ?_
  rw [SM.mem_whiteCorners]
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    apply odd_of_white hrb
    rw [SM.right_invol]
    obtain ⟨L, hL, hwL⟩ := List.mem_flatten.mp hw
    rcases List.mem_append.mp hL with hL | hL
    · exact (hG.records.whiteCycle L hL).2 w hwL
    · exact (hG.records.outerCycle L hL).2 w hwL
  · intro hy
    have hw := colour_odd hrb hy
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp (hG.records.face_cover (SM.right y))
    refine List.mem_map.mpr ⟨SM.right y, List.mem_flatten.mpr ⟨L, ?_, hyL⟩, SM.right_invol y⟩
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · have : SM.colour (SM.right y) = true := (hG.records.blackCycle L hL).2 _ hyL
        rw [hw] at this
        exact absurd this (by decide)
      · exact List.mem_append_left _ hL
    · exact List.mem_append_right _ hL

theorem uallPairs_nodup (hG : SM.UGood) : (SM.uallPairs.flatMap fun pr => [pr.1, pr.2]).Nodup :=
  (SM.uallPairs_corners hG).nodup_iff.mpr SM.whiteCorners_nodup

/-- **The first corners of the pairs of the unmarked seed are the black darts of `R`.** -/
theorem uallPairs_fst (hG : SM.UGood) :
    (SM.uallPairs.map Prod.fst).Perm (SM.blacks.flatten.filter fun d => SM.shore d.1) := by
  have hrb := SM.rootBlack_of_ugood hG
  have hnd₁ := SM.nodup_fst_of_flatMap (SM.uallPairs_nodup hG)
  have hnd₂ : (SM.blacks.flatten.filter fun d => SM.shore d.1).Nodup := by
    refine List.Nodup.filter _ ?_
    have := hG.records.faceNodup
    rw [List.flatten_append, List.flatten_append] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).1).1
  refine (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun y => ?_
  simp only [List.mem_filter]
  constructor
  · intro hy
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, -, hR, -, -⟩ := SM.uallPairs_shape hG pr hpr
    refine ⟨?_, by simpa using hR⟩
    have hc : SM.colour pr.1 = true := by
      have := colour_odd hrb h1
      rw [SM.colour_right] at this
      simpa using this
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp (hG.records.face_cover pr.1)
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · exact List.mem_flatten.mpr ⟨L, hL, hyL⟩
      · have : SM.colour pr.1 = false := (hG.records.whiteCycle L hL).2 _ hyL
        rw [hc] at this; exact absurd this (by decide)
    · have : SM.colour pr.1 = false := (hG.records.outerCycle L hL).2 _ hyL
      rw [hc] at this; exact absurd this (by decide)
  · rintro ⟨hy, hR⟩
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp hy
    have hc : SM.colour y = true := (hG.records.blackCycle L hL).2 _ hyL
    have hodd : y.2.val % 2 = 1 := by
      have h := SM.colour_parity hrb y.1 y.2.val y.2.isLt
      rw [show (⟨y.1, ⟨y.2.val, y.2.isLt⟩⟩ : SM.D) = y from rfl, hc] at h
      simpa using h.symm
    have hm := (SM.uallPairs_corners hG).symm.subset (SM.mem_whiteCorners.mpr hodd)
    obtain ⟨pr, hpr, hy'⟩ := List.mem_flatMap.mp hm
    obtain ⟨-, -, -, hL', -⟩ := SM.uallPairs_shape hG pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
    rcases hy' with rfl | rfl
    · exact List.mem_map.mpr ⟨pr, hpr, rfl⟩
    · rw [hR] at hL'
      exact absurd hL' (by decide)

/-! ### The root trees without marks -/

/-- **The legs of the root tree without marks** are those of the root tree with marks. -/
theorem utree_legs (v : V) : (SM.utree EK vcp cn v).legs = (SM.tree EK vcp v).legs := by
  rw [SM.tree_legs EK vcp v]
  simp only [utree, CTree.legs, CForest.legs_ofList, List.flatMap_append, List.flatMap_map, List.nil_append,
    List.flatMap_singleton]

/-- **The colours of the corner names read through a naming of the corners**: the name of the corner of `d` at the
colour of `cn d`, the marks at the colour `p`. -/
def ucol (κ : ℕ → ℕ) (p : ℕ) (n : ℕ) : ℕ :=
  if n < 2 then p
  else if h : n - 2 < Fintype.card SM.D then κ (cn ((Fintype.equivFin SM.D).symm ⟨n - 2, h⟩)) else 0

theorem ucol_cnm (κ : ℕ → ℕ) (p : ℕ) (d : SM.D) : SM.ucol cn κ p (SM.cnm d) = κ (cn d) := by
  have h : SM.cnm d - 2 = SM.code d := by simp [cnm]
  have h2 : ¬ SM.cnm d < 2 := by simp [cnm]
  unfold ucol
  simp only [h2, h, SM.code_lt d, ↓reduceIte, ↓reduceDIte]
  simp [code]

theorem ucol_markOf (κ : ℕ → ℕ) (p : ℕ) (v : V) :
    ((SM.markOf v).map fun k => if p = SM.ucol cn κ p k then (1 : ℂ) else 0).prod = 1 := by
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
  have hk2 : k < 2 := by rcases SM.markOf_mem hk with rfl | rfl <;> simp [markOne, markTwo]
  simp [ucol, hk2]

/-- **The root tree without marks at a colour**: the strips of the dual strings and the decoder. -/
theorem uval_tree (v : V) (p : ℕ) (κ ℓ : ℕ → ℕ) (hκ : ∀ i, κ (cn (SM.stripDart v i)) < Kt.q) :
    (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) p κ ℓ =
      ((List.range (SM.half v - 1)).map fun i => EK.dualStrip (SM.shore v) (SM.gr EK vcp v (i + 1)) p
        (κ (cn (SM.stripDart v (i + 1)))) ((SM.stripA EK vcp v (i + 1)).map ℓ)
          ((SM.stripB EK vcp v (i + 1)).map ℓ)).prod *
      Kt.decEntry (SM.shore v) (vcp v).dec p ((SM.decLegs Kt vcp v).map ℓ) := by
  simp only [utree, CTree.val, CForest.val_ofList, List.map_append, List.prod_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply]
  rw [val_strip_leaf _ _ _ _ _ _ _ _ (hκ _)]
  rfl

/-- **The root tree without marks is the root tree with marks read with the marks at the colour of its root.** -/
theorem uval_tree_eq (v : V) (p : ℕ) (κ ℓ : ℕ → ℕ) (hκ : ∀ i, κ (cn (SM.stripDart v i)) < Kt.q) :
    (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) p κ ℓ =
      (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) p (SM.ucol cn κ p) ℓ := by
  rw [SM.uval_tree EK vcp cn v p κ ℓ hκ,
    SM.val_tree EK vcp v p _ ℓ (fun i => by rw [leafName, SM.ucol_cnm]; exact hκ i), SM.ucol_markOf, mul_one]
  simp only [leafName, SM.ucol_cnm]

/-- **The sum over the legs of a vertex without marks**: the root tree at the colour `p` against the
contents of the white corners at their incidences `ws` is the chain of the vertex. -/
theorem usum_vertex (v : V) (p : ℕ) (κ : ℕ → ℕ) (ws : ℕ → List ℕ) (hκ : ∀ i, κ (cn (SM.stripDart v i)) < Kt.q)
    (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) (hws : Valid Kt.dim (EK.str (SM.shore v) 1) (ws 1))
    (base : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.tree EK vcp v).legs
      (fun ℓ => (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) p κ ℓ *
        ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v ws (i + 1) ℓ).prod) base =
      chainVal EK (SM.shore v) p (vcp v) ws (fun i => κ (cn (SM.stripDart v i))) (SM.gr EK vcp v) (SM.half v) := by
  have h := SM.sum_vertex EK vcp v p (SM.ucol cn κ p) ws (fun i => by rw [leafName, SM.ucol_cnm]; exact hκ i) hg hws
    base
  rw [SM.ucol_markOf, mul_one] at h
  simp only [SM.uval_tree_eq EK vcp cn v p κ _ hκ]
  rw [h]
  congr 1
  funext i
  simp only [csOf, leafName, SM.ucol_cnm]

/-! ### The sum over the legs of the unmarked seed state -/

theorem ustate_legs : (SM.ustate EK vcp cn).legs = SM.treeLegs EK vcp := by
  show ((Finset.univ.toList : List V).flatMap fun v => (SM.utree EK vcp cn v).legs) = _
  simp only [SM.utree_legs EK vcp cn]
  rfl

theorem uvertexProd_state (κ ℓ : ℕ → ℕ) : (SM.ustate EK vcp cn).frame.vertexProd Kt κ ℓ =
    ((Finset.univ.toList : List V).map fun v =>
      (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) (κ (cn (SM.root v))) κ ℓ).prod := by
  simp only [Frame.vertexProd, OState.frame, ustate, List.map_map]
  rfl

theorem uhostProd_state (κ ℓ : ℕ → ℕ) : (SM.ustate EK vcp cn).frame.hostProd Kt κ ℓ =
    (SM.blacks.map fun ds => Matrix.trace ((ds.map fun e =>
      cornerAt Kt (SM.shore (SM.right e).1) (κ (cn (SM.right e)))).prod)).prod := by
  simp only [Frame.hostProd, OState.frame, OState.deco, ustate, Deco.hostWord, fringeMat, List.map_nil,
    List.prod_nil, one_mul]
  rfl

/-- **The regions of the unmarked seed state are the product of the maps of all its pairs.** -/
theorem uregions_state (κ ℓ : ℕ → ℕ) :
    (SM.ustate EK vcp cn).frame.regionProd ℓ * (SM.ustate EK vcp cn).frame.outerVal Kt κ ℓ =
      (SM.uallPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
  have hreg : (SM.ustate EK vcp cn).frame.regionProd ℓ = ((SM.whites.flatMap fun ds =>
      SM.cornerPairs (SM.readCorners ds)).map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
    show ((SM.ustate EK vcp cn).whites.map fun w =>
      w.R ((itemLegs ((SM.ustate EK vcp cn).deco.reading w.ds)).map ℓ)).prod = _
    rw [show (SM.ustate EK vcp cn).whites =
        SM.whites.map (fun ds => (⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩ : WRec SM.D)) from rfl,
      List.map_map, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun ds _ => ?_
    simp only [Function.comp_apply]
    rw [SM.ureading_eq EK vcp cn ds, SM.itemLegs_uflatMap, SM.regionOf_flatMap]
  have hov : (SM.ustate EK vcp cn).frame.outerVal Kt κ ℓ =
      ((SM.cornerPairs (SM.readCorners SM.outer)).map fun pr =>
        SM.pairMap EK vcp pr.1 pr.2 ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
    rw [SM.uouterVal_eq EK vcp cn, SM.regionOf_flatMap]
  rw [hreg, hov, ← List.prod_append, ← List.map_append]
  rfl

/-- **The named incidences of all the pairs of the unmarked seed.** -/
def uallE : List ℕ := SM.uallPairs.flatMap fun pr => SM.enm EK pr.1 ++ SM.enm EK pr.2

theorem uallE_eq : SM.uallE EK = (SM.uallPairs.flatMap fun pr => [pr.1, pr.2]).flatMap (SM.enm EK) := by
  simp [uallE, List.flatMap_assoc]

theorem uenm_sub_allE (hG : SM.UGood) {y : SM.D} (hy : y.2.val % 2 = 1) {n : ℕ} (h : n ∈ SM.enm EK y) :
    n ∈ SM.uallE EK := by
  rw [SM.uallE_eq]
  exact List.mem_flatMap.mpr ⟨y, (SM.uallPairs_corners hG).symm.subset (SM.mem_whiteCorners.mpr hy), h⟩

theorem uallE_nodup (hG : SM.UGood) : (SM.uallE EK).Nodup := by
  rw [SM.uallE_eq, List.nodup_flatMap]
  refine ⟨fun y _ => SM.enm_nodup EK y, (SM.uallPairs_nodup hG).pairwise_of_forall_ne fun y _ y' _ hne => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro n hn hn'
  exact hne (SM.code_injective ((SM.mem_enm EK hn).symm.trans (SM.mem_enm EK hn')))

theorem uallE_not_leg (hG : SM.UGood) {n : ℕ} (h : n ∈ SM.uallE EK) (v : V) : n ∉ (SM.tree EK vcp v).legs := by
  rw [SM.uallE_eq] at h
  obtain ⟨y, hy, hn⟩ := List.mem_flatMap.mp h
  exact SM.enm_not_leg EK vcp (SM.mem_whiteCorners.mp ((SM.uallPairs_corners hG).subset hy)) hn v

theorem uallE_not_treeLegs (hG : SM.UGood) {n : ℕ} (h : n ∈ SM.uallE EK) : n ∉ SM.treeLegs EK vcp := by
  intro h'
  unfold treeLegs at h'
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp h'
  exact SM.uallE_not_leg EK vcp hG h v hv

/-- **The product of the maps of all the pairs is one sum over all the named incidences.** -/
theorem upairs_sum (hG : SM.UGood) (ℓ : ℕ → ℕ) :
    (SM.uallPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod =
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK)
        (fun ℓ' => (SM.uallPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod) ℓ := by
  set ps := SM.uallPairs.map fun pr => (SM.enm EK pr.1 ++ SM.enm EK pr.2, SM.pairTerm EK vcp pr.1 pr.2) with hps
  have hfl : ps.flatMap Prod.fst = SM.uallE EK := by
    rw [hps, uallE, List.flatMap_map]
  have e₁ : (SM.uallPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
      ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)) =
      ps.map fun p => sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) p.1 p.2 ℓ := by
    rw [hps, List.map_map]
    refine List.map_congr_left fun pr hpr => ?_
    obtain ⟨h1, h2, hR, hL, -⟩ := SM.uallPairs_shape hG pr hpr
    have hne : pr.1 ≠ pr.2 := fun e => by rw [e, hL] at hR; exact absurd hR (by decide)
    exact SM.pairMap_eq EK vcp h1 h2 hR hL hne ℓ
  have e₂ : (fun ℓ' => (SM.uallPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod) =
      fun ℓ' => (ps.map fun p => p.2 ℓ').prod := by
    funext ℓ'
    rw [hps, List.map_map]
    rfl
  rw [e₁, e₂, ← hfl]
  refine (sumVars_prod_blocks _ ps (hfl ▸ SM.uallE_nodup EK hG) (fun p hp => ?_) ℓ).symm
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp (hps ▸ hp)
  intro ℓ₁ ℓ₂ e
  have hE : ∀ n ∈ SM.enm EK pr.1 ++ SM.enm EK pr.2, ℓ₁ n = ℓ₂ n := fun n hn => e n (Or.inl hn)
  have hleg : ∀ z : SM.D, ∀ n ∈ SM.legsOf EK vcp z, ℓ₁ n = ℓ₂ n := fun z n hn => e n (Or.inr fun h' => by
    rw [hfl] at h'
    exact SM.uallE_not_leg EK vcp hG h' z.1 (SM.legsOf_sub EK vcp z hn))
  show SM.pairTerm EK vcp pr.1 pr.2 ℓ₁ = SM.pairTerm EK vcp pr.1 pr.2 ℓ₂
  simp only [pairTerm]
  rw [map_eq_of_agree hE, map_eq_of_agree (hleg pr.1), map_eq_of_agree (hleg pr.2),
    map_eq_of_agree fun n hn => hE n (List.mem_append_left _ hn),
    map_eq_of_agree fun n hn => hE n (List.mem_append_right _ hn)]

/-- The product of the root trees without marks at the colours `κ` and the indices `ℓ`. -/
def utreesAt (κ ℓ : ℕ → ℕ) : ℂ := ((Finset.univ.toList : List V).map fun v =>
  (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) (κ (cn (SM.root v))) κ ℓ).prod

/-- The product of the terms of all the pairs of the unmarked seed. -/
def upairsAt (ℓ : ℕ → ℕ) : ℂ := (SM.uallPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ).prod

variable (Kt) in
/-- The product of the host traces at the colours `κ` of the corner names `cn`. -/
def uhostsAt (κ : ℕ → ℕ) : ℂ := (SM.blacks.map fun ds => Matrix.trace ((ds.map fun e =>
  cornerAt Kt (SM.shore (SM.right e).1) (κ (cn (SM.right e)))).prod)).prod

/-- **The integrand of the unmarked seed state**: the host traces, the root trees and the sum of the terms of the pairs
over the named incidences. -/
theorem uintegrand_state (hG : SM.UGood) (κ ℓ : ℕ → ℕ) :
    (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ = SM.uhostsAt Kt cn κ * (SM.utreesAt EK vcp cn κ ℓ *
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK) (SM.upairsAt EK vcp) ℓ) := by
  have h := SM.uregions_state EK vcp cn κ ℓ
  rw [SM.upairs_sum EK vcp hG ℓ] at h
  simp only [Frame.integrand]
  rw [mul_assoc _ ((SM.ustate EK vcp cn).frame.regionProd ℓ), h, SM.uvertexProd_state EK vcp cn,
    SM.uhostProd_state EK vcp cn, show SM.upairsAt EK vcp = fun ℓ' =>
      (SM.uallPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod from rfl]
  simp only [utreesAt, uhostsAt]
  ring

theorem utreesAt_congr (κ : ℕ → ℕ) {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ SM.treeLegs EK vcp, ℓ n = ℓ' n) :
    SM.utreesAt EK vcp cn κ ℓ = SM.utreesAt EK vcp cn κ ℓ' := by
  unfold utreesAt
  congr 1
  exact List.map_congr_left fun v hv => CTree.val_congr_legs _ _ _ fun n hn =>
    h n (List.mem_flatMap.mpr ⟨v, hv, by rw [← SM.utree_legs EK vcp cn]; exact hn⟩)

/-- **The legs and the named incidences exchange.** -/
theorem ulegSum_swap (hG : SM.UGood) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ) ℓ₀ =
      SM.uhostsAt Kt cn κ * sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK) (fun ℓ₁ =>
        sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
          (fun ℓ => SM.utreesAt EK vcp cn κ ℓ * SM.upairsAt EK vcp ℓ) ℓ₁) ℓ₀ := by
  simp only [SM.uintegrand_state EK vcp cn hG κ]
  rw [sumVars_mul_left]
  congr 1
  have e : ∀ ℓ, SM.utreesAt EK vcp cn κ ℓ *
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK) (SM.upairsAt EK vcp) ℓ =
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK)
        (fun ℓ' => SM.utreesAt EK vcp cn κ ℓ' * SM.upairsAt EK vcp ℓ') ℓ := by
    intro ℓ
    refine (sumVars_factor _ (SM.uallE EK) _ _ ℓ fun ℓ' h' => SM.utreesAt_congr EK vcp cn κ fun n hn =>
      h' n fun hE => SM.uallE_not_treeLegs EK vcp hG hE hn).symm
  simp only [e]
  have hnd : (SM.treeLegs EK vcp ++ SM.uallE EK).Nodup :=
    List.nodup_append.mpr ⟨SM.treeLegs_nodup EK vcp, SM.uallE_nodup EK hG, fun a ha b hb e => by
      subst e; exact SM.uallE_not_treeLegs EK vcp hG hb ha⟩
  rw [← sumVars_append, sumVars_perm _ List.perm_append_comm hnd, sumVars_append]

/-- The edge coupons of all the pairs of the unmarked seed. -/
def uedgesAt (ℓ₁ : ℕ → ℕ) : ℂ :=
  (SM.uallPairs.map fun pr => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁)).prod

theorem uvalid_ws (hG : SM.UGood) {ℓ₁ : ℕ → ℕ} (hr : ∀ n ∈ SM.uallE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1)
    (v : V) (j : ℕ) : Valid Kt.dim (EK.str (SM.shore v) 1) (SM.wsOf EK ℓ₁ v j) :=
  valid_of_dims Kt.dim (SM.ltr EK vcp) ℓ₁ _ _ (fst_map_eq (SM.ltr_enm EK vcp _ (SM.whiteDart_odd v j)))
    fun n hn => hr n (SM.uenm_sub_allE EK hG (SM.whiteDart_odd v j) hn)

/-- **The terms of the pairs at fixed incidences**: the edge coupons and the contents of the white corners, vertex by
vertex. -/
theorem upairsAt_eq (hG : SM.UGood) (ℓ₁ ℓ : ℕ → ℕ) (hv : ∀ n ∈ SM.uallE EK, ℓ n = ℓ₁ n) :
    SM.upairsAt EK vcp ℓ = SM.uedgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
      ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod).prod := by
  have e₁ : SM.upairsAt EK vcp ℓ = (SM.uallPairs.map fun pr =>
      EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁) *
        (SM.content EK vcp pr.1.1 (SM.cornerIdx pr.1) ((SM.legsOf EK vcp pr.1).map ℓ) ((SM.enm EK pr.1).map ℓ₁) *
          SM.content EK vcp pr.2.1 (SM.cornerIdx pr.2) ((SM.legsOf EK vcp pr.2).map ℓ)
            ((SM.enm EK pr.2).map ℓ₁))).prod := by
    unfold upairsAt
    congr 1
    refine List.map_congr_left fun pr hpr => ?_
    have h₁ : (SM.enm EK pr.1).map ℓ = (SM.enm EK pr.1).map ℓ₁ := map_eq_of_agree fun n hn =>
      hv n (by rw [uallE]; exact List.mem_flatMap.mpr ⟨pr, hpr, List.mem_append_left _ hn⟩)
    have h₂ : (SM.enm EK pr.2).map ℓ = (SM.enm EK pr.2).map ℓ₁ := map_eq_of_agree fun n hn =>
      hv n (by rw [uallE]; exact List.mem_flatMap.mpr ⟨pr, hpr, List.mem_append_right _ hn⟩)
    simp only [pairTerm, List.map_append, h₁, h₂]
    ring
  have e₂ := SM.prod_pairs (fun y => SM.content EK vcp y.1 (SM.cornerIdx y) ((SM.legsOf EK vcp y).map ℓ)
    ((SM.enm EK y).map ℓ₁)) SM.uallPairs
  rw [e₁, List.prod_map_mul]
  unfold uedgesAt
  congr 1
  rw [← e₂, ((SM.uallPairs_corners hG).map _).prod_eq, SM.prod_whiteCorners]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [ctAt, wsOf]
  rw [SM.cornerIdx_whiteDart v hi', SM.legsOf_whiteDart EK vcp v hi']
  rfl

/-- **The sum over the legs at fixed incidences**: the edge coupons of the pairs times, for every vertex,
its chain at the colour of its root corner. -/
theorem ulegSum_vertex (hG : SM.UGood) (κ : ℕ → ℕ) (hκ : ∀ v i, κ (cn (SM.stripDart v i)) < Kt.q)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) (ℓ₁ : ℕ → ℕ)
    (hr : ∀ n ∈ SM.uallE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => SM.utreesAt EK vcp cn κ ℓ * SM.upairsAt EK vcp ℓ) ℓ₁ =
      SM.uedgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
        chainVal EK (SM.shore v) (κ (cn (SM.root v))) (vcp v) (SM.wsOf EK ℓ₁ v)
          (fun i => κ (cn (SM.stripDart v i))) (SM.gr EK vcp v) (SM.half v)).prod := by
  have e₁ : ∀ ℓ, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp) ℓ₁ ℓ →
      SM.utreesAt EK vcp cn κ ℓ * SM.upairsAt EK vcp ℓ =
        SM.uedgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
          (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) (κ (cn (SM.root v))) κ ℓ *
            ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod).prod := by
    intro ℓ hv
    have hE : ∀ n ∈ SM.uallE EK, ℓ n = ℓ₁ n := fun n hn => hv.2 n (SM.uallE_not_treeLegs EK vcp hG hn)
    rw [SM.upairsAt_eq EK vcp hG ℓ₁ ℓ hE, utreesAt, List.prod_map_mul]
    ring
  rw [sumVars_congr_on _ _ _ _ ℓ₁ e₁, sumVars_mul_left]
  congr 1
  have hps := sumVars_prod_blocks (fun n => Kt.dim (SM.ltr EK vcp n).1)
    ((Finset.univ.toList : List V).map fun v => ((SM.tree EK vcp v).legs, fun ℓ =>
      (SM.utree EK vcp cn v).val (Kt.strand (SM.shore v)) (κ (cn (SM.root v))) κ ℓ *
        ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod))
  simp only [List.flatMap_map, List.map_map, Function.comp_def] at hps
  rw [treeLegs, hps (SM.treeLegs_nodup EK vcp) ?_ ℓ₁]
  · congr 1
    exact List.map_congr_left fun v _ =>
      SM.usum_vertex EK vcp cn v _ κ _ (hκ v) (hg v) (SM.uvalid_ws EK vcp hG hr v 1) ℓ₁
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    intro ℓ ℓ' e
    have hl : ∀ n ∈ (SM.tree EK vcp v).legs, ℓ n = ℓ' n := fun n hn => e n (Or.inl hn)
    have hl' : ∀ n ∈ (SM.utree EK vcp cn v).legs, ℓ n = ℓ' n := by
      rw [SM.utree_legs EK vcp cn]; exact hl
    simp only
    rw [CTree.val_congr_legs _ _ _ hl']
    congr 1
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [ctAt]
    rw [map_eq_of_agree fun n hn => hl n (by
      rw [← SM.legsOf_whiteDart EK vcp v hi'] at hn
      exact SM.legsOf_sub EK vcp _ hn)]

/-- The class vector of grade one at the incidence of a white corner, at the colour of the name of the root corner of
its vertex. -/
def uclsAt (κ ℓ₁ : ℕ → ℕ) (y : SM.D) : ℂ :=
  EK.cls (SM.shore y.1) 1 ((SM.enm EK y).map ℓ₁) (κ (cn (SM.root y.1)))

/-- **The chain of a vertex at fixed incidences**: the constant, the field and the gauge of its coupon at
the colour of its root corner, every crossed black corner reading that colour, and the class vectors of grade one at
its white corners. -/
theorem uchain_vertex (hG : SM.UGood) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (κ : ℕ → ℕ) (hκ : ∀ v i, κ (cn (SM.stripDart v i)) < Kt.q) (hp : ∀ v, κ (cn (SM.root v)) < Kt.q)
    {ℓ₁ : ℕ → ℕ} (hr : ∀ n ∈ SM.uallE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1) (v : V) :
    chainVal EK (SM.shore v) (κ (cn (SM.root v))) (vcp v) (SM.wsOf EK ℓ₁ v) (fun i => κ (cn (SM.stripDart v i)))
        (SM.gr EK vcp v) (SM.half v) =
      (vcp v).const * (vcp v).field (κ (cn (SM.root v))) *
          EK.gauge (SM.shore v) (κ (cn (SM.root v))) ^ (vcp v).grade *
        ((List.range (SM.half v - 1)).map fun i =>
          if κ (cn (SM.stripDart v (i + 1))) = κ (cn (SM.root v)) then (1 : ℂ) else 0).prod *
        ((List.range (SM.half v)).map fun i => SM.uclsAt EK cn κ ℓ₁ (SM.whiteDart v (i + 1))).prod := by
  rw [chain_law EK (SM.shore v) _ laws mate (hp v) (vcp v) (hV v) _ _ _ (SM.half_pos v) (hg v)
    (SM.gr_top EK vcp v) (SM.uvalid_ws EK vcp hG hr v) (hκ v)]
  simp only [uclsAt, wsOf, whiteDart_fst]
  ring

/-- **The sum over the incidences of one pair of the unmarked seed.** -/
theorem upair_block (hG : SM.UGood) {pr : SM.D × SM.D} (hpr : pr ∈ SM.uallPairs) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.enm EK pr.1 ++ SM.enm EK pr.2)
        (fun ℓ => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.uclsAt EK cn κ ℓ pr.1 *
          SM.uclsAt EK cn κ ℓ pr.2) ℓ₀ =
      EK.edgeSum (κ (cn (SM.root pr.2.1))) (κ (cn (SM.root pr.1.1))) := by
  obtain ⟨h1, h2, hR, hL, -⟩ := SM.uallPairs_shape hG pr hpr
  have hnd : (SM.enm EK pr.1 ++ SM.enm EK pr.2).Nodup := by
    refine List.nodup_append.mpr ⟨SM.enm_nodup EK _, SM.enm_nodup EK _, fun a ha b hb e => ?_⟩
    subst e
    have := SM.code_injective ((SM.mem_enm EK ha).symm.trans (SM.mem_enm EK hb))
    rw [this, hL] at hR
    exact absurd hR (by decide)
  have hW : (SM.enm EK pr.1 ++ SM.enm EK pr.2).map (SM.ltr EK vcp) = EK.str true 1 ++ EK.str false 1 := by
    rw [List.map_append, SM.ltr_enm EK vcp _ h1, SM.ltr_enm EK vcp _ h2, hR, hL]
  have hlen : (SM.enm EK pr.1).length = (EK.str true 1).length := by
    rw [← hR]; simp [enm]
  have e : ∀ ℓ, EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.uclsAt EK cn κ ℓ pr.1 *
      SM.uclsAt EK cn κ ℓ pr.2 =
      (fun w => EK.edge w * EK.cls true 1 (w.take (EK.str true 1).length) (κ (cn (SM.root pr.1.1))) *
        EK.cls false 1 (w.drop (EK.str true 1).length) (κ (cn (SM.root pr.2.1))))
          ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) := by
    intro ℓ
    simp only [uclsAt, List.map_append, hR, hL]
    rw [← hlen, List.take_left' (by simp), List.drop_left' (by simp)]
  rw [sumVars_congr _ _ _ _ ℓ₀ e]
  exact sumVars_block Kt.dim (SM.ltr EK vcp) _ hnd _ (fst_map_eq hW) (fun w =>
    EK.edge w * EK.cls true 1 (w.take (EK.str true 1).length) (κ (cn (SM.root pr.1.1))) *
      EK.cls false 1 (w.drop (EK.str true 1).length) (κ (cn (SM.root pr.2.1)))) ℓ₀

/-- **The sum over all the named incidences**: the edge coupons against the class vectors of grade one
at all the white corners are the product over the pairs of their incidence sums. -/
theorem uincidences_sum (hG : SM.UGood) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK)
        (fun ℓ₁ => SM.uedgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.uclsAt EK cn κ ℓ₁)).prod) ℓ₀ =
      (SM.uallPairs.map fun pr => EK.edgeSum (κ (cn (SM.root pr.2.1))) (κ (cn (SM.root pr.1.1)))).prod := by
  have e : ∀ ℓ₁, SM.uedgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.uclsAt EK cn κ ℓ₁)).prod =
      (SM.uallPairs.map fun pr => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁) *
        SM.uclsAt EK cn κ ℓ₁ pr.1 * SM.uclsAt EK cn κ ℓ₁ pr.2).prod := by
    intro ℓ₁
    rw [← ((SM.uallPairs_corners hG).map _).prod_eq, SM.prod_pairs, uedgesAt, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun pr _ => by ring
  simp only [e]
  have hps := sumVars_prod_blocks (fun n => Kt.dim (SM.ltr EK vcp n).1)
    (SM.uallPairs.map fun pr => (SM.enm EK pr.1 ++ SM.enm EK pr.2, fun ℓ =>
      EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.uclsAt EK cn κ ℓ pr.1 * SM.uclsAt EK cn κ ℓ pr.2))
  simp only [List.flatMap_map, List.map_map, Function.comp_def] at hps
  rw [uallE, hps (by simpa only [uallE] using SM.uallE_nodup EK hG) ?_ ℓ₀]
  · congr 1
    exact List.map_congr_left fun pr hpr => SM.upair_block EK vcp cn hG hpr κ ℓ₀
  · intro p hp
    obtain ⟨pr, -, rfl⟩ := List.mem_map.mp hp
    intro ℓ ℓ' e
    have hE : ∀ n ∈ SM.enm EK pr.1 ++ SM.enm EK pr.2, ℓ n = ℓ' n := fun n hn => e n (Or.inl hn)
    simp only [uclsAt]
    rw [map_eq_of_agree hE, map_eq_of_agree fun n hn => hE n (List.mem_append_left _ hn),
      map_eq_of_agree fun n hn => hE n (List.mem_append_right _ hn)]

/-- **The factor of a vertex without marks** after the sums over its legs and its incidences: the constant, the field
and the gauge of its coupon at the colour of its root corner, and the crossed black corners reading that colour. -/
def uvertexFactor (κ : ℕ → ℕ) (v : V) : ℂ :=
  (vcp v).const * (vcp v).field (κ (cn (SM.root v))) *
      EK.gauge (SM.shore v) (κ (cn (SM.root v))) ^ (vcp v).grade *
    ((List.range (SM.half v - 1)).map fun i =>
      if κ (cn (SM.stripDart v (i + 1))) = κ (cn (SM.root v)) then (1 : ℂ) else 0).prod

/-- **The sum over the legs of the unmarked seed state** at the colours `κ` of its black corners: the
host traces, the factors of the vertices and the incidence sums of the pairs. -/
theorem ulegSum (hG : SM.UGood) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (κ : ℕ → ℕ) (hκ : ∀ v i, κ (cn (SM.stripDart v i)) < Kt.q) (hp : ∀ v, κ (cn (SM.root v)) < Kt.q)
    (ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ) ℓ₀ =
      SM.uhostsAt Kt cn κ * (((Finset.univ.toList : List V).map (SM.uvertexFactor EK vcp cn κ)).prod *
        (SM.uallPairs.map fun pr =>
          EK.edgeSum (κ (cn (SM.root pr.2.1))) (κ (cn (SM.root pr.1.1)))).prod) := by
  rw [SM.ulegSum_swap EK vcp cn hG κ ℓ₀]
  congr 1
  have e : ∀ ℓ₁, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.uallE EK) ℓ₀ ℓ₁ →
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => SM.utreesAt EK vcp cn κ ℓ * SM.upairsAt EK vcp ℓ) ℓ₁ =
      ((Finset.univ.toList : List V).map (SM.uvertexFactor EK vcp cn κ)).prod *
        (SM.uedgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.uclsAt EK cn κ ℓ₁)).prod) := by
    intro ℓ₁ hv
    rw [SM.ulegSum_vertex EK vcp cn hG κ hκ hg ℓ₁ hv.1]
    simp only [SM.uchain_vertex EK vcp cn hG laws mate hV hg κ hκ hp hv.1, SM.prod_whiteCorners]
    rw [mul_left_comm ((Finset.univ.toList : List V).map (SM.uvertexFactor EK vcp cn κ)).prod,
      ← List.prod_map_mul]
    congr 2
  rw [sumVars_congr_on _ _ _ _ ℓ₀ e, sumVars_mul_left, SM.uincidences_sum EK vcp cn hG κ ℓ₀]

/-! ### The black corners of the unmarked seed -/

/-- The names of the root corners. -/
def urootNames : List ℕ := (Finset.univ.toList : List V).map fun v => cn (SM.root v)

/-- The names of the black corners after the root corners, `b_1, …, b_{m-1}` at every vertex. -/
def uleafNames : List ℕ := (Finset.univ.toList : List V).flatMap fun v =>
  (List.range (SM.half v - 1)).map fun i => cn (SM.stripDart v (i + 1))

/-- The name of the root corner of the vertex of a corner name. -/
def urootOf (n : ℕ) : ℕ := if h : ∃ d, cn d = n then cn (SM.root (Classical.choose h).1) else 0

variable {cn}

theorem urootOf_cn (hcn : Function.Injective cn) (d : SM.D) : SM.urootOf cn (cn d) = cn (SM.root d.1) := by
  unfold urootOf
  split_ifs with h
  · rw [hcn (Classical.choose_spec h)]
  · exact absurd ⟨d, rfl⟩ h

theorem ucolour_eq (hG : SM.UGood) (d : SM.D) : SM.colour d = decide (d.2.val % 2 = 1) := by
  have h := SM.colour_parity (SM.rootBlack_of_ugood hG) d.1 d.2.val d.2.isLt
  rwa [show (⟨d.1, ⟨d.2.val, d.2.isLt⟩⟩ : SM.D) = d from rfl] at h

/-- **The black darts are the odd darts.** -/
theorem umem_blacks_iff (hG : SM.UGood) {e : SM.D} : e ∈ SM.blacks.flatten ↔ e.2.val % 2 = 1 := by
  constructor
  · intro h
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp h
    have hc : SM.colour e = true := (hG.records.blackCycle L hL).2 e heL
    rw [SM.ucolour_eq hG] at hc
    simpa using hc
  · intro h
    have hc : SM.colour e = true := by rw [SM.ucolour_eq hG]; simpa using h
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp (hG.records.face_cover e)
    rcases List.mem_append.mp hL with hL | hL
    · rcases List.mem_append.mp hL with hL | hL
      · exact List.mem_flatten.mpr ⟨L, hL, heL⟩
      · have : SM.colour e = false := (hG.records.whiteCycle L hL).2 e heL
        rw [hc] at this; exact absurd this (by decide)
    · have : SM.colour e = false := (hG.records.outerCycle L hL).2 e heL
      rw [hc] at this; exact absurd this (by decide)

theorem uparity_right (hG : SM.UGood) (d : SM.D) : (SM.right d).2.val % 2 = 1 ↔ d.2.val % 2 = 0 := by
  have h := SM.colour_right d
  rw [SM.ucolour_eq hG, SM.ucolour_eq hG] at h
  constructor
  · intro h'
    rw [show decide ((SM.right d).2.val % 2 = 1) = true from decide_eq_true h'] at h
    by_contra hc
    have : d.2.val % 2 = 1 := by omega
    simp [this] at h
  · intro h'
    have : ¬ d.2.val % 2 = 1 := by omega
    simp only [this, decide_false, Bool.not_false] at h
    simpa using h

/-- **The corner names of the unmarked seed state are the names of the even darts.** -/
theorem umem_corners (hG : SM.UGood) {n : ℕ} :
    n ∈ SM.blacks.flatten.map (fun e => cn (SM.right e)) ↔ ∃ d : SM.D, d.2.val % 2 = 0 ∧ n = cn d := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨SM.right e, ?_, rfl⟩
    have h := (SM.uparity_right hG (SM.right e)).mp
    rw [SM.right_invol] at h
    exact h ((SM.umem_blacks_iff hG).mp he)
  · rintro ⟨d, hd, rfl⟩
    exact ⟨SM.right d, (SM.umem_blacks_iff hG).mpr ((SM.uparity_right hG d).mpr hd), by rw [SM.right_invol]⟩

theorem umem_rootLeaf {n : ℕ} :
    n ∈ SM.urootNames cn ++ SM.uleafNames cn ↔ ∃ d : SM.D, d.2.val % 2 = 0 ∧ n = cn d := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact ⟨SM.root v, rfl, rfl⟩
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp h
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      exact ⟨SM.stripDart v (i + 1), SM.stripDart_even v _, rfl⟩
  · rintro ⟨⟨v, j⟩, hd, rfl⟩
    simp only at hd
    by_cases hj : j.val = 0
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), ?_⟩)
      exact congrArg cn (Sigma.ext rfl (heq_of_eq (Fin.ext hj.symm)))
    · have hjl := j.isLt
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v),
        List.mem_map.mpr ⟨j.val / 2 - 1, List.mem_range.mpr (by omega), ?_⟩⟩)
      show cn (SM.stripDart v (j.val / 2 - 1 + 1)) = cn ⟨v, j⟩
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      show (2 * (j.val / 2 - 1 + 1)) % (2 * SM.half v) = j.val
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem uroot_ne_leaf (hcn : Function.Injective cn) (v w : V) {i : ℕ} (hi : i < SM.half w - 1) :
    cn (SM.root v) ≠ cn (SM.stripDart w (i + 1)) := by
  intro h
  have := congrArg (fun d : SM.D => d.2.val) (hcn h)
  simp only [root] at this
  rw [SM.stripDart_val w (by omega)] at this
  omega

theorem urootNames_nodup (hcn : Function.Injective cn) : (SM.urootNames cn).Nodup :=
  (Finset.nodup_toList _).map fun _ _ h => congrArg Sigma.fst (hcn h)

theorem uleafNames_nodup (hcn : Function.Injective cn) : (SM.uleafNames cn).Nodup := by
  unfold uleafNames
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => List.nodup_range.map_on fun i hi i' hi' h => ?_,
    (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ w _ hne => ?_⟩
  · have hi := List.mem_range.mp hi
    have hi' := List.mem_range.mp hi'
    have := SM.stripDart_injective v (by omega) (by omega) (hcn h)
    omega
  · rw [Function.onFun, List.disjoint_left]
    intro n hn hn'
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i', -, h⟩ := List.mem_map.mp hn'
    exact hne (congrArg Sigma.fst (hcn h)).symm

theorem urootLeaf_nodup (hcn : Function.Injective cn) : (SM.urootNames cn ++ SM.uleafNames cn).Nodup := by
  refine List.nodup_append.mpr ⟨SM.urootNames_nodup hcn, SM.uleafNames_nodup hcn, fun a ha b hb e => ?_⟩
  subst e
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨w, -, hw⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, h⟩ := List.mem_map.mp hw
  exact SM.uroot_ne_leaf hcn v w (List.mem_range.mp hi) h.symm

theorem ucorners_nodup (hG : SM.UGood) (hcn : Function.Injective cn) :
    (SM.blacks.flatten.map fun e => cn (SM.right e)).Nodup := by
  refine List.Nodup.map (fun d e h => SM.right.injective (hcn h)) ?_
  have := hG.records.faceNodup
  rw [List.flatten_append, List.flatten_append] at this
  exact (List.nodup_append.mp (List.nodup_append.mp this).1).1

/-- **The black corners of the unmarked seed are the root corners and the corners after them.** -/
theorem ucorners_perm (hG : SM.UGood) (hcn : Function.Injective cn) :
    (SM.blacks.flatten.map fun e => cn (SM.right e)).Perm (SM.urootNames cn ++ SM.uleafNames cn) :=
  (List.perm_ext_iff_of_nodup (SM.ucorners_nodup hG hcn) (SM.urootLeaf_nodup hcn)).mpr fun _ =>
    (SM.umem_corners hG).trans SM.umem_rootLeaf.symm

theorem ucn_mem_corners (hG : SM.UGood) {d : SM.D} (hd : d.2.val % 2 = 0) :
    cn d ∈ SM.blacks.flatten.map fun e => cn (SM.right e) :=
  (SM.umem_corners hG).mpr ⟨d, hd, rfl⟩

/-- An even dart is a root, or its corner is a corner after the root. -/
theorem ueven_cases (hcn : Function.Injective cn) {d : SM.D} (hd : d.2.val % 2 = 0) :
    d = SM.root d.1 ∨ cn d ∈ SM.uleafNames cn := by
  by_cases h : d.2.val = 0
  · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
  · right
    rcases List.mem_append.mp (SM.umem_rootLeaf.mpr ⟨d, hd, rfl⟩) with h' | h'
    · obtain ⟨v, -, e⟩ := List.mem_map.mp h'
      have := hcn e
      subst this
      exact absurd rfl h
    · exact h'

variable (cn)

/-! ### The value as a sum over the colourings of the vertices -/

/-- The factor of a vertex without the indicators of its corners after the root. -/
def uvertexMark (κ : ℕ → ℕ) (v : V) : ℂ :=
  (vcp v).const * (vcp v).field (κ (cn (SM.root v))) * EK.gauge (SM.shore v) (κ (cn (SM.root v))) ^ (vcp v).grade

/-- The indicators of the corners after the roots leave the factors of the vertices. -/
theorem uvertexFactor_prod (hcn : Function.Injective cn) (κ : ℕ → ℕ) :
    ((Finset.univ.toList : List V).map (SM.uvertexFactor EK vcp cn κ)).prod =
      ((SM.uleafNames cn).map fun n => if κ n = κ (SM.urootOf cn n) then (1 : ℂ) else 0).prod *
        ((Finset.univ.toList : List V).map (SM.uvertexMark EK vcp cn κ)).prod := by
  unfold uleafNames
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  have e : ∀ i, (if κ (cn (SM.stripDart v (i + 1))) = κ (SM.urootOf cn (cn (SM.stripDart v (i + 1)))) then (1 : ℂ)
      else 0) = if κ (cn (SM.stripDart v (i + 1))) = κ (cn (SM.root v)) then (1 : ℂ) else 0 := by
    intro i
    rw [SM.urootOf_cn hcn, stripDart_fst]
  simp only [Function.comp_apply, List.map_map, Function.comp_def, e, uvertexFactor, uvertexMark]
  ring

/-- The factor of a vertex without marks at the colour `p` of its root. -/
def uvertexCol (v : V) (p : ℕ) : ℂ := (vcp v).const * (vcp v).field p * EK.gauge (SM.shore v) p ^ (vcp v).grade

/-- **The integrand of the unmarked seed state at a colouring of the vertices**: the host traces, the factors of the
vertices and the incidence sums of the pairs. -/
def ucolVal (p : V → ℕ) : ℂ :=
  SM.hostsCol Kt p * (((Finset.univ.toList : List V).map fun v => SM.uvertexCol EK vcp v (p v)).prod *
    (SM.uallPairs.map fun pr => EK.edgeSum (p pr.2.1) (p pr.1.1)).prod)

/-- **The value of the unmarked seed state is a sum over the colourings of the vertices**: every corner after a root
reads the colour of the root. -/
theorem uvalue_eq_sum (hG : SM.UGood) (hcn : Function.Injective cn) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (m₁ m₂ : ℕ) :
    (SM.ustate EK vcp cn).value Kt m₁ m₂ = ∑ x : V → Fin Kt.q, SM.ucolVal EK vcp fun v => (x v).val := by
  have hl : (SM.ustate EK vcp cn).frame.legs = SM.treeLegs EK vcp := SM.ustate_legs EK vcp cn
  show sumVars (fun _ => Kt.q) (SM.ustate EK vcp cn).frame.corners (fun κ =>
    sumVars ((SM.ustate EK vcp cn).frame.ldim Kt) (SM.ustate EK vcp cn).frame.legs
      (fun ℓ => (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ) (fun _ => 0)) (markBase m₁ m₂) = _
  rw [hl]
  show sumVars (fun _ => Kt.q) (SM.blacks.flatten.map fun e => cn (SM.right e)) (fun κ =>
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
      (fun ℓ => (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ) (fun _ => 0)) (markBase m₁ m₂) = _
  -- the sum over the legs at the visited colours
  have e₁ : ∀ κ, Visits (fun _ => Kt.q) (SM.blacks.flatten.map fun e => cn (SM.right e)) (markBase m₁ m₂) κ →
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.ustate EK vcp cn).frame.integrand Kt κ ℓ) (fun _ => 0) =
      ((SM.uleafNames cn).map fun n => if κ n = κ (SM.urootOf cn n) then (1 : ℂ) else 0).prod *
        (SM.uhostsAt Kt cn κ * (((Finset.univ.toList : List V).map (SM.uvertexMark EK vcp cn κ)).prod *
          (SM.uallPairs.map fun pr =>
            EK.edgeSum (κ (cn (SM.root pr.2.1))) (κ (cn (SM.root pr.1.1)))).prod)) := by
    intro κ hv
    rw [SM.ulegSum EK vcp cn hG laws mate hV hg κ
      (fun v i => hv.1 _ (SM.ucn_mem_corners hG (SM.stripDart_even v i)))
      (fun v => hv.1 _ (SM.ucn_mem_corners hG rfl)) _, SM.uvertexFactor_prod EK vcp cn hcn]
    ring
  rw [sumVars_congr_on _ _ _ _ _ e₁, sumVars_perm _ (SM.ucorners_perm hG hcn) (SM.ucorners_nodup hG hcn),
    sumVars_append]
  -- every corner after a root reads the colour of the root
  have e₂ : ∀ κ', Visits (fun _ => Kt.q) (SM.urootNames cn) (markBase m₁ m₂) κ' →
      sumVars (fun _ => Kt.q) (SM.uleafNames cn) (fun κ =>
        ((SM.uleafNames cn).map fun n => if κ n = κ (SM.urootOf cn n) then (1 : ℂ) else 0).prod *
          (SM.uhostsAt Kt cn κ * (((Finset.univ.toList : List V).map (SM.uvertexMark EK vcp cn κ)).prod *
            (SM.uallPairs.map fun pr =>
              EK.edgeSum (κ (cn (SM.root pr.2.1))) (κ (cn (SM.root pr.1.1)))).prod))) κ' =
        SM.ucolVal EK vcp fun v => κ' (cn (SM.root v)) := by
    intro κ' hv
    have hroot : ∀ n ∈ SM.uleafNames cn, SM.urootOf cn n ∈ SM.urootNames cn := by
      intro n hn
      obtain ⟨v, -, hv'⟩ := List.mem_flatMap.mp hn
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv'
      rw [SM.urootOf_cn hcn, stripDart_fst]
      exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
    rw [sumVars_force _ (SM.urootOf cn) (SM.uleafNames cn) (SM.uleafNames_nodup hcn) (fun n hn hn' =>
      (List.nodup_append.mp (SM.urootLeaf_nodup hcn)).2.2 _ (hroot n hn) _ hn' rfl) _ κ'
      (fun n hn => hv.1 _ (hroot n hn))]
    -- the colours after the collapse
    have hev : ∀ d : SM.D, d.2.val % 2 = 0 →
        (if cn d ∈ SM.uleafNames cn then κ' (SM.urootOf cn (cn d)) else κ' (cn d)) =
          κ' (cn (SM.root d.1)) := by
      intro d hd
      split_ifs with h
      · rw [SM.urootOf_cn hcn]
      · rcases SM.ueven_cases hcn hd with e | e
        · rw [← e]
        · exact absurd e h
    unfold ucolVal uhostsAt hostsCol uvertexMark uvertexCol
    congr 1
    · congr 1
      refine List.map_congr_left fun ds hds => ?_
      congr 2
      refine List.map_congr_left fun e he => ?_
      have hb : e ∈ SM.blacks.flatten := List.mem_flatten.mpr ⟨ds, hds, he⟩
      beta_reduce
      rw [hev _ ((SM.uparity_right hG _).mp (by rw [SM.right_invol]; exact (SM.umem_blacks_iff hG).mp hb))]
    · congr 1
      · congr 1
        refine List.map_congr_left fun v _ => ?_
        simp only [hev _ (show (SM.root v).2.val % 2 = 0 from rfl), root_fst]
      · congr 1
        refine List.map_congr_left fun pr _ => ?_
        simp only [hev _ (show (SM.root pr.2.1).2.val % 2 = 0 from rfl),
          hev _ (show (SM.root pr.1.1).2.val % 2 = 0 from rfl), root_fst]
  rw [sumVars_congr_on _ _ _ _ _ e₂]
  exact sumVars_vertices Kt.q (fun v => cn (SM.root v))
    (fun v w h => congrArg Sigma.fst (hcn h)) _ _

/-! ### The integrand at a colouring -/

/-- **The host traces at a colouring**: one inner product for every black dart. -/
theorem uhostsCol_eq (hG : SM.UGood) (x : V → Fin Kt.q) :
    SM.hostsCol Kt (fun v => (x v).val) = (SM.blacks.flatten.map fun e =>
      cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod := by
  unfold hostsCol
  rw [List.map_flatten, List.prod_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun ds hds => ?_
  have hc := (hG.records.blackCycle ds hds).1
  simp only [Function.comp_apply, cornerAt_val, corner_eq_vecMulVec]
  rw [trace_cycle hc]
  have e₁ : (ds.map fun e => cornerV Kt.H (SM.shore (SM.right e).1) (x (SM.right e).1) ⬝ᵥ
      cornerU Kt.H (SM.shore (SM.right (facePerm SM.S e)).1) (x (SM.right (facePerm SM.S e)).1)) =
      (ds.map (facePerm SM.S)).map fun e =>
        cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1) := by
    rw [List.map_map]
    rfl
  rw [e₁, (hc.map_self_perm.map _).prod_eq]

/-- **The incidence sums of the pairs at a colouring**: `c_E H_{xy}^2` at every black dart of `R`, and the inverse
gauges of the colours of the vertices, one for every white corner. -/
theorem upairs_col (hG : SM.UGood) {letters : List ℕ} (laws : EK.Laws letters) (x : V → Fin Kt.q) :
    (SM.uallPairs.map fun pr => EK.edgeSum (x pr.2.1).val (x pr.1.1).val).prod =
      ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
          EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod *
        ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod := by
  have e₁ : ∀ pr ∈ SM.uallPairs, EK.edgeSum (x pr.2.1).val (x pr.1.1).val =
      (EK.econst * natEntry Kt.H (x (SM.right pr.1).1).val (x pr.1.1).val ^ 2) *
        ((EK.gauge (SM.shore pr.1.1) (x pr.1.1).val)⁻¹ * (EK.gauge (SM.shore pr.2.1) (x pr.2.1).val)⁻¹) := by
    intro pr hpr
    obtain ⟨-, -, hR, hL, hpsi⟩ := SM.uallPairs_shape hG pr hpr
    rw [EK.edgeSum_eq laws (x _).isLt (x _).isLt, hR, hL, hpsi, SM.psi_fst]
    ring
  rw [List.map_congr_left e₁, List.prod_map_mul]
  congr 1
  · rw [show (SM.uallPairs.map fun pr => EK.econst * natEntry Kt.H (x (SM.right pr.1).1).val (x pr.1.1).val ^ 2) =
        (SM.uallPairs.map Prod.fst).map (fun d => EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2)
        from by rw [List.map_map]; rfl, ((SM.uallPairs_fst hG).map _).prod_eq]
  · rw [← SM.prod_pairs (fun y => (EK.gauge (SM.shore y.1) (x y.1).val)⁻¹) SM.uallPairs,
      ((SM.uallPairs_corners hG).map _).prod_eq, SM.prod_whiteCorners]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [whiteDart_fst, List.map_const', List.length_range, List.prod_replicate]

/-- **The integrand of the unmarked seed state at a colouring** (`H_{xy}^2 \overline{H_{xy}} = H_{xy}`): the
constants and the fields of the coupons, and on every black dart `c_E H_{xy}` at a dart of `R`, `q^{-1} H_{xy}` at a
dart of `L`. -/
theorem ucolVal_eq (hG : SM.UGood) {letters : List ℕ} (laws : EK.Laws letters)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) (hH : Kt.H.IsHadamard) (x : V → Fin Kt.q) :
    SM.ucolVal EK vcp (fun v => (x v).val) =
      ((Finset.univ.toList : List V).map fun v => (vcp v).const * (vcp v).field (x v).val).prod *
        (SM.blacks.flatten.map fun e => (if SM.shore e.1 then EK.econst else (Kt.q : ℂ)⁻¹) *
          Kt.H (x (SM.lEnd e)) (x (SM.rEnd e))).prod := by
  unfold ucolVal
  rw [SM.uhostsCol_eq hG, SM.upairs_col EK hG laws]
  -- the gauges cancel at every vertex
  have hv : ((Finset.univ.toList : List V).map fun v => SM.uvertexCol EK vcp v (x v).val).prod *
      ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod =
      ((Finset.univ.toList : List V).map fun v => (vcp v).const * (vcp v).field (x v).val).prod := by
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    have := SM.gauge_cancel EK vcp hg laws v (x v).isLt
    unfold uvertexCol
    linear_combination ((vcp v).const * (vcp v).field (x v).val) * this
  -- every black dart of `R` receives `c_E H^2` and gives `\overline{H}`
  have hb : (SM.blacks.flatten.map fun e =>
      cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod *
      ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
        EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod =
      (SM.blacks.flatten.map fun e => (if SM.shore e.1 then EK.econst else (Kt.q : ℂ)⁻¹) *
        Kt.H (x (SM.lEnd e)) (x (SM.rEnd e))).prod := by
    rw [prod_filter_map, ← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    rw [SM.hostPair_eq e x, natEntry_val]
    unfold lEnd rEnd
    cases h : SM.shore e.1
    · simp
    · simp only [↓reduceIte]
      have hu : star (Kt.H (x (SM.right e).1) (x e.1)) * Kt.H (x (SM.right e).1) (x e.1) = 1 :=
        Unitary.star_mul_self_of_mem (hH.apply_mem _ _)
      linear_combination (EK.econst * Kt.H (x (SM.right e).1) (x e.1)) * hu
  calc _ = ((Finset.univ.toList : List V).map fun v => SM.uvertexCol EK vcp v (x v).val).prod *
        ((Finset.univ.toList : List V).map fun v => ((EK.gauge (SM.shore v) (x v).val)⁻¹) ^ SM.half v).prod *
        ((SM.blacks.flatten.map fun e =>
          cornerPair Kt.H (SM.shore e.1) (x e.1) (SM.shore (SM.right e).1) (x (SM.right e).1)).prod *
        ((SM.blacks.flatten.filter fun d => SM.shore d.1).map fun d =>
          EK.econst * natEntry Kt.H (x (SM.right d).1).val (x d.1).val ^ 2).prod) := by ring
    _ = _ := by rw [hv, hb]

/-- **The value of the unmarked seed state** (Lemma 14.21): the constant of the seed
times the colour sum of the seed map with the fields of the coupons and `H`. -/
theorem uvalue_ustate : SM.UValueStatement EK vcp cn := by
  intro letters hG hcn laws mate hV hg hH m₁ m₂
  rw [SM.uvalue_eq_sum EK vcp cn hG hcn.inj laws mate hV hg m₁ m₂, umapSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [SM.ucolVal_eq EK vcp hG laws hg hH x, seedConst, List.prod_map_mul, ← Finset.prod_map_toList,
    ← Finset.prod_map_toList (f := fun v => (vcp v).field (x v).val), List.prod_map_mul]
  ring

end SeedMap

end SymPlGH.Decision.Even.Open
