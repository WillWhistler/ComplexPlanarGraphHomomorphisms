module

public import SymPlGH.Decision.Even.Open.SeedFaces

/-!
# The sum over the legs of the seed state

Section 14 (the value at the free inputs is the sum over these colours and leg indices of the product of root
values, black traces, region maps and detached tree values; at the entrance this follows by expanding the
contraction in coordinates) and Lemma 14.21 (the entrance at a fixed colouring). At the seed state the product of
the root trees is the product over the vertices (`SeedMap.vertexProd_state`), the hosts carry no fringes
(`SeedMap.hostProd_state`), and the region maps of the inner white faces with the map of the outer region are the
product of the maps of all the pairs (`SeedMap.regions_state`). Each map of a pair is a sum over its named incidences,
so the product of the pairs is one sum over all the named incidences (`SeedMap.pairs_sum`), and the sum over the legs
exchanges with it (`SeedMap.legSum_swap`).

At fixed incidences the vertices are independent: the root tree of a vertex against the contents of its white corners
is its chain (`SeedMap.legSum_vertex`, through `SeedMap.sum_vertex`), whose value is the constant, the field and the
gauge of its coupon at the colour of its root corner, the indicators of the crossed black corners and the class vectors
of grade one at its white corners (`SeedMap.chain_vertex`, `chain_law`). The class vectors meet the edge coupons pair by
pair (`SeedMap.incidences_sum`): the sum over the legs at the colours of the black corners is the host traces times the
factors of the vertices times the incidence sums of the pairs (`SeedMap.legSum`).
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
  (vcp : V → VCoupon)

/-- **The root trees of the seed state**, one per vertex, at the colour of its root corner. -/
theorem vertexProd_state (κ ℓ : ℕ → ℕ) : (SM.state EK vcp).frame.vertexProd Kt κ ℓ =
    ((Finset.univ.toList : List V).map fun v =>
      (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) (κ (SM.cnm (SM.root v))) κ ℓ).prod := by
  simp only [Frame.vertexProd, OState.frame, state, List.map_map]
  rfl

/-- **The hosts of the seed state** carry no fringes. -/
theorem hostProd_state (κ ℓ : ℕ → ℕ) : (SM.state EK vcp).frame.hostProd Kt κ ℓ =
    (SM.blacks.map fun ds => Matrix.trace ((ds.map fun e =>
      cornerAt Kt (SM.shore (SM.right e).1) (κ (SM.cnm (SM.right e)))).prod)).prod := by
  simp only [Frame.hostProd, OState.frame, OState.deco, state, Deco.hostWord, fringeMat, List.map_nil,
    List.prod_nil, one_mul]
  rfl

/-- The corners read from a face cycle are distinct. -/
theorem readCorners_nodup {L : List SM.D} (h : IsCycleList (facePerm SM.S) L) : (SM.readCorners L).Nodup :=
  (SM.readCorners_cycle h).2.1

/-- **The regions of the seed state are the product of the maps of all the pairs.** -/
theorem regions_state (hG : SM.Good) (κ ℓ : ℕ → ℕ) :
    (SM.state EK vcp).frame.regionProd ℓ * (SM.state EK vcp).frame.outerVal Kt κ ℓ =
      (SM.allPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
  have hcyc := (hG.records.outerCycle SM.outer (List.mem_singleton_self _)).1
  have hout := SM.outerReading_eq EK vcp (SM.readCorners_nodup hcyc) hG.top₁
  have hreg : (SM.state EK vcp).frame.regionProd ℓ = ((SM.whites.flatMap fun ds =>
      SM.cornerPairs (SM.readCorners ds)).map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
    show ((SM.state EK vcp).whites.map fun w =>
      w.R ((itemLegs ((SM.state EK vcp).deco.reading w.ds)).map ℓ)).prod = _
    rw [show (SM.state EK vcp).whites =
        SM.whites.map (fun ds => (⟨ds, SM.regionOf EK vcp (SM.readCorners ds)⟩ : WRec SM.D)) from rfl,
      List.map_map, List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun ds _ => ?_
    simp only [Function.comp_apply]
    rw [SM.reading_eq EK vcp ds, SM.itemLegs_flatMap, SM.regionOf_flatMap]
  have hov : (SM.state EK vcp).frame.outerVal Kt κ ℓ = ((SM.cornerPairs SM.outerCorners).map fun pr =>
      SM.pairMap EK vcp pr.1 pr.2 ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod := by
    show ((SM.state EK vcp).pieces.map fun P => pieceVal Kt P κ ℓ).prod *
      (SM.state EK vcp).outerMap ((itemLegs (SM.state EK vcp).frame.outerReading).map ℓ) = _
    rw [SM.state_pieces EK vcp, hout, SM.itemLegs_flatMap,
      show (SM.state EK vcp).outerMap = SM.regionOf EK vcp SM.outerCorners from rfl, SM.regionOf_flatMap]
    simp [pieceVal]
  rw [hreg, hov, ← List.prod_append, ← List.map_append]
  rfl

/-! ### The named incidences of all the pairs -/

/-- **The named incidences of all the pairs.** -/
def allE : List ℕ := SM.allPairs.flatMap fun pr => SM.enm EK pr.1 ++ SM.enm EK pr.2

/-- The edge names are the names of both ends of every pair. -/
theorem allE_eq : SM.allE EK = (SM.allPairs.flatMap fun pr => [pr.1, pr.2]).flatMap (SM.enm EK) := by
  simp [allE, List.flatMap_assoc]

/-- The edge names of every odd dart are edge names. -/
theorem enm_sub_allE (hG : SM.Good) {y : SM.D} (hy : y.2.val % 2 = 1) {n : ℕ} (h : n ∈ SM.enm EK y) :
    n ∈ SM.allE EK := by
  rw [SM.allE_eq]
  exact List.mem_flatMap.mpr ⟨y, (SM.allPairs_corners hG).symm.subset (SM.mem_whiteCorners.mpr hy), h⟩

/-- The edge names are distinct. -/
theorem allE_nodup (hG : SM.Good) : (SM.allE EK).Nodup := by
  rw [SM.allE_eq, List.nodup_flatMap]
  refine ⟨fun y _ => SM.enm_nodup EK y, (SM.allPairs_nodup hG).pairwise_of_forall_ne fun y _ y' _ hne => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro n hn hn'
  exact hne (SM.code_injective ((SM.mem_enm EK hn).symm.trans (SM.mem_enm EK hn')))

/-- The named incidences are not legs. -/
theorem allE_not_leg (hG : SM.Good) {n : ℕ} (h : n ∈ SM.allE EK) (v : V) : n ∉ (SM.tree EK vcp v).legs := by
  rw [SM.allE_eq] at h
  obtain ⟨y, hy, hn⟩ := List.mem_flatMap.mp h
  exact SM.enm_not_leg EK vcp (SM.mem_whiteCorners.mp ((SM.allPairs_corners hG).subset hy)) hn v

/-- **The product of the maps of all the pairs is one sum over all the named incidences.** -/
theorem pairs_sum (hG : SM.Good) (ℓ : ℕ → ℕ) :
    (SM.allPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
        ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)).prod =
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK)
        (fun ℓ' => (SM.allPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod) ℓ := by
  set ps := SM.allPairs.map fun pr => (SM.enm EK pr.1 ++ SM.enm EK pr.2, SM.pairTerm EK vcp pr.1 pr.2) with hps
  have hfl : ps.flatMap Prod.fst = SM.allE EK := by
    rw [hps, allE, List.flatMap_map]
  have e₁ : (SM.allPairs.map fun pr => SM.pairMap EK vcp pr.1 pr.2
      ((SM.legsOf EK vcp pr.1 ++ SM.legsOf EK vcp pr.2).map ℓ)) =
      ps.map fun p => sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) p.1 p.2 ℓ := by
    rw [hps, List.map_map]
    refine List.map_congr_left fun pr hpr => ?_
    obtain ⟨h1, h2, hR, hL, -⟩ := SM.allPairs_shape hG pr hpr
    have hne : pr.1 ≠ pr.2 := fun e => by rw [e, hL] at hR; exact absurd hR (by decide)
    exact SM.pairMap_eq EK vcp h1 h2 hR hL hne ℓ
  have e₂ : (fun ℓ' => (SM.allPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod) =
      fun ℓ' => (ps.map fun p => p.2 ℓ').prod := by
    funext ℓ'
    rw [hps, List.map_map]
    rfl
  rw [e₁, e₂, ← hfl]
  refine (sumVars_prod_blocks _ ps (hfl ▸ SM.allE_nodup EK hG) (fun p hp => ?_) ℓ).symm
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp (hps ▸ hp)
  intro ℓ₁ ℓ₂ e
  have hE : ∀ n ∈ SM.enm EK pr.1 ++ SM.enm EK pr.2, ℓ₁ n = ℓ₂ n := fun n hn => e n (Or.inl hn)
  have hleg : ∀ z : SM.D, ∀ n ∈ SM.legsOf EK vcp z, ℓ₁ n = ℓ₂ n := fun z n hn => e n (Or.inr fun h' => by
    rw [hfl] at h'
    exact SM.allE_not_leg EK vcp hG h' z.1 (SM.legsOf_sub EK vcp z hn))
  show SM.pairTerm EK vcp pr.1 pr.2 ℓ₁ = SM.pairTerm EK vcp pr.1 pr.2 ℓ₂
  simp only [pairTerm]
  rw [map_eq_of_agree hE, map_eq_of_agree (hleg pr.1), map_eq_of_agree (hleg pr.2),
    map_eq_of_agree fun n hn => hE n (List.mem_append_left _ hn),
    map_eq_of_agree fun n hn => hE n (List.mem_append_right _ hn)]

/-! ### The legs of the root trees -/

/-- **The legs of the root trees.** -/
def treeLegs : List ℕ := (Finset.univ.toList : List V).flatMap fun v => (SM.tree EK vcp v).legs

/-- Every leg of a tree has the code of a dart at its vertex. -/
theorem dartNum_tree_leg {n : ℕ} {v : V} (h : n ∈ (SM.tree EK vcp v).legs) :
    ∃ d : SM.D, d.1 = v ∧ dartNum n = SM.code d := by
  rw [SM.tree_legs EK vcp v, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨i, -, hn⟩ | hn
  · exact ⟨SM.stripDart v (i + 1), rfl, SM.dartNum_strip EK vcp v (List.mem_append.mp hn)⟩
  · exact ⟨SM.root v, rfl, SM.dartNum_dec vcp v hn⟩

/-- The legs of every tree are distinct. -/
theorem tree_legs_nodup (v : V) : (SM.tree EK vcp v).legs.Nodup := by
  have hm := SM.half_pos v
  rw [SM.tree_legs EK vcp v]
  have hperm : ((List.range (SM.half v - 1)).flatMap fun i => SM.stripA EK vcp v (i + 1) ++
      SM.stripB EK vcp v (i + 1)) ++ SM.decLegs Kt vcp v |>.Perm
        (SM.decLegs Kt vcp v ++ SM.revL EK vcp v (SM.half v - 1)) :=
    ((SM.legs_perm EK vcp v _ (by omega)).append_right _).trans List.perm_append_comm
  refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨SM.decLegs_nodup vcp v, SM.revL_nodup EK vcp v (by omega), ?_⟩)
  intro a ha b hb e
  subst e
  exact SM.decLegs_not_revL EK vcp v (by omega) ha hb

/-- The tree legs of the seed state are distinct. -/
theorem treeLegs_nodup : (SM.treeLegs EK vcp).Nodup := by
  unfold treeLegs
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => SM.tree_legs_nodup EK vcp v,
    (Finset.nodup_toList _).pairwise_of_forall_ne fun v _ v' _ hne => ?_⟩
  rw [Function.onFun, List.disjoint_left]
  intro n hn hn'
  obtain ⟨d, hd, e⟩ := SM.dartNum_tree_leg EK vcp hn
  obtain ⟨d', hd', e'⟩ := SM.dartNum_tree_leg EK vcp hn'
  have := SM.code_injective (e.symm.trans e')
  subst this
  exact hne (hd.symm.trans hd')

/-- No edge name is a tree leg. -/
theorem allE_not_treeLegs (hG : SM.Good) {n : ℕ} (h : n ∈ SM.allE EK) : n ∉ SM.treeLegs EK vcp := by
  intro h'
  unfold treeLegs at h'
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp h'
  exact SM.allE_not_leg EK vcp hG h v hv

/-! ### The integrand of the seed state -/

/-- The product of the root trees at the colours `κ` and the indices `ℓ`. -/
def treesAt (κ ℓ : ℕ → ℕ) : ℂ := ((Finset.univ.toList : List V).map fun v =>
  (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) (κ (SM.cnm (SM.root v))) κ ℓ).prod

/-- The product of the terms of all the pairs. -/
def pairsAt (ℓ : ℕ → ℕ) : ℂ := (SM.allPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ).prod

variable (Kt) in
/-- The product of the host traces at the colours `κ`. -/
def hostsAt (κ : ℕ → ℕ) : ℂ := (SM.blacks.map fun ds => Matrix.trace ((ds.map fun e =>
  cornerAt Kt (SM.shore (SM.right e).1) (κ (SM.cnm (SM.right e)))).prod)).prod

/-- **The integrand of the seed state**: the host traces, the root trees and the sum of the terms of the pairs over
the named incidences. -/
theorem integrand_state (hG : SM.Good) (κ ℓ : ℕ → ℕ) :
    (SM.state EK vcp).frame.integrand Kt κ ℓ = SM.hostsAt Kt κ * (SM.treesAt EK vcp κ ℓ *
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK) (SM.pairsAt EK vcp) ℓ) := by
  have h := SM.regions_state EK vcp hG κ ℓ
  rw [SM.pairs_sum EK vcp hG ℓ] at h
  simp only [Frame.integrand]
  rw [mul_assoc _ ((SM.state EK vcp).frame.regionProd ℓ), h, SM.vertexProd_state EK vcp,
    SM.hostProd_state EK vcp, show SM.pairsAt EK vcp = fun ℓ' =>
      (SM.allPairs.map fun pr => SM.pairTerm EK vcp pr.1 pr.2 ℓ').prod from rfl]
  simp only [treesAt, hostsAt]
  ring

/-- The value of the trees depends only on the leg assignment at the tree legs. -/
theorem treesAt_congr (κ : ℕ → ℕ) {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ SM.treeLegs EK vcp, ℓ n = ℓ' n) :
    SM.treesAt EK vcp κ ℓ = SM.treesAt EK vcp κ ℓ' := by
  unfold treesAt
  congr 1
  exact List.map_congr_left fun v hv => CTree.val_congr_legs _ _ _ fun n hn =>
    h n (List.mem_flatMap.mpr ⟨v, hv, hn⟩)

/-- **The legs and the named incidences exchange**: the sum over the legs of the integrand is the host traces times
the sum over the named incidences of the sum over the legs of the root trees and the terms of the pairs. -/
theorem legSum_swap (hG : SM.Good) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.state EK vcp).frame.integrand Kt κ ℓ) ℓ₀ =
      SM.hostsAt Kt κ * sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK) (fun ℓ₁ =>
        sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
          (fun ℓ => SM.treesAt EK vcp κ ℓ * SM.pairsAt EK vcp ℓ) ℓ₁) ℓ₀ := by
  simp only [SM.integrand_state EK vcp hG κ]
  rw [sumVars_mul_left]
  congr 1
  have e : ∀ ℓ, SM.treesAt EK vcp κ ℓ *
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK) (SM.pairsAt EK vcp) ℓ =
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK)
        (fun ℓ' => SM.treesAt EK vcp κ ℓ' * SM.pairsAt EK vcp ℓ') ℓ := by
    intro ℓ
    refine (sumVars_factor _ (SM.allE EK) _ _ ℓ fun ℓ' h' => SM.treesAt_congr EK vcp κ fun n hn =>
      h' n fun hE => SM.allE_not_treeLegs EK vcp hG hE hn).symm
  simp only [e]
  have hnd : (SM.treeLegs EK vcp ++ SM.allE EK).Nodup :=
    List.nodup_append.mpr ⟨SM.treeLegs_nodup EK vcp, SM.allE_nodup EK hG, fun a ha b hb e => by
      subst e; exact SM.allE_not_treeLegs EK vcp hG hb ha⟩
  rw [← sumVars_append, sumVars_perm _ List.perm_append_comm hnd, sumVars_append]

/-! ### The sum over the legs of the root trees -/

/-- **The white corner `c_j` of a vertex** (`1 ≤ j ≤ m`: the dart `(v, 2j - 1)`), read cyclically. -/
def whiteDart (v : V) (j : ℕ) : SM.D :=
  ⟨v, ⟨2 * ((j - 1) % SM.half v) + 1, by have := Nat.mod_lt (j - 1) (SM.half_pos v); omega⟩⟩

/-- The white dart of `v` at `j` is hosted at `v`. -/
@[simp] theorem whiteDart_fst (v : V) (j : ℕ) : (SM.whiteDart v j).1 = v := rfl

/-- Every white dart is odd. -/
theorem whiteDart_odd (v : V) (j : ℕ) : (SM.whiteDart v j).2.val % 2 = 1 := by
  show (2 * ((j - 1) % SM.half v) + 1) % 2 = 1
  omega

/-- White dart `i + 1` is dart `2 i + 1`. -/
theorem whiteDart_succ (v : V) {i : ℕ} (hi : i < SM.half v) :
    SM.whiteDart v (i + 1) = ⟨v, ⟨2 * i + 1, by omega⟩⟩ := by
  simp only [whiteDart, Nat.add_sub_cancel, Nat.mod_eq_of_lt hi]

/-- The corner index of white dart `i + 1` is `i + 1`. -/
theorem cornerIdx_whiteDart (v : V) {i : ℕ} (hi : i < SM.half v) :
    SM.cornerIdx (SM.whiteDart v (i + 1)) = i + 1 := by
  rw [SM.whiteDart_succ v hi]
  simp only [cornerIdx]
  omega

/-- The legs of a white dart are its corner legs. -/
theorem legsOf_whiteDart (v : V) {i : ℕ} (hi : i < SM.half v) :
    SM.legsOf EK vcp (SM.whiteDart v (i + 1)) = SM.cornerLegs EK vcp v (i + 1) := by
  simp only [legsOf, SM.whiteDart_odd v (i + 1), ↓reduceIte, SM.cornerIdx_whiteDart v hi, whiteDart_fst]

/-- The product over the white corners, vertex by vertex. -/
theorem prod_whiteCorners (f : SM.D → ℂ) :
    (SM.whiteCorners.map f).prod = ((Finset.univ.toList : List V).map fun v =>
      ((List.range (SM.half v)).map fun i => f (SM.whiteDart v (i + 1))).prod).prod := by
  unfold whiteCorners
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  rw [Function.comp_apply, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  rw [SM.whiteDart_succ v i.isLt]

/-- The product over the corners of a list of pairs. -/
theorem prod_pairs (f : SM.D → ℂ) : ∀ ps : List (SM.D × SM.D),
    ((ps.flatMap fun pr => [pr.1, pr.2]).map f).prod = (ps.map fun pr => f pr.1 * f pr.2).prod
  | [] => rfl
  | pr :: ps => by
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
        List.map_nil, List.prod_nil, mul_one, prod_pairs f ps]

/-- The assignments of the incidences of the white corners of a vertex. -/
def wsOf (ℓ₁ : ℕ → ℕ) (v : V) (j : ℕ) : List ℕ := (SM.enm EK (SM.whiteDart v j)).map ℓ₁

/-- The edge coupons of all the pairs. -/
def edgesAt (ℓ₁ : ℕ → ℕ) : ℂ :=
  (SM.allPairs.map fun pr => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁)).prod

/-- The leg indices of a white corner are valid for the first junction string. -/
theorem valid_ws (hG : SM.Good) {ℓ₁ : ℕ → ℕ} (hr : ∀ n ∈ SM.allE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1) (v : V)
    (j : ℕ) : Valid Kt.dim (EK.str (SM.shore v) 1) (SM.wsOf EK ℓ₁ v j) :=
  valid_of_dims Kt.dim (SM.ltr EK vcp) ℓ₁ _ _ (fst_map_eq (SM.ltr_enm EK vcp _ (SM.whiteDart_odd v j)))
    fun n hn => hr n (SM.enm_sub_allE EK hG (SM.whiteDart_odd v j) hn)

/-- **The terms of the pairs at fixed incidences**: the edge coupons and the contents of the white corners, vertex by
vertex. -/
theorem pairsAt_eq (hG : SM.Good) (ℓ₁ ℓ : ℕ → ℕ) (hv : ∀ n ∈ SM.allE EK, ℓ n = ℓ₁ n) :
    SM.pairsAt EK vcp ℓ = SM.edgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
      ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod).prod := by
  have e₁ : SM.pairsAt EK vcp ℓ = (SM.allPairs.map fun pr =>
      EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁) *
        (SM.content EK vcp pr.1.1 (SM.cornerIdx pr.1) ((SM.legsOf EK vcp pr.1).map ℓ) ((SM.enm EK pr.1).map ℓ₁) *
          SM.content EK vcp pr.2.1 (SM.cornerIdx pr.2) ((SM.legsOf EK vcp pr.2).map ℓ)
            ((SM.enm EK pr.2).map ℓ₁))).prod := by
    unfold pairsAt
    congr 1
    refine List.map_congr_left fun pr hpr => ?_
    have h₁ : (SM.enm EK pr.1).map ℓ = (SM.enm EK pr.1).map ℓ₁ := map_eq_of_agree fun n hn =>
      hv n (by rw [allE]; exact List.mem_flatMap.mpr ⟨pr, hpr, List.mem_append_left _ hn⟩)
    have h₂ : (SM.enm EK pr.2).map ℓ = (SM.enm EK pr.2).map ℓ₁ := map_eq_of_agree fun n hn =>
      hv n (by rw [allE]; exact List.mem_flatMap.mpr ⟨pr, hpr, List.mem_append_right _ hn⟩)
    simp only [pairTerm, List.map_append, h₁, h₂]
    ring
  have e₂ := SM.prod_pairs (fun y => SM.content EK vcp y.1 (SM.cornerIdx y) ((SM.legsOf EK vcp y).map ℓ)
    ((SM.enm EK y).map ℓ₁)) SM.allPairs
  rw [e₁, List.prod_map_mul]
  unfold edgesAt
  congr 1
  rw [← e₂, ((SM.allPairs_corners hG).map _).prod_eq, SM.prod_whiteCorners]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [ctAt, wsOf]
  rw [SM.cornerIdx_whiteDart v hi', SM.legsOf_whiteDart EK vcp v hi']
  rfl

/-- **The sum over the legs at fixed incidences** (Section 14): the edge coupons of the pairs times, for every vertex,
its chain at the colour of its root corner and the leaves of its marks. -/
theorem legSum_vertex (hG : SM.Good) (κ : ℕ → ℕ) (hκ : ∀ v i, κ (SM.leafName v i) < Kt.q)
    (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) (ℓ₁ : ℕ → ℕ)
    (hr : ∀ n ∈ SM.allE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => SM.treesAt EK vcp κ ℓ * SM.pairsAt EK vcp ℓ) ℓ₁ =
      SM.edgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
        chainVal EK (SM.shore v) (κ (SM.cnm (SM.root v))) (vcp v) (SM.wsOf EK ℓ₁ v) (SM.csOf v κ)
            (SM.gr EK vcp v) (SM.half v) *
          ((SM.markOf v).map fun k => if κ (SM.cnm (SM.root v)) = κ k then (1 : ℂ) else 0).prod).prod := by
  have e₁ : ∀ ℓ, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp) ℓ₁ ℓ →
      SM.treesAt EK vcp κ ℓ * SM.pairsAt EK vcp ℓ =
        SM.edgesAt EK ℓ₁ * ((Finset.univ.toList : List V).map fun v =>
          (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) (κ (SM.cnm (SM.root v))) κ ℓ *
            ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod).prod := by
    intro ℓ hv
    have hE : ∀ n ∈ SM.allE EK, ℓ n = ℓ₁ n := fun n hn => hv.2 n (SM.allE_not_treeLegs EK vcp hG hn)
    rw [SM.pairsAt_eq EK vcp hG ℓ₁ ℓ hE, treesAt, List.prod_map_mul]
    ring
  rw [sumVars_congr_on _ _ _ _ ℓ₁ e₁, sumVars_mul_left]
  congr 1
  have hps := sumVars_prod_blocks (fun n => Kt.dim (SM.ltr EK vcp n).1)
    ((Finset.univ.toList : List V).map fun v => ((SM.tree EK vcp v).legs, fun ℓ =>
      (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) (κ (SM.cnm (SM.root v))) κ ℓ *
        ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v (SM.wsOf EK ℓ₁ v) (i + 1) ℓ).prod))
  simp only [List.flatMap_map, List.map_map, Function.comp_def] at hps
  rw [treeLegs, hps (SM.treeLegs_nodup EK vcp) ?_ ℓ₁]
  · congr 1
    exact List.map_congr_left fun v _ =>
      SM.sum_vertex EK vcp v _ κ _ (hκ v) (hg v) (SM.valid_ws EK vcp hG hr v 1) ℓ₁
  · intro p hp
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
    intro ℓ ℓ' e
    have hl : ∀ n ∈ (SM.tree EK vcp v).legs, ℓ n = ℓ' n := fun n hn => e n (Or.inl hn)
    simp only
    rw [CTree.val_congr_legs _ _ _ hl]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    have hi' := List.mem_range.mp hi
    simp only [ctAt]
    rw [map_eq_of_agree fun n hn => hl n (by
      rw [← SM.legsOf_whiteDart EK vcp v hi'] at hn
      exact SM.legsOf_sub EK vcp _ hn)]

/-- The class vector of grade one at the incidence of a white corner, at the colour of the root corner of its vertex. -/
def clsAt (κ ℓ₁ : ℕ → ℕ) (y : SM.D) : ℂ :=
  EK.cls (SM.shore y.1) 1 ((SM.enm EK y).map ℓ₁) (κ (SM.cnm (SM.root y.1)))

/-- **The chain of a vertex at fixed incidences** (Section 14): the constant, the field and the gauge of its coupon at
the colour of its root corner, every crossed black corner reading that colour, and the class vectors of grade one at
its white corners. -/
theorem chain_vertex (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (κ : ℕ → ℕ) (hκ : ∀ v i, κ (SM.leafName v i) < Kt.q) (hp : ∀ v, κ (SM.cnm (SM.root v)) < Kt.q)
    {ℓ₁ : ℕ → ℕ} (hr : ∀ n ∈ SM.allE EK, ℓ₁ n < Kt.dim (SM.ltr EK vcp n).1) (v : V) :
    chainVal EK (SM.shore v) (κ (SM.cnm (SM.root v))) (vcp v) (SM.wsOf EK ℓ₁ v) (SM.csOf v κ) (SM.gr EK vcp v)
        (SM.half v) =
      (vcp v).const * (vcp v).field (κ (SM.cnm (SM.root v))) *
          EK.gauge (SM.shore v) (κ (SM.cnm (SM.root v))) ^ (vcp v).grade *
        ((List.range (SM.half v - 1)).map fun i =>
          if κ (SM.leafName v (i + 1)) = κ (SM.cnm (SM.root v)) then (1 : ℂ) else 0).prod *
        ((List.range (SM.half v)).map fun i => SM.clsAt EK κ ℓ₁ (SM.whiteDart v (i + 1))).prod := by
  rw [chain_law EK (SM.shore v) _ laws mate (hp v) (vcp v) (hV v) _ _ _ (SM.half_pos v) (hg v)
    (SM.gr_top EK vcp v) (SM.valid_ws EK vcp hG hr v) (hκ v)]
  simp only [clsAt, wsOf, whiteDart_fst]
  ring

/-- **The sum over the incidences of a pair** (Lemma 14.21: each `R → L` edge receives `H_{xy}^2` from `E`): the edge
coupon against the class vectors of grade one of the colour `y` at the corner of `R` and the colour `x` at the
corner of
`L`. -/
def _root_.SymPlGH.Decision.Even.Open.EntKit.edgeSum (x y : ℕ) : ℂ :=
  sumOver Kt.dim (EK.str true 1 ++ EK.str false 1) fun w =>
    EK.edge w * EK.cls true 1 (w.take (EK.str true 1).length) y * EK.cls false 1 (w.drop (EK.str true 1).length) x

/-- Under the kit laws, the gauges times the edge sum at colours `x, y` give the listed edge value. -/
theorem _root_.SymPlGH.Decision.Even.Open.EntKit.edgeSum_law {letters : List ℕ} (laws : EK.Laws letters) {x y : ℕ}
    (hx : x < Kt.q) (hy : y < Kt.q) :
    EK.gauge false x * EK.gauge true y * EK.edgeSum x y = EK.econst * natEntry Kt.H x y ^ 2 := by
  rw [← laws.edge x y hx hy, EntKit.edgeSum]
  congr 1
  exact sumOver_congr Kt.dim _ fun w _ => by ring

/-- **The sum over the incidences of one pair.** -/
theorem pair_block (hG : SM.Good) {pr : SM.D × SM.D} (hpr : pr ∈ SM.allPairs) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.enm EK pr.1 ++ SM.enm EK pr.2)
        (fun ℓ => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.clsAt EK κ ℓ pr.1 *
          SM.clsAt EK κ ℓ pr.2) ℓ₀ =
      EK.edgeSum (κ (SM.cnm (SM.root pr.2.1))) (κ (SM.cnm (SM.root pr.1.1))) := by
  obtain ⟨h1, h2, hR, hL, -⟩ := SM.allPairs_shape hG pr hpr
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
  have e : ∀ ℓ, EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.clsAt EK κ ℓ pr.1 *
      SM.clsAt EK κ ℓ pr.2 =
      (fun w => EK.edge w * EK.cls true 1 (w.take (EK.str true 1).length) (κ (SM.cnm (SM.root pr.1.1))) *
        EK.cls false 1 (w.drop (EK.str true 1).length) (κ (SM.cnm (SM.root pr.2.1))))
          ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) := by
    intro ℓ
    simp only [clsAt, List.map_append, hR, hL]
    rw [← hlen, List.take_left' (by simp), List.drop_left' (by simp)]
  rw [sumVars_congr _ _ _ _ ℓ₀ e]
  exact sumVars_block Kt.dim (SM.ltr EK vcp) _ hnd _ (fst_map_eq hW) (fun w =>
    EK.edge w * EK.cls true 1 (w.take (EK.str true 1).length) (κ (SM.cnm (SM.root pr.1.1))) *
      EK.cls false 1 (w.drop (EK.str true 1).length) (κ (SM.cnm (SM.root pr.2.1)))) ℓ₀

/-- **The sum over all the named incidences** (Section 14): the edge coupons against the class vectors of grade one
at all the white corners are the product over the pairs of their incidence sums. -/
theorem incidences_sum (hG : SM.Good) (κ ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK)
        (fun ℓ₁ => SM.edgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.clsAt EK κ ℓ₁)).prod) ℓ₀ =
      (SM.allPairs.map fun pr => EK.edgeSum (κ (SM.cnm (SM.root pr.2.1))) (κ (SM.cnm (SM.root pr.1.1)))).prod := by
  have e : ∀ ℓ₁, SM.edgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.clsAt EK κ ℓ₁)).prod =
      (SM.allPairs.map fun pr => EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ₁) * SM.clsAt EK κ ℓ₁ pr.1 *
        SM.clsAt EK κ ℓ₁ pr.2).prod := by
    intro ℓ₁
    rw [← ((SM.allPairs_corners hG).map _).prod_eq, SM.prod_pairs, edgesAt, ← List.prod_map_mul]
    congr 1
    exact List.map_congr_left fun pr _ => by ring
  simp only [e]
  have hps := sumVars_prod_blocks (fun n => Kt.dim (SM.ltr EK vcp n).1)
    (SM.allPairs.map fun pr => (SM.enm EK pr.1 ++ SM.enm EK pr.2, fun ℓ =>
      EK.edge ((SM.enm EK pr.1 ++ SM.enm EK pr.2).map ℓ) * SM.clsAt EK κ ℓ pr.1 * SM.clsAt EK κ ℓ pr.2))
  simp only [List.flatMap_map, List.map_map, Function.comp_def] at hps
  rw [allE, hps (by simpa only [allE] using SM.allE_nodup EK hG) ?_ ℓ₀]
  · congr 1
    exact List.map_congr_left fun pr hpr => SM.pair_block EK vcp hG hpr κ ℓ₀
  · intro p hp
    obtain ⟨pr, -, rfl⟩ := List.mem_map.mp hp
    intro ℓ ℓ' e
    have hE : ∀ n ∈ SM.enm EK pr.1 ++ SM.enm EK pr.2, ℓ n = ℓ' n := fun n hn => e n (Or.inl hn)
    simp only [clsAt]
    rw [map_eq_of_agree hE, map_eq_of_agree fun n hn => hE n (List.mem_append_left _ hn),
      map_eq_of_agree fun n hn => hE n (List.mem_append_right _ hn)]

/-- **The factor of a vertex** after the sums over its legs and its incidences: the constant, the field and the gauge
of its coupon at the colour of its root corner, the crossed black corners reading that colour, and the leaves of its
marks. -/
def vertexFactor (κ : ℕ → ℕ) (v : V) : ℂ :=
  (vcp v).const * (vcp v).field (κ (SM.cnm (SM.root v))) *
      EK.gauge (SM.shore v) (κ (SM.cnm (SM.root v))) ^ (vcp v).grade *
    ((List.range (SM.half v - 1)).map fun i =>
      if κ (SM.leafName v (i + 1)) = κ (SM.cnm (SM.root v)) then (1 : ℂ) else 0).prod *
    ((SM.markOf v).map fun k => if κ (SM.cnm (SM.root v)) = κ k then (1 : ℂ) else 0).prod

/-- **The sum over the legs of the seed state** at the colours `κ` of its black corners (Lemma 14.21, the entrance at a
fixed colouring): the host traces, the factors of the vertices and the incidence sums of the pairs. -/
theorem legSum (hG : SM.Good) {letters : List ℕ} (laws : EK.Laws letters)
    (mate : ∀ s, ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hV : ∀ v, (vcp v).Law EK (SM.shore v)) (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (κ : ℕ → ℕ) (hκ : ∀ v i, κ (SM.leafName v i) < Kt.q) (hp : ∀ v, κ (SM.cnm (SM.root v)) < Kt.q)
    (ℓ₀ : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => (SM.state EK vcp).frame.integrand Kt κ ℓ) ℓ₀ =
      SM.hostsAt Kt κ * (((Finset.univ.toList : List V).map (SM.vertexFactor EK vcp κ)).prod *
        (SM.allPairs.map fun pr =>
          EK.edgeSum (κ (SM.cnm (SM.root pr.2.1))) (κ (SM.cnm (SM.root pr.1.1)))).prod) := by
  rw [SM.legSum_swap EK vcp hG κ ℓ₀]
  congr 1
  have e : ∀ ℓ₁, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.allE EK) ℓ₀ ℓ₁ →
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.treeLegs EK vcp)
        (fun ℓ => SM.treesAt EK vcp κ ℓ * SM.pairsAt EK vcp ℓ) ℓ₁ =
      ((Finset.univ.toList : List V).map (SM.vertexFactor EK vcp κ)).prod *
        (SM.edgesAt EK ℓ₁ * (SM.whiteCorners.map (SM.clsAt EK κ ℓ₁)).prod) := by
    intro ℓ₁ hv
    rw [SM.legSum_vertex EK vcp hG κ hκ hg ℓ₁ hv.1]
    simp only [SM.chain_vertex EK vcp hG laws mate hV hg κ hκ hp hv.1, SM.prod_whiteCorners]
    rw [mul_left_comm ((Finset.univ.toList : List V).map (SM.vertexFactor EK vcp κ)).prod,
      ← List.prod_map_mul]
    congr 2
    exact List.map_congr_left fun v _ => by unfold vertexFactor; ring
  rw [sumVars_congr_on _ _ _ _ ℓ₀ e, sumVars_mul_left, SM.incidences_sum EK vcp hG κ ℓ₀]

end SeedMap

end SymPlGH.Decision.Even.Open
