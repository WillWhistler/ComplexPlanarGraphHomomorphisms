module

public import SymPlGH.Decision.Even.Open.SeedChain

/-!
# The vertex sum of the seed state

See Section 42. The root tree of a vertex of the seed state at the
colour `p` is the product of the strips of the dual strings, the decoder and the marks (`SeedMap.val_tree`). Summed over
its legs against the contents of the white corners, the strips and the junctions below the corner `j` are the tail of
the chain below `j` (`SeedMap.sum_lower`), and the whole sum is the chain of the vertex (`SeedMap.sum_vertex`).

The legs are summed from the top corner down: the decoder legs, then the two sides of the strip on `b_{m-1}` (second
side first), then those of the strip on `b_{m-2}`, and so on (`SeedMap.revL`).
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

/-! ### The root tree -/

/-- The value of a strip on a leaf is the word block at the colour of the leaf. -/
theorem val_strip_leaf (K : StrandKit) (W : Word) (a b : List ℕ) (k p : ℕ) (κ ℓ : ℕ → ℕ) (hk : κ k < K.q) :
    (CTree.strip W a b (.leaf k)).val K p κ ℓ = wordBlock K.q K.pass W p (κ k) (a.map ℓ).reverse (b.map ℓ) := by
  simp only [CTree.val]
  rw [Finset.sum_eq_single ⟨κ k, hk⟩]
  · simp
  · intro i _ hi
    have : ¬ i.val = κ k := fun e => hi (Fin.ext e)
    simp [this]
  · simp

/-- **The legs of the root tree**: the two sides of the strips, then the decoder legs. -/
theorem tree_legs (v : V) : (SM.tree EK vcp v).legs =
    (List.range (SM.half v - 1)).flatMap (fun i => SM.stripA EK vcp v (i + 1) ++ SM.stripB EK vcp v (i + 1)) ++
      SM.decLegs Kt vcp v := by
  simp only [tree, CTree.legs, CForest.legs_ofList, List.flatMap_append, List.flatMap_map, List.nil_append,
    List.flatMap_singleton]
  have e : ((SM.markOf v).flatMap fun _ => ([] : List ℕ)) = [] := by simp
  rw [e, List.append_nil]

/-- **The root tree at a colour**: the strips of the dual strings, the decoder and the leaves of the marks. -/
theorem val_tree (v : V) (p : ℕ) (κ ℓ : ℕ → ℕ)
    (hκ : ∀ i, κ (SM.leafName v i) < Kt.q) :
    (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) p κ ℓ =
      ((List.range (SM.half v - 1)).map fun i => EK.dualStrip (SM.shore v) (SM.gr EK vcp v (i + 1)) p
        (κ (SM.leafName v (i + 1))) ((SM.stripA EK vcp v (i + 1)).map ℓ) ((SM.stripB EK vcp v (i + 1)).map ℓ)).prod *
      Kt.decEntry (SM.shore v) (vcp v).dec p ((SM.decLegs Kt vcp v).map ℓ) *
      ((SM.markOf v).map fun k => if p = κ k then (1 : ℂ) else 0).prod := by
  simp only [tree, CTree.val, CForest.val_ofList, List.map_append, List.prod_append, List.map_map, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 2
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply]
  rw [val_strip_leaf _ _ _ _ _ _ _ _ (hκ _)]
  rfl

/-! ### Names of a vertex -/

section Names

variable (v : V)

/-- Every first strip name is a name of the strip dart at a position in the strip word. -/
theorem mem_stripA {i n : ℕ} (h : n ∈ SM.stripA EK vcp v i) :
    ∃ j, j < (SM.stripWord EK vcp v i).length ∧ n = SM.nm (SM.stripDart v i) j := by
  unfold stripA at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- Every second strip name is a name of the strip dart at a position after the strip word. -/
theorem mem_stripB {i n : ℕ} (h : n ∈ SM.stripB EK vcp v i) :
    ∃ j, j < (SM.stripWord EK vcp v i).length ∧
      n = SM.nm (SM.stripDart v i) ((SM.stripWord EK vcp v i).length + j) := by
  unfold stripB at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- Every decoder leg is a name of the root. -/
theorem mem_decLegs {n : ℕ} (h : n ∈ SM.decLegs Kt vcp v) : ∃ j, n = SM.nm (SM.root v) j := by
  unfold decLegs at h
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
  exact ⟨j, rfl⟩

/-- The dart of a name. -/
def dartNum (n : ℕ) : ℕ := (Nat.unpair n).1

/-- The name `nm d j` carries the code of `d`. -/
theorem dartNum_nm (d : SM.D) (j : ℕ) : dartNum (SM.nm d j) = SM.code d := by
  simp [dartNum, nm]

/-- The names of the strips on `b_i` lie at the dart `(v, 2i)`. -/
theorem dartNum_strip {i n : ℕ} (h : n ∈ SM.stripA EK vcp v i ∨ n ∈ SM.stripB EK vcp v i) :
    dartNum n = SM.code (SM.stripDart v i) := by
  rcases h with h | h
  · obtain ⟨j, -, rfl⟩ := SM.mem_stripA EK vcp v h
    rw [dartNum_nm]
  · obtain ⟨j, -, rfl⟩ := SM.mem_stripB EK vcp v h
    rw [dartNum_nm]

/-- Every decoder leg at `v` carries the code of the root of `v`. -/
theorem dartNum_dec {n : ℕ} (h : n ∈ SM.decLegs Kt vcp v) : dartNum n = SM.code (SM.root v) := by
  obtain ⟨j, rfl⟩ := SM.mem_decLegs vcp v h
  rw [dartNum_nm]

/-- Different strip darts have different codes. -/
theorem code_strip_ne {i i' : ℕ} (him : i < SM.half v) (him' : i' < SM.half v) (h : i ≠ i') :
    SM.code (SM.stripDart v i) ≠ SM.code (SM.stripDart v i') :=
  fun e => h (SM.stripDart_injective v him him' (SM.code_injective e))

/-- No strip dart has the code of the root. -/
theorem code_strip_ne_root {i : ℕ} (hi : 1 ≤ i) (him : i < SM.half v) :
    SM.code (SM.stripDart v i) ≠ SM.code (SM.root v) := by
  intro e
  have := congrArg (fun d : SM.D => d.2.val) (SM.code_injective e)
  simp only [root] at this
  rw [SM.stripDart_val v him] at this
  omega

/-- The first strip names are distinct. -/
theorem stripA_nodup (i : ℕ) : (SM.stripA EK vcp v i).Nodup := by
  unfold stripA
  refine (List.nodup_range).map_on fun a _ b _ e => (SM.nm_injective e).2

/-- The second strip names are distinct. -/
theorem stripB_nodup (i : ℕ) : (SM.stripB EK vcp v i).Nodup := by
  unfold stripB
  refine (List.nodup_range).map_on fun a _ b _ e => by have := (SM.nm_injective e).2; omega

/-- The decoder legs at a vertex are distinct. -/
theorem decLegs_nodup : (SM.decLegs Kt vcp v).Nodup := by
  unfold decLegs
  refine (List.nodup_range).map_on fun a _ b _ e => (SM.nm_injective e).2

/-- No first strip name is a second strip name. -/
theorem stripA_stripB_disjoint (i : ℕ) {n : ℕ} (hA : n ∈ SM.stripA EK vcp v i) : n ∉ SM.stripB EK vcp v i := by
  intro hB
  obtain ⟨j, hj, rfl⟩ := SM.mem_stripA EK vcp v hA
  obtain ⟨j', hj', e⟩ := SM.mem_stripB EK vcp v hB
  have := (SM.nm_injective e).2
  omega

end Names

/-! ### The sum from the top corner down -/

section Lower

variable (v : V) (p : ℕ) (κ : ℕ → ℕ) (ws : ℕ → List ℕ)

/-- **The names of the strips on `b_j, …, b_1`**, each strip with its second side first. -/
def revL : ℕ → List ℕ
  | 0 => []
  | j + 1 => SM.stripB EK vcp v (j + 1) ++ SM.stripA EK vcp v (j + 1) ++ revL j

/-- The strip on `b_i` at the colour `p` of the vertex. -/
def dsAt (i : ℕ) (ℓ : ℕ → ℕ) : ℂ :=
  EK.dualStrip (SM.shore v) (SM.gr EK vcp v i) p (κ (SM.leafName v i)) ((SM.stripA EK vcp v i).map ℓ)
    ((SM.stripB EK vcp v i).map ℓ)

/-- The contents of the white corner `c_i`. -/
def ctAt (i : ℕ) (ℓ : ℕ → ℕ) : ℂ := SM.content EK vcp v i ((SM.cornerLegs EK vcp v i).map ℓ) (ws i)

/-- **The strips and contents below the corner `j + 1`**: the strips on `b_1, …, b_j` and the contents of
`c_1, …, c_j`. -/
def lowerAt : ℕ → (ℕ → ℕ) → ℂ
  | 0, _ => 1
  | j + 1, ℓ => SM.dsAt EK vcp v p κ (j + 1) ℓ * SM.ctAt EK vcp v ws (j + 1) ℓ * lowerAt j ℓ

/-- Every reversed leg name belongs to a strip dart up to the given index. -/
theorem mem_revL {j n : ℕ} (h : n ∈ SM.revL EK vcp v j) :
    ∃ i, 1 ≤ i ∧ i ≤ j ∧ dartNum n = SM.code (SM.stripDart v i) := by
  induction j with
  | zero => simp [revL] at h
  | succ j ih =>
      simp only [revL, List.mem_append] at h
      rcases h with (h | h) | h
      · exact ⟨j + 1, by omega, le_rfl, SM.dartNum_strip EK vcp v (Or.inr h)⟩
      · exact ⟨j + 1, by omega, le_rfl, SM.dartNum_strip EK vcp v (Or.inl h)⟩
      · obtain ⟨i, h1, h2, h3⟩ := ih h
        exact ⟨i, h1, by omega, h3⟩

/-- The reversed strip legs up to `j` are distinct. -/
theorem revL_nodup {j : ℕ} (hj : j < SM.half v) : (SM.revL EK vcp v j).Nodup := by
  induction j with
  | zero => simp [revL]
  | succ j ih =>
      simp only [revL]
      refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨SM.stripB_nodup EK vcp v _, SM.stripA_nodup EK vcp v _,
        fun a ha b hb e => SM.stripA_stripB_disjoint EK vcp v _ (e ▸ hb) ha⟩, ih (by omega), ?_⟩
      intro a ha b hb e
      subst e
      obtain ⟨i, h1, h2, h3⟩ := SM.mem_revL EK vcp v hb
      have h4 := SM.dartNum_strip EK vcp v (i := j + 1)
        (by simp only [List.mem_append] at ha; exact ha.symm)
      rw [h3] at h4
      exact SM.code_strip_ne v (by omega) hj (by omega) h4

/-! #### The contents of the corners -/

/-- With half degree above one, the legs of the bottom corner are the first strip names. -/
theorem cornerLegs_bot (hm : 1 < SM.half v) : SM.cornerLegs EK vcp v 1 = SM.stripA EK vcp v 1 := by
  simp [cornerLegs, show (1 : ℕ) ≠ SM.half v by omega]

/-- The legs of a middle corner are the second strip names below and the first strip names above. -/
theorem cornerLegs_mid {i : ℕ} (hi : 2 ≤ i) (him : i < SM.half v) :
    SM.cornerLegs EK vcp v i = SM.stripB EK vcp v (i - 1) ++ SM.stripA EK vcp v i := by
  simp [cornerLegs, show i ≠ 1 by omega, show i ≠ SM.half v by omega]

/-- With half degree above one, the legs of the top corner are the last second strip names and the
    decoder legs. -/
theorem cornerLegs_top (hm : 1 < SM.half v) :
    SM.cornerLegs EK vcp v (SM.half v) = SM.stripB EK vcp v (SM.half v - 1) ++ SM.decLegs Kt vcp v := by
  simp [cornerLegs, show SM.half v ≠ 1 by omega]

/-- With half degree one, the legs of the only corner are the decoder legs. -/
theorem cornerLegs_one (hm : SM.half v = 1) : SM.cornerLegs EK vcp v 1 = SM.decLegs Kt vcp v := by
  simp [cornerLegs, hm]

/-- The bottom content is the indicator that the leg word matches the first strip names. -/
theorem ctAt_bot (hm : 1 < SM.half v) (ℓ : ℕ → ℕ) :
    SM.ctAt EK vcp v ws 1 ℓ = if ws 1 = (SM.stripA EK vcp v 1).map ℓ then 1 else 0 := by
  simp [ctAt, content, SM.cornerLegs_bot EK vcp v hm, show (1 : ℕ) ≠ SM.half v by omega]

/-- In the middle the content is the junction state of the grade on the strip names and leg word. -/
theorem ctAt_mid {i : ℕ} (hi : 2 ≤ i) (him : i < SM.half v) (ℓ : ℕ → ℕ) :
    SM.ctAt EK vcp v ws i ℓ = EK.jn (SM.shore v) (SM.gr EK vcp v i)
      ((SM.stripA EK vcp v i).map ℓ ++ ((ws i).reverse ++ (SM.stripB EK vcp v (i - 1)).map ℓ)) := by
  simp only [ctAt, content, SM.cornerLegs_mid EK vcp v hi him, show i ≠ SM.half v by omega,
    show i ≠ 1 by omega, ↓reduceIte, List.map_append]
  rw [List.drop_left' (by simp), List.take_left' (by simp)]

/-- At the top the content is the decoder state contracted with the junction state. -/
theorem ctAt_top (hm : 1 < SM.half v) (ℓ : ℕ → ℕ) :
    SM.ctAt EK vcp v ws (SM.half v) ℓ = sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map ℓ) * EK.jn (SM.shore v) (vcp v).grade
        (t ++ ((ws (SM.half v)).reverse ++ (SM.stripB EK vcp v (SM.half v - 1)).map ℓ)) := by
  simp only [ctAt, content, SM.cornerLegs_top EK vcp v hm, show SM.half v ≠ 1 by omega, ↓reduceIte,
    List.map_append]
  rw [List.drop_left' (by simp), List.take_left' (by simp)]

/-- At half-degree one the content is the decoder state on the leg word and decoder legs. -/
theorem ctAt_one (hm : SM.half v = 1) (ℓ : ℕ → ℕ) :
    SM.ctAt EK vcp v ws 1 ℓ = (vcp v).B ((ws 1).reverse ++ (SM.decLegs Kt vcp v).map ℓ) := by
  simp [ctAt, content, SM.cornerLegs_one EK vcp v hm, hm]

/-! #### Reading only some names -/

/-- The dimensions of the letters of a list of names read as a word. -/
theorem fst_map_eq {ns : List ℕ} {ltr : ℕ → Letter} {W : Word} (h : ns.map ltr = W) :
    ns.map (fun m => (ltr m).1) = W.map Prod.fst := by
  rw [← h, List.map_map]
  rfl

/-- A function of the values of a list of names does not read the other names. -/
theorem map_eq_of_agree {X : List ℕ} {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ X, ℓ n = ℓ' n) : X.map ℓ = X.map ℓ' :=
  List.map_congr_left h

/-- A first strip name of a higher strip is not a reversed leg name below it. -/
theorem stripA_not_revL {i j : ℕ} (hij : j < i) (him : i < SM.half v) {n : ℕ} (h : n ∈ SM.stripA EK vcp v i) :
    n ∉ SM.revL EK vcp v j := by
  intro h'
  obtain ⟨i', h1, h2, h3⟩ := SM.mem_revL EK vcp v h'
  rw [SM.dartNum_strip EK vcp v (Or.inl h)] at h3
  exact SM.code_strip_ne v him (by omega) (by omega) h3

/-- A second strip name of a higher strip is not a reversed leg name below it. -/
theorem stripB_not_revL {i j : ℕ} (hij : j < i) (him : i < SM.half v) {n : ℕ} (h : n ∈ SM.stripB EK vcp v i) :
    n ∉ SM.revL EK vcp v j := by
  intro h'
  obtain ⟨i', h1, h2, h3⟩ := SM.mem_revL EK vcp v h'
  rw [SM.dartNum_strip EK vcp v (Or.inr h)] at h3
  exact SM.code_strip_ne v him (by omega) (by omega) h3

/-- No decoder leg is a reversed strip leg. -/
theorem decLegs_not_revL {j : ℕ} (hj : j < SM.half v) {n : ℕ} (h : n ∈ SM.decLegs Kt vcp v) :
    n ∉ SM.revL EK vcp v j := by
  intro h'
  obtain ⟨i', h1, h2, h3⟩ := SM.mem_revL EK vcp v h'
  rw [SM.dartNum_dec vcp v h] at h3
  exact SM.code_strip_ne_root v h1 (by omega) h3.symm

/-! #### The sum below a corner -/

/-- The colours of the corners crossed by the chain. -/
abbrev csOf (i : ℕ) : ℕ := κ (SM.leafName v i)

/-- **One step down the chain**: summed over the names of the strips on `b_j, …, b_1`, a factor reading the second
side of the strip on `b_j` and the strips and contents below `c_{j+1}` give the sum over the second side and the
first side of that strip of the strip and the tail below `c_j`. -/
theorem sum_step {j : ℕ} (hj₁ : 1 ≤ j) (hjm : j < SM.half v)
    (T : List ℕ → ℂ) (base : ℕ → ℕ)
    (ih : ∀ base' : ℕ → ℕ, sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (j - 1))
      (fun ℓ => SM.ctAt EK vcp v ws j ℓ * SM.lowerAt EK vcp v p κ ws (j - 1) ℓ) base' =
        tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) j ((SM.stripA EK vcp v j).map base')) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v j)
      (fun ℓ => T ((SM.stripB EK vcp v j).map ℓ) * SM.lowerAt EK vcp v p κ ws j ℓ) base =
    sumOver Kt.dim (WordNode.dualWord (SM.stripWord EK vcp v j)) fun b => T b *
      sumOver Kt.dim (SM.stripWord EK vcp v j) fun a =>
        EK.dualStrip (SM.shore v) (SM.gr EK vcp v j) p (κ (SM.leafName v j)) a b *
          tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) j a := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ih
  simp only [revL, lowerAt, List.append_assoc]
  rw [sumVars_append, ← sumVars_block Kt.dim (SM.ltr EK vcp) (SM.stripB EK vcp v (j' + 1))
    (SM.stripB_nodup EK vcp v _) (WordNode.dualWord (SM.stripWord EK vcp v (j' + 1)))
    (fst_map_eq (SM.ltr_stripB EK vcp v (by omega) hjm)) _ base]
  refine sumVars_congr_on _ _ _ _ base fun ℓ₁ hv₁ => ?_
  rw [sumVars_append]
  -- the sum over the first side of the strip
  have e₂ : ∀ ℓ₂ : ℕ → ℕ, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.stripA EK vcp v (j' + 1)) ℓ₁ ℓ₂ →
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v j') (fun ℓ =>
        T ((SM.stripB EK vcp v (j' + 1)).map ℓ) * (SM.dsAt EK vcp v p κ (j' + 1) ℓ *
          SM.ctAt EK vcp v ws (j' + 1) ℓ * SM.lowerAt EK vcp v p κ ws j' ℓ)) ℓ₂ =
        T ((SM.stripB EK vcp v (j' + 1)).map ℓ₁) *
          (EK.dualStrip (SM.shore v) (SM.gr EK vcp v (j' + 1)) p (κ (SM.leafName v (j' + 1)))
            ((SM.stripA EK vcp v (j' + 1)).map ℓ₂) ((SM.stripB EK vcp v (j' + 1)).map ℓ₁) *
          tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (j' + 1)
            ((SM.stripA EK vcp v (j' + 1)).map ℓ₂)) := by
    intro ℓ₂ hv₂
    have hB : (SM.stripB EK vcp v (j' + 1)).map ℓ₂ = (SM.stripB EK vcp v (j' + 1)).map ℓ₁ :=
      map_eq_of_agree fun n hn => hv₂.2 n fun h' => SM.stripA_stripB_disjoint EK vcp v _ h' hn
    have e : ∀ ℓ, T ((SM.stripB EK vcp v (j' + 1)).map ℓ) * (SM.dsAt EK vcp v p κ (j' + 1) ℓ *
        SM.ctAt EK vcp v ws (j' + 1) ℓ * SM.lowerAt EK vcp v p κ ws j' ℓ) =
        (T ((SM.stripB EK vcp v (j' + 1)).map ℓ) * SM.dsAt EK vcp v p κ (j' + 1) ℓ) *
          (SM.ctAt EK vcp v ws (j' + 1) ℓ * SM.lowerAt EK vcp v p κ ws j' ℓ) := fun ℓ => by ring
    simp only [e]
    rw [sumVars_factor _ _ _ _ ℓ₂ fun ℓ' h' => by
      have hA : (SM.stripA EK vcp v (j' + 1)).map ℓ' = (SM.stripA EK vcp v (j' + 1)).map ℓ₂ :=
        map_eq_of_agree fun n hn => h' n (SM.stripA_not_revL EK vcp v (by omega) hjm hn)
      have hB' : (SM.stripB EK vcp v (j' + 1)).map ℓ' = (SM.stripB EK vcp v (j' + 1)).map ℓ₂ :=
        map_eq_of_agree fun n hn => h' n (SM.stripB_not_revL EK vcp v (by omega) hjm hn)
      simp only [dsAt, hA, hB']]
    rw [ih ℓ₂]
    simp only [dsAt, hB]
    ring
  rw [sumVars_congr_on _ _ _ _ ℓ₁ e₂]
  have e₃ := sumVars_block Kt.dim (SM.ltr EK vcp) (SM.stripA EK vcp v (j' + 1))
    (SM.stripA_nodup EK vcp v _) (SM.stripWord EK vcp v (j' + 1))
    (fst_map_eq (SM.ltr_stripA EK vcp v (by omega) hjm))
    (fun a => T ((SM.stripB EK vcp v (j' + 1)).map ℓ₁) *
      (EK.dualStrip (SM.shore v) (SM.gr EK vcp v (j' + 1)) p (κ (SM.leafName v (j' + 1))) a
        ((SM.stripB EK vcp v (j' + 1)).map ℓ₁) *
        tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (j' + 1) a)) ℓ₁
  rw [e₃, sumOver_mul_left]

/-- The grade at the top corner of `v` is the grade of its vertex coupon. -/
theorem gr_top : SM.gr EK vcp v (SM.half v) = (vcp v).grade := by simp [gr]

/-- **The sum below a corner** (Lemma 14.21, by induction on `m`): summed over the names of the strips on
`b_{j-1}, …, b_1`, the contents of `c_j` and everything below it are the tail of the chain below `c_j`, at the first
side of the strip on `b_j`. -/
theorem sum_lower (hκ : ∀ i, κ (SM.leafName v i) < Kt.q) :
    ∀ j, 1 ≤ j → j < SM.half v → ∀ base : ℕ → ℕ,
      sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (j - 1))
        (fun ℓ => SM.ctAt EK vcp v ws j ℓ * SM.lowerAt EK vcp v p κ ws (j - 1) ℓ) base =
      tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) j ((SM.stripA EK vcp v j).map base)
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, hm, base => by
      simp only [Nat.sub_self, revL, lowerAt, mul_one, sumVars, tailVal]
      rw [SM.ctAt_bot EK vcp v ws hm]
  | j + 2, _, hm, base => by
      have ih := sum_lower hκ (j + 1) (by omega) (by omega)
      simp only [show j + 2 - 1 = j + 1 by omega]
      -- the junction at `c_{j+2}` reads the second side of the strip on `b_{j+1}` and the fixed first side above
      have e : ∀ ℓ, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (j + 1)) base ℓ →
          SM.ctAt EK vcp v ws (j + 2) ℓ * SM.lowerAt EK vcp v p κ ws (j + 1) ℓ =
          (fun b => EK.jn (SM.shore v) (SM.gr EK vcp v (j + 2))
            ((SM.stripA EK vcp v (j + 2)).map base ++ ((ws (j + 2)).reverse ++ b)))
              ((SM.stripB EK vcp v (j + 1)).map ℓ) * SM.lowerAt EK vcp v p κ ws (j + 1) ℓ := by
        intro ℓ hv
        rw [SM.ctAt_mid EK vcp v ws (by omega) hm]
        have hA : (SM.stripA EK vcp v (j + 2)).map ℓ = (SM.stripA EK vcp v (j + 2)).map base :=
          map_eq_of_agree fun n hn => hv.2 n (SM.stripA_not_revL EK vcp v (by omega) hm hn)
        rw [show j + 2 - 1 = j + 1 by omega, hA]
      rw [sumVars_congr_on _ _ _ _ base e]
      rw [SM.sum_step EK vcp v p κ ws (j := j + 1) (by omega) (by omega) (fun b => EK.jn (SM.shore v)
        (SM.gr EK vcp v (j + 2)) ((SM.stripA EK vcp v (j + 2)).map base ++ ((ws (j + 2)).reverse ++ b))) base
        (fun base' => by simpa only [Nat.add_sub_cancel] using ih base')]
      simp only [tailVal]
      refine sumOver_congr Kt.dim _ fun b _ => ?_
      rw [← sumOver_mul_left]
      exact sumOver_congr Kt.dim _ fun a _ => by ring

/-- **The sum below the top corner** (`m > 1`): the vertex coupon at the decoder legs against the tail of the chain
below the top corner. -/
theorem sum_top (hκ : ∀ i, κ (SM.leafName v i) < Kt.q) (hm : 1 < SM.half v) (base : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (SM.half v - 1))
      (fun ℓ => SM.ctAt EK vcp v ws (SM.half v) ℓ * SM.lowerAt EK vcp v p κ ws (SM.half v - 1) ℓ) base =
    sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map base) *
        tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v) t := by
  have e : ∀ ℓ, Visits (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (SM.half v - 1)) base ℓ →
      SM.ctAt EK vcp v ws (SM.half v) ℓ * SM.lowerAt EK vcp v p κ ws (SM.half v - 1) ℓ =
      (fun b => sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
        (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map base) *
          EK.jn (SM.shore v) (vcp v).grade (t ++ ((ws (SM.half v)).reverse ++ b)))
        ((SM.stripB EK vcp v (SM.half v - 1)).map ℓ) * SM.lowerAt EK vcp v p κ ws (SM.half v - 1) ℓ := by
    intro ℓ hv
    rw [SM.ctAt_top EK vcp v ws hm]
    have hZ : (SM.decLegs Kt vcp v).map ℓ = (SM.decLegs Kt vcp v).map base :=
      map_eq_of_agree fun n hn => hv.2 n (SM.decLegs_not_revL EK vcp v (by omega) hn)
    rw [hZ]
  rw [sumVars_congr_on _ _ _ _ base e]
  have ih := SM.sum_lower EK vcp v p κ ws hκ (SM.half v - 1) (by omega) (by omega)
  rw [SM.sum_step EK vcp v p κ ws (j := SM.half v - 1) (by omega) (by omega) (fun b =>
    sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map base) *
        EK.jn (SM.shore v) (vcp v).grade (t ++ ((ws (SM.half v)).reverse ++ b))) base ih]
  -- exchange the sum over the second side with the sum over the string of the coupon
  have e₂ : ∀ b, (sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map base) *
        EK.jn (SM.shore v) (vcp v).grade (t ++ ((ws (SM.half v)).reverse ++ b))) *
      sumOver Kt.dim (SM.stripWord EK vcp v (SM.half v - 1)) (fun a =>
        EK.dualStrip (SM.shore v) (SM.gr EK vcp v (SM.half v - 1)) p (κ (SM.leafName v (SM.half v - 1))) a b *
          tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v - 1) a) =
      sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
        (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map base) *
          sumOver Kt.dim (SM.stripWord EK vcp v (SM.half v - 1)) (fun a =>
            EK.jn (SM.shore v) (vcp v).grade (t ++ ((ws (SM.half v)).reverse ++ b)) *
              EK.dualStrip (SM.shore v) (SM.gr EK vcp v (SM.half v - 1)) p (κ (SM.leafName v (SM.half v - 1))) a b *
              tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v - 1) a) := by
    intro b
    rw [← sumOver_mul_right_word]
    refine sumOver_congr Kt.dim _ fun t _ => ?_
    rw [mul_assoc, ← sumOver_mul_left]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    exact sumOver_congr Kt.dim _ fun a _ => by ring
  simp only [e₂]
  rw [sumOver_comm]
  refine sumOver_congr Kt.dim _ fun t _ => ?_
  rw [sumOver_mul_left]
  congr 1
  obtain ⟨m', hm'⟩ : ∃ m', SM.half v = m' + 2 := ⟨SM.half v - 2, by omega⟩
  have h1 : SM.half v - 1 = m' + 1 := by omega
  rw [show tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v) t =
      tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (m' + 2) t by rw [hm']]
  simp only [tailVal]
  rw [h1, ← hm', SM.gr_top EK vcp v]
  rfl

/-- The lower part up to `j` is the product of the decoder factors and the contents. -/
theorem lowerAt_eq (ℓ : ℕ → ℕ) : ∀ j, SM.lowerAt EK vcp v p κ ws j ℓ =
    ((List.range j).map fun i => SM.dsAt EK vcp v p κ (i + 1) ℓ).prod *
      ((List.range j).map fun i => SM.ctAt EK vcp v ws (i + 1) ℓ).prod
  | 0 => by simp [lowerAt]
  | j + 1 => by
      rw [lowerAt, lowerAt_eq ℓ j]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      ring

/-- The strip names up to `k` are a permutation of the reversed strip legs up to `k`. -/
theorem legs_perm : ∀ k, k < SM.half v →
    ((List.range k).flatMap fun i => SM.stripA EK vcp v (i + 1) ++ SM.stripB EK vcp v (i + 1)).Perm
      (SM.revL EK vcp v k)
  | 0, _ => by simp [revL]
  | k + 1, hk => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, revL]
      have ih := legs_perm k (by omega)
      refine ((ih.append_right _).trans List.perm_append_comm).trans ?_
      exact List.Perm.append_right _ List.perm_append_comm

/-- **The sum over the legs of a vertex** (Section 14): the root tree at the colour `p` against the contents of the
white corners at their incidences `ws` is the chain of the vertex, times the leaves of the marks. -/
theorem sum_vertex (hκ : ∀ i, κ (SM.leafName v i) < Kt.q) (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))
    (hws : Valid Kt.dim (EK.str (SM.shore v) 1) (ws 1)) (base : ℕ → ℕ) :
    sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.tree EK vcp v).legs
      (fun ℓ => (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) p κ ℓ *
        ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v ws (i + 1) ℓ).prod) base =
      chainVal EK (SM.shore v) p (vcp v) ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v) *
        ((SM.markOf v).map fun k => if p = κ k then (1 : ℂ) else 0).prod := by
  set marks := ((SM.markOf v).map fun k => if p = κ k then (1 : ℂ) else 0).prod
  have hm := SM.half_pos v
  -- the integrand: the decoder, the marks, the top contents and everything below
  have e₁ : ∀ ℓ, (SM.tree EK vcp v).val (Kt.strand (SM.shore v)) p κ ℓ *
      ((List.range (SM.half v)).map fun i => SM.ctAt EK vcp v ws (i + 1) ℓ).prod =
      (Kt.decEntry (SM.shore v) (vcp v).dec p ((SM.decLegs Kt vcp v).map ℓ) * marks) *
        (SM.ctAt EK vcp v ws (SM.half v) ℓ * SM.lowerAt EK vcp v p κ ws (SM.half v - 1) ℓ) := by
    intro ℓ
    rw [SM.val_tree EK vcp v p κ ℓ hκ, SM.lowerAt_eq EK vcp v p κ ws ℓ]
    obtain ⟨m', hm'⟩ : ∃ m', SM.half v = m' + 1 := ⟨SM.half v - 1, by omega⟩
    rw [hm', Nat.add_sub_cancel, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    unfold dsAt
    ring
  simp only [e₁]
  rw [SM.tree_legs EK vcp v]
  have hperm : ((List.range (SM.half v - 1)).flatMap fun i => SM.stripA EK vcp v (i + 1) ++
      SM.stripB EK vcp v (i + 1)) ++ SM.decLegs Kt vcp v |>.Perm
        (SM.decLegs Kt vcp v ++ SM.revL EK vcp v (SM.half v - 1)) :=
    ((SM.legs_perm EK vcp v _ (by omega)).append_right _).trans List.perm_append_comm
  have hnd : (SM.decLegs Kt vcp v ++ SM.revL EK vcp v (SM.half v - 1)).Nodup := by
    refine List.nodup_append.mpr ⟨SM.decLegs_nodup vcp v, SM.revL_nodup EK vcp v (by omega), ?_⟩
    intro a ha b hb e
    subst e
    exact SM.decLegs_not_revL EK vcp v (by omega) ha hb
  rw [sumVars_perm _ hperm (hperm.nodup_iff.mpr hnd), sumVars_append]
  -- the decoder and the marks leave the sum below the top corner
  have e₂ : ∀ ℓ₁ : ℕ → ℕ, sumVars (fun n => Kt.dim (SM.ltr EK vcp n).1) (SM.revL EK vcp v (SM.half v - 1))
      (fun ℓ => (Kt.decEntry (SM.shore v) (vcp v).dec p ((SM.decLegs Kt vcp v).map ℓ) * marks) *
        (SM.ctAt EK vcp v ws (SM.half v) ℓ * SM.lowerAt EK vcp v p κ ws (SM.half v - 1) ℓ)) ℓ₁ =
      (Kt.decEntry (SM.shore v) (vcp v).dec p ((SM.decLegs Kt vcp v).map ℓ₁) * marks) *
        sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
          (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map ℓ₁) *
            tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v) t := by
    intro ℓ₁
    rw [sumVars_factor _ _ _ _ ℓ₁ fun ℓ' h' => by
      rw [map_eq_of_agree fun n hn => h' n (SM.decLegs_not_revL EK vcp v (by omega) hn)]]
    congr 1
    rcases Nat.lt_or_ge 1 (SM.half v) with h1 | h1
    · exact SM.sum_top EK vcp v p κ ws hκ h1 ℓ₁
    · have h1' : SM.half v = 1 := by omega
      have hg1 : (vcp v).grade = 1 := by
        have := hg.bottom
        rw [← SM.gr_top EK vcp v, h1']
        exact this
      simp only [h1', Nat.sub_self, revL, lowerAt, mul_one, sumVars]
      rw [SM.ctAt_one EK vcp v ws h1', hg1]
      simp only [tailVal]
      have := MagicBlocks.sumOver_delta Kt.dim (EK.str (SM.shore v) 1) (ws 1) hws
        fun t => (vcp v).B (t.reverse ++ (SM.decLegs Kt vcp v).map ℓ₁)
      rw [← this]
      exact sumOver_congr Kt.dim _ fun t _ => by ring
  simp only [e₂]
  have e₃ := sumVars_block Kt.dim (SM.ltr EK vcp) (SM.decLegs Kt vcp v) (SM.decLegs_nodup vcp v)
    (Kt.decWord (SM.shore v) (vcp v).dec) (fst_map_eq (SM.ltr_decLegs EK vcp v))
    (fun z => (Kt.decEntry (SM.shore v) (vcp v).dec p z * marks) *
      sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
        (vcp v).B (t.reverse ++ z) * tailVal EK (SM.shore v) p ws (SM.csOf v κ) (SM.gr EK vcp v) (SM.half v) t) base
  rw [e₃, chainVal, ← sumOver_mul_right_word]
  exact sumOver_congr Kt.dim _ fun z _ => by ring

end Lower

end SeedMap

end SymPlGH.Decision.Even.Open
