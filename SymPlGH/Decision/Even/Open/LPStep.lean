module

public import SymPlGH.Decision.Even.Open.BOStep

/-!
# The black leaf petal between two frames

Lemma 14.9 (the shaded bigon, including a separating bigon and a shaded leaf); every component
losing its last incidence is a tree. An unmarked tree is replaced by its expansion (Theorem 42.1;
Lemma 14.9 at a black face): at an unmarked vertex
`u` of degree two whose two edges end at the hub and bound a black face
`B` of length two, the move of the black bigon at `B` grafts the decoder of the hub and the decoder of `u`; `u` keeps
no edge, and its tree, rooted at its corner in `B` and grafted there, is closed. It is retired at once into the content
of the white face `W` on the other side of `u`: the legs of the closed tree and the new legs of its graft are summed in
that content (`region`). If the hub has degree two as well, it carries a mark and becomes a detached tree.

* `bb_value`: the value identity of the black bigon family on frames. The old integrand at the two corner colours is
  `Tx a · Ty b · Tr(P_a I Q_b J) · Rest`; an intermediate integrand reads the grafts and the two indicators; the new
  integrand is the intermediate one summed over the contracted names (none when no tree is retired). Then the value
  before is `q⁻¹` times the value after (`bb_pointwise`, `sumVars_surgery`).
* `LPStepX` (`u` on the shore `L`, the hub on `R`), `LPStepY` (`u` on `R`, the hub on `L`), `LPStepYD` (`u` on `R`, the
  hub of degree two detached at its mark): the frames of the move and `value_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

mutual
/-- The legs of a tree with a leaf replaced are legs of the tree or of the inserted tree. -/
theorem CTree.mem_legs_substAt (k : ℕ) (s : CTree) :
    ∀ (t : CTree) {n : ℕ}, n ∈ (t.substAt k s).legs → n ∈ t.legs ∨ n ∈ s.legs
  | .copy cs, n, h => by
      simp only [CTree.substAt, CTree.legs] at h ⊢
      exact CForest.mem_legs_substAt k s cs h
  | .strip W a b c, n, h => by
      simp only [CTree.substAt, CTree.legs, List.mem_append] at h ⊢
      rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases CTree.mem_legs_substAt k s c h with h | h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h))
  | .decoder d a, n, h => by
      simp only [CTree.substAt, CTree.legs] at h ⊢
      exact Or.inl h
  | .leaf j, n, h => by
      simp only [CTree.substAt] at h
      split_ifs at h with hj
      · exact Or.inr h
      · simp [CTree.legs] at h

/-- The legs of a forest with a leaf replaced are legs of the forest or of the inserted tree. -/
theorem CForest.mem_legs_substAt (k : ℕ) (s : CTree) :
    ∀ (cs : CForest) {n : ℕ}, n ∈ (cs.substAt k s).legs → n ∈ cs.legs ∨ n ∈ s.legs
  | .nil, n, h => by simp [CForest.substAt, CForest.legs] at h
  | .cons t rest, n, h => by
      simp only [CForest.substAt, CForest.legs, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases CTree.mem_legs_substAt k s t h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · rcases CForest.mem_legs_substAt k s rest h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
end

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- The validity of the indices of a list of summed legs against a word with the same dimensions. -/
theorem valid_of_legs {fr : Frame D} {ℓ : ℕ → ℕ} (hℓ : Visits (fr.ldim Kt) fr.legs (fun _ => 0) ℓ) :
    ∀ (ns : List ℕ) (w : Word), ns.map (fun n => (fr.ltr n).1) = w.map Prod.fst →
      (∀ n ∈ ns, n ∈ fr.legs) → Valid Kt.dim w (ns.map ℓ) := by
  intro ns
  induction ns with
  | nil => intro w hw _; cases w with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hw
  | cons n ns ih =>
      intro w hw hin
      cases w with
      | nil => simp at hw
      | cons x w =>
          simp only [List.map_cons, List.cons.injEq] at hw
          refine List.Forall₂.cons ?_ (ih w hw.2 fun m hm => hin m (List.mem_cons_of_mem n hm))
          rw [← hw.1]; exact hℓ.1 n (hin n List.mem_cons_self)

/-- **The value identity of the black bigon family on frames** (Lemma 14.9: BB, BO, the black leaf petal). -/
theorem bb_value (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ} {fr fr' : Frame D}
    (I J : List (Bool × CTree)) (goodI : GoodFringes Kt letters I) (goodJ : GoodFringes Kt letters J)
    (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) (I.map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)))
    (hndR : ∀ f ∈ J ++ I, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ J ++ I, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false),
      ∀ j i a b, Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord (I.map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (nm : BBNames Kt fr'.ltr I J) (nx ny : ℕ) (Kc : List ℕ)
    (hcorners : fr.corners.Perm ([nx, ny] ++ fr'.corners)) (hcnd : fr.corners.Nodup)
    (hltr : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n)
    (hlegs : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Perm (fr'.legs ++ Kc))
    (hlnd : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Nodup)
    (zI_legs : ∀ n ∈ intervalLegs I, n ∈ fr.legs) (zJ_legs : ∀ n ∈ intervalLegs J, n ∈ fr.legs)
    (zI_dims : (intervalLegs I).map (fun n => (fr.ltr n).1) = (fringeWord (I.map (toFringe Kt))).map Prod.fst)
    (zJ_dims : (intervalLegs J).map (fun n => (fr.ltr n).1) = (fringeWord (J.map (toFringe Kt))).map Prod.fst)
    (m₁ m₂ : ℕ) (Tx Ty : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℂ) (Rest : (ℕ → ℕ) → (ℕ → ℕ) → ℂ)
    (Imid : (ℕ → ℕ) → (ℕ → ℕ) → ℂ)
    (hold : ∀ κ ℓ, Visits (fun _ => Kt.q) fr'.corners (markBase m₁ m₂) κ →
      Visits (fr.ldim Kt) fr.legs (fun _ => 0) ℓ → ∀ a b : Fin Kt.q,
        fr.integrand Kt (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
          Tx κ ℓ a.val * Ty κ ℓ b.val * Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) *
            Rest κ ℓ)
    (hnew : ∀ κ ℓ, Visits (fun _ => Kt.q) fr'.corners (markBase m₁ m₂) κ →
      Visits (fr.ldim Kt) fr.legs (fun _ => 0) ℓ → ∀ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
        Imid κ ℓ' =
          (∑ c : Fin Kt.q, Tx κ ℓ c.val * (xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) nm.zpx (J ++ I)
            (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) c.val κ ℓ') *
          (∑ c : Fin Kt.q, Ty κ ℓ c.val *
            (ygTree Kt (J ++ I) (intervalLegs J ++ nm.zpy) nm.zLy).val (Kt.strand true) c.val κ ℓ') * Rest κ ℓ *
          (joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ'))
    (hcontract : ∀ κ ℓ', fr'.integrand Kt κ ℓ' = sumVars (fr'.ldim Kt) Kc (Imid κ) ℓ') :
    fr.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * fr'.value Kt m₁ m₂ := by
  unfold Frame.value
  rw [← sumVars_mul_left]
  simp only [← sumVars_mul_left]
  have step := sumVars_surgery Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr'.corners [nx, ny] fr.legs
    (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy) hcorners hcnd (fun n hn' => by simp only [Frame.ldim, hltr n hn'])
    (fr.integrand Kt) (fun κ ℓ => (Kt.q : ℂ)⁻¹ * Imid κ ℓ) (markBase m₁ m₂) (fun _ => 0)
    (fun κ ℓ hκ hℓ => bb_pointwise hH hn I J goodI goodJ hI hJI hndR hmateR hmateL nm κ ℓ
      (valid_of_legs hℓ _ _ zI_dims zI_legs) (valid_of_legs hℓ _ _ zJ_dims zJ_legs) nx ny (Tx κ ℓ) (Ty κ ℓ)
      (Rest κ ℓ) (fun κ₁ => fr.integrand Kt κ₁ ℓ) (Imid κ) (hold κ ℓ hκ hℓ) (hnew κ ℓ hκ hℓ))
  refine step.trans ?_
  refine sumVars_congr _ fr'.corners _ _ _ fun κ => ?_
  rw [sumVars_perm _ hlegs hlnd, sumVars_append]
  refine sumVars_congr _ fr'.legs _ _ _ fun ℓ' => ?_
  rw [sumVars_mul_left, hcontract]

/-! ### The black leaf petal with `u` on the shore `L` -/

/-- **A black leaf petal at `u` on the shore `L`** (for Lemma 14.9): the black face `[e₁, e₂]` of length two
between `u` (the root `re₂`, its corner `P_u` in the face) and the hub `y` (on the shore `R`, its corner `Q_y` at
`re₁`). After the move `u` has no record, the hub carries the graft at `Q_y`, and the content of the white faces, with
the closed tree of `u` (rooted at `P_u`, the graft at `P_u` at the root) summed over the contracted names `Kc` (the legs
of the closed tree and the new legs of its graft), is the new content (`region`). -/
structure LPStepX (Kt : OpenKit) (fr fr' : Frame D) where
  e₁ : D
  e₂ : D
  re₁ : D
  re₂ : D
  ry : D
  restB : List (List D)
  restV : List (VRec D)
  dsu : List D
  dsy : List D
  dsy' : List D
  Tu : CTree
  Ty : CTree
  Kc : List ℕ
  nm : BBNames Kt fr'.ltr (fr.dc.fringes e₁) (fr.dc.fringes e₂)
  verts : fr.verts = ⟨re₂, dsu, Tu⟩ :: ⟨ry, dsy, Ty⟩ :: restV
  verts' : fr'.verts = ⟨ry, dsy', Ty.substAt (fr.dc.cname re₁)
      (ygTree Kt (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (intervalLegs (fr.dc.fringes e₂) ++ nm.zpy) nm.zLy)⟩ ::
    restV
  blacks : fr.blacks = [e₁, e₂] :: restB
  blacks' : fr'.blacks = restB
  right_e₁ : fr.dc.right e₁ = re₁
  right_e₂ : fr.dc.right e₂ = re₂
  shore_re₁ : fr.dc.shore re₁ = true
  shore_re₂ : fr.dc.shore re₂ = false
  shore_ry : fr.dc.shore ry = true
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes_rest : ∀ e, (∃ L ∈ restB, e ∈ L) → fr'.dc.fringes e = fr.dc.fringes e
  corners : fr.corners.Perm ([fr.dc.cname re₂, fr.dc.cname re₁] ++ fr'.corners)
  cornersNodup : fr.corners.Nodup
  legs : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Perm (fr'.legs ++ Kc)
  legsNodup : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Nodup
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  zI_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₁), n ∈ fr.legs
  zJ_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₂), n ∈ fr.legs
  zI_dims : (intervalLegs (fr.dc.fringes e₁)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))).map Prod.fst
  zJ_dims : (intervalLegs (fr.dc.fringes e₂)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₂).map (toFringe Kt))).map Prod.fst
  -- the tree of `u` has no leaves (its only black corner is its root)
  leaves_u : Tu.leaves = []
  leaf_y : fr.dc.cname re₁ ∈ Ty.leaves ∧ Ty.leaves.Nodup ∧ fr.dc.cname re₂ ∉ Ty.leaves
  root_y : fr.dc.cname ry ≠ fr.dc.cname re₂ ∧ fr.dc.cname ry ≠ fr.dc.cname re₁
  ry_corner : fr.dc.cname ry ∈ fr'.corners
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ restV, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname re₂ ∧ k ≠ fr.dc.cname re₁) ∧
    fr.dc.cname v.root ≠ fr.dc.cname re₂ ∧ fr.dc.cname v.root ≠ fr.dc.cname re₁ ∧
    ∀ n ∈ v.tree.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  rest_host : ∀ e, (∃ L ∈ restB, e ∈ L) →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₂ ∧ fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₁ ∧
      ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  legs_u : ∀ n ∈ Tu.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  legs_y : ∀ n ∈ Ty.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  yg_legs : ∀ n ∈ (ygTree Kt (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (intervalLegs (fr.dc.fringes e₂) ++ nm.zpy)
    nm.zLy).legs, n ∉ Kc
  outer_colours : ∀ κ ℓ (c c' : ℕ), fr.outerVal Kt (Function.update (Function.update κ (fr.dc.cname re₂) c)
    (fr.dc.cname re₁) c') ℓ = fr.outerVal Kt κ ℓ
  old_fresh : ∀ κ ℓ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
    fr.regionProd ℓ' * fr.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ', fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
    sumVars (fr'.ldim Kt) Kc (fun ℓ'' =>
      (∑ c : Fin Kt.q, Tu.val (Kt.strand false) c.val κ ℓ'' *
        (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
          (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx)).val
          (Kt.strand false) c.val κ ℓ'') *
      (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal nm.zpx nm.zpy ℓ'' * joinVal nm.zLx nm.zLy ℓ''))) ℓ'

namespace LPStepX

variable {fr fr' : Frame D} (st : LPStepX Kt fr fr')

/-- **A black leaf petal multiplies the value by `q⁻¹`** (Lemma 14.9; the entire scalar of
the state is kept). -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (goodI : GoodFringes Kt letters (fr.dc.fringes st.e₁)) (goodJ : GoodFringes Kt letters (fr.dc.fringes st.e₂))
    (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) ((fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true)
      ((fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hndR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false),
      ∀ j i a b, Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord ((fr.dc.fringes st.e₁).map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * fr'.value Kt m₁ m₂ := by
  set nx := fr.dc.cname st.re₂
  set ny := fr.dc.cname st.re₁
  set I := fr.dc.fringes st.e₁
  set J := fr.dc.fringes st.e₂
  set xg := xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) st.nm.zpx (J ++ I)
    (renameTo (lLegs (J ++ I)) st.nm.zLx)
  set yg := ygTree Kt (J ++ I) (intervalLegs J ++ st.nm.zpy) st.nm.zLy
  have hnd : ([nx, ny] ++ fr'.corners).Nodup := st.corners.nodup_iff.mp st.cornersNodup
  have hxy : nx ≠ ny := by
    intro e; simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl e)
  have hJIl : ∀ f ∈ J ++ I, f.2.leaves = [] := fun f hf =>
    (List.mem_append.mp hf).elim (st.fringe_leaves st.e₂ f) (st.fringe_leaves st.e₁ f)
  -- the factors of the new frame other than the regions
  let Vy : (ℕ → ℕ) → (ℕ → ℕ) → ℂ := fun κ ℓ' =>
    fr'.dc.vertexVal Kt ⟨st.ry, st.dsy', st.Ty.substAt ny yg⟩ κ ℓ' *
      (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod *
      (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod
  refine bb_value hH hn I J goodI goodJ hI hJI hndR hmateR hmateL st.nm nx ny st.Kc st.corners st.cornersNodup
    st.ltr_old st.legs st.legsNodup st.zI_legs st.zJ_legs st.zI_dims st.zJ_dims m₁ m₂
    (fun κ ℓ c => st.Tu.val (Kt.strand false) c κ ℓ)
    (fun κ ℓ c => st.Ty.val (Kt.strand true) (κ (fr.dc.cname st.ry)) (Function.update κ ny c) ℓ)
    (fun κ ℓ => (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
      (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ)
    (fun κ ℓ'' => (∑ c : Fin Kt.q, st.Tu.val (Kt.strand false) c.val κ ℓ'' * xg.val (Kt.strand false) c.val κ ℓ'') *
      Vy κ ℓ'' * (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
        (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ''))) ?_ ?_ ?_
  · -- the old integrand at the two corner colours
    intro κ ℓ _ _ a b
    have hκ₂ : ∀ k, k ≠ nx → k ≠ ny → Function.update (Function.update κ nx a.val) ny b.val k = κ k :=
      fun k h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hx2 : Function.update (Function.update κ nx a.val) ny b.val nx = a.val := by
      rw [Function.update_of_ne hxy, Function.update_self]
    have hy2 : Function.update (Function.update κ nx a.val) ny b.val ny = b.val := Function.update_self _ _ _
    have vx : fr.dc.vertexVal Kt ⟨st.re₂, st.dsu, st.Tu⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Tu.val (Kt.strand false) a.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_re₂]
      rw [hx2]
      exact CTree.val_colours_of_leaves_nil _ st.leaves_u _ _ _ _
    have vy : fr.dc.vertexVal Kt ⟨st.ry, st.dsy, st.Ty⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Ty.val (Kt.strand true) (κ (fr.dc.cname st.ry)) (Function.update κ ny b.val) ℓ := by
      simp only [Deco.vertexVal, st.shore_ry]
      rw [hκ₂ _ st.root_y.1 st.root_y.2, Function.update_comm hxy]
      exact CTree.val_update_of_not_mem nx a.val st.Ty st.leaf_y.2.2 _ _ ℓ
    have vrest : (st.restV.map fun v => fr.dc.vertexVal Kt v
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ).prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal]
      rw [hκ₂ _ h.2.1 h.2.2.1]
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ₂ k (h.1 k hk).1 (h.1 k hk).2
    have brest : (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ)).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨fringeMat_colours _ (st.fringe_leaves e) _ _ _, rfl, ?_⟩
      have h := st.rest_host e ⟨L, hL, he⟩
      exact hκ₂ _ h.1 h.2.1
    have hB : Matrix.trace (fr.dc.hostWord Kt [st.e₁, st.e₂]
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ) =
        Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) := by
      simp only [Deco.hostWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        st.right_e₁, st.right_e₂, st.shore_re₁, st.shore_re₂]
      rw [hx2, hy2, cornerAt_of_lt true b.isLt, cornerAt_of_lt false a.isLt,
        fringeMat_colours _ (st.fringe_leaves st.e₁) _ κ ℓ, fringeMat_colours _ (st.fringe_leaves st.e₂) _ κ ℓ]
      simp only [corner, ite_true, Bool.false_eq_true, ite_false, Fin.eta]
      rw [show fringeMat Kt I κ ℓ * Qc Kt.H b * (fringeMat Kt J κ ℓ * Pc a) =
          (fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) * Pc a by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts, st.blacks, List.map_cons,
      List.prod_cons]
    rw [vx, vy, vrest, hB, brest, st.outer_colours κ ℓ a.val b.val]
    ring
  · -- the intermediate integrand at the new legs
    intro κ ℓ hκ _ ℓ' hℓ'
    have hryq : κ (fr.dc.cname st.ry) < Kt.q := hκ.1 _ st.ry_corner
    have vy : fr'.dc.vertexVal Kt ⟨st.ry, st.dsy', st.Ty.substAt ny yg⟩ κ ℓ' =
        ∑ c : Fin Kt.q, st.Ty.val (Kt.strand true) (κ (fr.dc.cname st.ry)) (Function.update κ ny c.val) ℓ *
          yg.val (Kt.strand true) c.val κ ℓ' := by
      simp only [Deco.vertexVal, st.shore', st.cname', st.shore_ry]
      rw [CTree.val_substAt ny yg (by rw [ygTree_leaves Kt _ _ _ hJIl]; simp) st.Ty st.leaf_y.1 st.leaf_y.2.1 _ hryq]
      refine Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_y n hn').1
    have vrest : (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname']
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (h.2.2.2 n hn').1
    have brest : (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, by rw [st.shore', st.right'], by
        rw [st.cname', st.right']⟩
      rw [st.fringes_rest e ⟨L, hL, he⟩]
      exact fringeMat_congr_legs _ _ fun n hn' => hℓ' n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').1
    have vu : ∀ c : ℕ, st.Tu.val (Kt.strand false) c κ ℓ' = st.Tu.val (Kt.strand false) c κ ℓ := fun c =>
      CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_u n hn')
    simp only [Vy, vy, vrest, brest, vu, st.old_fresh κ ℓ ℓ' hℓ']
    ring
  · -- the new integrand: the closed tree of `u` summed in the content of the regions
    intro κ ℓ'
    have hV : ∀ ℓ'', Visits (fr'.ldim Kt) st.Kc ℓ' ℓ'' → Vy κ ℓ'' = Vy κ ℓ' := by
      intro ℓ'' hv
      have agree : ∀ n, n ∉ st.Kc → ℓ'' n = ℓ' n := hv.2
      simp only [Vy]
      congr 1
      congr 1
      · simp only [Deco.vertexVal]
        exact CTree.val_congr_legs _ _ _ fun n hn' => agree n (by
          rcases CTree.mem_legs_substAt ny yg st.Ty hn' with h | h
          · exact (st.legs_y n h).2
          · exact st.yg_legs n h)
      · congr 1
        refine List.map_congr_left fun v hv' => ?_
        simp only [Deco.vertexVal]
        exact CTree.val_congr_legs _ _ _ fun n hn' => agree n ((st.rest_verts v hv').2.2.2 n hn').2
      · congr 1
        refine List.map_congr_left fun L hL => ?_
        congr 1
        refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, rfl, rfl⟩
        rw [st.fringes_rest e ⟨L, hL, he⟩]
        exact fringeMat_congr_legs _ _ fun n hn' => agree n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').2
    have hreg := st.region κ ℓ'
    calc fr'.integrand Kt κ ℓ' = Vy κ ℓ' * (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by
          simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', List.map_cons,
            List.prod_cons, Vy]
          ring
      _ = sumVars (fr'.ldim Kt) st.Kc (fun ℓ'' => Vy κ ℓ' *
            ((∑ c : Fin Kt.q, st.Tu.val (Kt.strand false) c.val κ ℓ'' * xg.val (Kt.strand false) c.val κ ℓ'') *
              (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
                (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ'')))) ℓ' := by
          rw [hreg, sumVars_mul_left]
      _ = _ := by
          refine sumVars_congr_on _ _ _ _ ℓ' fun ℓ'' hv => ?_
          rw [hV ℓ'' hv]
          ring

end LPStepX

/-! ### The black leaf petal with `u` on the shore `R` -/

/-- **A black leaf petal at `u` on the shore `R`** (the mirror of `LPStepX`): `u` is rooted at its corner `Q_u` in the
face (`re₁`), the hub `x` on the shore `L` holds the corner `P_x` (`re₂`) as a leaf; after the move the hub carries the
graft at `P_x`, and the closed tree of `u` with the graft at `Q_u` is summed in the content over `Kc`. -/
structure LPStepY (Kt : OpenKit) (fr fr' : Frame D) where
  e₁ : D
  e₂ : D
  re₁ : D
  re₂ : D
  rx : D
  restB : List (List D)
  restV : List (VRec D)
  dsx : List D
  dsu : List D
  dsx' : List D
  Tx : CTree
  Tu : CTree
  Kc : List ℕ
  nm : BBNames Kt fr'.ltr (fr.dc.fringes e₁) (fr.dc.fringes e₂)
  verts : fr.verts = ⟨rx, dsx, Tx⟩ :: ⟨re₁, dsu, Tu⟩ :: restV
  verts' : fr'.verts = ⟨rx, dsx', Tx.substAt (fr.dc.cname re₂)
      (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
        (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx))⟩ ::
    restV
  blacks : fr.blacks = [e₁, e₂] :: restB
  blacks' : fr'.blacks = restB
  right_e₁ : fr.dc.right e₁ = re₁
  right_e₂ : fr.dc.right e₂ = re₂
  shore_re₁ : fr.dc.shore re₁ = true
  shore_re₂ : fr.dc.shore re₂ = false
  shore_rx : fr.dc.shore rx = false
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes_rest : ∀ e, (∃ L ∈ restB, e ∈ L) → fr'.dc.fringes e = fr.dc.fringes e
  corners : fr.corners.Perm ([fr.dc.cname re₂, fr.dc.cname re₁] ++ fr'.corners)
  cornersNodup : fr.corners.Nodup
  legs : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Perm (fr'.legs ++ Kc)
  legsNodup : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Nodup
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  zI_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₁), n ∈ fr.legs
  zJ_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₂), n ∈ fr.legs
  zI_dims : (intervalLegs (fr.dc.fringes e₁)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))).map Prod.fst
  zJ_dims : (intervalLegs (fr.dc.fringes e₂)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₂).map (toFringe Kt))).map Prod.fst
  leaves_u : Tu.leaves = []
  leaf_x : fr.dc.cname re₂ ∈ Tx.leaves ∧ Tx.leaves.Nodup ∧ fr.dc.cname re₁ ∉ Tx.leaves
  root_x : fr.dc.cname rx ≠ fr.dc.cname re₂ ∧ fr.dc.cname rx ≠ fr.dc.cname re₁
  rx_corner : fr.dc.cname rx ∈ fr'.corners
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ restV, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname re₂ ∧ k ≠ fr.dc.cname re₁) ∧
    fr.dc.cname v.root ≠ fr.dc.cname re₂ ∧ fr.dc.cname v.root ≠ fr.dc.cname re₁ ∧
    ∀ n ∈ v.tree.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  rest_host : ∀ e, (∃ L ∈ restB, e ∈ L) →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₂ ∧ fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₁ ∧
      ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  legs_u : ∀ n ∈ Tu.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  legs_x : ∀ n ∈ Tx.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  xg_legs : ∀ n ∈ (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁))
    nm.zpx (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)
    (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx)).legs, n ∉ Kc
  outer_colours : ∀ κ ℓ (c c' : ℕ), fr.outerVal Kt (Function.update (Function.update κ (fr.dc.cname re₂) c)
    (fr.dc.cname re₁) c') ℓ = fr.outerVal Kt κ ℓ
  old_fresh : ∀ κ ℓ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
    fr.regionProd ℓ' * fr.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ', fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
    sumVars (fr'.ldim Kt) Kc (fun ℓ'' =>
      (∑ c : Fin Kt.q, Tu.val (Kt.strand true) c.val κ ℓ'' *
        (ygTree Kt (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (intervalLegs (fr.dc.fringes e₂) ++ nm.zpy) nm.zLy).val
          (Kt.strand true) c.val κ ℓ'') *
      (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal nm.zpx nm.zpy ℓ'' * joinVal nm.zLx nm.zLy ℓ''))) ℓ'

namespace LPStepY

variable {fr fr' : Frame D} (st : LPStepY Kt fr fr')

/-- **A black leaf petal at `u` on the shore `R` multiplies the value by `q⁻¹`.** -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (goodI : GoodFringes Kt letters (fr.dc.fringes st.e₁)) (goodJ : GoodFringes Kt letters (fr.dc.fringes st.e₂))
    (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) ((fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true)
      ((fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hndR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false),
      ∀ j i a b, Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord ((fr.dc.fringes st.e₁).map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * fr'.value Kt m₁ m₂ := by
  set nx := fr.dc.cname st.re₂
  set ny := fr.dc.cname st.re₁
  set I := fr.dc.fringes st.e₁
  set J := fr.dc.fringes st.e₂
  set xg := xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) st.nm.zpx (J ++ I)
    (renameTo (lLegs (J ++ I)) st.nm.zLx)
  set yg := ygTree Kt (J ++ I) (intervalLegs J ++ st.nm.zpy) st.nm.zLy
  have hnd : ([nx, ny] ++ fr'.corners).Nodup := st.corners.nodup_iff.mp st.cornersNodup
  have hxy : nx ≠ ny := by
    intro e; simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl e)
  have hJIl : ∀ f ∈ J ++ I, f.2.leaves = [] := fun f hf =>
    (List.mem_append.mp hf).elim (st.fringe_leaves st.e₂ f) (st.fringe_leaves st.e₁ f)
  let Vx : (ℕ → ℕ) → (ℕ → ℕ) → ℂ := fun κ ℓ' =>
    fr'.dc.vertexVal Kt ⟨st.rx, st.dsx', st.Tx.substAt nx xg⟩ κ ℓ' *
      (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod *
      (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod
  refine bb_value hH hn I J goodI goodJ hI hJI hndR hmateR hmateL st.nm nx ny st.Kc st.corners st.cornersNodup
    st.ltr_old st.legs st.legsNodup st.zI_legs st.zJ_legs st.zI_dims st.zJ_dims m₁ m₂
    (fun κ ℓ c => st.Tx.val (Kt.strand false) (κ (fr.dc.cname st.rx)) (Function.update κ nx c) ℓ)
    (fun κ ℓ c => st.Tu.val (Kt.strand true) c κ ℓ)
    (fun κ ℓ => (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
      (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ)
    (fun κ ℓ'' => Vx κ ℓ'' *
      (∑ c : Fin Kt.q, st.Tu.val (Kt.strand true) c.val κ ℓ'' * yg.val (Kt.strand true) c.val κ ℓ'') *
      (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
        (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ''))) ?_ ?_ ?_
  · -- the old integrand at the two corner colours
    intro κ ℓ _ _ a b
    have hκ₂ : ∀ k, k ≠ nx → k ≠ ny → Function.update (Function.update κ nx a.val) ny b.val k = κ k :=
      fun k h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hx2 : Function.update (Function.update κ nx a.val) ny b.val nx = a.val := by
      rw [Function.update_of_ne hxy, Function.update_self]
    have hy2 : Function.update (Function.update κ nx a.val) ny b.val ny = b.val := Function.update_self _ _ _
    have vx : fr.dc.vertexVal Kt ⟨st.rx, st.dsx, st.Tx⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Tx.val (Kt.strand false) (κ (fr.dc.cname st.rx)) (Function.update κ nx a.val) ℓ := by
      simp only [Deco.vertexVal, st.shore_rx]
      rw [hκ₂ _ st.root_x.1 st.root_x.2]
      exact CTree.val_update_of_not_mem ny b.val st.Tx st.leaf_x.2.2 _ _ ℓ
    have vu : fr.dc.vertexVal Kt ⟨st.re₁, st.dsu, st.Tu⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Tu.val (Kt.strand true) b.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_re₁]
      rw [hy2]
      exact CTree.val_colours_of_leaves_nil _ st.leaves_u _ _ _ _
    have vrest : (st.restV.map fun v => fr.dc.vertexVal Kt v
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ).prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal]
      rw [hκ₂ _ h.2.1 h.2.2.1]
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ₂ k (h.1 k hk).1 (h.1 k hk).2
    have brest : (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ)).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨fringeMat_colours _ (st.fringe_leaves e) _ _ _, rfl, ?_⟩
      have h := st.rest_host e ⟨L, hL, he⟩
      exact hκ₂ _ h.1 h.2.1
    have hB : Matrix.trace (fr.dc.hostWord Kt [st.e₁, st.e₂]
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ) =
        Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) := by
      simp only [Deco.hostWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        st.right_e₁, st.right_e₂, st.shore_re₁, st.shore_re₂]
      rw [hx2, hy2, cornerAt_of_lt true b.isLt, cornerAt_of_lt false a.isLt,
        fringeMat_colours _ (st.fringe_leaves st.e₁) _ κ ℓ, fringeMat_colours _ (st.fringe_leaves st.e₂) _ κ ℓ]
      simp only [corner, ite_true, Bool.false_eq_true, ite_false, Fin.eta]
      rw [show fringeMat Kt I κ ℓ * Qc Kt.H b * (fringeMat Kt J κ ℓ * Pc a) =
          (fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) * Pc a by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts, st.blacks, List.map_cons,
      List.prod_cons]
    rw [vx, vu, vrest, hB, brest, st.outer_colours κ ℓ a.val b.val]
    ring
  · -- the intermediate integrand at the new legs
    intro κ ℓ hκ _ ℓ' hℓ'
    have hrxq : κ (fr.dc.cname st.rx) < Kt.q := hκ.1 _ st.rx_corner
    have vx : fr'.dc.vertexVal Kt ⟨st.rx, st.dsx', st.Tx.substAt nx xg⟩ κ ℓ' =
        ∑ c : Fin Kt.q, st.Tx.val (Kt.strand false) (κ (fr.dc.cname st.rx)) (Function.update κ nx c.val) ℓ *
          xg.val (Kt.strand false) c.val κ ℓ' := by
      simp only [Deco.vertexVal, st.shore', st.cname', st.shore_rx]
      rw [CTree.val_substAt nx xg (by rw [xgTree_leaves _ _ _ _ _ hJIl]; simp) st.Tx st.leaf_x.1 st.leaf_x.2.1 _ hrxq]
      refine Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_x n hn').1
    have vrest : (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname']
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (h.2.2.2 n hn').1
    have brest : (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, by rw [st.shore', st.right'], by
        rw [st.cname', st.right']⟩
      rw [st.fringes_rest e ⟨L, hL, he⟩]
      exact fringeMat_congr_legs _ _ fun n hn' => hℓ' n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').1
    have vu : ∀ c : ℕ, st.Tu.val (Kt.strand true) c κ ℓ' = st.Tu.val (Kt.strand true) c κ ℓ := fun c =>
      CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_u n hn')
    simp only [Vx, vx, vrest, brest, vu, st.old_fresh κ ℓ ℓ' hℓ']
    ring
  · -- the new integrand: the closed tree of `u` summed in the content of the regions
    intro κ ℓ'
    have hV : ∀ ℓ'', Visits (fr'.ldim Kt) st.Kc ℓ' ℓ'' → Vx κ ℓ'' = Vx κ ℓ' := by
      intro ℓ'' hv
      have agree : ∀ n, n ∉ st.Kc → ℓ'' n = ℓ' n := hv.2
      simp only [Vx]
      congr 1
      congr 1
      · simp only [Deco.vertexVal]
        exact CTree.val_congr_legs _ _ _ fun n hn' => agree n (by
          rcases CTree.mem_legs_substAt nx xg st.Tx hn' with h | h
          · exact (st.legs_x n h).2
          · exact st.xg_legs n h)
      · congr 1
        refine List.map_congr_left fun v hv' => ?_
        simp only [Deco.vertexVal]
        exact CTree.val_congr_legs _ _ _ fun n hn' => agree n ((st.rest_verts v hv').2.2.2 n hn').2
      · congr 1
        refine List.map_congr_left fun L hL => ?_
        congr 1
        refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, rfl, rfl⟩
        rw [st.fringes_rest e ⟨L, hL, he⟩]
        exact fringeMat_congr_legs _ _ fun n hn' => agree n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').2
    have hreg := st.region κ ℓ'
    calc fr'.integrand Kt κ ℓ' = Vx κ ℓ' * (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by
          simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', List.map_cons,
            List.prod_cons, Vx]
          ring
      _ = sumVars (fr'.ldim Kt) st.Kc (fun ℓ'' => Vx κ ℓ' *
            ((∑ c : Fin Kt.q, st.Tu.val (Kt.strand true) c.val κ ℓ'' * yg.val (Kt.strand true) c.val κ ℓ'') *
              (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
                (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ'')))) ℓ' := by
          rw [hreg, sumVars_mul_left]
      _ = _ := by
          refine sumVars_congr_on _ _ _ _ ℓ' fun ℓ'' hv => ?_
          rw [hV ℓ'' hv]
          ring

end LPStepY

/-! ### The black leaf petal at a hub of degree two -/

/-- **A black leaf petal at `u` on the shore `R` whose hub `x` has degree two** (Lemma 14.9; a
detached marked tree is retained, Theorem 42.1): the component is `u` and the hub, the hub carries the mark `m`, and
both lose all edges. The hub
becomes the tree rooted at its mark with the graft at `P_x` (`detach_val`), and the closed tree of `u` with the graft at
`Q_u` is summed in the content over `Kc` (`region`). -/
structure LPStepYD (Kt : OpenKit) (fr fr' : Frame D) where
  e₁ : D
  e₂ : D
  re₁ : D
  re₂ : D
  m : ℕ
  restB : List (List D)
  restV : List (VRec D)
  dsx : List D
  dsu : List D
  Tx : CTree
  Tu : CTree
  Kc : List ℕ
  nm : BBNames Kt fr'.ltr (fr.dc.fringes e₁) (fr.dc.fringes e₂)
  verts : fr.verts = ⟨re₂, dsx, Tx⟩ :: ⟨re₁, dsu, Tu⟩ :: restV
  verts' : fr'.verts = restV
  blacks : fr.blacks = [e₁, e₂] :: restB
  blacks' : fr'.blacks = restB
  right_e₁ : fr.dc.right e₁ = re₁
  right_e₂ : fr.dc.right e₂ = re₂
  shore_re₁ : fr.dc.shore re₁ = true
  shore_re₂ : fr.dc.shore re₂ = false
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes_rest : ∀ e, (∃ L ∈ restB, e ∈ L) → fr'.dc.fringes e = fr.dc.fringes e
  corners : fr.corners.Perm ([fr.dc.cname re₂, fr.dc.cname re₁] ++ fr'.corners)
  cornersNodup : fr.corners.Nodup
  legs : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Perm (fr'.legs ++ Kc)
  legsNodup : (fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)).Nodup
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  zI_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₁), n ∈ fr.legs
  zJ_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₂), n ∈ fr.legs
  zI_dims : (intervalLegs (fr.dc.fringes e₁)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))).map Prod.fst
  zJ_dims : (intervalLegs (fr.dc.fringes e₂)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₂).map (toFringe Kt))).map Prod.fst
  mark_x : m ∈ Tx.leaves ∧ Tx.leaves.Nodup ∧ fr.dc.cname re₂ ∉ Tx.leaves ∧ fr.dc.cname re₁ ∉ Tx.leaves
  mark_is : m = markOne ∨ m = markTwo
  mark_free : m ∉ fr'.corners
  leaves_u : Tu.leaves = []
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ restV, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname re₂ ∧ k ≠ fr.dc.cname re₁) ∧
    fr.dc.cname v.root ≠ fr.dc.cname re₂ ∧ fr.dc.cname v.root ≠ fr.dc.cname re₁ ∧
    ∀ n ∈ v.tree.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  rest_host : ∀ e, (∃ L ∈ restB, e ∈ L) →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₂ ∧ fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₁ ∧
      ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy ∧ n ∉ Kc
  legs_u : ∀ n ∈ Tu.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  legs_x : ∀ n ∈ Tx.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  tree_legs : ∀ n ∈ ((Tx.rerootIn m (.leaf (fr.dc.cname re₂))).substAt (fr.dc.cname re₂)
      (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
        (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx))).legs,
    n ∉ Kc
  outer_colours : ∀ κ ℓ (c c' : ℕ), fr.outerVal Kt (Function.update (Function.update κ (fr.dc.cname re₂) c)
    (fr.dc.cname re₁) c') ℓ = fr.outerVal Kt κ ℓ
  old_fresh : ∀ κ ℓ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
    fr.regionProd ℓ' * fr.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ', fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
    ((Tx.rerootIn m (.leaf (fr.dc.cname re₂))).substAt (fr.dc.cname re₂)
        (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
          (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx))).val
        (Kt.strand false) (κ m) κ ℓ' *
      sumVars (fr'.ldim Kt) Kc (fun ℓ'' =>
        (∑ c : Fin Kt.q, Tu.val (Kt.strand true) c.val κ ℓ'' *
          (ygTree Kt (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (intervalLegs (fr.dc.fringes e₂) ++ nm.zpy) nm.zLy).val
            (Kt.strand true) c.val κ ℓ'') *
        (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' * (joinVal nm.zpx nm.zpy ℓ'' * joinVal nm.zLx nm.zLy ℓ''))) ℓ'

namespace LPStepYD

variable {fr fr' : Frame D} (st : LPStepYD Kt fr fr')

/-- **A black leaf petal at a hub of degree two multiplies the value by `q⁻¹`.** -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (hwf : st.Tx.WF (Kt.strand false) letters)
    (hmate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (goodI : GoodFringes Kt letters (fr.dc.fringes st.e₁)) (goodJ : GoodFringes Kt letters (fr.dc.fringes st.e₂))
    (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) ((fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true)
      ((fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁).map (toFringe Kt)))
    (hndR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ fr.dc.fringes st.e₂ ++ fr.dc.fringes st.e₁, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false),
      ∀ j i a b, Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord ((fr.dc.fringes st.e₁).map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a) {m₁ m₂ : ℕ} (hm₁ : m₁ < Kt.q)
    (hm₂ : m₂ < Kt.q) :
    fr.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * fr'.value Kt m₁ m₂ := by
  set nx := fr.dc.cname st.re₂
  set ny := fr.dc.cname st.re₁
  set I := fr.dc.fringes st.e₁
  set J := fr.dc.fringes st.e₂
  set xg := xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) st.nm.zpx (J ++ I)
    (renameTo (lLegs (J ++ I)) st.nm.zLx)
  set yg := ygTree Kt (J ++ I) (intervalLegs J ++ st.nm.zpy) st.nm.zLy
  have hnd : ([nx, ny] ++ fr'.corners).Nodup := st.corners.nodup_iff.mp st.cornersNodup
  have hxy : nx ≠ ny := by
    intro e; simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl e)
  have hJIl : ∀ f ∈ J ++ I, f.2.leaves = [] := fun f hf =>
    (List.mem_append.mp hf).elim (st.fringe_leaves st.e₂ f) (st.fringe_leaves st.e₁ f)
  let Td : (ℕ → ℕ) → (ℕ → ℕ) → ℂ := fun κ ℓ' =>
    ((st.Tx.rerootIn st.m (.leaf nx)).substAt nx xg).val (Kt.strand false) (κ st.m) κ ℓ'
  let Vr : (ℕ → ℕ) → (ℕ → ℕ) → ℂ := fun κ ℓ' =>
    (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod *
      (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod
  refine bb_value hH hn I J goodI goodJ hI hJI hndR hmateR hmateL st.nm nx ny st.Kc st.corners st.cornersNodup
    st.ltr_old st.legs st.legsNodup st.zI_legs st.zJ_legs st.zI_dims st.zJ_dims m₁ m₂
    (fun κ ℓ c => st.Tx.val (Kt.strand false) c κ ℓ)
    (fun κ ℓ c => st.Tu.val (Kt.strand true) c κ ℓ)
    (fun κ ℓ => (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
      (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ)
    (fun κ ℓ'' => Td κ ℓ'' * Vr κ ℓ'' *
      (∑ c : Fin Kt.q, st.Tu.val (Kt.strand true) c.val κ ℓ'' * yg.val (Kt.strand true) c.val κ ℓ'') *
      (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
        (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ''))) ?_ ?_ ?_
  · -- the old integrand at the two corner colours
    intro κ ℓ _ _ a b
    have hκ₂ : ∀ k, k ≠ nx → k ≠ ny → Function.update (Function.update κ nx a.val) ny b.val k = κ k :=
      fun k h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hx2 : Function.update (Function.update κ nx a.val) ny b.val nx = a.val := by
      rw [Function.update_of_ne hxy, Function.update_self]
    have hy2 : Function.update (Function.update κ nx a.val) ny b.val ny = b.val := Function.update_self _ _ _
    have vx : fr.dc.vertexVal Kt ⟨st.re₂, st.dsx, st.Tx⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Tx.val (Kt.strand false) a.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_re₂]
      rw [hx2]
      exact CTree.val_congr_colours _ _ _ fun k hk =>
        hκ₂ k (fun e => st.mark_x.2.2.1 (show nx ∈ st.Tx.leaves from e ▸ hk))
          (fun e => st.mark_x.2.2.2 (show ny ∈ st.Tx.leaves from e ▸ hk))
    have vu : fr.dc.vertexVal Kt ⟨st.re₁, st.dsu, st.Tu⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        st.Tu.val (Kt.strand true) b.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_re₁]
      rw [hy2]
      exact CTree.val_colours_of_leaves_nil _ st.leaves_u _ _ _ _
    have vrest : (st.restV.map fun v => fr.dc.vertexVal Kt v
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ).prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal]
      rw [hκ₂ _ h.2.1 h.2.2.1]
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ₂ k (h.1 k hk).1 (h.1 k hk).2
    have brest : (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ)).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨fringeMat_colours _ (st.fringe_leaves e) _ _ _, rfl, ?_⟩
      have h := st.rest_host e ⟨L, hL, he⟩
      exact hκ₂ _ h.1 h.2.1
    have hB : Matrix.trace (fr.dc.hostWord Kt [st.e₁, st.e₂]
        (Function.update (Function.update κ nx a.val) ny b.val) ℓ) =
        Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) := by
      simp only [Deco.hostWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        st.right_e₁, st.right_e₂, st.shore_re₁, st.shore_re₂]
      rw [hx2, hy2, cornerAt_of_lt true b.isLt, cornerAt_of_lt false a.isLt,
        fringeMat_colours _ (st.fringe_leaves st.e₁) _ κ ℓ, fringeMat_colours _ (st.fringe_leaves st.e₂) _ κ ℓ]
      simp only [corner, ite_true, Bool.false_eq_true, ite_false, Fin.eta]
      rw [show fringeMat Kt I κ ℓ * Qc Kt.H b * (fringeMat Kt J κ ℓ * Pc a) =
          (fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) * Pc a by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts, st.blacks, List.map_cons,
      List.prod_cons]
    rw [vx, vu, vrest, hB, brest, st.outer_colours κ ℓ a.val b.val]
    ring
  · -- the intermediate integrand at the new legs
    intro κ ℓ hκ _ ℓ' hℓ'
    have hmq : κ st.m < Kt.q := by
      rw [hκ.2 st.m st.mark_free]
      rcases st.mark_is with h | h
      · rw [h]; simp [markBase, markOne, hm₁]
      · rw [h]; simp [markBase, markOne, markTwo, hm₂]
    have vd : Td κ ℓ' = ∑ c : Fin Kt.q, st.Tx.val (Kt.strand false) c.val κ ℓ * xg.val (Kt.strand false) c.val κ ℓ' := by
      simp only [Td]
      rw [detach_val hmate st.Tx xg st.m nx hwf st.mark_x.1 st.mark_x.2.1 st.mark_x.2.2.1
        (by rw [xgTree_leaves _ _ _ _ _ hJIl]; simp) κ ℓ' hmq]
      refine Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_x n hn')
    have vrest : (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname']
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (h.2.2.2 n hn').1
    have brest : (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, by rw [st.shore', st.right'], by
        rw [st.cname', st.right']⟩
      rw [st.fringes_rest e ⟨L, hL, he⟩]
      exact fringeMat_congr_legs _ _ fun n hn' => hℓ' n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').1
    have vu : ∀ c : ℕ, st.Tu.val (Kt.strand true) c κ ℓ' = st.Tu.val (Kt.strand true) c κ ℓ := fun c =>
      CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_u n hn')
    rw [vd]
    simp only [Vr, vrest, brest, vu, st.old_fresh κ ℓ ℓ' hℓ']
    ring
  · -- the new integrand: the detached hub and the closed tree of `u` summed in the content
    intro κ ℓ'
    have hT : ∀ ℓ'', Visits (fr'.ldim Kt) st.Kc ℓ' ℓ'' → Td κ ℓ'' = Td κ ℓ' := by
      intro ℓ'' hv
      simp only [Td]
      exact CTree.val_congr_legs _ _ _ fun n hn' => hv.2 n (st.tree_legs n hn')
    have hV : ∀ ℓ'', Visits (fr'.ldim Kt) st.Kc ℓ' ℓ'' → Vr κ ℓ'' = Vr κ ℓ' := by
      intro ℓ'' hv
      have agree : ∀ n, n ∉ st.Kc → ℓ'' n = ℓ' n := hv.2
      simp only [Vr]
      congr 1
      · congr 1
        refine List.map_congr_left fun v hv' => ?_
        simp only [Deco.vertexVal]
        exact CTree.val_congr_legs _ _ _ fun n hn' => agree n ((st.rest_verts v hv').2.2.2 n hn').2
      · congr 1
        refine List.map_congr_left fun L hL => ?_
        congr 1
        refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, rfl, rfl⟩
        rw [st.fringes_rest e ⟨L, hL, he⟩]
        exact fringeMat_congr_legs _ _ fun n hn' => agree n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn').2
    have hreg := st.region κ ℓ'
    calc fr'.integrand Kt κ ℓ' = Vr κ ℓ' * (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by
          simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', Vr]
          ring
      _ = sumVars (fr'.ldim Kt) st.Kc (fun ℓ'' => Vr κ ℓ' * Td κ ℓ' *
            ((∑ c : Fin Kt.q, st.Tu.val (Kt.strand true) c.val κ ℓ'' * yg.val (Kt.strand true) c.val κ ℓ'') *
              (fr.regionProd ℓ'' * fr.outerVal Kt κ ℓ'' *
                (joinVal st.nm.zpx st.nm.zpy ℓ'' * joinVal st.nm.zLx st.nm.zLy ℓ'')))) ℓ' := by
          rw [hreg, sumVars_mul_left]
          simp only [Td]
          ring
      _ = _ := by
          refine sumVars_congr_on _ _ _ _ ℓ' fun ℓ'' hv => ?_
          rw [hV ℓ'' hv, hT ℓ'' hv]
          ring

end LPStepYD

end SymPlGH.Decision.Even.Open
