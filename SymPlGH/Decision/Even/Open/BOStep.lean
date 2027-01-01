module

public import SymPlGH.Decision.Even.Open.BBStep

/-!
# The outer black bigon with a detached endpoint

Lemma 14.9 (the same calculation applies if the exterior connects two boundary points to each
other, and a marked tree is retained) and Theorem 42.1 (BO; a detached marked tree is retained). When the
endpoint `x` (shore `L`) of an outer black bigon has degree two, its side of the bigon is `x` alone: `x` carries a mark
`m`, its only black corner is the corner `P_x` of the bigon, and after the move `x` is a detached tree rooted at its
mark. Its root tree, rooted at `P_x`, is re-rooted at the mark with the leaf `P_x` at the old root (`CTree.rerootIn`),
and the graft at `P_x` replaces that leaf.

* `CTree.leaves_rerootIn`: the leaves of a re-rooted tree;
* `detach_val`: the detached tree at the colour of its mark is the sum over the colour of `P_x` of the old root tree at
  that colour times the graft;
* `BODetach`, `BODetach.value_eq`: the value of the frame before is `q⁻¹` times the value of the frame after, by
  `bb_pointwise` with the root tree of `x` read at the colour of its root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

/-- **The leaves of a re-rooted tree**: the leaves after the new root leaf, the leaves of the attached tree, the leaves
before the new root leaf. -/
theorem CTree.leaves_rerootIn (k : ℕ) (H t : CTree) (hk : k ∈ t.leaves) :
    ∃ P Q, t.leaves = P ++ k :: Q ∧ (t.rerootIn k H).leaves = Q ++ H.leaves ++ P := by
  obtain ⟨P, Q, e₁, e₂⟩ := CTree.items_rerootIn k H t hk
  refine ⟨P.filterMap Sum.getRight?, Q.filterMap Sum.getRight?, ?_, ?_⟩
  · rw [CTree.leaves_eq_items, e₁, List.filterMap_append, List.filterMap_cons]
    rfl
  · rw [CTree.leaves_eq_items, e₂, List.filterMap_append, List.filterMap_append, ← CTree.leaves_eq_items]

/-- **The detached tree at its mark**: the root tree `T`, rooted at the corner named `nx`, re-rooted at its leaf `m`
with the leaf `nx` at the old root, and the tree `s` in place of that leaf, reads at the colour of `m` the sum over the
colour of `nx` of `T` at that colour times `s`. -/
theorem detach_val {K : StrandKit} {letters : List ℕ}
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, K.pass (x.1, !x.2) j i a b = K.pass x i j b a)
    (T s : CTree) (m nx : ℕ) (hwf : T.WF K letters)
    (hm : m ∈ T.leaves) (hnd : T.leaves.Nodup) (hnx : nx ∉ T.leaves) (hs : nx ∉ s.leaves) (κ ℓ : ℕ → ℕ)
    (hκ : κ m < K.q) :
    ((T.rerootIn m (.leaf nx)).substAt nx s).val K (κ m) κ ℓ =
      ∑ c : Fin K.q, T.val K c.val κ ℓ * s.val K c.val κ ℓ := by
  have hne : m ≠ nx := fun e => hnx (e ▸ hm)
  obtain ⟨P, Q, e₁, e₂⟩ := CTree.leaves_rerootIn m (.leaf nx) T hm
  have hmem : nx ∈ (T.rerootIn m (.leaf nx)).leaves := by
    rw [e₂]; simp [CTree.leaves]
  have hnd' : (T.rerootIn m (.leaf nx)).leaves.Nodup := by
    rw [e₂]
    rw [e₁] at hnd hnx
    have h1 : (P ++ Q).Nodup := hnd.sublist ((List.Sublist.refl P).append (List.sublist_cons_self m Q))
    have h2 : nx ∉ P ++ Q := fun h => hnx (by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem m h))
    have hp : (Q ++ [nx] ++ P).Perm (nx :: (P ++ Q)) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.trans (List.Perm.of_eq (by simp))
    show (Q ++ [nx] ++ P).Nodup
    exact hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨h2, h1⟩)
  have hH : m ∉ (CTree.leaf nx).leaves := by simp [CTree.leaves, hne]
  have key : ∀ c : Fin K.q,
      (T.rerootIn m (.leaf nx)).val K (κ m) (Function.update κ nx c.val) ℓ = T.val K c.val κ ℓ := by
    intro c
    rw [CTree.val_rerootIn mate m (.leaf nx) hH T hwf hm hnd (κ m) hκ (Function.update κ nx c.val) ℓ]
    rw [Finset.sum_eq_single c (fun p _ hp => by
        have : ¬ p.val = c.val := fun e => hp (Fin.ext e)
        simp [CTree.val, Function.update_self, this]) (by simp)]
    have hupd : Function.update (Function.update κ nx c.val) m (Function.update κ nx c.val m) =
        Function.update κ nx c.val := Function.update_eq_self _ _
    rw [Function.update_of_ne hne] at hupd
    have hleaf : (CTree.leaf nx).val K c.val (Function.update κ nx c.val) ℓ = 1 := by simp [CTree.val]
    rw [hleaf, mul_one, hupd]
    exact CTree.val_update_of_not_mem nx c.val T hnx c.val κ ℓ
  rw [CTree.val_substAt nx s hs _ hmem hnd' (κ m) hκ κ ℓ]
  exact Finset.sum_congr rfl fun c _ => by rw [key c]

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **An outer black bigon with the endpoint `x` detached** (Lemma 14.9, BO; Theorem 42.1): as `BBStep`, with the root
tree of `x` rooted at the corner `P_x` (`re₂`, its only black corner) and carrying the mark `m`; after the move `x` has
no record, and the outer content holds its tree, re-rooted at `m` with the graft at `P_x` (`region`). -/
structure BODetach (Kt : OpenKit) (fr fr' : Frame D) where
  e₁ : D
  e₂ : D
  re₁ : D
  re₂ : D
  ry : D
  m : ℕ
  restB : List (List D)
  restV : List (VRec D)
  dsx : List D
  dsy : List D
  dsy' : List D
  Tx : CTree
  Ty : CTree
  nm : BBNames Kt fr'.ltr (fr.dc.fringes e₁) (fr.dc.fringes e₂)
  verts : fr.verts = ⟨re₂, dsx, Tx⟩ :: ⟨ry, dsy, Ty⟩ :: restV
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
  legs' : fr'.legs = fr.legs ++ (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy)
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  zI_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₁), n ∈ fr.legs
  zJ_legs : ∀ n ∈ intervalLegs (fr.dc.fringes e₂), n ∈ fr.legs
  zI_dims : (intervalLegs (fr.dc.fringes e₁)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))).map Prod.fst
  zJ_dims : (intervalLegs (fr.dc.fringes e₂)).map (fun n => (fr.ltr n).1) =
    (fringeWord ((fr.dc.fringes e₂).map (toFringe Kt))).map Prod.fst
  -- the tree of `x` holds its mark once and neither corner name
  mark_x : m ∈ Tx.leaves ∧ Tx.leaves.Nodup ∧ fr.dc.cname re₂ ∉ Tx.leaves ∧ fr.dc.cname re₁ ∉ Tx.leaves
  mark_is : m = markOne ∨ m = markTwo
  mark_free : m ∉ fr'.corners
  leaf_y : fr.dc.cname re₁ ∈ Ty.leaves ∧ Ty.leaves.Nodup ∧ fr.dc.cname re₂ ∉ Ty.leaves
  root_y : fr.dc.cname ry ≠ fr.dc.cname re₂ ∧ fr.dc.cname ry ≠ fr.dc.cname re₁
  ry_corner : fr.dc.cname ry ∈ fr'.corners
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ restV, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname re₂ ∧ k ≠ fr.dc.cname re₁) ∧
    fr.dc.cname v.root ≠ fr.dc.cname re₂ ∧ fr.dc.cname v.root ≠ fr.dc.cname re₁ ∧
    ∀ n ∈ v.tree.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  rest_host : ∀ e, (∃ L ∈ restB, e ∈ L) →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₂ ∧ fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname re₁ ∧
      ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  legs_x : ∀ n ∈ Tx.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  legs_y : ∀ n ∈ Ty.legs, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy
  outer_colours : ∀ κ ℓ (c c' : ℕ), fr.outerVal Kt (Function.update (Function.update κ (fr.dc.cname re₂) c)
    (fr.dc.cname re₁) c') ℓ = fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
      ((Tx.rerootIn m (.leaf (fr.dc.cname re₂))).substAt (fr.dc.cname re₂)
          (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
            (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx))).val
          (Kt.strand false) (κ m) κ ℓ' *
        (fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ'))

namespace BODetach

variable {fr fr' : Frame D} (st : BODetach Kt fr fr')

/-- **BO with a detached endpoint multiplies the value by `q⁻¹`** (Lemma 14.9: the trace ends with
`Tr(P_k Q_c) = q^{-1}`). -/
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
  have hq : 0 < Kt.q := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  set nx := fr.dc.cname st.re₂
  set ny := fr.dc.cname st.re₁
  set I := fr.dc.fringes st.e₁
  set J := fr.dc.fringes st.e₂
  set fresh := st.nm.zpx ++ st.nm.zpy ++ st.nm.zLx ++ st.nm.zLy
  unfold Frame.value
  rw [← sumVars_mul_left]
  simp only [← sumVars_mul_left]
  rw [st.legs']
  refine sumVars_surgery Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr'.corners [nx, ny] fr.legs fresh
    st.corners st.cornersNodup (fun n hn' => by simp only [Frame.ldim, st.ltr_old n hn'])
    (fr.integrand Kt) (fun κ ℓ => (Kt.q : ℂ)⁻¹ * fr'.integrand Kt κ ℓ) (markBase m₁ m₂) (fun _ => 0) ?_
  intro κ ℓ hκ hℓ
  have hnd : ([nx, ny] ++ fr'.corners).Nodup := st.corners.nodup_iff.mp st.cornersNodup
  have hxy : nx ≠ ny := by
    intro e; simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl e)
  have hryq : κ (fr.dc.cname st.ry) < Kt.q := hκ.1 _ st.ry_corner
  -- the colour of the mark
  have hmq : κ st.m < Kt.q := by
    rw [hκ.2 st.m st.mark_free]
    rcases st.mark_is with h | h
    · rw [h]; simp [markBase, markOne, hm₁]
    · rw [h]; simp [markBase, markOne, markTwo, hm₂]
  -- the validity of the old legs of the two intervals
  have valid_of : ∀ (ns : List ℕ) (w : Word), ns.map (fun n => (fr.ltr n).1) = w.map Prod.fst →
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
  have vI := valid_of _ _ st.zI_dims st.zI_legs
  have vJ := valid_of _ _ st.zJ_dims st.zJ_legs
  -- the rest of the integrand
  set Rest : ℂ := (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
    (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ
  set Tx : ℕ → ℂ := fun c => st.Tx.val (Kt.strand false) c κ ℓ
  set Ty : ℕ → ℂ := fun c => st.Ty.val (Kt.strand true) (κ (fr.dc.cname st.ry)) (Function.update κ ny c) ℓ
  -- the old integrand at the two corner colours
  have hold : ∀ a b : Fin Kt.q, fr.integrand Kt (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
      Tx a.val * Ty b.val * Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) * Rest := by
    intro a b
    have hκ₂ : ∀ k, k ≠ nx → k ≠ ny → Function.update (Function.update κ nx a.val) ny b.val k = κ k :=
      fun k h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hx2 : Function.update (Function.update κ nx a.val) ny b.val nx = a.val := by
      rw [Function.update_of_ne hxy, Function.update_self]
    have hy2 : Function.update (Function.update κ nx a.val) ny b.val ny = b.val := Function.update_self _ _ _
    have vx : fr.dc.vertexVal Kt ⟨st.re₂, st.dsx, st.Tx⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        Tx a.val := by
      simp only [Deco.vertexVal, st.shore_re₂, Tx]
      rw [hx2]
      exact CTree.val_congr_colours _ _ _ fun k hk =>
        hκ₂ k (fun e => st.mark_x.2.2.1 (show nx ∈ st.Tx.leaves from e ▸ hk))
          (fun e => st.mark_x.2.2.2 (show ny ∈ st.Tx.leaves from e ▸ hk))
    have vy : fr.dc.vertexVal Kt ⟨st.ry, st.dsy, st.Ty⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        Ty b.val := by
      simp only [Deco.vertexVal, st.shore_ry, Ty]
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
    simp only [Rest]
    ring
  -- the new integrand at the new legs
  set xg := xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) st.nm.zpx (J ++ I)
    (renameTo (lLegs (J ++ I)) st.nm.zLx)
  set yg := ygTree Kt (J ++ I) (intervalLegs J ++ st.nm.zpy) st.nm.zLy
  have hJIl : ∀ f ∈ J ++ I, f.2.leaves = [] := fun f hf =>
    (List.mem_append.mp hf).elim (st.fringe_leaves st.e₂ f) (st.fringe_leaves st.e₁ f)
  have hnew : ∀ ℓ', (∀ n, n ∉ fresh → ℓ' n = ℓ n) →
      fr'.integrand Kt κ ℓ' =
        (∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ') *
          (∑ c : Fin Kt.q, Ty c.val * yg.val (Kt.strand true) c.val κ ℓ') * Rest *
          (joinVal st.nm.zpx st.nm.zpy ℓ' * joinVal st.nm.zLx st.nm.zLy ℓ') := by
    intro ℓ' hℓ'
    have vx : ((st.Tx.rerootIn st.m (.leaf nx)).substAt nx xg).val (Kt.strand false) (κ st.m) κ ℓ' =
        ∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ' := by
      rw [detach_val hmate st.Tx xg st.m nx hwf st.mark_x.1 st.mark_x.2.1 st.mark_x.2.2.1
        (by rw [xgTree_leaves _ _ _ _ _ hJIl]; simp) κ ℓ' hmq]
      refine Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_x n hn')
    have vy : fr'.dc.vertexVal Kt ⟨st.ry, st.dsy', st.Ty.substAt ny yg⟩ κ ℓ' =
        ∑ c : Fin Kt.q, Ty c.val * yg.val (Kt.strand true) c.val κ ℓ' := by
      simp only [Deco.vertexVal, st.shore', st.cname', st.shore_ry]
      rw [CTree.val_substAt ny yg (by rw [ygTree_leaves Kt _ _ _ hJIl]; simp) st.Ty st.leaf_y.1 st.leaf_y.2.1 _ hryq]
      refine Finset.sum_congr rfl fun c _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (st.legs_y n hn')
    have vrest : (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname']
      exact CTree.val_congr_legs _ _ _ fun n hn' => hℓ' n (h.2.2.2 n hn')
    have brest : (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      congr 1
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨?_, by rw [st.shore', st.right'], by
        rw [st.cname', st.right']⟩
      rw [st.fringes_rest e ⟨L, hL, he⟩]
      exact fringeMat_congr_legs _ _ fun n hn' => hℓ' n ((st.rest_host e ⟨L, hL, he⟩).2.2 n hn')
    have hreg : fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' =
        (∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ') *
          (fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal st.nm.zpx st.nm.zpy ℓ' * joinVal st.nm.zLx st.nm.zLy ℓ')) := by
      rw [← vx]; exact st.region κ ℓ ℓ' hℓ'
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', List.map_cons,
      List.prod_cons]
    rw [vy, vrest, brest]
    calc _ = (∑ c : Fin Kt.q, Ty c.val * yg.val (Kt.strand true) c.val κ ℓ') *
          (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
          (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod *
          (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by ring
      _ = _ := by rw [hreg]; simp only [Rest]; ring
  exact bb_pointwise hH hn I J goodI goodJ hI hJI hndR hmateR hmateL st.nm κ ℓ vI vJ nx ny Tx Ty Rest _ _ hold hnew

end BODetach

end SymPlGH.Decision.Even.Open
