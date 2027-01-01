module

public import SymPlGH.Decision.Even.Open.M2Step
public import SymPlGH.Decision.Even.Open.BBLocal

/-!
# A black bigon between two frames

Lemma 14.9 (the black bigon): the host of a black face of length
two between the vertex `x` (shore `L`) and the vertex `y` (shore `R`), with fringe intervals `I` (along the edge from
`x` to `y`) and `J` (back), is deleted; the graft at `P_x` replaces the corner leaf of `x`, the graft at `Q_y` replaces
the corner leaf of `y`, and the scalar `q⁻¹` is retained.

`bb_pointwise`: at fixed colours of the other names and fixed old legs, the sum over the two corner colours of an
integrand of the form `Tx a · Ty b · Tr(P_a I Q_b J) · Rest` is `q⁻¹` times the sum over the new legs of the integrand
with the grafts; the endpoints enter only through `Tx` and `Ty`, so the identity serves an endpoint that keeps its root
as well as one whose tree is rooted at the corner. `BBStep fr fr'` records the two frames of the move;
`BBStep.value_eq`: the value of `fr` is `q⁻¹` times the value of `fr'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **A black bigon step between two frames** (for Lemma 14.9): the darts `e₁` (from `x` to `y`) and `e₂` (back)
of the bigon with the corners `re₁ = right e₁` (the corner `Q_y`) and `re₂ = right e₂` (the corner `P_x`), the root
trees of `x` and `y` holding these corner leaves, the grafts at their places, the new names of the legs, the locality
of every other factor and the change of the region maps (two indicators joining the new legs). -/
structure BBStep (Kt : OpenKit) (fr fr' : Frame D) where
  e₁ : D
  e₂ : D
  re₁ : D
  re₂ : D
  rx : D
  ry : D
  restB : List (List D)
  restV : List (VRec D)
  dsx : List D
  dsy : List D
  dsx' : List D
  dsy' : List D
  Tx : CTree
  Ty : CTree
  nm : BBNames Kt fr'.ltr (fr.dc.fringes e₁) (fr.dc.fringes e₂)
  verts : fr.verts = ⟨rx, dsx, Tx⟩ :: ⟨ry, dsy, Ty⟩ :: restV
  verts' : fr'.verts = ⟨rx, dsx', Tx.substAt (fr.dc.cname re₂)
      (xgTree (fringeWord ((fr.dc.fringes e₁).map (toFringe Kt))) (intervalLegs (fr.dc.fringes e₁)) nm.zpx
        (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (renameTo (lLegs (fr.dc.fringes e₂ ++ fr.dc.fringes e₁)) nm.zLx))⟩ ::
    ⟨ry, dsy', Ty.substAt (fr.dc.cname re₁)
      (ygTree Kt (fr.dc.fringes e₂ ++ fr.dc.fringes e₁) (intervalLegs (fr.dc.fringes e₂) ++ nm.zpy) nm.zLy)⟩ ::
    restV
  blacks : fr.blacks = [e₁, e₂] :: restB
  blacks' : fr'.blacks = restB
  right_e₁ : fr.dc.right e₁ = re₁
  right_e₂ : fr.dc.right e₂ = re₂
  shore_re₁ : fr.dc.shore re₁ = true
  shore_re₂ : fr.dc.shore re₂ = false
  shore_rx : fr.dc.shore rx = false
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
  -- the two corner names are leaves of the trees of `x` and `y` only
  leaf_x : fr.dc.cname re₂ ∈ Tx.leaves ∧ Tx.leaves.Nodup ∧ fr.dc.cname re₁ ∉ Tx.leaves
  leaf_y : fr.dc.cname re₁ ∈ Ty.leaves ∧ Ty.leaves.Nodup ∧ fr.dc.cname re₂ ∉ Ty.leaves
  root_names : fr.dc.cname rx ≠ fr.dc.cname re₂ ∧ fr.dc.cname rx ≠ fr.dc.cname re₁ ∧
    fr.dc.cname ry ≠ fr.dc.cname re₂ ∧ fr.dc.cname ry ≠ fr.dc.cname re₁
  rx_corner : fr.dc.cname rx ∈ fr'.corners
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
      fr.regionProd ℓ * fr.outerVal Kt κ ℓ * (joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ')

/-- If no fringe has leaves, the tree `xgTree` has no leaves. -/
theorem xgTree_leaves (WI : Word) (zI zpx : List ℕ) (fs : List (Bool × CTree)) (ρ : ℕ → ℕ)
    (h : ∀ f ∈ fs, f.2.leaves = []) : (xgTree WI zI zpx fs ρ).leaves = [] := by
  simp only [xgTree, xgCopy, CTree.leaves, CForest.leaves_ofList, List.flatMap_eq_nil_iff, List.mem_map]
  rintro t ⟨f, hf, rfl⟩
  rw [CTree.leaves_mapLegs]
  exact h f (List.mem_of_mem_filter hf)

/-- If no fringe has leaves, the tree `ygTree` has no leaves. -/
theorem ygTree_leaves (Kt : OpenKit) : ∀ (fs : List (Bool × CTree)) (zs zLs : List ℕ),
    (∀ f ∈ fs, f.2.leaves = []) → (ygTree Kt fs zs zLs).leaves = []
  | [], _, _, _ => rfl
  | f :: fs, zs, zLs, h => by
      have hrest := ygTree_leaves Kt fs (zs.drop f.2.legs.length) zLs fun g hg => h g (List.mem_cons_of_mem f hg)
      have hrest' := ygTree_leaves Kt fs (zs.drop f.2.legs.length) (zLs.drop f.2.legs.length)
        fun g hg => h g (List.mem_cons_of_mem f hg)
      by_cases hs : f.1
      · simp only [ygTree, hs, ↓reduceIte, CTree.leaves, CForest.leaves, CTree.leaves_mapLegs,
          h f List.mem_cons_self, hrest, List.append_nil]
      · simp only [ygTree, hs, Bool.false_eq_true, ↓reduceIte, CTree.leaves, hrest']

/-- **The pointwise identity of a black bigon** (Lemma 14.9: the absorption recursion on `Tr(P_i I Q_j J)`
uses the corner law to pass a corner, `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to graft at the two
roots, and `Tr(P_k Q_c) = q^{-1}` at the end): if the old integrand at the colours `a`, `b` of the two corner
names is `Tx a · Ty b · Tr(P_a I Q_b J) · Rest`, and the new integrand reads, at the new legs,
`(Σ_c Tx c · xg c) (Σ_c Ty c · yg c) · Rest` times the two indicators joining the new legs, then the sum over
the two corner colours of the old integrand is `q⁻¹` times the sum over the new legs of the new
one. The two endpoints enter
only through `Tx` and `Ty`: a root tree read with its corner leaf at the colour, or a tree rooted at the corner. -/
theorem bb_pointwise (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    {ltr : ℕ → Letter} (I J : List (Bool × CTree)) (goodI : GoodFringes Kt letters I)
    (goodJ : GoodFringes Kt letters J) (hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) (I.map (toFringe Kt)))
    (hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true) ((J ++ I).map (toFringe Kt)))
    (hndR : ∀ f ∈ J ++ I, f.1 = true → f.2.legs.Nodup)
    (hmateR : ∀ f ∈ J ++ I, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false),
      ∀ j i a b, Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a)
    (hmateL : ∀ x ∈ fringeWord (I.map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a)
    (nm : BBNames Kt ltr I J) (κ ℓ : ℕ → ℕ)
    (vI : Valid Kt.dim (fringeWord (I.map (toFringe Kt))) ((intervalLegs I).map ℓ))
    (vJ : Valid Kt.dim (fringeWord (J.map (toFringe Kt))) ((intervalLegs J).map ℓ))
    (nx ny : ℕ) (Tx Ty : ℕ → ℂ) (Rest : ℂ) (Iold Inew : (ℕ → ℕ) → ℂ)
    (hold : ∀ a b : Fin Kt.q, Iold (Function.update (Function.update κ nx a.val) ny b.val) =
      Tx a.val * Ty b.val * Matrix.trace (Pc a * fringeMat Kt I κ ℓ * Qc Kt.H b * fringeMat Kt J κ ℓ) * Rest)
    (hnew : ∀ ℓ', (∀ n, n ∉ nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy → ℓ' n = ℓ n) →
      Inew ℓ' =
        (∑ c : Fin Kt.q, Tx c.val * (xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) nm.zpx (J ++ I)
          (renameTo (lLegs (J ++ I)) nm.zLx)).val (Kt.strand false) c.val κ ℓ') *
        (∑ c : Fin Kt.q, Ty c.val *
          (ygTree Kt (J ++ I) (intervalLegs J ++ nm.zpy) nm.zLy).val (Kt.strand true) c.val κ ℓ') * Rest *
        (joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ')) :
    sumVars (fun _ => Kt.q) [nx, ny] Iold κ =
      sumVars (fun n => Kt.dim (ltr n).1) (nm.zpx ++ nm.zpy ++ nm.zLx ++ nm.zLy) (fun ℓ' => (Kt.q : ℂ)⁻¹ * Inew ℓ') ℓ := by
  set xg := xgTree (fringeWord (I.map (toFringe Kt))) (intervalLegs I) nm.zpx (J ++ I)
    (renameTo (lLegs (J ++ I)) nm.zLx)
  set yg := ygTree Kt (J ++ I) (intervalLegs J ++ nm.zpy) nm.zLy
  simp only [sumVars]
  rw [sumVars_congr_on _ _ _ _ ℓ fun ℓ' hv' => by rw [hnew ℓ' hv'.2]]
  have expand : ∀ ℓ' : ℕ → ℕ, (Kt.q : ℂ)⁻¹ *
      ((∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ') *
        (∑ c : Fin Kt.q, Ty c.val * yg.val (Kt.strand true) c.val κ ℓ') * Rest *
        (joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ')) =
      ∑ a : Fin Kt.q, ∑ b : Fin Kt.q, ((Kt.q : ℂ)⁻¹ * Tx a.val * Ty b.val * Rest) *
        (xg.val (Kt.strand false) a.val κ ℓ' * yg.val (Kt.strand true) b.val κ ℓ' *
          joinVal nm.zpx nm.zpy ℓ' * joinVal nm.zLx nm.zLy ℓ') := by
    intro ℓ'
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [sumVars_congr _ _ _ _ _ expand, sumVars_fin_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumVars_fin_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hold a b, sumVars_mul_left, trace_BB_named hH hn I J goodI goodJ hI hJI hndR hmateR hmateL nm a b κ ℓ vI vJ]
  ring

namespace BBStep

variable {fr fr' : Frame D} (st : BBStep Kt fr fr')

/-- **A black bigon multiplies the value by `q⁻¹`** (Lemma 14.9: the trace ends with
`Tr(P_k Q_c) = q^{-1}`). -/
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
  have hrxq : κ (fr.dc.cname st.rx) < Kt.q := hκ.1 _ st.rx_corner
  have hryq : κ (fr.dc.cname st.ry) < Kt.q := hκ.1 _ st.ry_corner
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
  -- the factors read neither the two corner names nor the new legs
  -- the rest of the integrand
  set Rest : ℂ := (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
    (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ
  set Tx : ℕ → ℂ := fun c => st.Tx.val (Kt.strand false) (κ (fr.dc.cname st.rx)) (Function.update κ nx c) ℓ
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
    have vx : fr.dc.vertexVal Kt ⟨st.rx, st.dsx, st.Tx⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        Tx a.val := by
      simp only [Deco.vertexVal, st.shore_rx, Tx]
      rw [hκ₂ _ st.root_names.1 st.root_names.2.1]
      exact CTree.val_update_of_not_mem ny b.val st.Tx st.leaf_x.2.2 _ _ ℓ
    have vy : fr.dc.vertexVal Kt ⟨st.ry, st.dsy, st.Ty⟩ (Function.update (Function.update κ nx a.val) ny b.val) ℓ =
        Ty b.val := by
      simp only [Deco.vertexVal, st.shore_ry, Ty]
      rw [hκ₂ _ st.root_names.2.2.1 st.root_names.2.2.2, Function.update_comm hxy]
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
    have vx : fr'.dc.vertexVal Kt ⟨st.rx, st.dsx', st.Tx.substAt nx xg⟩ κ ℓ' =
        ∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ' := by
      simp only [Deco.vertexVal, st.shore', st.cname', st.shore_rx]
      rw [CTree.val_substAt nx xg (by rw [xgTree_leaves _ _ _ _ _ hJIl]; simp) st.Tx st.leaf_x.1 st.leaf_x.2.1 _ hrxq]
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
    have hreg := st.region κ ℓ ℓ' hℓ'
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', List.map_cons,
      List.prod_cons]
    rw [vx, vy, vrest, brest]
    calc _ = (∑ c : Fin Kt.q, Tx c.val * xg.val (Kt.strand false) c.val κ ℓ') *
          (∑ c : Fin Kt.q, Ty c.val * yg.val (Kt.strand true) c.val κ ℓ') *
          (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
          (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod *
          (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by ring
      _ = _ := by rw [hreg]; simp only [Rest]; ring
  exact bb_pointwise hH hn I J goodI goodJ hI hJI hndR hmateR hmateL st.nm κ ℓ vI vJ nx ny Tx Ty Rest _ _ hold hnew

end BBStep

end SymPlGH.Decision.Even.Open
