module

public import SymPlGH.Decision.Even.Open.StateBBFrame

/-!
# A black bigon as a step between frames

Lemma 14.9 (the shaded bigon), on the open state: for the data of a black bigon in a state (`BBData`) with
new legs (`BBFresh`), the frame of the state and the frame after the move moved back to the original darts form a step
of a black bigon (`BBData.step`), so that the move divides the value by `q` (`OState.value_bbNext`). The merged region
map of the two opposite faces reads their old maps and the two cups joining the new legs (`bb_region_inner` through
the readings `bb_readings`, `BBData.readings`); the legs of the grafts are the old legs of the intervals and the new
legs (`xgTree_legs`, `ygTree_legs`); the outer content reads no colour of a black corner
(`StateInv.outerVal_update`). The fields of the step that read one part of the data are proved for that part: the
names and the legs of the black faces (`BBBase.step_corners`, `BBBase.rest_host`), of an end of degree at least four
(`BBXBig.names_x`, `BBXBig.leaf_x`, `BBYBig.names_y`, `BBYBig.leaf_y`) and of the other records
(`BBEnds.rest_verts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

/-! ### The legs of the grafts -/

/-- The legs of the grafted first tree are its inner legs, the renamed left legs and the reversed
    outer legs. -/
theorem xgTree_legs (WI : Word) (zI zpx : List ℕ) (fs : List (Bool × CTree)) (zLx : List ℕ)
    (hnd : (lLegs fs).Nodup) (hlen : (lLegs fs).length = zLx.length) :
    (xgTree WI zI zpx fs (renameTo (lLegs fs) zLx)).legs = zI ++ (zLx ++ zpx.reverse) := by
  simp only [xgTree, xgCopy, CTree.legs, CForest.legs_ofList, List.flatMap_map, CTree.legs_mapLegs]
  rw [← List.map_flatMap, show (lFringes fs).flatMap (fun f => f.2.legs) = lLegs fs from rfl,
    map_renameTo _ _ hnd hlen]

/-- The legs of the grafted second tree are its interval legs and the reversed left legs. -/
theorem ygTree_legs (Kt : OpenKit) : ∀ (fs : List (Bool × CTree)) (zs zLs : List ℕ),
    (∀ f ∈ fs, f.2.legs.Nodup) → zs.length = (intervalLegs fs).length → zLs.length = (lLegs fs).length →
    (ygTree Kt fs zs zLs).legs = zs ++ zLs.reverse
  | [], zs, zLs, _, hz, hL => by
      have hz' : zs = [] := List.length_eq_zero_iff.mp (by simpa [intervalLegs] using hz)
      have hL' : zLs = [] := List.length_eq_zero_iff.mp (by simpa [lLegs, lFringes, intervalLegs] using hL)
      subst hz'
      subst hL'
      rfl
  | f :: fs, zs, zLs, hnd, hz, hL => by
      have hzf : zs.length = f.2.legs.length + (intervalLegs fs).length := by
        rw [hz, intervalLegs_cons, List.length_append]
      have hnd' : ∀ g ∈ fs, g.2.legs.Nodup := fun g hg => hnd g (List.mem_cons_of_mem _ hg)
      have htake : f.2.legs.length = (zs.take f.2.legs.length).length := by
        rw [List.length_take]; omega
      by_cases hs : f.1
      · have hL' : zLs.length = (lLegs fs).length := by rw [hL, lLegs_cons_true f fs hs]
        simp only [ygTree, hs, ↓reduceIte, CTree.legs, CForest.legs, CTree.legs_mapLegs, List.append_nil]
        rw [map_renameTo _ _ (hnd f List.mem_cons_self) htake,
          ygTree_legs Kt fs (zs.drop f.2.legs.length) zLs hnd' (by rw [List.length_drop]; omega) hL',
          ← List.append_assoc, List.take_append_drop]
      · have hs' : f.1 = false := by simpa using hs
        have hLf : zLs.length = f.2.legs.length + (lLegs fs).length := by
          rw [hL, lLegs_cons_false f fs hs', List.length_append]
        simp only [ygTree, hs, Bool.false_eq_true, ↓reduceIte, CTree.legs]
        rw [ygTree_legs Kt fs (zs.drop f.2.legs.length) (zLs.drop f.2.legs.length) hnd'
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), List.append_assoc,
          ← List.reverse_append, List.take_append_drop, ← List.append_assoc, List.take_append_drop]

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Runs of a listed face -/

/-- A cycle list ending with `y` turned to start at `y`. -/
theorem IsCycleList.last_first {α : Type} {p : Equiv.Perm α} {x y : α} {L : List α}
    (h : IsCycleList p (x :: L ++ [y])) : IsCycleList p (y :: x :: L) := by
  have turned := h.rotate (x :: L).length
  rw [List.rotate_append_length_eq, List.singleton_append] at turned
  exact turned

/-- **The pairs of the run before the last dart of a cycle list are steps of the permutation.** -/
theorem IsCycleList.run_pairs {α : Type} {p : Equiv.Perm α} {x y : α} {L : List α}
    (h : IsCycleList p (x :: L ++ [y])) : ∀ pr ∈ pairsOf x L, p pr.2 = pr.1 := by
  intro pr hpr
  refine pairsOf_step h.last_first pr ?_
  simp only [pairsOf]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpr)

/-- The last dart of the run is moved to the last dart of the cycle list. -/
theorem IsCycleList.run_last {α : Type} {p : Equiv.Perm α} {x y : α} {L : List α}
    (h : IsCycleList p (x :: L ++ [y])) : p ((x :: L).getLast (List.cons_ne_nil x L)) = y := by
  have h' := h.last_first.apply_getLast
  rw [List.getLast_cons (List.cons_ne_nil x L)] at h'
  exact h'

/-! ### The outer content and the colours of black corners -/

section Outer

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The outer content does not read the colours of black corners**: its trees read only the colours of the marks. -/
theorem StateInv.outerVal_update {x y : D} (hx : st.black x = true) (hy : st.black y = true) (κ ℓ : ℕ → ℕ)
    (c c' : ℕ) : st.frame.outerVal Kt (Function.update (Function.update κ (st.cname x) c) (st.cname y) c') ℓ =
      st.frame.outerVal Kt κ ℓ := by
  show (st.pieces.map fun P => pieceVal Kt P (Function.update (Function.update κ (st.cname x) c) (st.cname y) c')
      ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ) =
    (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * st.outerMap ((itemLegs st.frame.outerReading).map ℓ)
  congr 2
  refine List.map_congr_left fun P hP => ?_
  cases P with
  | face L => rfl
  | tree m t =>
    obtain ⟨hm, hleaves, -⟩ := inv.piece_ok m t hP
    have kk : ∀ k, (k = markOne ∨ k = markTwo) →
        Function.update (Function.update κ (st.cname x) c) (st.cname y) c' k = κ k := by
      intro k hk
      have n₁ : k ≠ st.cname y := by
        rcases hk with rfl | rfl
        · exact fun e => (inv.cname_mark y hy).1 e.symm
        · exact fun e => (inv.cname_mark y hy).2 e.symm
      have n₂ : k ≠ st.cname x := by
        rcases hk with rfl | rfl
        · exact fun e => (inv.cname_mark x hx).1 e.symm
        · exact fun e => (inv.cname_mark x hx).2 e.symm
      rw [Function.update_of_ne n₁, Function.update_of_ne n₂]
    show t.val (Kt.strand false) _ _ ℓ = t.val (Kt.strand false) (κ m) κ ℓ
    rw [kk m hm]
    exact CTree.val_congr_colours t _ ℓ fun k hk => kk k (hleaves k hk)

end Outer


/-! ### The change of the decorations -/

/-- **The change of the decorations at a black bigon** (`BBChange`): the white corners `h₁` of `y` and `h₂` of `x` read
the grafts between the old corners. -/
def OState.bbChange (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (hne : st.bbH₁ pl ≠ st.bbH₂ pl) :
    BBChange st.deco (st.bbDeco pl Kt) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  h₁ := st.bbH₁ pl
  h₂ := st.bbH₂ pl
  ygItems := (st.bbYg pl Kt).items
  xgItems := (st.bbXg pl Kt).items
  right' := rfl
  fringes_keep := fun _ _ _ => rfl
  seg_keep := fun d h₁ h₂ => by
    show st.bbSeg pl Kt d = st.seg d
    unfold OState.bbSeg
    rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
  seg_h₁ := by
    show st.bbSeg pl Kt (st.bbH₁ pl) = _
    unfold OState.bbSeg
    rw [Function.update_of_ne hne, Function.update_self]
    rfl
  seg_h₂ := by
    show st.bbSeg pl Kt (st.bbH₂ pl) = _
    unfold OState.bbSeg
    rw [Function.update_self]
    rfl

/-- **The region condition of a black bigon**: after the move on the cut `K` with the inner white faces `ws`, the outer
pieces `ps` and the outer map `om`, the regions read the old regions and the two cups joining the new legs. -/
def OState.BBRegionCond (st : OState D) (pl : BBPlan D) (Kt : OpenKit) (K : OpenCut st.S st.C)
    (ws : List (WRec D)) (ps : List (Piece D)) (om : List ℕ → ℂ) : Prop :=
  ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ n, n ∉ pl.fresh → ℓ' n = ℓ n) →
    (st.frameD K (st.bbDataG pl Kt K ws ps om)).regionProd ℓ' *
        (st.frameD K (st.bbDataG pl Kt K ws ps om)).outerVal Kt κ ℓ' =
      st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ * (joinVal pl.zpx pl.zpy ℓ' * joinVal pl.zLx pl.zLy ℓ')

section StepBase

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBBase st pl)

include dat in
/-- The bigon lies among the black faces, its darts are black-face darts. -/
theorem BBBase.bigon_flat : pl.e₁ ∈ st.blacks.flatten ∧ st.bbE₂ pl ∈ st.blacks.flatten :=
  ⟨List.mem_flatten.mpr ⟨_, dat.memB, List.mem_cons_self⟩,
    List.mem_flatten.mpr ⟨_, dat.memB, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

include inv dat in
/-- **The names of the corners at the ends of the bigon are distinct**: the corners lie on different shores. -/
theorem BBBase.names_re : st.cname (st.bbRe₂ pl) ≠ st.cname (st.bbRe₁ pl) := fun e => by
  have s := dat.shore_re₂ inv
  rw [inv.cname_inj _ _ (dat.black_re₂ inv) (dat.black_re₁ inv) e, dat.shore_re₁] at s
  exact absurd s (by decide)

include inv dat in
/-- The white corners of `y` in `W₁` and of `x` in `W₂` are distinct: they lie on different shores. -/
theorem BBBase.h_ne : st.bbH₁ pl ≠ st.bbH₂ pl := fun e => by
  have s := dat.shore_h₁
  rw [e, dat.shore_h₂ inv] at s
  exact absurd s (by decide)

include inv dat in
/-- The legs of each fringe tree along the bigon are distinct. -/
theorem BBBase.fringe_nodup : ∀ f ∈ st.bbJ pl ++ st.bbI pl, f.2.legs.Nodup := by
  have legsNd : ∀ e ∈ st.blacks.flatten, ∀ f ∈ st.fringes e, f.2.legs.Nodup := fun e he f hf =>
    (List.nodup_flatMap.mp (inv.fringe_legs_ok.1 e he)).1 f hf
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact legsNd _ dat.bigon_flat.2 f h
  · exact legsNd _ dat.bigon_flat.1 f h

include inv dat in
/-- **The legs of the graft at `Q_y`**: the old legs of `J`, the new legs `zpy`, the new legs `zLy` reversed. -/
theorem BBBase.yg_legs (fresh : BBFresh Kt st pl) :
    (st.bbYg pl Kt).legs = intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse :=
  ygTree_legs Kt (st.bbJ pl ++ st.bbI pl) (intervalLegs (st.bbJ pl) ++ pl.zpy) pl.zLy (dat.fringe_nodup inv)
    (by rw [intervalLegs_append, List.length_append, List.length_append, fresh.len_py]) fresh.len_Ly

include inv dat in
/-- **The two corner names of the bigon are summed**, and the others stay summed. -/
theorem BBBase.step_corners : st.corners.Perm ([st.cname (st.bbRe₂ pl), st.cname (st.bbRe₁ pl)] ++
    ((st.corners.erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl)))) := by
  have h₁ : st.cname (st.bbRe₂ pl) ∈ st.corners := inv.cname_mem_corners (dat.black_re₂ inv)
  have h₂ : st.cname (st.bbRe₁ pl) ∈ st.corners.erase (st.cname (st.bbRe₂ pl)) :=
    (List.mem_erase_of_ne fun e => dat.names_re inv e.symm).mpr (inv.cname_mem_corners (dat.black_re₁ inv))
  exact (List.perm_cons_erase h₁).trans ((List.perm_cons_erase h₂).cons _)

include inv dat in
/-- **The host corners of the other black faces** are not the corners of the bigon, and their fringe legs are old. -/
theorem BBBase.rest_host (fresh : BBFresh Kt st pl) : ∀ e, (∃ L ∈ pl.restB, e ∈ L) →
    st.cname (st.S.right e) ≠ st.cname (st.bbRe₂ pl) ∧ st.cname (st.S.right e) ≠ st.cname (st.bbRe₁ pl) ∧
      ∀ n ∈ intervalLegs (st.fringes e), n ∉ pl.fresh := by
  intro e he
  obtain ⟨L, hL, heL⟩ := he
  have eFlat : e ∈ st.blacks.flatten := List.mem_flatten.mpr ⟨L, dat.memRestB hL, heL⟩
  have nB := dat.restB_apart inv hL heL
  have eBlack : st.black (st.S.right e) = true := inv.right_black ⟨L, dat.memRestB hL, heL⟩
  have inv' : Function.Involutive st.S.right := st.C.pairInvolutive
  have hre₂ : st.S.right (st.bbRe₂ pl) = st.bbE₂ pl := inv' (st.bbE₂ pl)
  have hre₁ : st.S.right (st.bbRe₁ pl) = pl.e₁ := inv' pl.e₁
  refine ⟨fun h => nB ?_, fun h => nB ?_, fun n hn => fresh.fresh n (inv.fringe_legs eFlat n hn)⟩
  · have := congrArg st.S.right (inv.cname_inj _ _ eBlack (dat.black_re₂ inv) h)
    rw [inv' e, hre₂] at this
    rw [this]; simp
  · have := congrArg st.S.right (inv.cname_inj _ _ eBlack (dat.black_re₁ inv) h)
    rw [inv' e, hre₁] at this
    rw [this]; simp

include inv in
/-- The old legs of an interval have the dimensions of its word. -/
theorem StateInv.interval_dims (e : D) : (intervalLegs (st.fringes e)).map (fun n => (st.ltr n).1) =
    (fringeWord ((st.fringes e).map (toFringe Kt))).map Prod.fst := by
  have h := congrArg (List.map Prod.fst) (inv.intervalWord_eq e)
  simp only [OState.legWord, List.map_map] at h
  rw [fringeWord_map_toFringe]
  exact h.symm

include inv in
/-- **The fringe laws at a black bigon**, as the value steps of the bigon family ask them: the fringe trees along the
two edges are good, they pass the corners `P` and `Q`, and their letters satisfy the mate law. -/
theorem StateInv.bb_fringe_laws (laws : KitLaws Kt letters decs) :
    GoodFringes Kt letters (st.bbI pl) ∧ GoodFringes Kt letters (st.bbJ pl) ∧
      LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) ((st.bbI pl).map (toFringe Kt)) ∧
      LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true) ((st.bbJ pl ++ st.bbI pl).map (toFringe Kt)) ∧
      (∀ f ∈ st.bbJ pl ++ st.bbI pl, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false), ∀ j i a b,
        Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a) ∧
      ∀ x ∈ fringeWord ((st.bbI pl).map (toFringe Kt)), ∀ j i a b,
        Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a := by
  have ok : ∀ e, ∀ f ∈ st.fringes e, f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1) :=
    fun e f hf => ⟨(inv.fringe_ok e f hf).1, (inv.fringe_ok e f hf).2.1, (inv.fringe_ok e f hf).2.2.2⟩
  have good : ∀ e, GoodFringes Kt letters (st.fringes e) := fun e f hf => ⟨(ok e f hf).1, (ok e f hf).2.1⟩
  have okJI : ∀ f ∈ st.bbJ pl ++ st.bbI pl,
      f.2.leaves = [] ∧ f.2.WF (Kt.strand f.1) letters ∧ f.2.DecsIn (decs f.1) := fun f hf =>
    (List.mem_append.mp hf).elim (ok _ f) (ok _ f)
  have hI : LeavesPassP (H := Kt.H) Kt.dim (Kt.pass false) ((st.bbI pl).map (toFringe Kt)) :=
    leavesPass_of_ok laws false _ (ok pl.e₁)
  have hJI : LeavesOppL (H := Kt.H) Kt.dim (Kt.pass true) ((st.bbJ pl ++ st.bbI pl).map (toFringe Kt)) := by
    have hQ : LeavesPassQ (H := Kt.H) Kt.dim (Kt.pass true) ((st.bbJ pl ++ st.bbI pl).map (toFringe Kt)) :=
      leavesPass_of_ok laws true _ okJI
    intro F hF hs
    have h := hQ F hF
    rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true)] at h
    exact h
  have hmateR : ∀ f ∈ st.bbJ pl ++ st.bbI pl, f.1 = false → ∀ x ∈ f.2.word (Kt.strand false), ∀ j i a b,
      Kt.pass true (x.1, !x.2) j i a b = Kt.pass true x i j b a := by
    intro f hf hs x hx
    obtain ⟨-, hw, hd⟩ := okJI f hf
    rw [hs] at hw hd
    exact laws.mate true x (CTree.onWord_word laws false f.2 hw hd x hx)
  have hmateL : ∀ x ∈ fringeWord ((st.bbI pl).map (toFringe Kt)), ∀ j i a b,
      Kt.pass false (x.1, !x.2) j i a b = Kt.pass false x i j b a := by
    intro x hx
    rw [fringeWord_map_toFringe] at hx
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨-, hw, hd⟩ := ok _ f hf
    exact laws.mate false x (CTree.onWord_word laws f.1 f.2 hw hd x hx)
  exact ⟨good _, good _, hI, hJI, hmateR, hmateL⟩

end StepBase

section StepEnds

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D}

include inv in
/-- **The other records** hold neither corner of the bigon, and their legs are old. -/
theorem BBEnds.rest_verts {recX recY : VRec D} (dat : BBEnds st pl recX recY) (fresh : BBFresh Kt st pl) :
    ∀ v ∈ pl.restV, (∀ k ∈ v.tree.leaves, k ≠ st.cname (st.bbRe₂ pl) ∧ k ≠ st.cname (st.bbRe₁ pl)) ∧
      st.cname v.root ≠ st.cname (st.bbRe₂ pl) ∧ st.cname v.root ≠ st.cname (st.bbRe₁ pl) ∧
      ∀ n ∈ v.tree.legs, n ∉ pl.fresh := by
  intro v hv
  have vMem := dat.memRest hv
  have hr : ∀ z ∈ v.root :: v.ds, z ∈ pl.restV.flatMap fun v => v.root :: v.ds := fun z hz =>
    List.mem_flatMap.mpr ⟨v, hv, hz⟩
  have notRe₂ : st.bbRe₂ pl ∉ v.root :: v.ds := fun h =>
    dat.rest_apart inv (List.mem_append_left _ dat.hasX.2) (hr _ h)
  have notRe₁ : st.bbRe₁ pl ∉ v.root :: v.ds := fun h =>
    dat.rest_apart inv (List.mem_append_right _ dat.hasY.2) (hr _ h)
  refine ⟨fun k hk => ⟨inv.leaf_ne vMem hk (dat.black_re₂ inv) (fun h => notRe₂ (List.mem_cons_of_mem _ h)),
    inv.leaf_ne vMem hk (dat.black_re₁ inv) (fun h => notRe₁ (List.mem_cons_of_mem _ h))⟩, fun e => ?_,
    fun e => ?_, fun n hn => fresh.fresh n (inv.tree_legs vMem n hn)⟩
  · exact notRe₂ (by
      rw [← inv.cname_inj _ _ (inv.root_black vMem) (dat.black_re₂ inv) e]; exact List.mem_cons_self)
  · exact notRe₁ (by
      rw [← inv.cname_inj _ _ (inv.root_black vMem) (dat.black_re₁ inv) e]; exact List.mem_cons_self)

include inv in
/-- **The names at the root of `x`** are not the corner names of the bigon. -/
theorem BBXBig.names_x (dat : BBXBig st pl) :
    st.cname (st.bbRx pl) ≠ st.cname (st.bbRe₂ pl) ∧ st.cname (st.bbRx pl) ≠ st.cname (st.bbRe₁ pl) := by
  have bx : st.black (st.bbRx pl) = true := inv.root_black dat.memX
  obtain ⟨-, -, nx, -, -, -, -, -⟩ := nodup_root_tail3 (dat.cycX inv).nodup
  refine ⟨fun e => nx (inv.cname_inj _ _ bx (dat.black_re₂ inv) e), fun e => ?_⟩
  have s := dat.shore_rx inv
  rw [inv.cname_inj _ _ bx (dat.black_re₁ inv) e, dat.shore_re₁] at s
  exact absurd s (by decide)

include inv in
/-- **The names at the root of `y`** are not the corner names of the bigon. -/
theorem BBYBig.names_y (dat : BBYBig st pl) :
    st.cname (st.bbRy pl) ≠ st.cname (st.bbRe₂ pl) ∧ st.cname (st.bbRy pl) ≠ st.cname (st.bbRe₁ pl) := by
  have bY : st.black (st.bbRy pl) = true := inv.root_black dat.memY
  obtain ⟨-, -, ny, -, -, -, -, -⟩ := nodup_root_tail3 (dat.cycY inv).nodup
  refine ⟨fun e => ?_, fun e => ny (inv.cname_inj _ _ bY (dat.black_re₁ inv) e)⟩
  have s := dat.shore_ry
  rw [inv.cname_inj _ _ bY (dat.black_re₂ inv) e, dat.shore_re₂ inv] at s
  exact absurd s (by decide)

include inv in
/-- **The corner leaves of the tree of `x`.** -/
theorem BBXBig.leaf_x (dat : BBXBig st pl) : st.cname (st.bbRe₂ pl) ∈ pl.Tx.leaves ∧ pl.Tx.leaves.Nodup ∧
    st.cname (st.bbRe₁ pl) ∉ pl.Tx.leaves := by
  have hitems := inv.items _ dat.memX
  refine ⟨?_, (List.nodup_flatMap.mp inv.leaves_nodup).1 _ dat.memX, fun h => ?_⟩
  · rw [CTree.leaves_eq_items, hitems]
    refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname (st.bbRe₂ pl)), List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨st.bbRe₂ pl, by simp, rfl⟩, ?_⟩, rfl⟩
    simp [OState.cornerItems, dat.black_re₂ inv]
  · have hy : st.bbRe₁ pl ∉ pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl] := fun h' => by
      have s := dat.shore_x inv (List.mem_cons_of_mem _ h')
      rw [dat.shore_re₁] at s
      exact absurd s (by decide)
    exact inv.leaf_ne dat.memX h (dat.black_re₁ inv) hy rfl

include inv in
/-- **The corner leaves of the tree of `y`.** -/
theorem BBYBig.leaf_y (dat : BBYBig st pl) : st.cname (st.bbRe₁ pl) ∈ pl.Ty.leaves ∧ pl.Ty.leaves.Nodup ∧
    st.cname (st.bbRe₂ pl) ∉ pl.Ty.leaves := by
  have hitems := inv.items _ dat.memY
  refine ⟨?_, (List.nodup_flatMap.mp inv.leaves_nodup).1 _ dat.memY, fun h => ?_⟩
  · rw [CTree.leaves_eq_items, hitems]
    refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname (st.bbRe₁ pl)), List.mem_flatten.mpr ⟨_,
      List.mem_map.mpr ⟨st.bbRe₁ pl, by simp, rfl⟩, ?_⟩, rfl⟩
    simp [OState.cornerItems, dat.black_re₁ inv]
  · have hx : st.bbRe₂ pl ∉ pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl] := fun h' => by
      have s := dat.shore_y inv (List.mem_cons_of_mem _ h')
      rw [dat.shore_re₂ inv] at s
      exact absurd s (by decide)
    exact inv.leaf_ne dat.memY h (dat.black_re₂ inv) hx rfl

include inv in
/-- The root name of `x` stays summed. -/
theorem BBXBig.rx_corner (dat : BBXBig st pl) :
    st.cname (st.bbRx pl) ∈ (st.corners.erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl)) :=
  (List.mem_erase_of_ne (dat.names_x inv).2).mpr ((List.mem_erase_of_ne (dat.names_x inv).1).mpr
    (inv.cname_mem_corners (inv.root_black dat.memX)))

include inv in
/-- The root name of `y` stays summed. -/
theorem BBYBig.ry_corner (dat : BBYBig st pl) :
    st.cname (st.bbRy pl) ∈ (st.corners.erase (st.cname (st.bbRe₂ pl))).erase (st.cname (st.bbRe₁ pl)) :=
  (List.mem_erase_of_ne (dat.names_y inv).2).mpr ((List.mem_erase_of_ne (dat.names_y inv).1).mpr
    (inv.cname_mem_corners (inv.root_black dat.memY)))

include inv in
/-- The legs of the tree of `x` are old. -/
theorem BBXBig.legs_x (dat : BBXBig st pl) (fresh : BBFresh Kt st pl) : ∀ n ∈ pl.Tx.legs, n ∉ pl.fresh :=
  fun n hn => fresh.fresh n (inv.tree_legs dat.memX n hn)

include inv in
/-- The legs of the tree of `y` are old. -/
theorem BBYBig.legs_y (dat : BBYBig st pl) (fresh : BBFresh Kt st pl) : ∀ n ∈ pl.Ty.legs, n ∉ pl.fresh :=
  fun n hn => fresh.fresh n (inv.tree_legs dat.memY n hn)

end StepEnds

section Step

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBCore st pl)
  {K : OpenCut st.S st.C} (hK : st.BBCut pl K)

include dat in
/-- Both bigon darts lie on black faces. -/
theorem BBCore.bigon_flat : pl.e₁ ∈ st.blacks.flatten ∧ st.bbE₂ pl ∈ st.blacks.flatten := dat.toBase.bigon_flat

include inv dat in
/-- **The names of the corners around the bigon are distinct.** -/
theorem BBCore.names_ne : st.cname (st.bbRe₂ pl) ≠ st.cname (st.bbRe₁ pl) ∧
    st.cname (st.bbRx pl) ≠ st.cname (st.bbRe₂ pl) ∧ st.cname (st.bbRx pl) ≠ st.cname (st.bbRe₁ pl) ∧
    st.cname (st.bbRy pl) ≠ st.cname (st.bbRe₂ pl) ∧ st.cname (st.bbRy pl) ≠ st.cname (st.bbRe₁ pl) :=
  ⟨dat.toBase.names_re inv, (dat.toXBig.names_x inv).1, (dat.toXBig.names_x inv).2, (dat.toYBig.names_y inv).1,
    (dat.toYBig.names_y inv).2⟩

include inv dat in
/-- The corner name of the second re-entry dart is a leaf of the tree at `x`, its leaves are
    distinct, and the first is not a leaf there. -/
theorem BBCore.leaf_x : st.cname (st.bbRe₂ pl) ∈ pl.Tx.leaves ∧ pl.Tx.leaves.Nodup ∧
    st.cname (st.bbRe₁ pl) ∉ pl.Tx.leaves := dat.toXBig.leaf_x inv

include inv dat in
/-- The corner name of the first re-entry dart is a leaf of the tree at `y`, its leaves are
    distinct, and the second is not a leaf there. -/
theorem BBCore.leaf_y : st.cname (st.bbRe₁ pl) ∈ pl.Ty.leaves ∧ pl.Ty.leaves.Nodup ∧
    st.cname (st.bbRe₂ pl) ∉ pl.Ty.leaves := dat.toYBig.leaf_y inv

include inv dat in
/-- The two hinges are distinct. -/
theorem BBCore.h_ne : st.bbH₁ pl ≠ st.bbH₂ pl := dat.toBase.h_ne inv

include inv dat in
/-- Every fringe of the black-black move has distinct legs. -/
theorem BBCore.fringe_nodup : ∀ f ∈ st.bbJ pl ++ st.bbI pl, f.2.legs.Nodup := dat.toBase.fringe_nodup inv

/-- The old legs of the two intervals are distinct. -/
theorem BBFresh.nodup_JI {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) :
    (intervalLegs (st.bbJ pl) ++ intervalLegs (st.bbI pl)).Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp fresh.nodup).1).1).1).1

include inv dat in
/-- **The legs of the graft at `Q_y`**: the old legs of `J`, the new legs `zpy`, the new legs `zLy` reversed. -/
theorem BBFresh.yg_legs (fresh : BBFresh Kt st pl) :
    (st.bbYg pl Kt).legs = intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse :=
  dat.toBase.yg_legs inv fresh

/-- **The legs of the graft at `P_x`**: the old legs of `I`, the new legs `zLx`, the new legs `zpx` reversed. -/
theorem BBFresh.xg_legs {Kt : OpenKit} {st : OState D} {pl : BBPlan D} (fresh : BBFresh Kt st pl) :
    (st.bbXg pl Kt).legs = intervalLegs (st.bbI pl) ++ (pl.zLx ++ pl.zpx.reverse) :=
  xgTree_legs _ _ _ _ _ ((lLegs_sublist _).nodup (by rw [intervalLegs_append]; exact fresh.nodup_JI))
    fresh.len_Lx.symm

include inv dat hK in
/-- **A black bigon as a step between the frame of the state and the frame after the move** (for Lemma 14.9),
for inner white faces, outer pieces and an outer map after the move whose regions read the old regions and the two
cups joining the new legs. -/
def BBCore.stepG (fresh : BBFresh Kt st pl) {ws : List (WRec D)} {ps : List (Piece D)} {om : List ℕ → ℂ}
    (region : st.BBRegionCond pl Kt K ws ps om) :
    BBStep Kt st.frame (st.frameD K (st.bbDataG pl Kt K ws ps om)) where
  e₁ := pl.e₁
  e₂ := st.bbE₂ pl
  re₁ := st.bbRe₁ pl
  re₂ := st.bbRe₂ pl
  rx := st.bbRx pl
  ry := st.bbRy pl
  restB := pl.restB
  restV := pl.restV
  dsx := pl.dsX ++ [pl.e₁, st.bbRe₂ pl, st.bbH₂ pl]
  dsy := pl.dsY ++ [st.bbE₂ pl, st.bbRe₁ pl, st.bbH₁ pl]
  dsx' := pl.dsX ++ [st.bbH₂ pl]
  dsy' := pl.dsY ++ [st.bbH₁ pl]
  Tx := pl.Tx
  Ty := pl.Ty
  nm := fresh.names
  verts := dat.verts
  verts' := dat.frameD_verts inv hK
  blacks := dat.blacks
  blacks' := dat.frameD_blacks inv hK
  right_e₁ := rfl
  right_e₂ := rfl
  shore_re₁ := dat.shore_re₁
  shore_re₂ := dat.shore_re₂ inv
  shore_rx := dat.shore_rx inv
  shore_ry := dat.shore_ry
  right' := rfl
  shore' := rfl
  cname' := rfl
  fringes_rest := fun _ _ => rfl
  corners := dat.toBase.step_corners inv
  cornersNodup := inv.corners_nodup
  legs' := rfl
  ltr_old := fun _ _ => rfl
  zI_legs := inv.fringe_legs dat.bigon_flat.1
  zJ_legs := inv.fringe_legs dat.bigon_flat.2
  zI_dims := inv.interval_dims pl.e₁
  zJ_dims := inv.interval_dims (st.bbE₂ pl)
  leaf_x := dat.leaf_x inv
  leaf_y := dat.leaf_y inv
  root_names := (dat.names_ne inv).2
  rx_corner := dat.toXBig.rx_corner inv
  ry_corner := dat.toYBig.ry_corner inv
  fringe_leaves := fun e f hf => (inv.fringe_ok e f hf).1
  rest_verts := dat.toEnds.rest_verts inv fresh
  rest_host := dat.toBase.rest_host inv fresh
  legs_x := dat.toXBig.legs_x inv fresh
  legs_y := dat.toYBig.legs_y inv fresh
  outer_colours := fun κ ℓ c c' => inv.outerVal_update (dat.black_re₂ inv) (dat.black_re₁ inv) κ ℓ c c'
  region := region

include inv dat hK in
/-- **A black bigon divides the value by `q`** (Lemma 14.9): the value of
the state is `q⁻¹` times the value of the state after the move. -/
theorem BBCore.value_bbNextG (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) {ws : List (WRec D)}
    {ps : List (Piece D)} {om : List ℕ → ℂ} (region : st.BBRegionCond pl Kt K ws ps om) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.bbNextG pl Kt K ws ps om).value Kt m₁ m₂ := by
  obtain ⟨gI, gJ, hI, hJI, hmateR, hmateL⟩ := inv.bb_fringe_laws (pl := pl) laws
  rw [OState.bbNextG, OState.onCut_value _ _ _ Kt rfl rfl]
  exact (dat.stepG inv hK fresh region).value_eq laws.hadamard laws.q_ne gI gJ hI hJI
    (fun f hf _ => dat.fringe_nodup inv f hf) hmateR hmateL m₁ m₂

end Step

section StepInner

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} (dat : BBData st pl)
  (move : BigonAt st.S st.OuterP pl.e₁)

include inv dat move in
/-- **The readings of the two opposite faces and of the merged face** (`bb_readings`): `W₁` reads the old legs of `I`
and `A₁`, `W₂` the old legs of `J`, its old corner of `x` and `A₂`, and the merged face `A₂`, the graft at `Q_y`, `A₁`,
the graft at `P_x` and the old corner of `x` in `W₂`. -/
theorem BBData.readings (fresh : BBFresh Kt st pl) :
    itemLegs (st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl])) = intervalLegs (st.bbI pl) ++ st.bbA₁ pl ∧
    itemLegs (st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl])) =
      intervalLegs (st.bbJ pl) ++ itemLegs (st.seg (st.bbH₂ pl)) ++ st.bbA₂ pl ∧
    itemLegs ((st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      st.bbA₂ pl ++ intervalLegs (st.bbJ pl) ++ pl.zpy ++ pl.zLy.reverse ++ st.bbA₁ pl ++
        intervalLegs (st.bbI pl) ++ pl.zLx ++ pl.zpx.reverse ++ itemLegs (st.seg (st.bbH₂ pl)) := by
  have cyc₁ := (inv.records.whiteCycle _ dat.memW₁).1
  have cyc₂ := (inv.records.whiteCycle _ dat.memW₂).1
  have nd₁ := cyc₁.nodup
  have nd₂ := cyc₂.nodup
  have hL₁ : ∀ z ∈ pl.L₁, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := fun z hz =>
    ⟨fun e => (List.nodup_append.mp nd₁).2.2 z (List.mem_cons_of_mem _ hz) _ (List.mem_singleton_self _) e,
      fun e => dat.faces_apart inv move (inv.face_eq dat.memFaces_W₁ dat.memFaces_W₂
        (List.mem_append_left _ (List.mem_cons_of_mem _ hz)) (by rw [e]; simp))⟩
  have hL₂ : ∀ z ∈ pl.L₂, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl := fun z hz =>
    ⟨fun e => dat.faces_apart inv move (inv.face_eq dat.memFaces_W₁ dat.memFaces_W₂ (by rw [e]; simp)
        (List.mem_append_left _ (List.mem_cons_of_mem _ hz))),
      fun e => (List.nodup_append.mp nd₂).2.2 z (List.mem_cons_of_mem _ hz) _ (List.mem_singleton_self _) e⟩
  have run : ∀ (w : D) (L : List D) (y : D), IsCycleList (facePerm st.S) (w :: L ++ [y]) →
      (∀ z ∈ L, z ≠ st.bbRe₁ pl ∧ z ≠ st.bbRe₂ pl) → (st.bbDeco pl Kt).chain w L = st.deco.chain w L := by
    intro w L y cyc hL
    refine Deco.chain_congr_pairs st.deco (st.bbDeco pl Kt) w L fun pr hpr => ?_
    have hm := mem_pairsOf_fst hpr
    show (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.bbSeg pl Kt (st.S.right pr.2) =
      (st.deco.fringeLegs (st.S.right pr.1)).map Sum.inl ++ st.seg (st.S.right pr.2)
    rw [OState.bbSeg_off st pl Kt (cyc.run_pairs pr hpr) (hL _ hm).1 (hL _ hm).2]
  have last : ∀ (w : D) (L : List D) (y : D), IsCycleList (facePerm st.S) (w :: L ++ [y]) →
      st.S.right ((w :: L).getLast (List.cons_ne_nil _ _)) = st.S.left⁻¹ y := by
    intro w L y cyc
    rw [← cyc.run_last]
    simp [facePerm]
  obtain ⟨ra, rb, rc⟩ := bb_readings (st.bbChange pl Kt (dat.h_ne inv)) pl.L₁ pl.L₂ (re₁ := st.bbRe₁ pl)
    (re₂ := st.bbRe₂ pl) (w₁ := pl.w₁) (w₂ := pl.w₂) (st.C.pairInvolutive pl.e₁)
    (st.C.pairInvolutive (st.bbE₂ pl)) (last _ _ _ cyc₁) (last _ _ _ cyc₂) (run _ _ _ cyc₁ hL₁)
    (run _ _ _ cyc₂ hL₂) rfl rfl
  have ra' : st.deco.reading (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) = (intervalLegs (st.bbI pl)).map Sum.inl ++
      (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
        st.seg pl.e₁) := ra
  have rb' : st.deco.reading (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) = (intervalLegs (st.bbJ pl)).map Sum.inl ++
      st.seg (st.bbH₂ pl) ++ (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++
        st.seg (st.bbE₂ pl)) := rb
  have rc' : (st.bbDeco pl Kt).reading (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) =
      (st.deco.chain pl.w₂ pl.L₂ ++ (st.deco.fringeLegs (st.S.right pl.w₂)).map Sum.inl ++ st.seg (st.bbE₂ pl)) ++
        (st.bbYg pl Kt).items ++
        (st.seg (st.bbH₁ pl) ++ st.deco.chain pl.w₁ pl.L₁ ++ (st.deco.fringeLegs (st.S.right pl.w₁)).map Sum.inl ++
          st.seg pl.e₁) ++ (st.bbXg pl Kt).items ++ st.seg (st.bbH₂ pl) := rc
  have il : ∀ t : CTree, itemLegs t.items = t.legs := fun t => (CTree.legs_eq_items t).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [ra']
    simp only [OState.bbA₁, itemLegs_append, itemLegs_map_inl]
  · rw [rb']
    simp only [OState.bbA₂, itemLegs_append, itemLegs_map_inl]
  · rw [rc']
    simp only [OState.bbA₁, OState.bbA₂, itemLegs_append, il, fresh.yg_legs inv dat.toBBCore, fresh.xg_legs,
      List.append_assoc]

include inv dat move in
/-- **The regions after a black bigon with both opposite faces inner** read the old regions and the two cups joining
the new legs (`bb_region_inner`). -/
theorem BBData.region_inner (fresh : BBFresh Kt st pl) :
    st.BBRegionCond pl Kt (move.cut st.C) (⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, st.bbMap pl⟩ :: pl.restW) st.pieces
      st.outerMap := by
    intro κ ℓ ℓ' hℓ
    obtain ⟨r₁, r₂, r'⟩ := dat.readings inv move fresh
    have notfresh : ∀ n ∈ st.legs, ℓ' n = ℓ n := fun n hn => hℓ n (fresh.fresh n hn)
    have hp : pl.zpy.length = pl.zpx.length := fresh.len_py.trans fresh.len_px.symm
    have hL : pl.zLy.length = pl.zLx.length := fresh.len_Ly.trans fresh.len_Lx.symm
    have h₁ := inv.reading_legs (List.mem_append_left _ dat.memW₁)
    have h₂ := inv.reading_legs (List.mem_append_left _ dat.memW₂)
    rw [r₁] at h₁
    rw [r₂] at h₂
    refine bb_region_inner (fr := st.frame) (fr' := st.frameD (move.cut st.C) (st.bbData Kt move)) pl.R₁ pl.R₂
      (pl.w₁ :: pl.L₁ ++ [st.bbRe₁ pl]) (pl.w₂ :: pl.L₂ ++ [st.bbRe₂ pl]) (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)
      pl.restW (st.bbA₁ pl) (st.bbA₂ pl) (itemLegs (st.seg (st.bbH₂ pl))) (intervalLegs (st.bbI pl))
      (intervalLegs (st.bbJ pl)) pl.zpx pl.zpy pl.zLx pl.zLy κ ℓ ℓ' dat.whites (dat.frameD_whites inv move) r₁ r₂ r'
      (fun w hw => inv.bbReading_same (List.mem_append_left _ (dat.memRestW hw))
        (fun h => (dat.restW_apart inv hw h).1 (by simp)) (fun h => (dat.restW_apart inv hw h).2 (by simp)))
      (fun n hn => notfresh n ?_)
      (fun w hw n hn => notfresh n (inv.reading_legs (List.mem_append_left _ (dat.memRestW hw)) n hn)) ?_ hp hL
    · simp only [List.mem_append] at hn
      rcases hn with (((h | h) | h) | h) | h
      · exact h₁ n (List.mem_append_left _ h)
      · exact h₁ n (List.mem_append_right _ h)
      · exact h₂ n (List.mem_append_left _ (List.mem_append_left _ h))
      · exact h₂ n (List.mem_append_left _ (List.mem_append_right _ h))
      · exact h₂ n (List.mem_append_right _ h)
    · unfold Frame.outerVal
      rw [dat.frameD_pieces inv move, dat.frameD_outerReading inv move]
      congr 1
      · congr 1
        refine List.map_congr_left fun P hP => ?_
        cases P with
        | face L => rfl
        | tree m t =>
          show t.val (Kt.strand false) (κ m) κ ℓ' = t.val (Kt.strand false) (κ m) κ ℓ
          exact CTree.val_congr_legs t _ κ fun n hn => notfresh n (inv.piece_legs hP n hn)
      · show st.outerMap ((itemLegs st.frame.outerReading).map ℓ') =
          st.outerMap ((itemLegs st.frame.outerReading).map ℓ)
        rw [List.map_congr_left fun n hn => notfresh n (inv.outer_legs n hn)]

include inv dat move in
/-- **A black bigon as a step between the frame of the state and the frame after the move** (Section 14),
both opposite faces inner. -/
def BBData.step (fresh : BBFresh Kt st pl) :
    BBStep Kt st.frame (st.frameD (move.cut st.C) (st.bbData Kt move)) :=
  dat.toBBCore.stepG inv move.bbCut fresh (dat.region_inner inv move fresh)

include inv dat move in
/-- **A black bigon divides the value by `q`** (Lemma 14.9), both
opposite faces inner. -/
theorem OState.value_bbNext (laws : KitLaws Kt letters decs) (fresh : BBFresh Kt st pl) (m₁ m₂ : ℕ) :
    st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (st.bbNext Kt move).value Kt m₁ m₂ :=
  dat.toBBCore.value_bbNextG inv move.bbCut laws fresh (dat.region_inner inv move fresh) m₁ m₂

end StepInner

end SymPlGH.Decision.Even.Open
