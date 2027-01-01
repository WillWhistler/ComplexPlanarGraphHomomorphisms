module

public import SymPlGH.Decision.Even.Open.State
public import SymPlGH.Decision.Even.Open.M2Frame
public import SymPlGH.Decision.Even.Open.TreeLocal

/-!
# M2 between two frames

Lemma 14.8 (the contraction): at an unmarked vertex `z` of degree two on
the shore `sz` with distinct neighbours `x`, `x'` on the other shore, in the black face `F` whose host word reads
`… C_x F_b C'_z F_c C_{x'} …` (`C` the corners of the shore of `x`, `C'` those of `sz`: `P_x F_b Q_z F_c P_{x'}` when
`z` lies on `R`, `Q_x F_b P_z F_c Q_{x'}` when `z` lies on `L`; both shore versions of the checks of
Section 42), the
interval `F_b j_{sz}(T_z) F_c` moves next to the retained corner `C_{x'}` and the roots of `x` and `x'` join through
the
strip of the strand of `x` through the word of the interval.

`M2Step sz fr fr'` records the two frames of a move: the darts of the three corners (`ra` the corner `C_x`, the root of
`x`; `rb` the corner `C'_z`, the root of `z`; `rc` the corner `C_{x'}`, the root of `x'`), the host of `F` listed from
the dart `b` before `C'_z` (`b`, `c`, then `LF₀`, then `a` before `C_x`), the merged root tree, the new names of the
legs, and the locality of the remaining factors. `M2Step.value_eq`: the two frames have the same value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- The merged root tree of M2: the root tree of `x'` beside the strip through the word `Y` of the interval (first side
on the strip legs `ys` reversed, second side on the old legs `y`) above the root tree of `x`. -/
def m2Tree (Y : Word) (ys y : List ℕ) (Tx Tx' : CTree) : CTree :=
  .copy (.cons (.strip Y ys.reverse y Tx) (.cons Tx' .nil))

/-- The tensor of the merged root tree. -/
theorem m2Tree_val (K : StrandKit) (Y : Word) (ys y : List ℕ) (Tx Tx' : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ) :
    (m2Tree Y ys y Tx Tx').val K p κ ℓ = (CTree.strip Y ys.reverse y Tx).val K p κ ℓ * Tx'.val K p κ ℓ := by
  simp only [m2Tree, CTree.val, CForest.val, mul_one]

/-- A host word reads the colours only at the corners and the leaves of its fringes. -/
theorem Deco.hostWord_congr (dc dc' : Deco D) (L : List D) (κ κ' ℓ ℓ' : ℕ → ℕ)
    (h : ∀ e ∈ L, fringeMat Kt (dc.fringes e) κ ℓ = fringeMat Kt (dc'.fringes e) κ' ℓ' ∧
      dc.shore (dc.right e) = dc'.shore (dc'.right e) ∧ κ (dc.cname (dc.right e)) = κ' (dc'.cname (dc'.right e))) :
    dc.hostWord Kt L κ ℓ = dc'.hostWord Kt L κ' ℓ' := by
  simp only [Deco.hostWord]
  congr 1
  refine List.map_congr_left fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := h e he
  rw [h1, h2, h3]

/-- The host word of `e :: L` is the fringe matrix of `e` and its corner followed by the host word
    of `L`. -/
theorem Deco.hostWord_cons (dc : Deco D) (e : D) (L : List D) (κ ℓ : ℕ → ℕ) :
    dc.hostWord Kt (e :: L) κ ℓ =
      (fringeMat Kt (dc.fringes e) κ ℓ * cornerAt Kt (dc.shore (dc.right e)) (κ (dc.cname (dc.right e)))) *
        dc.hostWord Kt L κ ℓ := by
  simp only [Deco.hostWord, List.map_cons, List.prod_cons]

/-- The host word of `L ++ [e]` is the host word of `L` followed by the fringe matrix and corner of
    `e`. -/
theorem Deco.hostWord_append_single (dc : Deco D) (L : List D) (e : D) (κ ℓ : ℕ → ℕ) :
    dc.hostWord Kt (L ++ [e]) κ ℓ = dc.hostWord Kt L κ ℓ *
      (fringeMat Kt (dc.fringes e) κ ℓ * cornerAt Kt (dc.shore (dc.right e)) (κ (dc.cname (dc.right e)))) := by
  simp only [Deco.hostWord, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]

/-- Below `q`, the natural-indexed corner is the corner of the Hadamard table. -/
theorem cornerAt_of_lt (s : Bool) {c : ℕ} (h : c < Kt.q) : cornerAt Kt s c = corner Kt.H s ⟨c, h⟩ := by
  simp only [cornerAt, h, ↓reduceDIte]

/-- The trace of a product of four factors brought to start at the last. -/
theorem trace_four {n : ℕ} (M₁ M₂ P M₃ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M₁ * (M₂ * (P * M₃))) = Matrix.trace (M₃ * M₁ * M₂ * P) := by
  rw [show M₁ * (M₂ * (P * M₃)) = (M₁ * M₂ * P) * M₃ by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The trace of a product of two factors, the last first. -/
theorem trace_two {n : ℕ} (P M : Matrix (Fin n) (Fin n) ℂ) : Matrix.trace (P * M) = Matrix.trace (M * P) :=
  Matrix.trace_mul_comm P M

/-- The word of a host interval. -/
def intervalWord (Kt : OpenKit) (fs : List (Bool × CTree)) : Word := fs.flatMap fun f => f.2.word (Kt.strand f.1)

/-- The renamed interval of M2. -/
def m2Renamed (Fz : List (Bool × CTree)) (yf : List ℕ) : List (Bool × CTree) :=
  Fz.map fun f => (f.1, f.2.mapLegs (renameTo (intervalLegs Fz) yf))

/-- **An M2 step between two frames** (for Lemma 14.8): the darts of the three corners (`ra` the corner of
`x`, `rb` the corner of `z`, `rc` the corner of `x'`, the roots of their vertices), the host of the black face listed
as `b, c, LF₀, a` with `right b = rb`, `right c = rc`, `right a = ra`, the merged root tree on the root `ra` (named
`cname rc`), the interval `F_b j_{sz}(T_z) F_c` renamed and appended to the fringes of the edge `a` (before the merged
corner), the new names of the legs, the locality of every other factor in the two removed corner names and in the
new leg
names, and the change of the region maps (one indicator joining the new legs). The vertex `z` lies on the shore `sz`,
its neighbours on the other shore. -/
structure M2Step (Kt : OpenKit) (sz : Bool) (fr fr' : Frame D) where
  ra : D
  rb : D
  rc : D
  a : D
  b : D
  c : D
  LF₀ : List D
  restB : List (List D)
  restV : List (VRec D)
  dsx : List D
  dsz : List D
  dsx' : List D
  dsm : List D
  Tx : CTree
  Tz : CTree
  Tx' : CTree
  nm : M2Names Kt fr'.ltr (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz) Tx
  verts : fr.verts = ⟨ra, dsx, Tx⟩ :: ⟨rb, dsz, Tz⟩ :: ⟨rc, dsx', Tx'⟩ :: restV
  verts' : fr'.verts = ⟨ra, dsm, m2Tree (intervalWord Kt (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz)) nm.ys
    (intervalLegs (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz)) Tx Tx'⟩ :: restV
  blacks : fr.blacks = (b :: c :: (LF₀ ++ [a])) :: restB
  blacks' : fr'.blacks = (LF₀ ++ [a]) :: restB
  right_b : fr.dc.right b = rb
  right_c : fr.dc.right c = rc
  right_a : fr.dc.right a = ra
  shore_ra : fr.dc.shore ra = !sz
  shore_rb : fr.dc.shore rb = sz
  shore_rc : fr.dc.shore rc = !sz
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = Function.update fr.dc.cname ra (fr.dc.cname rc)
  fringes' : fr'.dc.fringes = Function.update fr.dc.fringes a
    (fr.dc.fringes a ++ m2Renamed (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz) nm.yf)
  corners : fr.corners.Perm ([fr.dc.cname ra, fr.dc.cname rb] ++ fr'.corners)
  cornersNodup : fr.corners.Nodup
  rc_corner : fr.dc.cname rc ∈ fr'.corners
  legs' : fr'.legs = fr.legs ++ (nm.yf ++ nm.ys)
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  y_legs : ∀ n ∈ intervalLegs (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz), n ∈ fr.legs
  y_dims : (intervalLegs (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz)).map (fun n => (fr.ltr n).1) =
    (intervalWord Kt (m2Interval sz (fr.dc.fringes b) (fr.dc.fringes c) Tz)).map Prod.fst
  -- the two removed corner names are read only by the trees of `x`, `z` and the host of the face
  leaves_x : ∀ k ∈ Tx.leaves, k ≠ fr.dc.cname ra ∧ k ≠ fr.dc.cname rb
  leaves_z : Tz.leaves = []
  leaves_x' : ∀ k ∈ Tx'.leaves, k ≠ fr.dc.cname ra ∧ k ≠ fr.dc.cname rb
  name_rc : fr.dc.cname rc ≠ fr.dc.cname ra ∧ fr.dc.cname rc ≠ fr.dc.cname rb
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ restV, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname ra ∧ k ≠ fr.dc.cname rb) ∧
    fr.dc.cname v.root ≠ fr.dc.cname ra ∧ fr.dc.cname v.root ≠ fr.dc.cname rb ∧ v.root ≠ ra ∧
    ∀ n ∈ v.tree.legs, n ∉ nm.yf ∧ n ∉ nm.ys
  rest_host : ∀ e, (e ∈ LF₀ ∨ ∃ L ∈ restB, e ∈ L) →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname ra ∧ fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname rb ∧ e ≠ a ∧
      fr.dc.right e ≠ ra ∧ ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.yf ∧ n ∉ nm.ys
  legs_a : ∀ n ∈ intervalLegs (fr.dc.fringes a), n ∉ nm.yf ∧ n ∉ nm.ys
  legs_x' : ∀ n ∈ Tx'.legs, n ∉ nm.yf ∧ n ∉ nm.ys
  outer_colours : ∀ κ ℓ (c c' : ℕ), fr.outerVal Kt (Function.update (Function.update κ (fr.dc.cname ra) c)
    (fr.dc.cname rb) c') ℓ = fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ ℓ', (∀ n, n ∉ nm.yf ++ nm.ys → ℓ' n = ℓ n) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ * joinVal nm.yf nm.ys ℓ'

namespace M2Step

variable {fr fr' : Frame D} {sz : Bool} (st : M2Step Kt sz fr fr')

/-- The interval of the move. -/
abbrev Fz : List (Bool × CTree) := m2Interval sz (fr.dc.fringes st.b) (fr.dc.fringes st.c) st.Tz

/-- **The value is kept by M2** (Section 14). -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (good : GoodFringes Kt letters st.Fz)
    (pass : LeavesPass (H := Kt.H) (!sz) Kt.dim (Kt.pass (!sz)) (st.Fz.map (toFringe Kt))) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  have hq : 0 < Kt.q := Nat.pos_of_ne_zero fun h => hn (by simp [h])
  set nx := fr.dc.cname st.ra
  set nz := fr.dc.cname st.rb
  set nx' := fr.dc.cname st.rc
  unfold Frame.value
  rw [st.legs']
  refine sumVars_surgery Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr'.corners [nx, nz] fr.legs
    (st.nm.yf ++ st.nm.ys) st.corners st.cornersNodup (fun n hn' => by simp only [Frame.ldim, st.ltr_old n hn'])
    (fr.integrand Kt) (fr'.integrand Kt) (markBase m₁ m₂) (fun _ => 0) ?_
  intro κ ℓ hκ hℓ
  -- the colour of the retained corner
  have hjq : κ nx' < Kt.q := hκ.1 nx' st.rc_corner
  let jf : (ℕ → ℕ) → Fin Kt.q := fun κ₁ => ⟨κ₁ nx' % Kt.q, Nat.mod_lt _ hq⟩
  have hj : (jf κ).val = κ nx' := Nat.mod_eq_of_lt hjq
  -- the valid assignment of the old legs of the interval
  have hv : Valid Kt.dim (intervalWord Kt st.Fz) ((intervalLegs st.Fz).map ℓ) := by
    have hdims := st.y_dims
    have key : ∀ (ns : List ℕ) (w : Word), ns.map (fun n => (fr.ltr n).1) = w.map Prod.fst →
        (∀ n ∈ ns, ℓ n < Kt.dim (fr.ltr n).1) → Valid Kt.dim w (ns.map ℓ) := by
      intro ns
      induction ns with
      | nil => intro w hw _; cases w with
        | nil => exact List.Forall₂.nil
        | cons _ _ => simp at hw
      | cons n ns ih =>
          intro w hw hlt
          cases w with
          | nil => simp at hw
          | cons x w =>
              simp only [List.map_cons, List.cons.injEq] at hw
              refine List.Forall₂.cons ?_ (ih w hw.2 fun m hm => hlt m (List.mem_cons_of_mem n hm))
              rw [← hw.1]; exact hlt n List.mem_cons_self
    exact key _ _ hdims fun n hn' => hℓ.1 n (st.y_legs n hn')
  have hnd : ([nx, nz] ++ fr'.corners).Nodup := st.corners.nodup_iff.mp st.cornersNodup
  have hnxnz : nx ≠ nz := by
    intro e; simp only [List.cons_append, List.nodup_cons, List.mem_cons] at hnd; exact hnd.1 (Or.inl e)
  refine m2_pointwise hH hn sz (fr.dc.fringes st.b) (fr.dc.fringes st.c) st.Tz st.Tx good pass st.nm nx nz
    (fr.integrand Kt) (fr'.integrand Kt)
    (fun κ₁ ℓ₁ => fringeMat Kt (fr.dc.fringes st.a) κ₁ ℓ₁)
    (fun κ₁ ℓ₁ => fr.dc.hostWord Kt st.LF₀ κ₁ ℓ₁)
    (fun κ₁ ℓ₁ => st.Tx'.val (Kt.strand (!sz)) (κ₁ nx') κ₁ ℓ₁ *
      (st.restV.map fun v => fr.dc.vertexVal Kt v κ₁ ℓ₁).prod *
      (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ₁ ℓ₁)).prod * fr.regionProd ℓ₁ * fr.outerVal Kt κ₁ ℓ₁)
    jf κ ℓ ?_ ?_ hv
  · -- the old integrand at the two corner colours
    intro cx cz
    have hκ' : ∀ k, k ≠ nx → k ≠ nz →
        Function.update (Function.update κ nx cx.val) nz cz.val k = κ k := fun k h1 h2 => by
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    have hx : Function.update (Function.update κ nx cx.val) nz cz.val nx = cx.val := by
      rw [Function.update_of_ne hnxnz, Function.update_self]
    have hz : Function.update (Function.update κ nx cx.val) nz cz.val nz = cz.val := Function.update_self _ _ _
    have hx' := hκ' nx' st.name_rc.1 st.name_rc.2
    have hostRest : ∀ L, (∀ e ∈ L, e ∈ st.LF₀ ∨ ∃ L' ∈ st.restB, e ∈ L') →
        fr.dc.hostWord Kt L (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ = fr.dc.hostWord Kt L κ ℓ := by
      intro L hL
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ⟨fringeMat_colours _ (st.fringe_leaves e) _ _ _, rfl, ?_⟩
      have h := st.rest_host e (hL e he)
      exact hκ' _ h.1 h.2.1
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts, st.blacks, List.map_cons, List.prod_cons]
    have vx : fr.dc.vertexVal Kt ⟨st.ra, st.dsx, st.Tx⟩ (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ =
        st.Tx.val (Kt.strand (!sz)) cx.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_ra]
      rw [hx]
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ' k (st.leaves_x k hk).1 (st.leaves_x k hk).2
    have vz : fr.dc.vertexVal Kt ⟨st.rb, st.dsz, st.Tz⟩ (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ =
        st.Tz.val (Kt.strand sz) cz.val κ ℓ := by
      simp only [Deco.vertexVal, st.shore_rb]
      rw [hz]
      exact CTree.val_colours_of_leaves_nil _ st.leaves_z _ _ _ _
    have vx'' : fr.dc.vertexVal Kt ⟨st.rc, st.dsx', st.Tx'⟩
        (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ = st.Tx'.val (Kt.strand (!sz)) (κ nx') κ ℓ := by
      simp only [Deco.vertexVal, st.shore_rc]
      rw [hx']
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ' k (st.leaves_x' k hk).1 (st.leaves_x' k hk).2
    have vrest : (st.restV.map fun v => fr.dc.vertexVal Kt v
        (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ).prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal]
      rw [hκ' _ h.2.1 h.2.2.1]
      exact CTree.val_congr_colours _ _ _ fun k hk => hκ' k (h.1 k hk).1 (h.1 k hk).2
    have brest : (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L
        (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ)).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      rw [hostRest L fun e he => Or.inr ⟨L, hL, he⟩]
    have hF : Matrix.trace (fr.dc.hostWord Kt (st.b :: st.c :: (st.LF₀ ++ [st.a]))
        (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ) =
        Matrix.trace (fringeMat Kt (fr.dc.fringes st.a) κ ℓ * corner Kt.H (!sz) cx *
          fringeMat Kt (fr.dc.fringes st.b) κ ℓ * corner Kt.H sz cz * fringeMat Kt (fr.dc.fringes st.c) κ ℓ *
          corner Kt.H (!sz) (jf κ) * fr.dc.hostWord Kt st.LF₀ κ ℓ) := by
      rw [Deco.hostWord_cons, Deco.hostWord_cons, Deco.hostWord_append_single,
        hostRest st.LF₀ fun e he => Or.inl he]
      simp only [st.right_a, st.right_b, st.right_c, st.shore_ra, st.shore_rb, st.shore_rc]
      rw [hx, hz, hx', cornerAt_of_lt (!sz) cx.isLt, cornerAt_of_lt sz cz.isLt, cornerAt_of_lt (!sz) hjq,
        fringeMat_colours _ (st.fringe_leaves st.a) _ κ ℓ, fringeMat_colours _ (st.fringe_leaves st.b) _ κ ℓ,
        fringeMat_colours _ (st.fringe_leaves st.c) _ κ ℓ]
      have hjc : (⟨κ nx', hjq⟩ : Fin Kt.q) = jf κ := Fin.ext hj.symm
      rw [hjc]
      simp only [Fin.eta]
      rw [trace_four]
      simp only [Matrix.mul_assoc]
    rw [vx, vz, vx'', vrest, hF, brest, st.outer_colours κ ℓ cx.val cz.val]
    ring
  · -- the new integrand at the new indices
    intro ℓ' hℓ'
    have hfresh : ∀ n, (n ∉ st.nm.yf ∧ n ∉ st.nm.ys) → ℓ' n = ℓ n := fun n h =>
      hℓ' n (by simp only [List.mem_append, not_or]; exact h)
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', List.map_cons,
      List.prod_cons]
    have vm : fr'.dc.vertexVal Kt ⟨st.ra, st.dsm, m2Tree (intervalWord Kt st.Fz) st.nm.ys (intervalLegs st.Fz) st.Tx
        st.Tx'⟩ κ ℓ' =
        (CTree.strip (intervalWord Kt st.Fz) st.nm.ys.reverse (intervalLegs st.Fz) st.Tx).val (Kt.strand (!sz))
          (jf κ).val κ ℓ' * st.Tx'.val (Kt.strand (!sz)) (κ nx') κ ℓ := by
      simp only [Deco.vertexVal, st.shore', st.shore_ra, st.cname', Function.update_self, m2Tree_val, hj]
      congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn' => hfresh n (st.legs_x' n hn')
    have vrest : (st.restV.map fun v => fr'.dc.vertexVal Kt v κ ℓ').prod =
        (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
      congr 1
      refine List.map_congr_left fun v hv' => ?_
      have h := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname', Function.update_of_ne h.2.2.2.1]
      exact CTree.val_congr_legs _ _ _ fun n hn' => hfresh n (h.2.2.2.2 n hn')
    have hostRest : ∀ L, (∀ e ∈ L, e ∈ st.LF₀ ∨ ∃ L' ∈ st.restB, e ∈ L') →
        fr'.dc.hostWord Kt L κ ℓ' = fr.dc.hostWord Kt L κ ℓ := by
      intro L hL
      refine Deco.hostWord_congr _ _ L _ _ _ _ fun e he => ?_
      have h := st.rest_host e (hL e he)
      refine ⟨?_, by rw [st.shore', st.right'], by rw [st.cname', st.right', Function.update_of_ne h.2.2.2.1]⟩
      rw [st.fringes', Function.update_of_ne h.2.2.1]
      exact fringeMat_congr_legs _ _ fun n hn' => hfresh n (h.2.2.2.2 n hn')
    have brest : (st.restB.map fun L => Matrix.trace (fr'.dc.hostWord Kt L κ ℓ')).prod =
        (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod := by
      congr 1
      refine List.map_congr_left fun L hL => ?_
      rw [hostRest L fun e he => Or.inr ⟨L, hL, he⟩]
    have hF : Matrix.trace (fr'.dc.hostWord Kt (st.LF₀ ++ [st.a]) κ ℓ') =
        Matrix.trace (fringeMat Kt (fr.dc.fringes st.a) κ ℓ * fringeMat Kt (m2Renamed st.Fz st.nm.yf) κ ℓ' *
          corner Kt.H (!sz) (jf κ) * fr.dc.hostWord Kt st.LF₀ κ ℓ) := by
      rw [Deco.hostWord_append_single, hostRest st.LF₀ fun e he => Or.inl he, trace_two]
      simp only [st.fringes', Function.update_self, st.right', st.shore', st.cname', st.right_a, st.shore_ra,
        Function.update_self, fringeMat_append]
      rw [cornerAt_of_lt (!sz) hjq,
        fringeMat_congr_legs (fr.dc.fringes st.a) κ fun n hn' => hfresh n (st.legs_a n hn')]
      have hjc : (⟨κ nx', hjq⟩ : Fin Kt.q) = jf κ := Fin.ext hj.symm
      rw [hjc]
    have hreg := st.region κ ℓ ℓ' hℓ'
    calc _ = (CTree.strip (intervalWord Kt st.Fz) st.nm.ys.reverse (intervalLegs st.Fz) st.Tx).val (Kt.strand (!sz))
          (jf κ).val κ ℓ' * st.Tx'.val (Kt.strand (!sz)) (κ nx') κ ℓ *
          (st.restV.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
          (Matrix.trace (fringeMat Kt (fr.dc.fringes st.a) κ ℓ * fringeMat Kt (m2Renamed st.Fz st.nm.yf) κ ℓ' *
            corner Kt.H (!sz) (jf κ) * fr.dc.hostWord Kt st.LF₀ κ ℓ) *
          (st.restB.map fun L => Matrix.trace (fr.dc.hostWord Kt L κ ℓ)).prod) *
          (fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ') := by
          rw [vm, vrest, hF, brest]; ring
      _ = _ := by
          rw [hreg]
          simp only [m2Renamed, intervalWord]
          ring


end M2Step

end SymPlGH.Decision.Even.Open
