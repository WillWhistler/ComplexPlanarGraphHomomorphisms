module

public import SymPlGH.Decision.Even.Open.GraftStep

/-!
# A corner passes the interval after it

Theorem 14.10 and Section 14 (`P_i F(y) = Σ_j F(h^Y_{ji} y) P_j`, and its mirror for `Q`), on the
open state. The corner of the shore `s` at the leaf `k` of a root tree, followed in its host by the interval
`F` of the fringes of the next edge, passes `F`: the interval moves, its legs renamed, to the end of the fringes of
the edge before the corner; the leaf `k` gets a strip of the strand of `s` through the word of `F` (its first side the
old legs of `F`, its second side new legs `ys`, reversed), above a leaf with the same name; the renamed legs `yf` and
the legs `ys` meet in the white face beyond the corner, joined there by a cup.

* `CTree.val_substAt'`: substitution at a leaf by a tree that reads the same name.
* `cornerLaw_apply`, `sum_trace_pass`: the corner law of the shore `s`, summed against a tensor of the colour of the
  passing corner.
* `trace_pass_named`: the pass on named trees.
* `sumVars_surgery_same`: the surgery of a value at a corner name summed on both sides.
* `PassStep`, `PassStep.value_eq`: the pass keeps the value of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Substitution at a leaf by a tree reading the same name -/

mutual
/-- **Substitution at a leaf** when the leaf `k` occurs once: the tree with `s` in place of the leaf `k` has the
tensor `Σ_c t(κ[k ↦ c]) s(c)`, the tree `s` reading the colours `κ` (in particular the colour of `k` if `s` has a leaf
`k`). -/
theorem CTree.val_substAt' {K : StrandKit} (k : ℕ) (s : CTree) : ∀ (t : CTree), k ∈ t.leaves →
    t.leaves.Nodup → ∀ (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (t.substAt k s).val K p κ ℓ = ∑ c : Fin K.q, t.val K p (Function.update κ k c.val) ℓ * s.val K c.val κ ℓ
  | .copy cs, hk, hn, p, hp, κ, ℓ => by
      have hk' : k ∈ cs.leaves := by simpa only [CTree.leaves] using hk
      have hn' : cs.leaves.Nodup := by simpa only [CTree.leaves] using hn
      simp only [CTree.substAt, CTree.val]
      exact CForest.val_substAt' k s cs hk' hn' p hp κ ℓ
  | .strip W a b t, hk, hn, p, hp, κ, ℓ => by
      have hk' : k ∈ t.leaves := by simpa only [CTree.leaves] using hk
      have hn' : t.leaves.Nodup := by simpa only [CTree.leaves] using hn
      simp only [CTree.substAt, CTree.val]
      simp only [CTree.val_substAt' k s t hk' hn' _ (Fin.isLt _), Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by ring
  | .decoder d a, hk, _, p, _, κ, ℓ => by simp [CTree.leaves] at hk
  | .leaf j, hk, _, p, hp, κ, ℓ => by
      have hj : j = k := by simp only [CTree.leaves, List.mem_singleton] at hk; exact hk.symm
      subst hj
      simp only [CTree.substAt, ↓reduceIte, CTree.val, Function.update_self]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun c _ hc => by
        have : ¬ p = c.val := fun e => hc (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp

/-- **Substitution at a leaf of a forest** by a tree reading the same name. -/
theorem CForest.val_substAt' {K : StrandKit} (k : ℕ) (s : CTree) : ∀ (cs : CForest), k ∈ cs.leaves →
    cs.leaves.Nodup → ∀ (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
      (cs.substAt k s).val K p κ ℓ = ∑ c : Fin K.q, cs.val K p (Function.update κ k c.val) ℓ * s.val K c.val κ ℓ
  | .nil, hk, _, _, _, _, _ => by simp [CForest.leaves] at hk
  | .cons t rest, hk, hn, p, hp, κ, ℓ => by
      have hn' : t.leaves.Nodup ∧ rest.leaves.Nodup ∧ ∀ x ∈ t.leaves, x ∉ rest.leaves := by
        simp only [CForest.leaves, List.nodup_append] at hn
        exact ⟨hn.1, hn.2.1, fun x hx hr => hn.2.2 x hx x hr rfl⟩
      simp only [CForest.leaves, List.mem_append] at hk
      simp only [CForest.substAt, CForest.val]
      rcases hk with ht | hr
      · have hnr : k ∉ rest.leaves := hn'.2.2 k ht
        rw [CForest.substAt_of_not_mem k s rest hnr, CTree.val_substAt' k s t ht hn'.1 p hp κ ℓ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ => by
          rw [CForest.val_update_of_not_mem k c.val rest hnr]; ring
      · have hnt : k ∉ t.leaves := fun ht => hn'.2.2 k ht hr
        rw [CTree.substAt_of_not_mem k s t hnt, CForest.val_substAt' k s rest hr hn'.2.1 p hp κ ℓ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by
          rw [CTree.val_update_of_not_mem k c.val t hnt]; ring
end

/-! ### The corner law of a shore, summed against a tensor of the passing colour -/

section Law

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- **The corner law of the shore `s`** (Section 14): `C_i F(y) = Σ_j Σ_{y'} h^Y_{j i}(y', y) F(y') C_j`. -/
theorem cornerLaw_apply {s : Bool} {dim : ℕ → ℕ} {h : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLaw n H s dim h w F) (i : Fin n) (y : List ℕ) (hy : Valid dim w y) :
    corner H s i * F y =
      ∑ j : Fin n, sumOver dim w (fun y' => wordBlock n h w j.val i.val y' y • (F y' * corner H s j)) := by
  cases s
  · simp only [CornerLaw, Bool.false_eq_true, ↓reduceIte] at hF
    simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact hF i y hy
  · simp only [CornerLaw, ↓reduceIte] at hF
    simp only [corner, ↓reduceIte]
    exact hF i y hy

/-- **The pass of a corner summed against a tensor `α` of its colour** (Section 14): in a trace, the corner `C_i`
before the interval `F` becomes the corner `C_j` after it, `α` read through the passage of the word of `F`. -/
theorem sum_trace_pass {s : Bool} {dim : ℕ → ℕ} {h : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLaw n H s dim h w F) (X Z : Matrix (Fin n) (Fin n) ℂ) (α : ℕ → ℂ) (y : List ℕ)
    (hy : Valid dim w y) :
    ∑ i : Fin n, α i.val * Matrix.trace (X * corner H s i * F y * Z) =
      ∑ j : Fin n, sumOver dim w (fun y' => (∑ i : Fin n, α i.val * wordBlock n h w j.val i.val y' y) *
        Matrix.trace (X * F y' * corner H s j * Z)) := by
  have e : ∀ i : Fin n, α i.val * Matrix.trace (X * corner H s i * F y * Z) =
      ∑ j : Fin n, sumOver dim w (fun y' => α i.val * wordBlock n h w j.val i.val y' y *
        Matrix.trace (X * F y' * corner H s j * Z)) := by
    intro i
    rw [show X * corner H s i * F y * Z = X * (corner H s i * F y) * Z by simp only [Matrix.mul_assoc],
      cornerLaw_apply hF i y hy, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_smul_sumOver, ← sumOver_mul_left]
    refine sumOver_congr dim w fun y' _ => ?_
    simp only [Matrix.mul_assoc]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sumOver_fin_sum]
  refine sumOver_congr dim w fun y' _ => ?_
  rw [Finset.sum_mul]

end Law

/-! ### The pass on named trees -/

section Named

variable {Kt : OpenKit} {ltr : ℕ → Letter} {Fz : List (Bool × CTree)} {T₀ : CTree}

/-- **The strip left by a pass**: on the leaf `k`, the strip of the word `dualWord Y` with first side the old legs
`y` and second side the new legs `ys` reversed, above a leaf with the same name. -/
def cornerPassStrip (Y : Word) (y ys : List ℕ) (k : ℕ) : CTree := .strip (WordNode.dualWord Y) y ys.reverse (.leaf k)

/-- **The pass of a corner on named trees** (Section 14): the root tree `T₀` of the vertex of the corner
of the shore `s` at its leaf `k`, summed against the corner `C_i` before the interval `F`, equals, over the indices of
the new legs, the tree with the strip `cornerPassStrip` at the leaf `k`, the renamed interval before the corner `C_j`, and
the cup joining the renamed legs `yf` to the strip legs `ys`. -/
theorem trace_pass_named (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ} (s : Bool)
    (hmate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (hgood : GoodFringes Kt letters Fz) (hold : MagicBlocks.OnWord letters (intervalWord Kt Fz))
    (hpass : LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) (Fz.map (toFringe Kt)))
    (nm : M2Names Kt ltr Fz T₀) (k : ℕ) (hk : k ∈ T₀.leaves) (hnd : T₀.leaves.Nodup) (p : ℕ) (hp : p < Kt.q)
    (X Z : Matrix (Fin Kt.q) (Fin Kt.q) ℂ) (κ ℓ : ℕ → ℕ)
    (hv : Valid Kt.dim (intervalWord Kt Fz) ((intervalLegs Fz).map ℓ)) :
    ∑ i : Fin Kt.q, T₀.val (Kt.strand s) p (Function.update κ k i.val) ℓ *
        Matrix.trace (X * corner Kt.H s i * fringeMat Kt Fz κ ℓ * Z) =
      ∑ j : Fin Kt.q, sumVars (fun n => Kt.dim (ltr n).1) (nm.yf ++ nm.ys) (fun ℓ' =>
        (T₀.substAt k (cornerPassStrip (intervalWord Kt Fz) (intervalLegs Fz) nm.ys k)).val (Kt.strand s) p
            (Function.update κ k j.val) ℓ' *
          joinVal nm.yf nm.ys ℓ' *
          Matrix.trace (X * fringeMat Kt (m2Renamed Fz nm.yf) κ ℓ' * corner Kt.H s j * Z)) ℓ := by
  set Y := intervalWord Kt Fz with hYdef
  set y := intervalLegs Fz with hydef
  have hFY : fringeWord (Fz.map (toFringe Kt)) = Y := fringeWord_map_toFringe Fz
  have hF : CornerLaw Kt.q Kt.H s Kt.dim (Kt.pass s) Y (fringeProd Kt.H (Fz.map (toFringe Kt))) := by
    rw [← hFY]; exact cornerLaw_fringeProd hH hn s _ hpass
  have hYlen : Y.length = y.length := (intervalLegs_length Fz hgood).symm
  have hYold : ∀ x ∈ Y, x.1 ∈ letters := hold
  -- the left side through the host product of the fringe leaves
  have lhs : ∀ i : Fin Kt.q, Matrix.trace (X * corner Kt.H s i * fringeMat Kt Fz κ ℓ * Z) =
      Matrix.trace (X * corner Kt.H s i * fringeProd Kt.H (Fz.map (toFringe Kt)) (y.map ℓ) * Z) := by
    intro i; rw [fringeMat_eq_fringeProd κ ℓ Fz hgood]
  simp only [lhs]
  rw [sum_trace_pass hF X Z (fun c => T₀.val (Kt.strand s) p (Function.update κ k c) ℓ) (y.map ℓ) hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the right side as two sums over assignments of `Y`
  rw [sumVars_append, sumVars_eq_sumOver Kt.dim ltr nm.yf,
    sumOver_eq_of_fst Kt.dim (nm.yf.map ltr) Y (by rw [List.map_map]; exact nm.dims_f)]
  refine sumOver_congr Kt.dim Y fun u hu => ?_
  have hlu : u.length = nm.yf.length := by rw [← hu.length_eq, hYlen, nm.len_f]
  rw [sumVars_eq_sumOver Kt.dim ltr nm.ys,
    sumOver_eq_of_fst Kt.dim (nm.ys.map ltr) Y (by rw [List.map_map]; exact nm.dims_s)]
  have key : ∀ v, Valid Kt.dim Y v →
      (T₀.substAt k (cornerPassStrip Y y nm.ys k)).val (Kt.strand s) p (Function.update κ k j.val)
          (assign (assign ℓ nm.yf u) nm.ys v) *
        joinVal nm.yf nm.ys (assign (assign ℓ nm.yf u) nm.ys v) *
        Matrix.trace (X * fringeMat Kt (m2Renamed Fz nm.yf) κ (assign (assign ℓ nm.yf u) nm.ys v) *
          corner Kt.H s j * Z) =
      (if u = v then 1 else 0) *
        ((∑ i : Fin Kt.q, T₀.val (Kt.strand s) p (Function.update κ k i.val) ℓ *
            wordBlock Kt.q (Kt.pass s) Y j.val i.val u (y.map ℓ)) *
          Matrix.trace (X * fringeProd Kt.H (Fz.map (toFringe Kt)) u * corner Kt.H s j * Z)) := by
    intro v hvv
    have hlv : v.length = nm.ys.length := by rw [← hvv.length_eq, hYlen, nm.len_s]
    set ℓ' := assign (assign ℓ nm.yf u) nm.ys v with hℓ'
    have hout : ∀ n, n ∉ nm.ys → n ∉ nm.yf → ℓ' n = ℓ n := fun n h1 h2 => by
      rw [hℓ', assign_of_not_mem _ nm.ys v h1, assign_of_not_mem ℓ nm.yf u h2]
    have hs : nm.ys.map ℓ' = v := map_assign _ nm.ys v nm.nodup_s hlv
    have hf : nm.yf.map ℓ' = u :=
      (List.map_congr_left fun n hn => assign_of_not_mem _ nm.ys v (nm.disj_f_s n hn)).trans
        (map_assign ℓ nm.yf u nm.nodup_f hlu)
    have hy : y.map ℓ' = y.map ℓ := List.map_congr_left fun n hn =>
      hout n (nm.disj_y_s n hn) (nm.disj_y_f n hn)
    have hx : ∀ (c : ℕ) (κ' : ℕ → ℕ), T₀.val (Kt.strand s) p κ' ℓ' = T₀.val (Kt.strand s) p κ' ℓ := fun c κ' =>
      CTree.val_congr_legs T₀ p κ' fun n hn => hout n (nm.fresh_x n hn).2 (nm.fresh_x n hn).1
    -- the tree with the strip at the leaf `k`
    have hstrip : (T₀.substAt k (cornerPassStrip Y y nm.ys k)).val (Kt.strand s) p (Function.update κ k j.val) ℓ' =
        ∑ i : Fin Kt.q, T₀.val (Kt.strand s) p (Function.update κ k i.val) ℓ *
          wordBlock Kt.q (Kt.pass s) Y j.val i.val v (y.map ℓ) := by
      rw [CTree.val_substAt' k _ T₀ hk hnd p hp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.update_idem, hx i.val]
      congr 1
      simp only [cornerPassStrip, CTree.val, Function.update_self]
      rw [Finset.sum_eq_single (⟨j.val, j.isLt⟩ : Fin (Kt.strand s).q) (fun c _ hc => by
        have : ¬ c.val = j.val := fun e => hc (Fin.ext e)
        simp [this]) (by simp)]
      simp only [↓reduceIte, mul_one]
      have e := wordBlock_dualWord Kt.q (Kt.pass s) Y (fun x hx => hmate x (hYold x hx)) i.val j.val
        (y.map ℓ') (nm.ys.map ℓ') i.isLt j.isLt (by rw [List.length_map, hYlen])
        (by rw [List.length_map, hYlen, nm.len_s])
      simp only [List.map_reverse]
      show wordBlock Kt.q (Kt.pass s) (WordNode.dualWord Y) i.val j.val (y.map ℓ').reverse (nm.ys.map ℓ').reverse =
        wordBlock Kt.q (Kt.pass s) Y j.val i.val v (y.map ℓ)
      rw [e, hs, hy]
    -- the renamed interval
    have hren : fringeMat Kt (m2Renamed Fz nm.yf) κ ℓ' = fringeProd Kt.H (Fz.map (toFringe Kt)) u := by
      rw [m2Renamed, fringeMat_mapLegs, fringeMat_eq_fringeProd κ _ Fz hgood, ← List.map_map,
        map_renameTo y nm.yf nm.nodup_y (by rw [nm.len_f]), hf]
    have hjoin : joinVal nm.yf nm.ys ℓ' = if u = v then 1 else 0 := by
      simp only [joinVal, hs, hf]
    rw [hstrip, hren, hjoin]
    by_cases e : u = v
    · subst e; simp only [↓reduceIte]; ring
    · simp only [e, ↓reduceIte]; ring
  rw [sumOver_congr Kt.dim Y key, MagicBlocks.sumOver_delta Kt.dim Y u hu]

end Named

/-! ### The surgery at a corner name summed on both sides -/

/-- **The surgery of a value at a corner name summed on both sides**: the colour of the name `k` stays summed, and
new legs `new` enter the sum, when at every visited assignment of the other names the sum over the colour of `k` of
the old integrand equals the sum over the colour of `k` of the sum over the indices of `new` of the new integrand. -/
theorem sumVars_surgery_same (q : ℕ) (ldim ldim' : ℕ → ℕ) (corners legs new : List ℕ) (k : ℕ)
    (hk : k ∈ corners) (hnd : corners.Nodup) (hld : ∀ n ∈ legs, ldim' n = ldim n)
    (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (base lbase : ℕ → ℕ)
    (hpt : ∀ κ ℓ, Visits (fun _ => q) (corners.erase k) base κ → Visits ldim legs lbase ℓ →
      sumVars (fun _ => q) [k] (fun κ₁ => I κ₁ ℓ) κ =
        sumVars (fun _ => q) [k] (fun κ₁ => sumVars ldim' new (I' κ₁) ℓ) κ) :
    sumVars (fun _ => q) corners (fun κ => sumVars ldim legs (I κ) lbase) base =
      sumVars (fun _ => q) corners (fun κ => sumVars ldim' (legs ++ new) (I' κ) lbase) base := by
  have hperm : corners.Perm ([k] ++ corners.erase k) := List.perm_cons_erase hk
  have hnd' : ([k] ++ corners.erase k).Nodup := hperm.nodup_iff.mp hnd
  rw [sumVars_perm _ hperm hnd, sumVars_perm _ hperm hnd, sumVars_append, sumVars_append,
    sumVars_disjoint_comm _ [k] (corners.erase k) hnd', sumVars_disjoint_comm _ [k] (corners.erase k) hnd']
  refine sumVars_congr_on _ (corners.erase k) _ _ base fun κ hκ => ?_
  conv_lhs => rw [sumVars_sumVars_comm]
  simp only [sumVars_append]
  conv_rhs => rw [sumVars_sumVars_comm]
  rw [sumVars_congr_range ldim' ldim legs hld]
  exact sumVars_congr_on _ legs _ _ lbase fun ℓ hℓ => hpt κ ℓ hκ hℓ

/-! ### A pass between two frames -/

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **A pass between two frames** (Section 14): in the black face listed `a :: b :: L` (`right a = r`), the
corner of the shore `s` at the leaf `cname r` of the root tree `T₀` of the vertex `⟨v₀, ds, T₀⟩` passes the fringes of
`b`. These are renamed by `yf` and appended to the fringes of `a`; the fringes of `b` become empty; the leaf gets the
strip `cornerPassStrip` through their word, with second side `ys` (reversed) and a leaf of the same name below it; the
regions gain the cup joining `yf` to `ys`. The name of the corner is read only by its leaf and by the host. -/
structure PassStep (Kt : OpenKit) (s : Bool) (fr fr' : Frame D) where
  pre : List (VRec D)
  post : List (VRec D)
  v₀ : D
  ds : List D
  T₀ : CTree
  r : D
  a : D
  b : D
  L : List D
  preB : List (List D)
  postB : List (List D)
  nm : M2Names Kt fr'.ltr (fr.dc.fringes b) T₀
  verts : fr.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post
  verts' : fr'.verts = pre ++ ⟨v₀, ds, T₀.substAt (fr.dc.cname r)
    (cornerPassStrip (intervalWord Kt (fr.dc.fringes b)) (intervalLegs (fr.dc.fringes b)) nm.ys (fr.dc.cname r))⟩ :: post
  blacks : fr.blacks = preB ++ (a :: b :: L) :: postB
  blacks' : fr'.blacks = fr.blacks
  right_a : fr.dc.right a = r
  shore_r : fr.dc.shore r = s
  shore_v : fr.dc.shore v₀ = s
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes' : fr'.dc.fringes = Function.update (Function.update fr.dc.fringes a
    (fr.dc.fringes a ++ m2Renamed (fr.dc.fringes b) nm.yf)) b []
  a_ne_b : a ≠ b
  corners' : fr'.corners = fr.corners
  cornersNodup : fr.corners.Nodup
  k_corner : fr.dc.cname r ∈ fr.corners
  root_corner : fr.dc.cname v₀ ∈ fr.corners
  legs' : fr'.legs = fr.legs ++ (nm.yf ++ nm.ys)
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  y_legs : ∀ n ∈ intervalLegs (fr.dc.fringes b), n ∈ fr.legs
  y_dims : (intervalLegs (fr.dc.fringes b)).map (fun n => (fr.ltr n).1) =
    (intervalWord Kt (fr.dc.fringes b)).map Prod.fst
  leaf_k : fr.dc.cname r ∈ T₀.leaves
  leaves_nodup : T₀.leaves.Nodup
  root_k : fr.dc.cname v₀ ≠ fr.dc.cname r
  next_k : fr.dc.cname (fr.dc.right b) ≠ fr.dc.cname r
  fringe_leaves : ∀ e, ∀ f ∈ fr.dc.fringes e, f.2.leaves = []
  rest_verts : ∀ v ∈ pre ++ post, (∀ k ∈ v.tree.leaves, k ≠ fr.dc.cname r) ∧
    fr.dc.cname v.root ≠ fr.dc.cname r ∧ ∀ n ∈ v.tree.legs, n ∉ nm.yf ∧ n ∉ nm.ys
  rest_host : ∀ e, (e ∈ L ∨ ∃ L' ∈ preB ++ postB, e ∈ L') →
    fr.dc.cname (fr.dc.right e) ≠ fr.dc.cname r ∧ e ≠ a ∧ e ≠ b ∧
      ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ nm.yf ∧ n ∉ nm.ys
  legs_a : ∀ n ∈ intervalLegs (fr.dc.fringes a), n ∉ nm.yf ∧ n ∉ nm.ys
  outer_colours : ∀ (κ ℓ : ℕ → ℕ) (c : ℕ),
    fr.outerVal Kt (Function.update κ (fr.dc.cname r) c) ℓ = fr.outerVal Kt κ ℓ
  region : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ n, n ∉ nm.yf ++ nm.ys → ℓ' n = ℓ n) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ * joinVal nm.yf nm.ys ℓ'

namespace PassStep

variable {fr fr' : Frame D} {s : Bool} (st : PassStep Kt s fr fr')

/-- **The value is kept by a pass** (Section 14). -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ}
    (hmate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, Kt.pass s (x.1, !x.2) j i a b = Kt.pass s x i j b a)
    (good : GoodFringes Kt letters (fr.dc.fringes st.b))
    (hold : MagicBlocks.OnWord letters (intervalWord Kt (fr.dc.fringes st.b)))
    (pass : LeavesPass (H := Kt.H) s Kt.dim (Kt.pass s) ((fr.dc.fringes st.b).map (toFringe Kt))) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  set k := fr.dc.cname st.r with hk
  set Fz := fr.dc.fringes st.b with hFz
  unfold Frame.value
  rw [st.legs', st.corners']
  refine sumVars_surgery_same Kt.q (fr.ldim Kt) (fr'.ldim Kt) fr.corners fr.legs (st.nm.yf ++ st.nm.ys) k
    st.k_corner st.cornersNodup (fun n hn' => by simp only [Frame.ldim, st.ltr_old n hn'])
    (fr.integrand Kt) (fr'.integrand Kt) (markBase m₁ m₂) (fun _ => 0) ?_
  intro κ ℓ hκ hℓ
  -- the valid assignment of the old legs of the interval
  have hv : Valid Kt.dim (intervalWord Kt Fz) ((intervalLegs Fz).map ℓ) :=
    valid_of_dims Kt.dim fr.ltr ℓ _ _ st.y_dims fun n hn' => hℓ.1 n (st.y_legs n hn')
  -- the parts of the integrands that do not move
  set p := κ (fr.dc.cname st.v₀) with hp
  set cb := κ (fr.dc.cname (fr.dc.right st.b)) with hcb
  set X := fringeMat Kt (fr.dc.fringes st.a) κ ℓ with hX
  set Z := cornerAt Kt (fr.dc.shore (fr.dc.right st.b)) cb * fr.dc.hostWord Kt st.L κ ℓ with hZ
  set Rest := (st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod * (st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
    (st.preB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ)).prod *
      (st.postB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ)).prod * fr.regionProd ℓ * fr.outerVal Kt κ ℓ
    with hRest
  have hupd : ∀ (c : ℕ) (k' : ℕ), k' ≠ k → Function.update κ k c k' = κ k' := fun c k' h' =>
    Function.update_of_ne h' c κ
  -- the old integrand at the colour `i` of the corner
  have old : ∀ i : Fin Kt.q, fr.integrand Kt (Function.update κ k i.val) ℓ =
      Rest * (st.T₀.val (Kt.strand s) p (Function.update κ k i.val) ℓ *
        Matrix.trace (X * corner Kt.H s i * fringeMat Kt Fz κ ℓ * Z)) := by
    intro i
    have hvv : ∀ v ∈ st.pre ++ st.post, fr.dc.vertexVal Kt v (Function.update κ k i.val) ℓ =
        fr.dc.vertexVal Kt v κ ℓ := by
      intro v hv'
      have h' := st.rest_verts v hv'
      simp only [Deco.vertexVal]
      rw [hupd _ _ h'.2.1]
      exact CTree.val_congr_colours _ _ _ fun k' hk' => hupd _ _ (h'.1 k' hk')
    have hhost : ∀ L', (∀ e ∈ L', e ∈ st.L ∨ ∃ L'' ∈ st.preB ++ st.postB, e ∈ L'') →
        fr.dc.hostWord Kt L' (Function.update κ k i.val) ℓ = fr.dc.hostWord Kt L' κ ℓ := by
      intro L' hL'
      refine Deco.hostWord_congr _ _ L' _ _ _ _ fun e he => ⟨fringeMat_colours _ (st.fringe_leaves e) _ _ _, rfl, ?_⟩
      exact hupd _ _ (st.rest_host e (hL' e he)).1
    have hpre : (st.pre.map fun v => fr.dc.vertexVal Kt v (Function.update κ k i.val) ℓ) =
        st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv' => hvv v (List.mem_append_left _ hv')
    have hpost : (st.post.map fun v => fr.dc.vertexVal Kt v (Function.update κ k i.val) ℓ) =
        st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv' => hvv v (List.mem_append_right _ hv')
    have hpreB : (st.preB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' (Function.update κ k i.val) ℓ)) =
        st.preB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ) :=
      List.map_congr_left fun L' hL' => by
        rw [hhost L' fun e he => .inr ⟨L', List.mem_append_left _ hL', he⟩]
    have hpostB : (st.postB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' (Function.update κ k i.val) ℓ)) =
        st.postB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ) :=
      List.map_congr_left fun L' hL' => by
        rw [hhost L' fun e he => .inr ⟨L', List.mem_append_right _ hL', he⟩]
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts, st.blacks, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons]
    rw [hpre, hpost, hpreB, hpostB, st.outer_colours κ ℓ i.val]
    have vx : fr.dc.vertexVal Kt ⟨st.v₀, st.ds, st.T₀⟩ (Function.update κ k i.val) ℓ =
        st.T₀.val (Kt.strand s) p (Function.update κ k i.val) ℓ := by
      simp only [Deco.vertexVal, st.shore_v]
      rw [hupd _ _ st.root_k]
    have hF : Matrix.trace (fr.dc.hostWord Kt (st.a :: st.b :: st.L) (Function.update κ k i.val) ℓ) =
        Matrix.trace (X * corner Kt.H s i * fringeMat Kt Fz κ ℓ * Z) := by
      rw [Deco.hostWord_cons, Deco.hostWord_cons, hhost st.L fun e he => .inl he]
      simp only [st.right_a, st.shore_r]
      rw [Function.update_self, hupd _ _ st.next_k, cornerAt_of_lt s i.isLt,
        fringeMat_colours _ (st.fringe_leaves st.a) _ κ ℓ, fringeMat_colours _ (st.fringe_leaves st.b) _ κ ℓ]
      simp only [hX, hZ, hcb, hFz, Fin.eta, Matrix.mul_assoc]
    rw [vx, hF]
    simp only [hRest]
    ring
  -- the new integrand at the colour `j` of the corner
  have new : ∀ (j : Fin Kt.q) (ℓ' : ℕ → ℕ), (∀ n, n ∉ st.nm.yf ++ st.nm.ys → ℓ' n = ℓ n) →
      fr'.integrand Kt (Function.update κ k j.val) ℓ' =
        Rest * ((st.T₀.substAt k (cornerPassStrip (intervalWord Kt Fz) (intervalLegs Fz) st.nm.ys k)).val (Kt.strand s) p
            (Function.update κ k j.val) ℓ' *
          joinVal st.nm.yf st.nm.ys ℓ' *
          Matrix.trace (X * fringeMat Kt (m2Renamed Fz st.nm.yf) κ ℓ' * corner Kt.H s j * Z)) := by
    intro j ℓ' hℓ'
    have hfresh : ∀ n, (n ∉ st.nm.yf ∧ n ∉ st.nm.ys) → ℓ' n = ℓ n := fun n h' =>
      hℓ' n (by simp only [List.mem_append, not_or]; exact h')
    have hvv : ∀ v ∈ st.pre ++ st.post, fr'.dc.vertexVal Kt v (Function.update κ k j.val) ℓ' =
        fr.dc.vertexVal Kt v κ ℓ := by
      intro v hv'
      have h' := st.rest_verts v hv'
      simp only [Deco.vertexVal, st.shore', st.cname']
      rw [hupd _ _ h'.2.1, CTree.val_congr_legs _ _ _ fun n hn' => hfresh n (h'.2.2 n hn')]
      exact CTree.val_congr_colours _ _ _ fun k' hk' => hupd _ _ (h'.1 k' hk')
    have hhost : ∀ L', (∀ e ∈ L', e ∈ st.L ∨ ∃ L'' ∈ st.preB ++ st.postB, e ∈ L'') →
        fr'.dc.hostWord Kt L' (Function.update κ k j.val) ℓ' = fr.dc.hostWord Kt L' κ ℓ := by
      intro L' hL'
      refine Deco.hostWord_congr _ _ L' _ _ _ _ fun e he => ?_
      have h' := st.rest_host e (hL' e he)
      refine ⟨?_, by rw [st.shore', st.right'], by rw [st.cname', st.right', hupd _ _ h'.1]⟩
      rw [st.fringes', Function.update_of_ne h'.2.2.1, Function.update_of_ne h'.2.1,
        fringeMat_colours _ (st.fringe_leaves e) _ κ ℓ']
      exact fringeMat_congr_legs _ _ fun n hn' => hfresh n (h'.2.2.2 n hn')
    have hreg := st.region (Function.update κ k j.val) ℓ ℓ' hℓ'
    rw [st.outer_colours κ ℓ j.val] at hreg
    have hpre : (st.pre.map fun v => fr'.dc.vertexVal Kt v (Function.update κ k j.val) ℓ') =
        st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv' => hvv v (List.mem_append_left _ hv')
    have hpost : (st.post.map fun v => fr'.dc.vertexVal Kt v (Function.update κ k j.val) ℓ') =
        st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ :=
      List.map_congr_left fun v hv' => hvv v (List.mem_append_right _ hv')
    have hpreB : (st.preB.map fun L' => Matrix.trace (fr'.dc.hostWord Kt L' (Function.update κ k j.val) ℓ')) =
        st.preB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ) :=
      List.map_congr_left fun L' hL' => by
        rw [hhost L' fun e he => .inr ⟨L', List.mem_append_left _ hL', he⟩]
    have hpostB : (st.postB.map fun L' => Matrix.trace (fr'.dc.hostWord Kt L' (Function.update κ k j.val) ℓ')) =
        st.postB.map fun L' => Matrix.trace (fr.dc.hostWord Kt L' κ ℓ) :=
      List.map_congr_left fun L' hL' => by
        rw [hhost L' fun e he => .inr ⟨L', List.mem_append_right _ hL', he⟩]
    simp only [Frame.integrand, Frame.vertexProd, Frame.hostProd, st.verts', st.blacks', st.blacks, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons]
    rw [hpre, hpost, hpreB, hpostB]
    have vx : fr'.dc.vertexVal Kt ⟨st.v₀, st.ds, st.T₀.substAt k
        (cornerPassStrip (intervalWord Kt Fz) (intervalLegs Fz) st.nm.ys k)⟩ (Function.update κ k j.val) ℓ' =
        (st.T₀.substAt k (cornerPassStrip (intervalWord Kt Fz) (intervalLegs Fz) st.nm.ys k)).val (Kt.strand s) p
          (Function.update κ k j.val) ℓ' := by
      simp only [Deco.vertexVal, st.shore', st.cname', st.shore_v]
      rw [hupd _ _ st.root_k]
    have hF : Matrix.trace (fr'.dc.hostWord Kt (st.a :: st.b :: st.L) (Function.update κ k j.val) ℓ') =
        Matrix.trace (X * fringeMat Kt (m2Renamed Fz st.nm.yf) κ ℓ' * corner Kt.H s j * Z) := by
      rw [Deco.hostWord_cons, Deco.hostWord_cons, hhost st.L fun e he => .inl he]
      have fa : fr'.dc.fringes st.a = fr.dc.fringes st.a ++ m2Renamed Fz st.nm.yf := by
        rw [st.fringes', Function.update_of_ne st.a_ne_b, Function.update_self]
      have fb : fr'.dc.fringes st.b = [] := by rw [st.fringes', Function.update_self]
      have hren : fringeMat Kt (m2Renamed Fz st.nm.yf) (Function.update κ k j.val) ℓ' =
          fringeMat Kt (m2Renamed Fz st.nm.yf) κ ℓ' := by
        refine fringeMat_colours _ (fun f hf => ?_) _ _ _
        simp only [m2Renamed, List.mem_map] at hf
        obtain ⟨g, hg, rfl⟩ := hf
        rw [CTree.leaves_mapLegs]
        exact st.fringe_leaves st.b g hg
      rw [fa, fb]
      simp only [st.right', st.shore', st.cname', st.right_a, st.shore_r]
      rw [Function.update_self, hupd _ _ st.next_k, cornerAt_of_lt s j.isLt, fringeMat_append,
        fringeMat_colours _ (st.fringe_leaves st.a) _ κ ℓ',
        fringeMat_congr_legs (fr.dc.fringes st.a) κ fun n hn' => hfresh n (st.legs_a n hn'), hren]
      simp only [fringeMat, List.map_nil, List.prod_nil, one_mul, hX, hZ, hcb, Fin.eta, Matrix.mul_assoc]
    rw [vx, hF, mul_assoc _ (fr'.regionProd ℓ'), hreg]
    simp only [hRest]
    ring
  -- the sums over the colour of the corner
  have hpq : p < Kt.q := hκ.1 _ ((List.mem_erase_of_ne st.root_k).mpr st.root_corner)
  simp only [sumVars]
  rw [Finset.sum_congr rfl fun i _ => old i, ← Finset.mul_sum,
    trace_pass_named hH hn s hmate good hold pass st.nm k st.leaf_k st.leaves_nodup p hpq X Z κ ℓ hv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sumVars_mul_left]
  exact sumVars_congr_on _ _ _ _ ℓ fun ℓ' hv' => (new j ℓ' hv'.2).symm

end PassStep

end SymPlGH.Decision.Even.Open
