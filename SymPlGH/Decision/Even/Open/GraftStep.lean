module

public import SymPlGH.Decision.Even.Open.TreeNorm

/-!
# The transfer of root grafts into a host interval

Theorem 14.10 and Lemma 14.9 (a
decoder grafted at the root tree of `x` equals a leaf next to a corner of `x`, by `P_i j_L(f) = f_i P_i`): the first
children of the root COPY vertex of a vertex, trees without leaves, leave the root tree and are appended, on the
shore of the vertex, to the fringes of the edge that ends at the root corner; the host reads each of them as a leaf
`j_s` next to the corner, which is the tensor of the graft at the colour of the corner.

* `jLeaf_mul_corner`, `fringeMat_mul_cornerAt`: leaves of the shore `s` before a corner of `s` are the product of
  their tensors at the colour of the corner.
* `GraftStep`, `GraftStep.value_eq`: the transfer keeps the value of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Leaves before a corner of their shore -/

section Leaves

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH hn in
/-- **A leaf of the shore `s` before a corner of `s`** is its tensor at the colour of the corner. -/
theorem jLeaf_mul_corner (s : Bool) (T : ℕ → ℂ) (x : Fin n) : jLeaf H s T * corner H s x = T x.val • corner H s x := by
  cases s
  · simp only [corner, Bool.false_eq_true, ↓reduceIte]
    exact jLeaf_false_mul_Pc H T x
  · simp only [corner, ↓reduceIte]
    exact jLeaf_true_mul_Qc hH hn T x

end Leaves

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **Leaves of the shore `s` before a corner of `s`** (`j_s(g) C_c = g_c C_c`): the host interval of the trees `gs`
on the shore `s` before the corner of `s` at the colour `c` is the product of their tensors at `c`. -/
theorem fringeMat_mul_cornerAt (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) (s : Bool) (c : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ gs : List CTree, fringeMat Kt (gs.map fun g => (s, g)) κ ℓ * cornerAt Kt s c =
      (gs.map fun g => g.val (Kt.strand s) c κ ℓ).prod • cornerAt Kt s c
  | [] => by simp [fringeMat]
  | g :: gs => by
      have ih := fringeMat_mul_cornerAt hH hn s c κ ℓ gs
      simp only [fringeMat, List.map_cons, List.map_map, List.prod_cons] at ih ⊢
      rw [Matrix.mul_assoc]
      simp only [Function.comp_def] at ih ⊢
      rw [ih, Matrix.mul_smul]
      by_cases hc : c < Kt.q
      · rw [cornerAt_of_lt s hc, jLeaf_mul_corner hH hn, smul_smul, mul_comm]
      · simp [cornerAt, hc]

/-- **The transfer of root grafts into a host interval** (for Theorem 14.10; Lemma 14.7, `j_s(g) C_c = g_c C_c`): the
vertex `⟨r, ds, .copy (gs ++ rest)⟩` loses its first children `gs` (trees without leaves), which are appended on its
shore to the fringes of the edge `e` ending at its root corner (`right e = r`), in the black face
`L₁ ++ e :: L₂`. The darts, the names and the readings of the regions do not change. -/
structure GraftStep (Kt : OpenKit) (fr fr' : Frame D) where
  pre : List (VRec D)
  post : List (VRec D)
  r : D
  ds : List D
  gs : List CTree
  rest : List CTree
  e : D
  preB : List (List D)
  postB : List (List D)
  L₁ : List D
  L₂ : List D
  verts : fr.verts = pre ++ ⟨r, ds, .copy (CForest.ofList (gs ++ rest))⟩ :: post
  verts' : fr'.verts = pre ++ ⟨r, ds, .copy (CForest.ofList rest)⟩ :: post
  blacks : fr.blacks = preB ++ (L₁ ++ e :: L₂) :: postB
  blacks' : fr'.blacks = fr.blacks
  e_once : e ∉ L₁ ∧ e ∉ L₂ ∧ ∀ L ∈ preB ++ postB, e ∉ L
  right_e : fr.dc.right e = r
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes' : fr'.dc.fringes =
    Function.update fr.dc.fringes e (fr.dc.fringes e ++ gs.map fun g => (fr.dc.shore r, g))
  corners' : fr'.corners = fr.corners
  legs' : fr'.legs = fr.legs
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  region : ∀ (κ ℓ : ℕ → ℕ), fr'.regionProd ℓ * fr'.outerVal Kt κ ℓ = fr.regionProd ℓ * fr.outerVal Kt κ ℓ

namespace GraftStep

variable {fr fr' : Frame D} (st : GraftStep Kt fr fr')

include st in
/-- **The value is kept by the transfer of root grafts** (Theorem 14.10). -/
theorem value_eq (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) (m₁ m₂ : ℕ) :
    fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  unfold Frame.value
  rw [st.corners', st.legs']
  refine sumVars_congr _ fr.corners _ _ _ fun κ => ?_
  rw [sumVars_congr_range (fr.ldim Kt) (fr'.ldim Kt) fr.legs
    (fun n hn' => by simp only [Frame.ldim, st.ltr_old n hn'])]
  refine sumVars_congr _ fr.legs _ _ _ fun ℓ => ?_
  -- the product of the grafts at the colour of the root corner
  set c := κ (fr.dc.cname st.r) with hc
  set s := fr.dc.shore st.r with hs
  set G : ℂ := (st.gs.map fun g => g.val (Kt.strand s) c κ ℓ).prod with hG
  -- the vertices
  have hvv : ∀ v : VRec D, fr'.dc.vertexVal Kt v κ ℓ = fr.dc.vertexVal Kt v κ ℓ := fun v => by
    simp only [Deco.vertexVal, st.shore', st.cname']
  have vert : fr.vertexProd Kt κ ℓ = G * fr'.vertexProd Kt κ ℓ := by
    simp only [Frame.vertexProd, st.verts, st.verts', List.map_append, List.map_cons, List.prod_append,
      List.prod_cons, hvv]
    simp only [Deco.vertexVal, CTree.val, CForest.val_ofList, List.map_append, List.prod_append, hG, hc, hs]
    ring
  -- the hosts
  have host_off : ∀ L : List D, st.e ∉ L → fr'.dc.hostWord Kt L κ ℓ = fr.dc.hostWord Kt L κ ℓ := by
    intro L hL
    refine Deco.hostWord_congr _ _ L _ _ _ _ fun d hd => ⟨?_, by rw [st.shore', st.right'],
      by rw [st.cname', st.right']⟩
    have hde : d ≠ st.e := fun h' => hL (h' ▸ hd)
    rw [st.fringes', Function.update_of_ne hde]
  have hostE : fr'.dc.hostWord Kt (st.L₁ ++ st.e :: st.L₂) κ ℓ = G • fr.dc.hostWord Kt (st.L₁ ++ st.e :: st.L₂) κ ℓ := by
    simp only [Deco.hostWord, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    have h₁ := host_off st.L₁ st.e_once.1
    have h₂ := host_off st.L₂ st.e_once.2.1
    simp only [Deco.hostWord] at h₁ h₂
    rw [h₁, h₂, st.fringes', Function.update_self, st.right', st.shore', st.cname', st.right_e, fringeMat_append,
      Matrix.mul_assoc (fringeMat Kt (fr.dc.fringes st.e) κ ℓ), ← hs, ← hc,
      fringeMat_mul_cornerAt hH hn s c κ ℓ st.gs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hG]
  have host : fr'.hostProd Kt κ ℓ = G * fr.hostProd Kt κ ℓ := by
    simp only [Frame.hostProd, st.blacks', st.blacks, List.map_append, List.map_cons, List.prod_append,
      List.prod_cons]
    have hpre : (st.preB.map fun L => (fr'.dc.hostWord Kt L κ ℓ).trace) =
        st.preB.map fun L => (fr.dc.hostWord Kt L κ ℓ).trace := List.map_congr_left fun L hL => by
      rw [host_off L (st.e_once.2.2 L (List.mem_append_left _ hL))]
    have hpost : (st.postB.map fun L => (fr'.dc.hostWord Kt L κ ℓ).trace) =
        st.postB.map fun L => (fr.dc.hostWord Kt L κ ℓ).trace := List.map_congr_left fun L hL => by
      rw [host_off L (st.e_once.2.2 L (List.mem_append_right _ hL))]
    rw [hostE, Matrix.trace_smul, smul_eq_mul, hpre, hpost]
    ring
  simp only [Frame.integrand]
  rw [vert, host, mul_assoc _ (fr'.regionProd ℓ), st.region κ ℓ]
  ring

end GraftStep

end SymPlGH.Decision.Even.Open
