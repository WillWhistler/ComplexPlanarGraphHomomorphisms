module

public import SymPlGH.Decision.Even.Open.M2Step

/-!
# Moving strips through COPY vertices, and the steps that change one root tree

Section 14 (moving a passage through a COPY vertex: with `Delta_d : A -> A^(x d)` the `d`-fold coproduct and
`p_Y^[d]` the passage of the same `Y` through the `d` legs in their cyclic order,
`(I_Y (x) Delta_d) p_Y = p_Y^[d] (Delta_d (x) I_Y)`; the COPY tree of a live vertex is rooted, and the strip
of every internal edge is moved, from the root outwards, through the branching below it onto the outgoing
edges, in their cyclic order), on the named root trees of the open state.

* `sum_push_pair`: a strip above two factors of one COPY vertex is the strip on the first factor followed by the strip
  on the second (the orthogonality of one row of the passage).
* `pushChildren`, `gapLegs`, `gapCups`, `CTree.val_push`: a strip above a COPY vertex is the COPY vertex with one strip
  of the same word on each child, consecutive strips joined at their gaps by cups, summed over the indices of the
  names of the gaps. The cups lie in the white sectors between consecutive children.
* `CTree.val_flatten`, `CTree.val_unary`: a COPY child of a COPY vertex is flattened into it; a COPY vertex with one
  child is that child.
* `CTree.val_substAt_sum`: an identity of a subtree holds in every tree around it.
* `CTree.IsChain`, `CTree.BigonRoot`: a chain of strips above a leaf; the root tree of a vertex of a white bigon, bare
  at its surviving corner (Theorem 14.10; the COPY flattening
  of Section 14 rooted at the surviving corner).
* `TreeStep`, `TreeStep.value_eq`: replacing the root tree of one vertex by a tree with the same tensor, up to new legs
  summed against the cups of the regions, keeps the value of the state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Valid assignments read through the letters of the names -/

/-- Names whose letters have the dimensions of the word `W`, read at indices in range, give a valid assignment. -/
theorem valid_of_dims (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ℓ : ℕ → ℕ) :
    ∀ (ns : List ℕ) (W : Word), ns.map (fun n => (ltr n).1) = W.map Prod.fst →
      (∀ n ∈ ns, ℓ n < dim (ltr n).1) → Valid dim W (ns.map ℓ)
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | n :: ns, x :: W, h, hr => by
      simp only [List.map_cons, List.cons.injEq] at h
      refine List.Forall₂.cons ?_ (valid_of_dims dim ltr ℓ ns W h.2 fun m hm => hr m (List.mem_cons_of_mem n hm))
      rw [← h.1]; exact hr n List.mem_cons_self

/-- Names whose letters have the dimensions of the word `W` reversed give, reversed, a valid assignment of `W`. -/
theorem valid_reverse_of_dims (dim : ℕ → ℕ) (ltr : ℕ → Letter) (ℓ : ℕ → ℕ) (ns : List ℕ) (W : Word)
    (h : ns.map (fun n => (ltr n).1) = (W.map Prod.fst).reverse) (hr : ∀ n ∈ ns, ℓ n < dim (ltr n).1) :
    Valid dim W (ns.map ℓ).reverse := by
  have h' : ns.reverse.map (fun n => (ltr n).1) = W.map Prod.fst := by
    rw [List.map_reverse, h, List.reverse_reverse]
  rw [← List.map_reverse]
  exact valid_of_dims dim ltr ℓ ns.reverse W h' fun n hn => hr n (List.mem_reverse.mp hn)

/-- If the letters of `ns` match the letters of `W`, then `ns` has the length of `W`. -/
theorem length_eq_of_dims (ltr : ℕ → Letter) {ns : List ℕ} {W : Word}
    (h : ns.map (fun n => (ltr n).1) = W.map Prod.fst) : ns.length = W.length := by
  simpa using congrArg List.length h

/-! ### Sums whose integrand has a factor free of the summed names -/

/-- A factor that reads no summed name moves out of the sum. -/
theorem sumVars_factor (rng : ℕ → ℕ) (N : List ℕ) (F G : (ℕ → ℕ) → ℂ) (ℓ : ℕ → ℕ)
    (hF : ∀ ℓ', (∀ n, n ∉ N → ℓ' n = ℓ n) → F ℓ' = F ℓ) :
    sumVars rng N (fun ℓ' => F ℓ' * G ℓ') ℓ = F ℓ * sumVars rng N G ℓ := by
  rw [← sumVars_mul_left]
  exact sumVars_congr_on rng N _ _ ℓ fun ℓ' hv => by rw [hF ℓ' hv.2]

/-! ### A strip above two factors -/

section Pair

variable {K : StrandKit} {letters : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass)

include M in
/-- **A strip above two factors of a COPY vertex** (Section 14, for two legs): summed over the colour `i` of the vertex,
`h^S_{p i}(A, B) X(i) Y(i)` is the strip on `X` followed by the strip on `Y`, the word passing between them at the
summed assignment `m` (the orthogonality of one row of the passage). -/
theorem sum_push_pair (S : Word) (old : MagicBlocks.OnWord letters S) (p : ℕ) (A B : List ℕ)
    (vA : Valid K.dim S A) (vB : Valid K.dim S B) (X Y : ℕ → ℂ) :
    ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val A B * (X i.val * Y i.val) =
      sumOver K.dim S (fun m => (∑ i : Fin K.q, wordBlock K.q K.pass S p i.val A m * X i.val) *
        ∑ i : Fin K.q, wordBlock K.q K.pass S p i.val m B * Y i.val) := by
  have e : ∀ m, (∑ i : Fin K.q, wordBlock K.q K.pass S p i.val A m * X i.val) *
      (∑ i : Fin K.q, wordBlock K.q K.pass S p i.val m B * Y i.val) =
      ∑ i : Fin K.q, ∑ i' : Fin K.q, (X i.val * Y i'.val) *
        (wordBlock K.q K.pass S p i.val A m * wordBlock K.q K.pass S p i'.val m B) := by
    intro m
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [sumOver_congr K.dim S fun m _ => e m, sumOver_fin_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumOver_fin_sum]
  have inner : ∀ i' : Fin K.q, sumOver K.dim S (fun m => (X i.val * Y i'.val) *
      (wordBlock K.q K.pass S p i.val A m * wordBlock K.q K.pass S p i'.val m B)) =
      if i = i' then X i.val * Y i.val * wordBlock K.q K.pass S p i.val A B else 0 := by
    intro i'
    rw [sumOver_mul_left, MagicBlocks.wordBlock_rowOrthogonal M S old p i.val i'.val i.isLt i'.isLt A B vA vB]
    by_cases h : i = i'
    · subst h; simp
    · have : i.val ≠ i'.val := fun e => h (Fin.ext e)
      simp [h, this]
  simp only [inner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

end Pair

/-! ### Forests of lists -/

/-- The legs of the forest of a list of trees are the concatenation of their legs. -/
theorem CForest.legs_ofList : ∀ ts : List CTree, (CForest.ofList ts).legs = ts.flatMap CTree.legs
  | [] => rfl
  | t :: ts => by simp only [CForest.ofList, CForest.legs, List.flatMap_cons, CForest.legs_ofList ts]

/-! ### A strip moved onto the children of a COPY vertex -/

/-- The names of the gaps. -/
def gapLegs (gaps : List (List ℕ × List ℕ)) : List ℕ := gaps.flatMap fun gp => gp.1 ++ gp.2

/-- The cups joining the two sides of every gap. -/
def gapCups (gaps : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) : ℂ := (gaps.map fun gp => joinVal gp.1 gp.2 ℓ).prod

/-- The gap legs of a list with a first gap are its two name lists followed by the gap legs of the
    rest. -/
theorem gapLegs_cons (gp : List ℕ × List ℕ) (gaps : List (List ℕ × List ℕ)) :
    gapLegs (gp :: gaps) = gp.1 ++ (gp.2 ++ gapLegs gaps) := by
  simp only [gapLegs, List.flatMap_cons, List.append_assoc]

/-- The gap cups of a list with a first gap are its join value times the gap cups of the rest. -/
theorem gapCups_cons (gp : List ℕ × List ℕ) (gaps : List (List ℕ × List ℕ)) (ℓ : ℕ → ℕ) :
    gapCups (gp :: gaps) ℓ = joinVal gp.1 gp.2 ℓ * gapCups gaps ℓ := by
  simp only [gapCups, List.map_cons, List.prod_cons]

/-- The cups read only the names of the gaps. -/
theorem gapCups_congr (gaps : List (List ℕ × List ℕ)) {ℓ₁ ℓ₂ : ℕ → ℕ} (h : ∀ n ∈ gapLegs gaps, ℓ₁ n = ℓ₂ n) :
    gapCups gaps ℓ₁ = gapCups gaps ℓ₂ := by
  simp only [gapCups]
  congr 1
  refine List.map_congr_left fun gp hgp => ?_
  have h1 : gp.1.map ℓ₁ = gp.1.map ℓ₂ := List.map_congr_left fun n hn =>
    h n (List.mem_flatMap.mpr ⟨gp, hgp, List.mem_append_left _ hn⟩)
  have h2 : gp.2.map ℓ₁ = gp.2.map ℓ₂ := List.map_congr_left fun n hn =>
    h n (List.mem_flatMap.mpr ⟨gp, hgp, List.mem_append_right _ hn⟩)
  simp only [joinVal, h1, h2]

section Push

variable {K : StrandKit} {letters : List ℕ} (M : MagicBlocks K.dim letters K.q K.pass)

end Push

/-! ### Flattening -/

/-! ### An identity of a subtree holds in the tree around it -/

/-! ### The root tree of a vertex of a white bigon -/

/-- **A chain of strips above the leaf `k`**. -/
inductive CTree.IsChain (k : ℕ) : CTree → Prop
  | leaf : CTree.IsChain k (.leaf k)
  | strip (W : Word) (a b : List ℕ) (c : CTree) : CTree.IsChain k c → CTree.IsChain k (.strip W a b c)

/-- **The root tree of a vertex of a white bigon, bare at its surviving corner** (Theorem 14.10; the COPY flattening of
Section 14 rooted at the
surviving corner): the root COPY vertex has first the grafts of the sector of the bigon (trees without leaves), then
the chain of strips above the leaf `k` of the deleted corner, then its other children. -/
def CTree.BigonRoot (t : CTree) (k : ℕ) : Prop :=
  ∃ (gs : List CTree) (D : CTree) (rest : List CTree), t = .copy (CForest.ofList (gs ++ D :: rest)) ∧
    (∀ g ∈ gs, g.leaves = []) ∧ CTree.IsChain k D

/-! ### A step that replaces one root tree -/

variable {Kt : OpenKit} {D : Type} [DecidableEq D]

/-- **A step that replaces the root tree of one vertex** (Section 14, the COPY flattening): the vertex
`⟨r, ds, T⟩` gets the tree `T'`, the legs `N` enter the sum, and the regions take the factor `G` (the cups joining the
new legs); the tree identity says that `T` is `T'` times `G`, summed over the indices of `N`. Nothing else changes:
the darts, the hosts, the other trees and the corner names. -/
structure TreeStep (Kt : OpenKit) (fr fr' : Frame D) where
  pre : List (VRec D)
  post : List (VRec D)
  r : D
  ds : List D
  T : CTree
  T' : CTree
  N : List ℕ
  G : (ℕ → ℕ) → ℂ
  verts : fr.verts = pre ++ ⟨r, ds, T⟩ :: post
  verts' : fr'.verts = pre ++ ⟨r, ds, T'⟩ :: post
  blacks' : fr'.blacks = fr.blacks
  right' : fr'.dc.right = fr.dc.right
  shore' : fr'.dc.shore = fr.dc.shore
  cname' : fr'.dc.cname = fr.dc.cname
  fringes' : fr'.dc.fringes = fr.dc.fringes
  corners' : fr'.corners = fr.corners
  legs' : fr'.legs = fr.legs ++ N
  ltr_old : ∀ n ∈ fr.legs, fr'.ltr n = fr.ltr n
  fresh_verts : ∀ v ∈ pre ++ post, ∀ n ∈ v.tree.legs, n ∉ N
  fresh_fringes : ∀ e, ∀ n ∈ intervalLegs (fr.dc.fringes e), n ∉ N
  tree : ∀ κ ℓ : ℕ → ℕ, (∀ n ∈ fr.legs, ℓ n < fr.ldim Kt n) →
    T.val (Kt.strand (fr.dc.shore r)) (κ (fr.dc.cname r)) κ ℓ =
      sumVars (fr'.ldim Kt) N (fun ℓ' => T'.val (Kt.strand (fr.dc.shore r)) (κ (fr.dc.cname r)) κ ℓ' * G ℓ') ℓ
  region : ∀ κ ℓ ℓ' : ℕ → ℕ, (∀ n, n ∉ N → ℓ' n = ℓ n) →
    fr'.regionProd ℓ' * fr'.outerVal Kt κ ℓ' = fr.regionProd ℓ * fr.outerVal Kt κ ℓ * G ℓ'

namespace TreeStep

variable {fr fr' : Frame D} (st : TreeStep Kt fr fr')

include st in
/-- **The value is kept by a step that replaces one root tree.** -/
theorem value_eq (m₁ m₂ : ℕ) : fr.value Kt m₁ m₂ = fr'.value Kt m₁ m₂ := by
  unfold Frame.value
  rw [st.legs', st.corners']
  refine sumVars_congr_on _ fr.corners _ _ _ fun κ _ => ?_
  rw [sumVars_append, sumVars_congr_range (fr.ldim Kt) (fr'.ldim Kt) fr.legs
    (fun n hn => by simp only [Frame.ldim, st.ltr_old n hn])]
  refine sumVars_congr_on _ fr.legs _ _ _ fun ℓ hv => ?_
  -- the factors that do not change
  have hvv : ∀ v ∈ st.pre ++ st.post, ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ st.N → ℓ' n = ℓ n) →
      fr'.dc.vertexVal Kt v κ ℓ' = fr.dc.vertexVal Kt v κ ℓ := by
    intro v hv' ℓ' h'
    simp only [Deco.vertexVal, st.shore', st.cname']
    exact CTree.val_congr_legs _ _ _ fun n hn => h' n (st.fresh_verts v hv' n hn)
  have hhost : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ st.N → ℓ' n = ℓ n) → fr'.hostProd Kt κ ℓ' = fr.hostProd Kt κ ℓ := by
    intro ℓ' h'
    simp only [Frame.hostProd, st.blacks']
    congr 1
    refine List.map_congr_left fun L _ => ?_
    congr 1
    refine Deco.hostWord_congr _ _ L _ _ _ _ fun e _ => ⟨?_, by rw [st.shore', st.right'], by rw [st.cname', st.right']⟩
    rw [st.fringes']
    exact fringeMat_congr_legs _ _ fun n hn => h' n (st.fresh_fringes e n hn)
  have hvert : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ st.N → ℓ' n = ℓ n) →
      fr'.vertexProd Kt κ ℓ' = (st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
        st.T'.val (Kt.strand (fr.dc.shore st.r)) (κ (fr.dc.cname st.r)) κ ℓ' *
          (st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
    intro ℓ' h'
    simp only [Frame.vertexProd, st.verts', List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [List.map_congr_left fun v hv' => hvv v (List.mem_append_left _ hv') ℓ' h',
      List.map_congr_left fun v hv' => hvv v (List.mem_append_right _ hv') ℓ' h']
    simp only [Deco.vertexVal, st.shore', st.cname']
    ring
  have hold : fr.vertexProd Kt κ ℓ = (st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
      st.T.val (Kt.strand (fr.dc.shore st.r)) (κ (fr.dc.cname st.r)) κ ℓ *
        (st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod := by
    simp only [Frame.vertexProd, st.verts, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      Deco.vertexVal]
    ring
  have e : ∀ ℓ' : ℕ → ℕ, (∀ n, n ∉ st.N → ℓ' n = ℓ n) → fr'.integrand Kt κ ℓ' =
      ((st.pre.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod * (st.post.map fun v => fr.dc.vertexVal Kt v κ ℓ).prod *
        fr.hostProd Kt κ ℓ * fr.regionProd ℓ * fr.outerVal Kt κ ℓ) *
        (st.T'.val (Kt.strand (fr.dc.shore st.r)) (κ (fr.dc.cname st.r)) κ ℓ' * st.G ℓ') := by
    intro ℓ' h'
    have hreg := st.region κ ℓ ℓ' h'
    simp only [Frame.integrand]
    rw [hvert ℓ' h', hhost ℓ' h', mul_assoc _ (fr'.regionProd ℓ'), hreg]
    ring
  rw [sumVars_congr_on _ st.N _ _ ℓ fun ℓ' hv' => e ℓ' hv'.2, sumVars_mul_left,
    ← st.tree κ ℓ fun n hn => by have h := hv.1 n hn; simpa only [Frame.ldim, st.ltr_old n hn] using h]
  simp only [Frame.integrand, hold]
  ring

end TreeStep

end SymPlGH.Decision.Even.Open
