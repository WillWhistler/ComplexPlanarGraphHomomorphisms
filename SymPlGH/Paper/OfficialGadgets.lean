module

public import SymPlGH.Paper.ConditionF
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Gadgets with sides and weights as official inputs with ordered ports

A gadget with sides whose inner vertices carry weights (functions of the colour
of the vertex) has the value

  `∑_f (∏_i [f(tᵢ) = xᵢ]) (∏_{v inner} w_v(f v)) ∏_e B(f(ends of e))`,

the sum over the colourings `f` that respect the sides (`blockWeightedGadgetValue`).
With all weights one this is `blockGadgetValue`. Its value does not change when
edges are reversed; it is zero when an edge joins two vertices of one side.

Every such gadget whose edges join the two sides is an official input with ordered
ports (`ResidueBoundaryGadget`) of a presentation whose fields give the weights:
its vertices are numbered side by side, its edges run from the left end to the
right end, and the terminal drawing is the ordered boundary drawing
(`exists_residueBoundaryGadget`). Its value read in the algebraic numbers is the
weighted value of the gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

section Weighted

variable {K L R : Type} [Field K] [Fintype L] [Fintype R]

/-- **The value of a gadget with sides and weights at its inner vertices.** -/
def blockWeightedGadgetValue (B : Matrix L R K) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (wt : V → L ⊕ R → K)
    (x : Fin n → L ⊕ R) : K :=
  ∑ f : {f : Fin n ⊕ V → L ⊕ R // ∀ v, shore (f v) = sort v},
    (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) * (∏ v, wt v (f.val (.inr v))) *
      ∏ e, blockTable B (f.val (G.src e)) (f.val (G.dst e))

theorem blockWeightedGadgetValue_one (B : Matrix L R K) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) :
    blockWeightedGadgetValue B G sort (fun _ _ => 1) = blockGadgetValue B G sort := by
  funext x
  unfold blockWeightedGadgetValue blockGadgetValue
  simp only [Finset.prod_const_one, mul_one]

/-- Reversing edges does not change the weighted value. -/
theorem blockWeightedGadgetValue_reorient (B : Matrix L R K) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (flip : E → Bool) (sort : Fin n ⊕ V → Fin 2)
    (wt : V → L ⊕ R → K) :
    blockWeightedGadgetValue B (G.reorient flip) sort wt = blockWeightedGadgetValue B G sort wt := by
  funext x
  unfold blockWeightedGadgetValue
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [MultiGraph.reorient]
  by_cases h : flip e
  · simp only [h, ite_true]; exact blockTable_symmetric B _ _
  · simp only [h]; rfl

/-- A gadget with an edge inside one side has the weighted value zero. -/
theorem blockWeightedGadgetValue_eq_zero (B : Matrix L R K) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (wt : V → L ⊕ R → K)
    (e : E) (same : sort (G.src e) = sort (G.dst e)) :
    blockWeightedGadgetValue B G sort wt = 0 := by
  funext x
  unfold blockWeightedGadgetValue
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
  have h1 := f.2 (G.src e)
  have h2 := f.2 (G.dst e)
  rw [same] at h1
  have hsh := h1.trans h2.symm
  rcases hs : f.val (G.src e) with a | b <;> rcases hd : f.val (G.dst e) with c | d <;>
    rw [hs, hd] at hsh <;> simp [shore] at hsh <;> simp [blockTable, Matrix.fromBlocks]

end Weighted

section Numbered

variable {K : Type} [Field K] {a b : ℕ} (B : Fin a → Fin b → K) {n : ℕ} {V E : Type} [Fintype V]
  [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2)
  (wt : V → Fin a ⊕ Fin b → K) {a' b' : ℕ} (ψ : Fin n ⊕ V ≃ Fin a' ⊕ Fin b')
  (hsort : ∀ u, sort u = Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) (ψ u))
  (row : E → Fin a') (col : E → Fin b')
  (hsrc : ∀ e, ψ (G.src e) = .inl (row e)) (hdst : ∀ e, ψ (G.dst e) = .inr (col e))

include hsort hsrc hdst in
/-- **The weighted value of a gadget whose vertices are numbered side by side**
and whose edges run from the left end to the right end: a sum over the colourings
of the left and of the right vertices. -/
theorem blockWeightedGadgetValue_eq_sum (x : Fin n → Fin a ⊕ Fin b) :
    blockWeightedGadgetValue (Matrix.of B) G sort wt x =
      ∑ left : Fin a' → Fin a, ∑ right : Fin b' → Fin b,
        (∏ i, if Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c)) (ψ (.inl i)) = x i
          then (1 : K) else 0) *
        (∏ v, wt v (Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c)) (ψ (.inr v)))) *
        ∏ e, B (left (row e)) (right (col e)) := by
  have hdef : blockWeightedGadgetValue (Matrix.of B) G sort wt x =
      ∑ f : {f : Fin n ⊕ V → Fin a ⊕ Fin b // ∀ v, shore (f v) = sort v},
        (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) * (∏ v, wt v (f.val (.inr v))) *
          ∏ e, blockTable (Matrix.of B) (f.val (G.src e)) (f.val (G.dst e)) := by
    unfold blockWeightedGadgetValue
    congr!
  rw [hdef, sum_shore_subtype sort
    (fun f => (∏ i, if f (.inl i) = x i then (1 : K) else 0) * (∏ v, wt v (f (.inr v))) *
      ∏ e, blockTable (Matrix.of B) (f (G.src e)) (f (G.dst e)))]
  let e := Equiv.arrowCongr ψ (Equiv.refl (Fin a ⊕ Fin b))
  rw [← e.symm.sum_comp]
  have he (u : Fin a' ⊕ Fin b' → Fin a ⊕ Fin b) (w) : e.symm u w = u (ψ w) := rfl
  have step (u : Fin a' ⊕ Fin b' → Fin a ⊕ Fin b) :
      (∏ w, shoreWeight (sort w) (e.symm u w)) *
        ((∏ i, if e.symm u (.inl i) = x i then (1 : K) else 0) * (∏ v, wt v (e.symm u (.inr v))) *
          ∏ f, blockTable (Matrix.of B) (e.symm u (G.src f)) (e.symm u (G.dst f))) =
      (∏ s, shoreWeight (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) s) (u s)) *
        ((∏ i, if u (ψ (.inl i)) = x i then (1 : K) else 0) * (∏ v, wt v (u (ψ (.inr v)))) *
          ∏ f, blockTable (Matrix.of B) (u (.inl (row f))) (u (.inr (col f)))) := by
    have hw : (∏ w, shoreWeight (sort w) (e.symm u w) : K) =
        ∏ s, shoreWeight (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) s) (u s) := by
      refine Fintype.prod_equiv ψ _ _ fun w => ?_
      rw [he, hsort]
    rw [hw]
    simp only [he, hsrc, hdst]
  simp only [step]
  rw [sum_colourings_sumElim]
  have split (y : Fin a' → Fin a ⊕ Fin b) (z : Fin b' → Fin a ⊕ Fin b) :
      (∏ s, shoreWeight (Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) s) (Sum.elim y z s) : K) =
        (∏ v, shoreWeight 0 (y v)) * ∏ c, shoreWeight 1 (z c) := by
    rw [Fintype.prod_sum_type]; rfl
  simp only [split, mul_assoc, ← Finset.mul_sum]
  refine (sum_shoreWeight_zero _).trans ?_
  refine Finset.sum_congr rfl fun left _ => ?_
  refine (sum_shoreWeight_one _).trans ?_
  refine Finset.sum_congr rfl fun right _ => ?_
  simp [blockTable, Matrix.fromBlocks]

end Numbered

section Official

theorem PlaneDrawing.cast_point {V E : Type} {G₁ G₂ : MultiGraph V E} (h : G₁ = G₂)
    (D : PlaneDrawing G₁) : (h ▸ D).point = D.point := by
  subst h; rfl

theorem PlaneDrawing.cast_curve {V E : Type} {G₁ G₂ : MultiGraph V E} (h : G₁ = G₂)
    (D : PlaneDrawing G₁) : (h ▸ D).curve = D.curve := by
  subst h; rfl

variable {l r : ℕ} {P : TwoSorted.Presentation l r} (R : ResiduePalette P)
  {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
  (word : Fin n → Bool) (sort : V → Fin 2)

/-- The sides of all vertices of a gadget: those of the word at the terminals. -/
abbrev fullSort : Fin n ⊕ V → Fin 2 := Sum.elim (wordSide word) sort

/-- The vertices on the left side. -/
abbrev LeftVertex := {u : Fin n ⊕ V // fullSort word sort u = 0}

/-- The vertices on the right side. -/
abbrev RightVertex := {u : Fin n ⊕ V // ¬ fullSort word sort u = 0}

/-- The numbering of the vertices side by side. -/
def sideNumbering : Fin n ⊕ V ≃
    Fin (Fintype.card (LeftVertex word sort)) ⊕ Fin (Fintype.card (RightVertex word sort)) :=
  (Equiv.sumCompl (fun u => fullSort word sort u = 0)).symm.trans
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))

theorem sideNumbering_left {u : Fin n ⊕ V} (h : fullSort word sort u = 0) :
    sideNumbering word sort u = .inl (Fintype.equivFin _ ⟨u, h⟩) := by
  simp [sideNumbering, Equiv.sumCompl, h]

theorem sideNumbering_right {u : Fin n ⊕ V} (h : ¬ fullSort word sort u = 0) :
    sideNumbering word sort u = .inr (Fintype.equivFin _ ⟨u, h⟩) := by
  simp [sideNumbering, Equiv.sumCompl, h]

theorem sort_eq_sideNumbering (u : Fin n ⊕ V) :
    fullSort word sort u =
      Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) (sideNumbering word sort u) := by
  by_cases h : fullSort word sort u = 0
  · rw [sideNumbering_left word sort h, h]; rfl
  · rw [sideNumbering_right word sort h]
    simp only [Sum.elim_inr]
    rcases Fin.exists_fin_two.mp ⟨fullSort word sort u, rfl⟩ with e | e
    · exact absurd e h
    · exact e

/-- The edges reversed so that they run from the left end to the right end. -/
def leftFirst (e : E) : Bool := decide (fullSort word sort (G.src e) ≠ 0)

variable {G word sort}
variable (bip : ∀ e, fullSort word sort (G.src e) ≠ fullSort word sort (G.dst e))

include bip in
theorem fin2_other {x y : Fin 2} (h : x ≠ y) (hx : ¬ x = 0) : y = 0 := by
  omega

include bip in
theorem reorient_src_left (e : E) :
    fullSort word sort ((G.reorient (leftFirst G word sort)).src e) = 0 := by
  have := bip e
  simp only [MultiGraph.reorient, leftFirst]
  by_cases h : fullSort word sort (G.src e) = 0
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
    omega

include bip in
theorem reorient_dst_right (e : E) :
    ¬ fullSort word sort ((G.reorient (leftFirst G word sort)).dst e) = 0 := by
  have := bip e
  simp only [MultiGraph.reorient, leftFirst]
  by_cases h : fullSort word sort (G.src e) = 0
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    rw [h] at this; exact fun h' => this h'.symm
  · simp [h]

/-- The left end of an edge, numbered. -/
def edge_row (e : E) : Fin (Fintype.card (LeftVertex word sort)) :=
  Fintype.equivFin _ ⟨_, reorient_src_left bip e⟩

/-- The right end of an edge, numbered. -/
def edgeCol (e : E) : Fin (Fintype.card (RightVertex word sort)) :=
  Fintype.equivFin _ ⟨_, reorient_dst_right bip e⟩

theorem sideNumbering_src (e : E) :
    sideNumbering word sort ((G.reorient (leftFirst G word sort)).src e) = .inl (edge_row bip e) :=
  sideNumbering_left word sort _

theorem sideNumbering_dst (e : E) :
    sideNumbering word sort ((G.reorient (leftFirst G word sort)).dst e) = .inr (edgeCol bip e) :=
  sideNumbering_right word sort _

/-- **The official graph of a gadget with sides**: the left and the right vertices
numbered, one edge occurrence per edge, from its left end to its right end. -/
abbrev officialCode : TwoSorted.GraphCode where
  leftVertices := Fintype.card (LeftVertex word sort)
  rightVertices := Fintype.card (RightVertex word sort)
  edges := List.ofFn fun i : Fin (Fintype.card E) =>
    ((edge_row bip ((Fintype.equivFin E).symm i)).val, (edgeCol bip ((Fintype.equivFin E).symm i)).val)

theorem officialCode_length : (officialCode bip).edges.length = Fintype.card E := List.length_ofFn

/-- The edge of the gadget of an edge occurrence of the official graph. -/
def officialEdge : E ≃ Fin (officialCode bip).edges.length :=
  (Fintype.equivFin E).trans (finCongr (officialCode_length bip).symm)

theorem officialCode_get (i : Fin (officialCode bip).edges.length) :
    (officialCode bip).edges.get i =
      ((edge_row bip ((officialEdge bip).symm i)).val, (edgeCol bip ((officialEdge bip).symm i)).val) := by
  rw [List.get_eq_getElem]
  simp only [officialCode, List.getElem_ofFn, officialEdge, Equiv.symm_trans_apply, finCongr_symm,
    finCongr_apply]
  rfl

theorem officialCode_valid : (officialCode bip).Valid := fun i => by
  rw [officialCode_get]
  exact ⟨(edge_row bip _).isLt, (edgeCol bip _).isLt⟩

theorem officialCode_toGraph :
    (officialCode bip).toGraph (officialCode_valid bip) =
      (G.reorient (leftFirst G word sort)).relabel (sideNumbering word sort) (officialEdge bip) := by
  have hs (i : Fin (officialCode bip).edges.length) :
      ((officialCode bip).toGraph (officialCode_valid bip)).src i =
        ((G.reorient (leftFirst G word sort)).relabel (sideNumbering word sort)
          (officialEdge bip)).src i := by
    show Sum.inl _ = sideNumbering word sort _
    rw [sideNumbering_src bip]
    exact congrArg Sum.inl (Fin.ext (congrArg Prod.fst (officialCode_get bip i)))
  have hd (i : Fin (officialCode bip).edges.length) :
      ((officialCode bip).toGraph (officialCode_valid bip)).dst i =
        ((G.reorient (leftFirst G word sort)).relabel (sideNumbering word sort)
          (officialEdge bip)).dst i := by
    show Sum.inr _ = sideNumbering word sort _
    rw [sideNumbering_dst bip]
    exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd (officialCode_get bip i)))
  cases h : (officialCode bip).toGraph (officialCode_valid bip)
  rw [h] at hs hd
  cases h' : (G.reorient (leftFirst G word sort)).relabel (sideNumbering word sort) (officialEdge bip)
  rw [h'] at hs hd
  congr 1 <;> funext i
  exacts [hs i, hd i]

theorem equivFin_left_symm {u : Fin n ⊕ V} {j : Fin (Fintype.card (LeftVertex word sort))}
    (h : sideNumbering word sort u = .inl j) : ((Fintype.equivFin _).symm j).val = u := by
  by_cases hu : fullSort word sort u = 0
  · rw [sideNumbering_left word sort hu] at h
    rw [← Sum.inl_injective h, Equiv.symm_apply_apply]
  · rw [sideNumbering_right word sort hu] at h; cases h

theorem equivFin_right_symm {u : Fin n ⊕ V} {c : Fin (Fintype.card (RightVertex word sort))}
    (h : sideNumbering word sort u = .inr c) : ((Fintype.equivFin _).symm c).val = u := by
  by_cases hu : fullSort word sort u = 0
  · rw [sideNumbering_left word sort hu] at h; cases h
  · rw [sideNumbering_right word sort hu] at h
    rw [← Sum.inr_injective h, Equiv.symm_apply_apply]

include bip in
theorem officialCode_leftDegree (j : Fin (Fintype.card (LeftVertex word sort))) :
    (officialCode bip).leftDegree j = vertexDegree G ((Fintype.equivFin _).symm j).val := by
  set u := ((Fintype.equivFin (LeftVertex word sort)).symm j).val with hu
  have hu0 : fullSort word sort u = 0 := ((Fintype.equivFin (LeftVertex word sort)).symm j).property
  have step1 : (officialCode bip).leftDegree j =
      (Finset.univ.filter fun e : E => edge_row bip e = j).card := by
    unfold TwoSorted.GraphCode.leftDegree
    refine Finset.card_bij (fun i _ => (officialEdge bip).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [officialCode_get] at hi
      exact Fin.ext hi
    · intro i _ i' _ h; exact (officialEdge bip).symm.injective h
    · intro e he
      refine ⟨officialEdge bip e, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [officialCode_get, Equiv.symm_apply_apply, he]
  have step2 (e : E) : edge_row bip e = j ↔ (G.reorient (leftFirst G word sort)).src e = u := by
    unfold edge_row
    rw [hu, Equiv.apply_eq_iff_eq_symm_apply]
    exact ⟨fun h => by rw [← h], fun h => Subtype.ext h⟩
  rw [step1, vertexDegree_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show (if edge_row bip e = j then 1 else 0) =
    (if (G.reorient (leftFirst G word sort)).src e = u then 1 else 0) from if_congr (step2 e) rfl rfl]
  have be := bip e
  simp only [MultiGraph.reorient, leftFirst]
  by_cases hs : G.src e = u
  · have : ¬ G.dst e = u := fun hd => be (by rw [hs, hd])
    have hs0 : fullSort word sort (G.src e) = 0 := hs ▸ hu0
    simp [hs, this, hu0]
  · by_cases hd : G.dst e = u
    · have hd0 : fullSort word sort (G.dst e) = 0 := hd ▸ hu0
      have hs0 : fullSort word sort (G.src e) ≠ 0 := fun h => be (h.trans hd0.symm)
      simp [hs, hd, hs0]
    · by_cases f : fullSort word sort (G.src e) = 0 <;> simp [hs, hd, f]

include bip in
theorem officialCode_rightDegree (c : Fin (Fintype.card (RightVertex word sort))) :
    (officialCode bip).rightDegree c = vertexDegree G ((Fintype.equivFin _).symm c).val := by
  set u := ((Fintype.equivFin (RightVertex word sort)).symm c).val with hu
  have hu0 : ¬ fullSort word sort u = 0 := ((Fintype.equivFin (RightVertex word sort)).symm c).property
  have step1 : (officialCode bip).rightDegree c =
      (Finset.univ.filter fun e : E => edgeCol bip e = c).card := by
    unfold TwoSorted.GraphCode.rightDegree
    refine Finset.card_bij (fun i _ => (officialEdge bip).symm i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [officialCode_get] at hi
      exact Fin.ext hi
    · intro i _ i' _ h; exact (officialEdge bip).symm.injective h
    · intro e he
      refine ⟨officialEdge bip e, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [officialCode_get, Equiv.symm_apply_apply, he]
  have step2 (e : E) : edgeCol bip e = c ↔ (G.reorient (leftFirst G word sort)).dst e = u := by
    unfold edgeCol
    rw [hu, Equiv.apply_eq_iff_eq_symm_apply]
    exact ⟨fun h => by rw [← h], fun h => Subtype.ext h⟩
  rw [step1, vertexDegree_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show (if edgeCol bip e = c then 1 else 0) =
    (if (G.reorient (leftFirst G word sort)).dst e = u then 1 else 0) from if_congr (step2 e) rfl rfl]
  have be := bip e
  simp only [MultiGraph.reorient, leftFirst]
  by_cases hs : G.src e = u
  · have : ¬ G.dst e = u := fun hd => be (by rw [hs, hd])
    have hs0 : ¬ fullSort word sort (G.src e) = 0 := hs ▸ hu0
    simp [hs, this, hu0]
  · by_cases hd : G.dst e = u
    · have hd0 : ¬ fullSort word sort (G.dst e) = 0 := hd ▸ hu0
      have hs0 : fullSort word sort (G.src e) = 0 := by
        rcases Fin.exists_fin_two.mp ⟨fullSort word sort (G.src e), rfl⟩ with h | h
        · exact h
        · rcases Fin.exists_fin_two.mp ⟨fullSort word sort (G.dst e), rfl⟩ with h' | h'
          · exact absurd h' hd0
          · exact absurd (h.trans h'.symm) be
      simp [hs, hd, hs0]
    · by_cases f : fullSort word sort (G.src e) = 0 <;> simp [hs, hd, f]

variable (d : TerminalDrawing G)

/-- The drawing of the official graph: the terminal drawing, with the edges
reversed and the vertices and edges renumbered. -/
def officialDrawing : PlaneDrawing ((officialCode bip).toGraph (officialCode_valid bip)) :=
  (officialCode_toGraph bip).symm ▸
    ((d.drawing.reorient (leftFirst G word sort)).relabel (sideNumbering word sort) (officialEdge bip))

theorem officialDrawing_point (v) :
    (officialDrawing bip d).point v = d.drawing.point ((sideNumbering word sort).symm v) := by
  unfold officialDrawing
  exact congrFun (PlaneDrawing.cast_point (officialCode_toGraph bip).symm _) v

theorem officialDrawing_curve_height (e) (t : unitInterval) (ht : Inside t) :
    0 < ((officialDrawing bip d).curve e t).2 := by
  unfold officialDrawing
  rw [congrFun (PlaneDrawing.cast_curve (officialCode_toGraph bip).symm _) e]
  show 0 < (((d.drawing.reorient (leftFirst G word sort)).curve ((officialEdge bip).symm e)) t).2
  simp only [PlaneDrawing.reorient]
  split_ifs
  · exact d.curve_above _ _ ((inside_symm_iff t).mpr ht)
  · exact d.curve_above _ _ ht

/-- The official plane input of a gadget with sides. -/
abbrev officialInput : TwoSorted.PlaneInput :=
  ⟨officialCode bip, officialCode_valid bip, ⟨officialDrawing bip d⟩⟩

/-- The terminals of the gadget as the ordered ports of the official input. -/
abbrev officialPorts : Fin n ↪ ShoreVertices (officialInput bip d).val :=
  ⟨fun i => sideNumbering word sort (.inl i), (sideNumbering word sort).injective.comp Sum.inl_injective⟩

theorem officialPorts_ordered : (officialInput bip d).HasOrderedBoundary (officialPorts bip d) := by
  refine ⟨toPlanarHomDrawing (officialDrawing bip d), fun v => ?_, fun e t ht => ?_, fun i => ?_, ?_⟩
  · show 0 ≤ ((officialDrawing bip d).point v).2
    rw [officialDrawing_point]
    rcases (sideNumbering word sort).symm v with i | w
    · exact (d.terminal_axis i).ge
    · exact (d.inner_above w).le
  · exact officialDrawing_curve_height bip d e t ht
  · show ((officialDrawing bip d).point (sideNumbering word sort (.inl i))).2 = 0
    rw [officialDrawing_point, Equiv.symm_apply_apply]
    exact d.terminal_axis i
  · intro i i' h
    show ((officialDrawing bip d).point (sideNumbering word sort (.inl i))).1 <
      ((officialDrawing bip d).point (sideNumbering word sort (.inl i'))).1
    rw [officialDrawing_point, officialDrawing_point, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact d.terminal_order h

theorem officialPorts_typed (i : Fin n) : shoreSide (officialPorts bip d i) = word i := by
  show shoreSide (sideNumbering word sort (.inl i)) = word i
  by_cases h : fullSort word sort (.inl i) = 0
  · rw [sideNumbering_left word sort h]
    simp only [fullSort, Sum.elim_inl, wordSide] at h
    cases hw : word i
    · rfl
    · rw [hw] at h; exact absurd h (by decide)
  · rw [sideNumbering_right word sort h]
    simp only [fullSort, Sum.elim_inl, wordSide] at h
    cases hw : word i
    · rw [hw] at h; exact absurd rfl h
    · rfl

variable (markL : V → List (Fin P.leftFields.length)) (markR : V → List (Fin P.rightFields.length))

/-- The official fielded input: the marks of the inner vertices, none at the
terminals. -/
abbrev officialFielded : FieldedInput P where
  graph := officialInput bip d
  leftMarks j := Sum.elim (fun _ => []) markL ((Fintype.equivFin (LeftVertex word sort)).symm j).val
  rightMarks c := Sum.elim (fun _ => []) markR ((Fintype.equivFin (RightVertex word sort)).symm c).val

variable (legalL : ∀ v, sort v = 0 →
    ((markL v).map R.left_grade).sum % R.leftOrder = vertexDegree G (.inr v) % R.leftOrder)
  (legalR : ∀ v, ¬ sort v = 0 →
    ((markR v).map R.right_grade).sum % R.rightOrder = vertexDegree G (.inr v) % R.rightOrder)

include legalL legalR in
theorem officialFielded_legal :
    R.LawOffBoundary (officialFielded bip d markL markR) (Set.range (officialPorts bip d)) := by
  constructor
  · intro j hj
    set u := ((Fintype.equivFin (LeftVertex word sort)).symm j) with hu
    have hψ : sideNumbering word sort u.val = .inl j := by
      rw [sideNumbering_left word sort u.property, hu]
      exact congrArg Sum.inl (Equiv.apply_symm_apply _ j)
    rcases hval : u.val with i | v
    · exact absurd ⟨i, by rw [hval] at hψ; exact hψ⟩ hj
    · have hs : sort v = 0 := by have := u.property; rw [hval] at this; exact this
      have deg := officialCode_leftDegree bip j
      rw [← hu, hval] at deg
      show ((Sum.elim (fun _ => []) markL u.val).map R.left_grade).sum % R.leftOrder =
        (officialCode bip).leftDegree j % R.leftOrder
      rw [hval, deg]
      exact legalL v hs
  · intro c hc
    set u := ((Fintype.equivFin (RightVertex word sort)).symm c) with hu
    have hψ : sideNumbering word sort u.val = .inr c := by
      rw [sideNumbering_right word sort u.property, hu]
      exact congrArg Sum.inr (Equiv.apply_symm_apply _ c)
    rcases hval : u.val with i | v
    · exact absurd ⟨i, by rw [hval] at hψ; exact hψ⟩ hc
    · have hs : ¬ sort v = 0 := by have := u.property; rw [hval] at this; exact this
      have deg := officialCode_rightDegree bip c
      rw [← hu, hval] at deg
      show ((Sum.elim (fun _ => []) markR u.val).map R.right_grade).sum % R.rightOrder =
        (officialCode bip).rightDegree c % R.rightOrder
      rw [hval, deg]
      exact legalR v hs

/-- **The official gadget of a gadget with sides and marks.** -/
abbrev officialGadget : ResidueBoundaryGadget R word where
  input := officialFielded bip d markL markR
  ports := officialPorts bip d
  typed := officialPorts_typed bip d
  ordered := officialPorts_ordered bip d
  legal := officialFielded_legal R bip d markL markR legalL legalR

omit legalL legalR in
/-- The weight of an inner vertex of the gadget: the product of the fields of its
marks at the colour. -/
def officialWeight (v : V) : Fin l ⊕ Fin r → P.field.K
  | .inl x => ((markL v).map fun k => P.leftFields.get k x).prod
  | .inr y => ((markR v).map fun k => P.rightFields.get k y).prod

variable {markL markR legalL legalR} in
theorem officialGadget_ports (i : Fin n) :
    (officialGadget R bip d markL markR legalL legalR).ports i = sideNumbering word sort (.inl i) := rfl

theorem officialGadget_leftMarks {u : Fin n ⊕ V} {j} (h : sideNumbering word sort u = .inl j) :
    (officialGadget R bip d markL markR legalL legalR).input.leftMarks j =
      Sum.elim (fun _ => []) markL u := by
  show Sum.elim (fun _ => []) markL ((Fintype.equivFin (LeftVertex word sort)).symm j).val = _
  rw [equivFin_left_symm h]

theorem officialGadget_rightMarks {u : Fin n ⊕ V} {j} (h : sideNumbering word sort u = .inr j) :
    (officialGadget R bip d markL markR legalL legalR).input.rightMarks j =
      Sum.elim (fun _ => []) markR u := by
  show Sum.elim (fun _ => []) markR ((Fintype.equivFin (RightVertex word sort)).symm j).val = _
  rw [equivFin_right_symm h]

theorem officialGadget_notPort {v : V} {s} (h : sideNumbering word sort (.inr v) = s) :
    s ∉ Set.range (officialGadget R bip d markL markR legalL legalR).ports := by
  rintro ⟨i, hi⟩
  rw [officialGadget_ports, ← h] at hi
  exact Sum.inl_ne_inr ((sideNumbering word sort).injective hi)

/-- **The official gadget has the weighted value of the gadget**, read in the
algebraic numbers. -/
theorem officialGadget_tensor (c : Fin n → Fin l ⊕ Fin r) :
    P.field.intoQbar ((officialGadget R bip d markL markR legalL legalR).tensor c) =
      blockWeightedGadgetValue (Matrix.of fun x y => P.field.intoQbar (P.block x y)) G
        (fullSort word sort) (fun v u => P.field.intoQbar (officialWeight markL markR v u)) c := by
  rw [← blockWeightedGadgetValue_reorient _ G (leftFirst G word sort),
    blockWeightedGadgetValue_eq_sum _ (G.reorient (leftFirst G word sort)) _ _
      (sideNumbering word sort) (sort_eq_sideNumbering word sort) (edge_row bip) (edgeCol bip)
      (sideNumbering_src bip) (sideNumbering_dst bip)]
  set ψ := sideNumbering word sort
  by_cases typed : ∀ i, shoreSide (c i) = word i
  · unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_left typed]
    unfold FieldedInput.pinnedValue weightedEdgeTableValue
    simp only [pinnedMarkWeight]
    rw [map_sum]
    refine Finset.sum_congr rfl fun left _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun right _ => ?_
    simp only [map_mul, map_prod]
    set G0 := officialGadget R bip d markL markR legalL legalR
    let ι := P.field.intoQbar
    let U : Fin _ ⊕ Fin _ → Fin l ⊕ Fin r := Sum.elim (fun v => Sum.inl (left v))
      (fun c => Sum.inr (right c))
    let W : Fin (officialCode bip).leftVertices ⊕ Fin (officialCode bip).rightVertices → Qbar :=
      Sum.elim
        (fun x => ι (if ∀ a ∈ (portState G0.ports c (Sum.inl x)).bind leftState, left x = a then
          (List.map (fun mark => P.leftFields.get mark (left x)) (G0.input.leftMarks x)).prod
          else 0))
        (fun x => ι (if ∀ a ∈ (portState G0.ports c (Sum.inr x)).bind rightState, right x = a then
          (List.map (fun mark => P.rightFields.get mark (right x)) (G0.input.rightMarks x)).prod
          else 0))
    have hport (i : Fin n) : W (ψ (.inl i)) = if U (ψ (.inl i)) = c i then 1 else 0 := by
      have ty := typed i
      have pt := G0.typed i
      rw [officialGadget_ports] at pt
      rcases hψ : ψ (.inl i) with j | j
      · have marks := officialGadget_leftMarks R bip d markL markR legalL legalR hψ
        have ps : portState G0.ports c (Sum.inl j) = some (c i) := by
          rw [← hψ, ← officialGadget_ports R bip d (markL := markL) (markR := markR)
            (legalL := legalL) (legalR := legalR), portState_port]
        rw [hψ] at pt
        rcases hc : c i with x | y
        · simp only [W, U, Sum.elim_inl, ps, hc, marks, Option.bind_some, leftState,
            Option.mem_def, Option.some.injEq, forall_eq', List.map_nil, List.prod_nil,
            Sum.inl.injEq]
          rw [marks]
          simp [apply_ite ι]
        · rw [hc] at ty; simp only [shoreSide, Sum.elim_inl, Sum.elim_inr] at pt ty
          exact absurd (pt.trans ty.symm) (by decide)
      · have marks := officialGadget_rightMarks R bip d markL markR legalL legalR hψ
        have ps : portState G0.ports c (Sum.inr j) = some (c i) := by
          rw [← hψ, ← officialGadget_ports R bip d (markL := markL) (markR := markR)
            (legalL := legalL) (legalR := legalR), portState_port]
        rw [hψ] at pt
        rcases hc : c i with x | y
        · rw [hc] at ty; simp only [shoreSide, Sum.elim_inl, Sum.elim_inr] at pt ty
          exact absurd (pt.trans ty.symm) (by decide)
        · simp only [W, U, Sum.elim_inr, ps, hc, marks, Option.bind_some, rightState,
            Option.mem_def, Option.some.injEq, forall_eq', List.map_nil, List.prod_nil,
            Sum.inr.injEq]
          rw [marks]
          simp [apply_ite ι]
    have hinner (v : V) : W (ψ (.inr v)) = ι (officialWeight markL markR v (U (ψ (.inr v)))) := by
      rcases hψ : ψ (.inr v) with j | j
      · have marks := officialGadget_leftMarks R bip d markL markR legalL legalR hψ
        have ps : portState G0.ports c (Sum.inl j) = none :=
          portState_of_not_mem _ _ (officialGadget_notPort R bip d markL markR legalL legalR hψ)
        simp only [W, U, Sum.elim_inl, ps, marks, Option.bind_none, Option.mem_def,
          reduceCtorEq, false_implies, implies_true, ite_true, Sum.elim_inr, officialWeight]
        rw [marks]; rfl
      · have marks := officialGadget_rightMarks R bip d markL markR legalL legalR hψ
        have ps : portState G0.ports c (Sum.inr j) = none :=
          portState_of_not_mem _ _ (officialGadget_notPort R bip d markL markR legalL legalR hψ)
        simp only [W, U, Sum.elim_inr, ps, marks, Option.bind_none, Option.mem_def,
          reduceCtorEq, false_implies, implies_true, ite_true, officialWeight]
        rw [marks]; rfl
    have hV : (∏ x, W (.inl x)) * (∏ x, W (.inr x)) =
        (∏ i, if U (ψ (.inl i)) = c i then (1 : Qbar) else 0) *
          ∏ v, ι (officialWeight markL markR v (U (ψ (.inr v)))) := by
      rw [← Fintype.prod_sum_type, ← Fintype.prod_equiv ψ (fun u => W (ψ u)) W (fun _ => rfl),
        Fintype.prod_sum_type]
      simp only [hport, hinner]
    simp only [W, G0, ι, Sum.elim_inl, Sum.elim_inr] at hV
    rw [Fintype.prod_equiv (officialEdge bip).symm _
      (fun e => ι (P.block (left (edge_row bip e)) (right (edgeCol bip e)))) ?_, mul_assoc, hV]
    · ring
    · intro x
      congr 3
      · exact Fin.ext (congrArg Prod.fst (officialCode_get bip x))
      · exact Fin.ext (congrArg Prod.snd (officialCode_get bip x))
  · unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_right typed, map_zero]
    push Not at typed
    obtain ⟨i, hi⟩ := typed
    symm
    refine Finset.sum_eq_zero fun left _ => Finset.sum_eq_zero fun right _ => ?_
    have pt := (officialGadget R bip d markL markR legalL legalR).typed i
    rw [officialGadget_ports] at pt
    have : Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c)) (ψ (.inl i)) ≠ c i := by
      intro h
      apply hi
      rw [← h, ← pt]
      rcases ψ (.inl i) <;> rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right this), zero_mul, zero_mul]

end Official

end SymPlGH.Paper
