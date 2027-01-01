module

public import SymPlGH.Paper.Section15LegsDiagramsOfGadget

/-!
# Ordered gadgets from a list of typed edges

An ordered gadget is assembled from finite types of left and of right vertices with numberings,
a list of edges between them, lists of weights with degrees at the vertices, and a drawing of the
graph with ordered terminals (`LegBuild.gadget`). Its value is a sum over the colours of the
vertices (`LegBuild.gadget_tensor`), and the degree of the leg at a terminal is the number of
ends of edges at it less the degrees of its weights (`LegBuild.gadget_terminalTag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegBuild

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarCounting.Statement
open scoped BigOperators

variable {LV RV : Type} [Fintype LV] [Fintype RV] [DecidableEq LV] [DecidableEq RV] {a b : ℕ}
  (φL : LV ≃ Fin a) (φR : RV ≃ Fin b) (L : List (LV × RV))

/-- The code of the graph: the numbers of the vertices, and the edges between their numbers. -/
@[reducible] def code : GraphCode := ⟨a, b, L.map fun e => ((φL e.1).val, (φR e.2).val)⟩

theorem code_valid : (code φL φR L).Valid := by
  intro k
  constructor <;> simp

/-- The numbering of the edges. -/
def edgeEquiv : Fin L.length ≃ Fin (code φL φR L).edges.length := finCongr (by simp [code])

theorem leftEnd_edgeEquiv (h : (code φL φR L).Valid) (k : Fin L.length) :
    (code φL φR L).leftEnd h (edgeEquiv φL φR L k) = φL (L.get k).1 :=
  Fin.ext (by simp [GraphCode.leftEnd, edgeEquiv])

theorem rightEnd_edgeEquiv (h : (code φL φR L).Valid) (k : Fin L.length) :
    (code φL φR L).rightEnd h (edgeEquiv φL φR L k) = φR (L.get k).2 :=
  Fin.ext (by simp [GraphCode.rightEnd, edgeEquiv])

/-- The graph of a list of edges between left and right vertices. -/
def listGraph (L : List (LV × RV)) : PlanarHom.MultiGraph (LV ⊕ RV) (Fin L.length) where
  src k := .inl (L.get k).1
  dst k := .inr (L.get k).2

/-- The graph of the list is the graph of the code. -/
def incidence (h : (code φL φR L).Valid) :
    IncidenceEquiv (listGraph L) (toPlanarHomGraph ((code φL φR L).toGraph h)) where
  vertex := φL.sumCongr φR
  edge := edgeEquiv φL φR L
  src_eq k := congrArg Sum.inl (leftEnd_edgeEquiv φL φR L h k)
  dst_eq k := congrArg Sum.inr (rightEnd_edgeEquiv φL φR L h k)

variable {n : ℕ} (ports : Fin n ↪ LV ⊕ RV)

/-- The plane graph of the list. -/
@[reducible] def input (drawn : Nonempty (OrderedPortDrawing (listGraph L) ports)) : PlaneInput :=
  ⟨code φL φR L, code_valid φL φR L, by
    obtain ⟨D⟩ := drawn
    exact fromPlanarHomGraph_isPlane ⟨D.drawing.transport (incidence φL φR L (code_valid φL φR L))⟩⟩

/-- The terminals of the gadget. -/
@[reducible] def codePorts : Fin n ↪ Fin a ⊕ Fin b := ports.trans (φL.sumCongr φR).toEmbedding

theorem input_ordered (drawn : Nonempty (OrderedPortDrawing (listGraph L) ports)) :
    (input φL φR L ports drawn).HasOrderedBoundary (codePorts φL φR ports) := by
  obtain ⟨D⟩ := drawn
  let D' := D.transport (incidence φL φR L (code_valid φL φR L))
  exact ⟨D'.drawing, D'.nonnegative, D'.curves, D'.axis, D'.order⟩

variable {l r T : ℕ} {P : Presentation l r} (R : ResiduePalette P) (word : Fin n → Bool)
  (mL : LV → List (Fin P.leftFields.length × Fin T)) (mR : RV → List (Fin P.rightFields.length × Fin T))

/-- The number of ends of edges at a left vertex, modulo the period. -/
def leftDeg (T : ℕ) (u : LV) : ZMod T := (L.map fun e => if e.1 = u then (1 : ZMod T) else 0).sum

/-- The number of ends of edges at a right vertex, modulo the period. -/
def rightDeg (T : ℕ) (u : RV) : ZMod T := (L.map fun e => if e.2 = u then (1 : ZMod T) else 0).sum

/-- The sum of the degrees of a list of weights, modulo the period. -/
def mass {A : Type} (row : List (A × Fin T)) : ZMod T := (((row.map fun e => e.2.val).sum : ℕ) : ZMod T)

theorem leftDegree_cast (h : (code φL φR L).Valid) (u : LV) :
    (((code φL φR L).leftDegree (φL u) : ℕ) : ZMod T) = leftDeg L T u := by
  unfold GraphCode.leftDegree leftDeg
  rw [← sum_list_get, ← Finset.sum_boole]
  refine (Equiv.sum_comp (edgeEquiv φL φR L) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have key := leftEnd_edgeEquiv φL φR L h k
  have iff : ((code φL φR L).edges.get (edgeEquiv φL φR L k)).1 = (φL u).val ↔ (L.get k).1 = u := by
    rw [← φL.apply_eq_iff_eq, ← key, Fin.ext_iff]
    rfl
  exact if_congr iff rfl rfl

theorem rightDegree_cast (h : (code φL φR L).Valid) (u : RV) :
    (((code φL φR L).rightDegree (φR u) : ℕ) : ZMod T) = rightDeg L T u := by
  unfold GraphCode.rightDegree rightDeg
  rw [← sum_list_get, ← Finset.sum_boole]
  refine (Equiv.sum_comp (edgeEquiv φL φR L) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have key := rightEnd_edgeEquiv φL φR L h k
  have iff : ((code φL φR L).edges.get (edgeEquiv φL φR L k)).2 = (φR u).val ↔ (L.get k).2 = u := by
    rw [← φR.apply_eq_iff_eq, ← key, Fin.ext_iff]
    rfl
  exact if_congr iff rfl rfl

/-- **The gadget of a list of edges**, with the given weights at its vertices. -/
def gadget (typed : ∀ i, shoreSide (ports i) = word i)
    (drawn : Nonempty (OrderedPortDrawing (listGraph L) ports))
    (leftLift : ∀ u, ∀ entry ∈ mL u, entry.2.val ≡ R.left_grade entry.1 [MOD R.leftOrder])
    (rightLift : ∀ u, ∀ entry ∈ mR u, entry.2.val ≡ R.right_grade entry.1 [MOD R.rightOrder])
    (leftClosed : ∀ u, Sum.inl u ∉ Set.range ports → mass (mL u) = leftDeg L T u)
    (rightClosed : ∀ u, Sum.inr u ∉ Set.range ports → mass (mR u) = rightDeg L T u) :
    CyclicBoundaryGadget R T word where
  graph := input φL φR L ports drawn
  ports := codePorts φL φR ports
  typed i := by
    rw [← typed i]
    change shoreSide ((φL.sumCongr φR) (ports i)) = _
    rcases ports i with u | u <;> rfl
  ordered := input_ordered φL φR L ports drawn
  left v := mL (φL.symm v)
  right v := mR (φR.symm v)
  leftLift v := leftLift (φL.symm v)
  rightLift v := rightLift (φR.symm v)
  leftClosed v off := by
    have off' : Sum.inl (φL.symm v) ∉ Set.range ports := by
      rintro ⟨i, hi⟩
      exact off ⟨i, by change (φL.sumCongr φR) (ports i) = _; rw [hi]; simp⟩
    have h := leftClosed (φL.symm v) off'
    rw [← leftDegree_cast φL φR L (code_valid φL φR L), Equiv.apply_symm_apply] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
  rightClosed v off := by
    have off' : Sum.inr (φR.symm v) ∉ Set.range ports := by
      rintro ⟨i, hi⟩
      exact off ⟨i, by change (φL.sumCongr φR) (ports i) = _; rw [hi]; simp⟩
    have h := rightClosed (φR.symm v) off'
    rw [← rightDegree_cast φL φR L (code_valid φL φR L), Equiv.apply_symm_apply] at h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h

variable (typed : ∀ i, shoreSide (ports i) = word i)
  (drawn : Nonempty (OrderedPortDrawing (listGraph L) ports))
  (leftLift : ∀ u, ∀ entry ∈ mL u, entry.2.val ≡ R.left_grade entry.1 [MOD R.leftOrder])
  (rightLift : ∀ u, ∀ entry ∈ mR u, entry.2.val ≡ R.right_grade entry.1 [MOD R.rightOrder])
  (leftClosed : ∀ u, Sum.inl u ∉ Set.range ports → mass (mL u) = leftDeg L T u)
  (rightClosed : ∀ u, Sum.inr u ∉ Set.range ports → mass (mR u) = rightDeg L T u)

/-- **The value of the gadget of a list of edges**: the sum over the colours of the vertices of
the product of the entries of the edges, of the weights, and of the brackets at the terminals. -/
theorem gadget_tensor (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (colour : Fin n → Fin l ⊕ Fin r) :
    ((gadget φL φR L ports R word mL mR typed drawn leftLift rightLift leftClosed rightClosed).toLocal
        leftDivides rightDivides).tensor colour =
      ∑ cL : LV → Fin l, ∑ cR : RV → Fin r,
        (L.map fun e => P.block (cL e.1) (cR e.2)).prod *
        (∏ u, gradedProductTable P.leftFields ((mL u).map Prod.fst) (cL u)) *
        (∏ u, gradedProductTable P.rightFields ((mR u).map Prod.fst) (cR u)) *
        ∏ i, if colour i = Sum.map cL cR (ports i) then 1 else 0 := by
  rw [ResidueBoundaryGadget.tensor_eq_brackets]
  refine Fintype.sum_equiv (Equiv.arrowCongr φL (Equiv.refl (Fin l))).symm _ _ fun la => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr φR (Equiv.refl (Fin r))).symm _ _ fun ra => ?_
  have edges : (∏ e, P.block (la ((code φL φR L).leftEnd (code_valid φL φR L) e))
      (ra ((code φL φR L).rightEnd (code_valid φL φR L) e))) =
      (L.map fun e => P.block (la (φL e.1)) (ra (φR e.2))).prod := by
    rw [← prod_list_get]
    refine (Equiv.prod_comp (edgeEquiv φL φR L) _).symm.trans (Finset.prod_congr rfl fun k _ => ?_)
    rw [leftEnd_edgeEquiv, rightEnd_edgeEquiv]
  have lefts : (∏ v : Fin a, gradedProductTable P.leftFields ((mL (φL.symm v)).map Prod.fst) (la v)) =
      ∏ u, gradedProductTable P.leftFields ((mL u).map Prod.fst) (la (φL u)) := by
    refine (Equiv.prod_comp φL _).symm.trans (Finset.prod_congr rfl fun u _ => ?_)
    rw [Equiv.symm_apply_apply]
  have rights : (∏ v : Fin b, gradedProductTable P.rightFields ((mR (φR.symm v)).map Prod.fst) (ra v)) =
      ∏ u, gradedProductTable P.rightFields ((mR u).map Prod.fst) (ra (φR u)) := by
    refine (Equiv.prod_comp φR _).symm.trans (Finset.prod_congr rfl fun u _ => ?_)
    rw [Equiv.symm_apply_apply]
  have portsEq (i : Fin n) : ResidueBoundaryGadget.vertexColour la ra (codePorts φL φR ports i) =
      Sum.map (fun u => la (φL u)) (fun u => ra (φR u)) (ports i) := by
    change ResidueBoundaryGadget.vertexColour la ra ((φL.sumCongr φR) (ports i)) = _
    rcases ports i with u | u <;> rfl
  change (∏ e, P.block (la ((code φL φR L).leftEnd (code_valid φL φR L) e))
      (ra ((code φL φR L).rightEnd (code_valid φL φR L) e))) *
      (∏ v : Fin a, gradedProductTable P.leftFields ((mL (φL.symm v)).map Prod.fst) (la v)) *
      (∏ v : Fin b, gradedProductTable P.rightFields ((mR (φR.symm v)).map Prod.fst) (ra v)) *
      (∏ i, if colour i = ResidueBoundaryGadget.vertexColour la ra (codePorts φL φR ports i) then 1 else 0) = _
  rw [edges, lefts, rights]
  simp only [portsEq]
  rfl

theorem fin_eq_of_cast {T : ℕ} (x y : Fin T) (h : ((x : ℕ) : ZMod T) = ((y : ℕ) : ZMod T)) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at this
  exact Fin.ext this

omit [Fintype LV] [Fintype RV] [DecidableEq LV] [DecidableEq RV] in
theorem terminalTag_left (G : CyclicBoundaryGadget R T word) (positive : 0 < T) (i : Fin n)
    (v : Fin G.graph.val.leftVertices) (h : G.ports i = .inl v) :
    (G.terminalTag positive i).val =
      (G.graph.val.leftDegree v + T - ((G.left v).map fun e => e.2.val).sum % T) % T := by
  simp only [CyclicBoundaryGadget.terminalTag, h]
  rfl

omit [Fintype LV] [Fintype RV] [DecidableEq LV] [DecidableEq RV] in
theorem terminalTag_right (G : CyclicBoundaryGadget R T word) (positive : 0 < T) (i : Fin n)
    (v : Fin G.graph.val.rightVertices) (h : G.ports i = .inr v) :
    (G.terminalTag positive i).val =
      (G.graph.val.rightDegree v + T - ((G.right v).map fun e => e.2.val).sum % T) % T := by
  simp only [CyclicBoundaryGadget.terminalTag, h]
  rfl

/-- **The degree of the leg at a terminal** of the gadget of a list of edges: the number of ends
of edges at the terminal less the degrees of its weights. -/
theorem gadget_terminalTag (positive : 0 < T) (i : Fin n) :
    ((((gadget φL φR L ports R word mL mR typed drawn leftLift rightLift leftClosed rightClosed).terminalTag
        positive i : Fin T) : ℕ) : ZMod T) =
      Sum.elim (fun u => leftDeg L T u - mass (mL u)) (fun u => rightDeg L T u - mass (mR u)) (ports i) := by
  rcases hp : ports i with u | u
  · have port : (gadget φL φR L ports R word mL mR typed drawn leftLift rightLift leftClosed rightClosed).ports i = .inl (φL u) := by
      change (φL.sumCongr φR) (ports i) = _
      rw [hp]
      rfl
    rw [terminalTag_left R word _ positive i _ port, CyclicBoundaryGadget.tag_cast _ _ positive T dvd_rfl]
    change (((code φL φR L).leftDegree (φL u) : ℕ) : ZMod T) - mass (mL (φL.symm (φL u))) = _
    rw [leftDegree_cast φL φR L (code_valid φL φR L), Equiv.symm_apply_apply]
    rfl
  · have port : (gadget φL φR L ports R word mL mR typed drawn leftLift rightLift leftClosed rightClosed).ports i = .inr (φR u) := by
      change (φL.sumCongr φR) (ports i) = _
      rw [hp]
      rfl
    rw [terminalTag_right R word _ positive i _ port, CyclicBoundaryGadget.tag_cast _ _ positive T dvd_rfl]
    change (((code φL φR L).rightDegree (φR u) : ℕ) : ZMod T) - mass (mR (φR.symm (φR u))) = _
    rw [rightDegree_cast φL φR L (code_valid φL φR L), Equiv.symm_apply_apply]
    rfl

end SymPlGH.TwoSorted.LegBuild
