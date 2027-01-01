module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerAssemblyRaw
public import SymPlGH.Paper.Witnesses.OrdinaryEulerSortedValue
public import SymPlGH.Paper.Witnesses.OrdinaryEulerPins

/-!
# The list scalars are the scalars of the value formula

* `factorProd_pathsData`: on an even pinned plane input, the list product `EulerRaw.factorProd`
  is the product of the vertex factors `κ_v` of the value formula.
* `pathProd_pathsData`: after the paths through the odd pins, the list product
  `EulerRaw.pathProd` of the new edges is the product of their entries at the prescribed colours
  (`pinnedValue_pathInput`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.ProjectingSpider SymPlGH.TwoSorted
open SymPlGH.Assembly SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open scoped BigOperators

variable {q : ℕ}

theorem listProd_map_range_fin {M : Type} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ i : Fin n, f i.val := by
  rw [Fin.prod_univ_eq_prod_range f n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

namespace PinnedFaceInput

theorem colourN_pinPairs (J : PinnedFaceInput q) (u : Fin J.graph.vertices) :
    EulerRaw.colourN J.pinPairs u.val = ((J.pinOf u).map Fin.val).getD 0 := by
  unfold EulerRaw.colourN PinnedFaceInput.pinPairs PinnedFaceInput.pinOf
  rw [List.find?_map]
  have : ((fun p : ℕ × ℕ => decide (p.1 = u.val)) ∘ fun p : Fin J.graph.vertices × Fin q =>
      (p.1.val, p.2.val)) =
      fun p => decide (p.1 = u) := by
    funext p; simp [Fin.ext_iff]
  rw [this, Option.map_map, Option.map_map]
  rfl

theorem leafCountN_lt (period T₂ : ℕ) (hT : 0 < T₂) (r : PathsData) (v : ℕ) :
    QueryRaw.leafCountN period T₂ r v < T₂ := by
  unfold QueryRaw.leafCountN
  split_ifs
  · exact hT
  · exact Nat.mod_lt _ hT
  · exact Nat.mod_lt _ hT

variable {K : Type} [Field K] (emb : K →+* ℂ) (P : Presentation q) (L : OrdLift P)
  (phasePow : ℕ → ℕ → K) (sqPow : ℕ → K) (rs : K)
  (hphase : ∀ y (hy : y < q) k, emb (phasePow y k) = L.rowPhase ⟨y, hy⟩ ^ k)
  (T₂ : ℕ) (hT : 0 < T₂) (hsq : ∀ k < T₂, emb (sqPow k) = (Real.sqrt L.order : ℂ) ^ k)
  (hrs : emb rs = (L.rowSize : ℂ))
  (J : PinnedFaceInput q) (even : ∀ v, Even
      ((codeGraph J.graph J.valid).selectedDegree Finset.univ v))
  (period : ℕ)

include hphase hT hsq hrs in
/-- The list factor at a left vertex is the vertex factor `κ_v`. -/
theorem factorAt_pathsData (v : Fin (J.queryJ even period).val.leftVertices) :
    emb (EulerRaw.factorAt phasePow sqPow rs L.period period T₂ J.pathsData v.val) =
      J.sortedFactor P L even period T₂ v := by
  obtain ⟨s, rfl⟩ := (J.readJ even).left.surjective v
  have hsorted := J.sorted_pathsData period even
  unfold EulerRaw.factorAt sortedFactor
  rw [Equiv.symm_apply_apply, J.graphOf_pathsData]
  rcases s with u | b
  · have hu : ((J.readJ even).left (.inl u)).val = u.val := (J.readJ even).oldAt u
    simp only [Sum.elim_inl]
    have hlt : ((J.readJ even).left (.inl u)).val < J.graph.vertices := J.old_lt even u
    simp only [hlt, ↓reduceIte]
    have hc := J.contains_pins_iff u
    rw [← hu] at hc
    cases hp : J.pinOf u with
    | none =>
      have : ¬ ((J.pathsData.2.map Prod.fst).contains ((J.readJ even).left (.inl u)).val =
          true) := by
        rw [hc, hp]; simp
      simp only [this, Bool.false_eq_true, ↓reduceIte, Option.elim_none]
      rw [ hsq _ (leafCountN_lt period T₂ hT _ _),
        J.leafCountN_pathsData period T₂ even]
    | some y =>
      have : (J.pathsData.2.map Prod.fst).contains ((J.readJ even).left (.inl u)).val = true := by
        rw [hc, hp]; rfl
      simp only [this, ↓reduceIte, Option.elim_some]
      have hcol : EulerRaw.colourN J.pathsData.2 ((J.readJ even).left (.inl u)).val = y.val := by
        rw [hu]
        change EulerRaw.colourN J.pinPairs u.val = _
        rw [colourN_pinPairs, hp]; rfl
      rw [hcol, hphase _ y.isLt]
      have hld : QueryRaw.leftDegreeN (QueryRaw.sorted period J.pathsData)
          ((J.readJ even).left (.inl u)).val =
          leftDegree (J.queryJ even period).val ((J.readJ even).left (.inl u)) := by
        have h' : ((J.readJ even).left (.inl u)).val < (J.queryJ even period).val.leftVertices :=
          ((J.readJ even).left (.inl u)).isLt
        rw [hsorted, leftDegreeN_eq]
        simp only [h', ↓reduceDIte]
        rfl
      have hdeg : QueryRaw.degreeN J.graph ((J.readJ even).left (.inl u)).val =
          PlanarCounting.Statement.MultiGraph.degree (J.graph.toGraph J.valid) u := by
        rw [hu]; exact J.degreeN_eq u
      rw [hld, hdeg]
  · simp only [Sum.elim_inr]
    have hge := J.new_ge even b
    have hn : ¬ ((J.readJ even).left (.inr b)).val < J.graph.vertices := by omega
    simp only [hn, ↓reduceIte]
    rw [map_mul, hrs, hsq _ (leafCountN_lt period T₂ hT _ _),
      J.leafCountN_pathsData period T₂ even]

include hphase hT hsq hrs in
/-- **The list product of the vertex factors** is the product of the factors `κ_v`. -/
theorem factorProd_pathsData :
    emb (EulerRaw.factorProd phasePow sqPow rs L.period period T₂ J.pathsData) =
      ∏ v, J.sortedFactor P L even period T₂ v := by
  unfold EulerRaw.factorProd
  rw [map_list_prod, List.map_map]
  have hsorted := J.sorted_pathsData period even
  have hlen : (QueryRaw.sorted period J.pathsData).leftVertices =
      (J.queryJ even period).val.leftVertices := by
    rw [hsorted]
  rw [hlen, listProd_map_range_fin]
  exact Finset.prod_congr rfl fun v _ =>
    factorAt_pathsData emb P L phasePow sqPow rs hphase T₂ hT hsq hrs J even period v

end PinnedFaceInput

/-! ### The new edges of the paths -/

namespace PinnedFaceInput

variable {K : Type} [Field K] (P : Presentation q) (f : P.field.K →+* K) (table : ℕ → ℕ → K)
  (htable : ∀ a b (ha : a < q) (hb : b < q), table a b = f (P.interaction.table ⟨a, ha⟩ ⟨b, hb⟩))
  (I : PinnedFaceInput q)

include htable in
/-- **The list product of the new edges** is the product of their entries at the prescribed
colours. -/
theorem pathProd_pathsData [Inhabited (Fin q)] :
    EulerRaw.pathProd table I.graph.edges.length (I.pathInput (oddMarks I)).pathsData =
      f (edgeListProd (Matrix.of P.interaction.table) I.pinColour (I.newEdges (oddMarks I))) := by
  unfold EulerRaw.pathProd edgeListProd
  rw [(I.pathInput (oddMarks I)).graphOf_pathsData, pathInput_graph]
  simp only [pathCode, List.drop_left, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := (I.mem_chordList (oddMarks I) j).mp hj
  have hcol : ∀ i, i < I.sortedPins.length →
      EulerRaw.colourN (I.pathInput (oddMarks I)).pathsData.2 (I.pinAt i).val =
          (I.pinColour (I.pinAt i)).val ∧
        readColour I.pinColour (I.pinAt i).val = I.pinColour (I.pinAt i) := by
    intro i hi
    refine ⟨?_, I.readColour_pinColour i⟩
    obtain ⟨y, hy⟩ := I.pinAt_pinned i hi
    change EulerRaw.colourN I.pinPairs (I.pinAt i).val = _
    rw [colourN_pinPairs, hy]
    simp [pinColour, hy]
  obtain ⟨h1, h1'⟩ := hcol j (by omega)
  obtain ⟨h2, h2'⟩ := hcol (j + 1) hj'.1
  simp only [Function.comp_apply, Matrix.of_apply]
  rw [h1, h2, h1', h2', htable _ _ (I.pinColour _).isLt (I.pinColour _).isLt]

end PinnedFaceInput

end SymPlGH.Paper.Witnesses
