module

public import SymPlGH.Geometry.ApexRealization
public import SymPlGH.Geometry.CyclicShift

/-!
# Plane rows with an apex: a cyclic sublist of designated ports

A variant of `orderedBoundaryDrawing_of_apexRows` in which the apex may
carry further edges (and loops): only the designated outer edges, whose
forward darts form a sublist of the apex row up to rotation, become ports;
every edge with an end at the apex is dropped
(`orderedBoundaryDrawing_of_apexRows_sublist`). The proof is that of the
exact case: the undesignated apex edges are discarded before the cut, and
the order of the designated cut points is the order of a cyclic
subsequence of the measured apex row (`CyclicShift.order_shift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.CirclePoleChart SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel
open SymPlGH.ApexCut SymPlGH.BoundaryRelabel PlanarHom.RadialPottsAssemblyGeometry

variable {n : ℕ} {V E : Type}

/-! ### Restricting a drawing and transporting an ordered drawing -/

/-- The graph on a subset of the edges. -/
def edgeRestrict {W : Type} (G : MultiGraph W E) (keep : E → Prop) : MultiGraph W {e // keep e} where
  src e := G.src e.1
  dst e := G.dst e.1

/-- A plane drawing restricted to a subset of the edges. -/
def restrictDrawing {W : Type} {G : MultiGraph W E} (D : PlaneDrawing G) (keep : E → Prop) :
    PlaneDrawing (SymPlGH.edgeRestrict G keep) where
  point := D.point
  point_injective := D.point_injective
  curve e := D.curve e.1
  curve_zero e := D.curve_zero e.1
  curve_one e := D.curve_one e.1
  interior_injective e f s t hs ht h := by
    obtain ⟨h1, h2⟩ := D.interior_injective _ _ s t hs ht h
    exact ⟨Subtype.ext h1, h2⟩
  interior_avoids e t ht v := D.interior_avoids e.1 t ht v

/-- An ordered-boundary drawing transported along a renaming of the edges. -/
def OrderedBoundaryDrawing.renameEdges {W F : Type} {G : MultiGraph (Fin n ⊕ W) E}
    (D : OrderedBoundaryDrawing G) (e : E ≃ F) :
    OrderedBoundaryDrawing (G.reindex (Equiv.refl _) e) where
  drawing := D.drawing.transport (G.reindexEquiv (Equiv.refl _) e)
  boundaryAxis := D.boundaryAxis
  boundaryOrder := D.boundaryOrder
  privateVertices := D.privateVertices
  privateCurves f t ht := D.privateCurves (e.symm f) t ht

/-! ### The cut, contraction and relabelling, for a given port order -/

/-- **The ordered drawing from a drawing with straight germs at the apex**:
the steps of `orderedBoundaryDrawing_of_apexRows` after the realization,
for cut points whose heights are `srt (π i)` with `srt` increasing. -/
theorem orderedBoundaryDrawing_of_germs [Fintype V] [Fintype E] [DecidableEq E]
    (Γ : MultiGraph (Option (Fin n ⊕ V)) E) (D : PlaneDrawing Γ)
    (outerEdge : Fin n → E) (outerInj : Function.Injective outerEdge)
    (outer_dst : ∀ i, Γ.dst (outerEdge i) = some (.inl i))
    (srcNe : ∀ e : Inner outerEdge, Γ.src e.1 ≠ none) (dstNe : ∀ e : Inner outerEdge, Γ.dst e.1 ≠ none)
    (r : Fin n → Plane) (hr : ∀ i, rayLength (r i) = 1)
    (germ : ∀ i, StraightGerm (D.curve (outerEdge i)) (D.point none) (r i))
    (P : Plane) (hP : rayLength P = 1) (hPr : ∀ i, r i ≠ P)
    (π : Equiv.Perm (Fin n)) (srt : Fin n → ℝ) (srtMono : StrictMono srt)
    (heights : ∀ i, height P (r i) = srt (π i)) :
    Nonempty (OrderedBoundaryDrawing
      ((innerGraph Γ outerEdge srcNe dstNe).reindex (portPerm n π) (Equiv.refl _))) := by
  classical
  have outerNe (i : Fin n) : Γ.dst (outerEdge i) ≠ none := by rw [outer_dst]; simp
  have unwrapOuter (i : Fin n) : unwrap (outerNe i) = .inl i :=
    Option.some_injective _ ((some_unwrap (outerNe i)).trans (outer_dst i))
  have rInj : Function.Injective r := by
    intro i j h
    have := heights i
    rw [h, heights j] at this
    exact π.injective (srtMono.injective this).symm
  obtain ⟨D', hport, hpriv, hcurve⟩ := exists_cutDrawing Γ D outerEdge outerInj outerNe srcNe dstNe r
    hr rInj germ P hP hPr
  have nonneg (v : Fin n ⊕ (Fin n ⊕ V)) : 0 ≤ (D'.point v).2 := by
    rcases v with i | x
    · rw [hport]
    · exact (hpriv x).le
  obtain ⟨Pd, hPpt, hPcv⟩ := D'.exists_polygonalDrawing_upperHalfPlane nonneg hcurve
  let τ := π.symm
  let q : Fin n ⊕ (Fin n ⊕ V) → Fin n ⊕ V
    | .inl i => .inl (π i)
    | .inr (.inl i) => .inl (π i)
    | .inr (.inr v) => .inr v
  let root : Fin n ⊕ V → Fin n ⊕ (Fin n ⊕ V)
    | .inl j => .inl (τ j)
    | .inr v => .inr (.inr v)
  let edges : Fin n ⊕ V → List (Inner outerEdge ⊕ Fin n)
    | .inl j => [.inr (τ j)]
    | .inr _ => []
  let H := cutGraph Γ outerEdge srcNe dstNe outerNe
  have order (w : Fin n ⊕ V) : H.RootedInsertionOrder (root w) (edges w) := by
    intro pre f post h
    rcases w with j | v
    · rcases pre with _ | ⟨a, pre⟩
      · simp only [List.nil_append, List.cons.injEq, edges] at h
        obtain ⟨rfl, -⟩ := h
        refine ⟨Or.inl rfl, ?_, by simp⟩
        simp [H, cutGraph, root]
      · simp [edges] at h
    · simp [edges] at h
  have owner (w : Fin n ⊕ V) (x : Fin n ⊕ (Fin n ⊕ V)) :
      x ∈ H.rootedEdgeVertexSet (root w) (edges w) ↔ q x = w := by
    rcases w with j | v <;> rcases x with i | (i | u) <;>
      simp [MultiGraph.rootedEdgeVertexSet, H, cutGraph, root, edges, q, τ, unwrapOuter,
        Equiv.eq_symm_apply, eq_comm]
  have atRoot (w : Fin n ⊕ V) : q (root w) = w := by
    rcases w with j | v <;> simp [q, root, τ]
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := Pd.exists_quotientDrawing_preserving_axis root edges order q atRoot
    owner (Sum.inl : Inner outerEdge → Inner outerEdge ⊕ Fin n) Sum.inl_injective
    (fun f w => by rcases w with j | v <;> simp [edges])
    (fun x => by rw [hPpt]; exact nonneg x) hPcv
    (fun x hx => by
      rw [hPpt] at hx
      rcases x with i | y
      · simp [q, root, τ]
      · exact absurd hx (hpriv y).ne')
  have portPt (j : Fin n) : Q.point (.inl j) = (srt j, 0) := by
    have h0 : (Pd.drawing.point (root (.inl j))).2 = 0 := by rw [hPpt]; simp [root, hport]
    rw [hQ1 (.inl j) h0, hPpt]
    simp only [root, hport, heights, τ, Equiv.apply_symm_apply]
  let OD := OrderedBoundaryDrawing.ofNonnegative Q
    (fun v => by
      rcases v with j | v
      · rw [portPt]
      · exact (hQ2 (.inr v) (by rw [hPpt]; exact hpriv _)).le)
    hQ3 (fun j => by rw [portPt]) (fun i j h => by simp only [portPt]; exact srtMono h)
  have graphEq : H.quotientGraph q (Sum.inl : Inner outerEdge → Inner outerEdge ⊕ Fin n) =
      (innerGraph Γ outerEdge srcNe dstNe).reindex (portPerm n π) (Equiv.refl _) := by
    have hq (x : Fin n ⊕ V) : q (.inr x) = portPerm n π x := by
      rcases x with i | v <;> rfl
    show MultiGraph.mk _ _ = MultiGraph.mk _ _
    congr 1 <;> funext f
    · exact hq _
    · exact hq _
  rw [graphEq] at OD
  exact ⟨OD⟩

/-! ### The sublist form -/

/-- The graph without the apex and without every edge at the apex. -/
def apexFreeGraph (Γ : MultiGraph (Option (Fin n ⊕ V)) E) :
    MultiGraph (Fin n ⊕ V) {e : E // Γ.src e ≠ none ∧ Γ.dst e ≠ none} where
  src e := unwrap e.2.1
  dst e := unwrap e.2.2

/-- A rotation-semiconjugate map is a cyclic shift. -/
theorem semiconj_val {L : ℕ} (hL : 0 < L) (f : Equiv.Perm (Fin L))
    (h : Function.Semiconj f (finRotate L) (finRotate L)) (i : Fin L) :
    (f i).val = (i.val + (f ⟨0, hL⟩).val) % L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [eq_addRight_of_semiconj f h]
  simp [Fin.val_add]

/-- A reflection-semiconjugate map is a cyclic reflection. -/
theorem semiconj_symm_val {L : ℕ} (hL : 0 < L) (f : Equiv.Perm (Fin L))
    (h : Function.Semiconj f (finRotate L) (finRotate L).symm) (i : Fin L) :
    (f i).val = ((L - i.val) + (f ⟨0, hL⟩).val) % L := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [eq_subLeft_of_semiconj f h]
  simp [Fin.sub_def]

/-- The kept inner edges are the edges with no end at the apex. -/
def keptEquiv (Γ : MultiGraph (Option (Fin n ⊕ V)) E)
    {keep : E → Prop} (outerEdge' : Fin n → {e // keep e})
    (keepOf : ∀ e : Inner outerEdge', Γ.src e.1.1 ≠ none ∧ Γ.dst e.1.1 ≠ none)
    (outerSrc' : ∀ (i : Fin n) (e : {e : E // Γ.src e ≠ none ∧ Γ.dst e ≠ none}), e.1 ≠ (outerEdge' i).1)
    (ofKeep : ∀ e : {e : E // Γ.src e ≠ none ∧ Γ.dst e ≠ none}, keep e.1) :
    Inner outerEdge' ≃ {e : E // Γ.src e ≠ none ∧ Γ.dst e ≠ none} where
  toFun e := ⟨e.1.1, keepOf e⟩
  invFun e := ⟨⟨e.1, ofKeep e⟩, fun i h => outerSrc' i e (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For `e, K < L`, `(L - (e + K) % L + c) % L = (L - 1 - e + (c + 1 + (L - K))) % L`. -/
theorem mod_sub_eq {L e K c : ℕ} (he : e < L) (hK : K < L) :
    (L - (e + K) % L + c) % L = (L - 1 - e + (c + 1 + (L - K))) % L := by
  by_cases h : e + K < L
  · rw [Nat.mod_eq_of_lt h]
    have : L - 1 - e + (c + 1 + (L - K)) = (L - (e + K) + c) + L := by omega
    rw [this, Nat.add_mod_right]
  · have h1 : (e + K) % L = e + K - L := by
      rw [Nat.mod_eq_sub_mod (by omega : e + K ≥ L), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    congr 1
    omega

/-- **Plane rows with an apex, a cyclic sublist of designated ports**: the
graph without the apex and without the edges at the apex has an
ordered-boundary drawing with the designated ports in their order. -/
theorem orderedBoundaryDrawing_of_apexRows_sublist [Fintype V] [Fintype E] [DecidableEq E]
    (Γ : MultiGraph (Option (Fin n ⊕ V)) E) (R : RotationRows Γ)
    (plane : (rotationSystem R).planarEulerMeasure = 0)
    (outerEdge : Fin n → E) (k : ℕ)
    (sub : (List.ofFn fun i => (outerEdge i, true)).Sublist ((R.row none).rotate k))
    (outer_dst : ∀ i, Γ.dst (outerEdge i) = some (.inl i)) :
    Nonempty (OrderedBoundaryDrawing (apexFreeGraph Γ)) := by
  classical
  obtain ⟨M⟩ := exists_measuredPlaneDrawing R plane
  let D := M.drawing
  have memRow (i : Fin n) : (outerEdge i, true) ∈ R.row none :=
    (List.mem_rotate).mp (sub.subset (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hostOuter (i : Fin n) : (Γ.dartPair (outerEdge i, true)).1 = none := (R.mem _ _).mp (memRow i)
  have outerSrc (i : Fin n) : Γ.src (outerEdge i) = none := by simpa [dartPair] using hostOuter i
  have outerInj : Function.Injective outerEdge := by
    have nd := (sub.nodup (List.nodup_rotate.mpr (R.nodup none)))
    rw [List.nodup_ofFn] at nd
    intro i j h
    exact nd (by simp [h])
  -- discard the undesignated edges at the apex
  let keep : E → Prop := fun e => (Γ.src e ≠ none ∧ Γ.dst e ≠ none) ∨ ∃ i, e = outerEdge i
  let Γ' := edgeRestrict Γ keep
  let D' := restrictDrawing D keep
  let outerEdge' : Fin n → {e // keep e} := fun i => ⟨outerEdge i, Or.inr ⟨i, rfl⟩⟩
  have outerInj' : Function.Injective outerEdge' := fun i j h =>
    outerInj (congrArg Subtype.val h)
  have keepOf (e : Inner outerEdge') : Γ.src e.1.1 ≠ none ∧ Γ.dst e.1.1 ≠ none := by
    rcases e.1.2 with h | ⟨i, hi⟩
    · exact h
    · exact absurd (Subtype.ext hi) (e.2 i)
  have srcNe' (e : Inner outerEdge') : Γ'.src e.1 ≠ none := (keepOf e).1
  have dstNe' (e : Inner outerEdge') : Γ'.dst e.1 ≠ none := (keepOf e).2
  let r (i : Fin n) : Plane := M.ray (outerEdge i, true)
  have germ (i : Fin n) : StraightGerm (D'.curve (outerEdge' i)) (D'.point none) (r i) := by
    have g := M.germ (outerEdge i, true)
    rw [hostOuter] at g
    have e : D.dartPath (outerEdge i, true) = D.curve (outerEdge i) := by
      ext t <;> simp [PlaneDrawing.dartPath, D]
    rw [e] at g
    exact g
  let P := M.pole none
  have hPr (i : Fin n) : r i ≠ P := by
    have := M.away (outerEdge i, true); rwa [hostOuter] at this
  -- the order of the designated cut points
  let A := M.row none
  let L := (R.row none).length
  obtain ⟨emb, hemb⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp sub
  have hlenRot : ((R.row none).rotate k).length = L := List.length_rotate _ _
  let p : Fin n → ℕ := fun i => (emb (Fin.cast (by simp) i)).val
  have pMono : StrictMono p := fun i j h => emb.strictMono (show Fin.cast _ i < Fin.cast _ j from h)
  have pLt (i : Fin n) : p i < L := lt_of_lt_of_eq (emb (Fin.cast (by simp) i)).isLt hlenRot
  rcases n with _ | m
  · obtain ⟨OD⟩ := orderedBoundaryDrawing_of_germs Γ' D' outerEdge' outerInj' (fun i => i.elim0)
      srcNe' dstNe' r (fun i => M.unit _) germ P (M.poleCircle none) hPr 1 (fun i => i.elim0)
      (fun i j h => i.elim0) (fun i => i.elim0)
    have e0 : portPerm (V := V) 0 (1 : Equiv.Perm (Fin 0)) = Equiv.refl _ := by
      ext x; rcases x with i | v
      · exact i.elim0
      · rfl
    rw [e0, reindex_refl] at OD
    exact ⟨OD.renameEdges (keptEquiv Γ outerEdge' keepOf (fun i => i.elim0) (fun e => Or.inl e.2))⟩
  have hL : 0 < L := List.length_pos_of_mem (memRow 0)
  let pos (i : Fin (m + 1)) : Fin L := ⟨(p i + k) % L, Nat.mod_lt _ hL⟩
  have getPos (i : Fin (m + 1)) : (R.row none).get (pos i) = (outerEdge i, true) := by
    have h1 := hemb (Fin.cast (by simp) i)
    rw [List.get_rotate] at h1
    simp only [List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self] at h1
    rw [h1]
  have readsPos (i : Fin (m + 1)) : A.sorted (A.rank (pos i)) = height P (r i) := by
    have := A.reads (pos i)
    rw [getPos i] at this
    rw [this, hostOuter]
  have outerSrc' (i : Fin (m + 1)) (e : {e : E // Γ.src e ≠ none ∧ Γ.dst e ≠ none}) :
      e.1 ≠ outerEdge i := fun h => e.2.1 (h ▸ outerSrc i)
  -- reduce to a cyclic shift of the designated indices
  have finish : ∀ (π : Equiv.Perm (Fin (m + 1))),
      (∀ i j, A.rank (pos i) < A.rank (pos j) ↔ π i < π j) →
      Nonempty (OrderedBoundaryDrawing ((innerGraph Γ' outerEdge' srcNe' dstNe').reindex
        (portPerm (m + 1) π) (Equiv.refl _))) := by
    intro π hπ
    refine orderedBoundaryDrawing_of_germs Γ' D' outerEdge' outerInj'
      (fun i => outer_dst i) srcNe' dstNe' r (fun i => M.unit _) germ P (M.poleCircle none) hPr
      π (fun a => height P (r (π.symm a))) (fun a b hab => ?_) (fun i => by simp)
    show height P (r (π.symm a)) < height P (r (π.symm b))
    rw [← readsPos (π.symm a), ← readsPos (π.symm b)]
    apply A.increasing
    rw [hπ]
    simpa using hab
  rcases A.order with h | h
  · obtain ⟨c0, hc0⟩ : ∃ c0, ∀ x, (A.rank x).val = (x.val + c0) % L := ⟨_, semiconj_val hL _ h⟩
    obtain ⟨c, hc⟩ := CyclicShift.order_shift (fun i => p i) pMono pLt ((k + c0) % L)
      (Nat.mod_lt _ hL)
    let π : Equiv.Perm (Fin (m + 1)) := Equiv.addRight ⟨c % (m + 1), Nat.mod_lt _ (by omega)⟩
    obtain ⟨OD⟩ := finish π (fun i j => by
      rw [Fin.lt_def, Fin.lt_def, hc0, hc0]
      have e (x : Fin (m + 1)) : ((pos x).val + c0) % L =
          (p x + (k + c0) % L) % L := by
        simp only [pos, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
      rw [e, e, hc]
      simp [π, Fin.val_add, Nat.add_mod_mod])
    obtain ⟨OD'⟩ := nonempty_of_addRight _ _ OD
    exact ⟨OD'.renameEdges (keptEquiv Γ outerEdge' keepOf outerSrc' (fun e => Or.inl e.2))⟩
  · let p' : Fin (m + 1) → ℕ := fun j => L - 1 - p (Fin.rev j)
    have p'Mono : StrictMono p' := fun i j hij => by
      have := pMono (Fin.rev_lt_rev.mpr hij)
      have := pLt (Fin.rev j)
      have := pLt (Fin.rev i)
      simp only [p']; omega
    have p'Lt (j : Fin (m + 1)) : p' j < L := by simp only [p']; omega
    obtain ⟨c0, hc0⟩ : ∃ c0, ∀ x, (A.rank x).val = ((L - x.val) + c0) % L :=
      ⟨_, semiconj_symm_val hL _ h⟩
    obtain ⟨c, hc⟩ := CyclicShift.order_shift p' p'Mono p'Lt
      ((c0 + 1 + (L - k % L)) % L) (Nat.mod_lt _ hL)
    let π : Equiv.Perm (Fin (m + 1)) :=
      Fin.revPerm.trans (Equiv.addRight ⟨c % (m + 1), Nat.mod_lt _ (by omega)⟩)
    obtain ⟨OD⟩ := finish π (fun i j => by
      rw [Fin.lt_def, Fin.lt_def, hc0, hc0]
      have e (x : Fin (m + 1)) : (L - (pos x).val + c0) % L =
          (p' (Fin.rev x) + (c0 + 1 + (L - k % L)) % L) % L := by
        have hx : (pos x).val = (p x + k % L) % L := by simp [pos, Nat.add_mod_mod]
        rw [hx, mod_sub_eq (pLt x) (Nat.mod_lt _ hL), Nat.add_mod_mod]
        simp [p']
      rw [e, e, hc]
      simp [π, Fin.val_add, Nat.add_mod_mod])
    have e2 : portPerm (V := V) (m + 1) π =
        portPerm (m + 1) (Equiv.subLeft (⟨c % (m + 1), Nat.mod_lt _ (by omega)⟩ + Fin.last m)) := by
      ext x; rcases x with i | v
      · simp only [portPerm, π, Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
          Fin.revPerm_apply, Equiv.coe_addRight, Equiv.subLeft_apply]
        rw [← Fin.last_sub]
        congr 1
        abel
      · rfl
    rw [e2] at OD
    obtain ⟨OD'⟩ := nonempty_of_subLeft _ _ OD
    exact ⟨OD'.renameEdges (keptEquiv Γ outerEdge' keepOf outerSrc' (fun e => Or.inl e.2))⟩


end SymPlGH
