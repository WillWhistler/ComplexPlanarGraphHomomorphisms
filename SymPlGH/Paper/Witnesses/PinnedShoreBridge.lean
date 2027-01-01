module

public import SymPlGH.Paper.Witnesses.PinnedPrimaryPalette
public import SymPlGH.Paper.Witnesses.PinnedOrientation
public import SymPlGH.Paper.Witnesses.SupportSplitShores

/-!
# Pinned inputs with shores as pinned inputs of the phased block

Pinned one-face evaluation of sorted sheets, for the one-face theorem of Section 48. A pinned plane
input with a proper shore
is a two-sorted plane input: number the left vertices (shore `true`) and the
right vertices in increasing order, as `numberedPlaneInput` does with the side
`not shore`, and place at every vertex pinned to a colour of its shore the
point indicator of that colour. If every pin names a colour of the shore of its
vertex and two pins at one vertex agree, the value of a block `B = κ · M`, `M`
the phased block of `D`, on the input with shores is `κ^{|E|}` times the value
of this pinned input (`shorePinnedValue_eq_pinnedPhysicalValue`). Otherwise
the value is zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r : ℕ}

/-! ### The plane graph of a pinned input -/

/-- The graph of a pinned input as a plane graph input: it is connected with a
genus-zero rotation system. -/
abbrev PinnedFaceInput.planeGraph {q : ℕ} (input : PinnedFaceInput q) : PlaneGraphInput :=
  ⟨input.graph, input.valid, fromPlanarHomGraph_isPlane
    (SymPlGH.Bridge.RotationContour.planar_of_connectedEulerRotation input.rotation input.face
        input.connected (by
      rw [Fintype.card_fin, Fintype.card_fin]
      change _ + Nat.card _ = _
      rw [Nat.card_eq_fintype_card]
      exact input.genusZero (by have := input.face.1.isLt; omega)))⟩

/-- The pins are consistent: two pins at one vertex prescribe the same colour. -/
def PinnedFaceInput.PinsAgree {q : ℕ} (input : PinnedFaceInput q) : Prop :=
  ∀ p ∈ input.pins, ∀ p' ∈ input.pins, p.1 = p'.1 → p.2 = p'.2

/-- The colour of the first pin at a vertex, if any. -/
def PinnedFaceInput.firstPin {q : ℕ} (input : PinnedFaceInput q) (v : Fin input.graph.vertices) :
    Option (Fin q) :=
  (input.pins.find? fun p => p.1 = v).map Prod.snd

theorem PinnedFaceInput.firstPin_mem {q : ℕ} (input : PinnedFaceInput q)
    {v : Fin input.graph.vertices}
    {y : Fin q} (h : input.firstPin v = some y) : (v, y) ∈ input.pins := by
  unfold PinnedFaceInput.firstPin at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hp
  have hv := List.find?_some hp
  simp only [decide_eq_true_eq] at hv
  rw [← hv]
  exact hmem

theorem PinnedFaceInput.firstPin_of_mem {q : ℕ} (input : PinnedFaceInput q) (h : input.PinsAgree)
    {p : Fin input.graph.vertices × Fin q} (hp : p ∈ input.pins) : input.firstPin p.1 =
        some p.2 := by
  unfold PinnedFaceInput.firstPin
  cases hf : input.pins.find? (fun p' => p'.1 = p.1) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf p hp)
  | some p' =>
    have hmem := List.mem_of_find?_eq_some hf
    have hv := List.find?_some hf
    simp only [decide_eq_true_eq] at hv
    simp only [Option.map_some]
    exact congrArg some (h p' hmem p hp hv)

/-- Inconsistent pins give the value zero. -/
theorem shorePinnedValue_eq_zero_of_pins {K : Type} [Field K] (B : Fin l → Fin r → K)
    (input : PinnedShoreInput l r) (h : ¬ input.input.PinsAgree) : shorePinnedValue B input =
        0 := by
  unfold shorePinnedValue
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hall
  · exfalso
    apply h
    intro p hp p' hp' he
    rw [← hall.1 p hp, ← hall.1 p' hp', he]
  · rfl

/-! ### The shores as numbered vertex sets -/

section Shores

variable (si : PinnedShoreInput l r)

/-- The side of the library's shore numbering: `false` on the left shore. -/
def PinnedShoreInput.side : Fin si.input.planeGraph.val.vertices → Bool := fun v => !si.shore v

theorem PinnedShoreInput.is_proper_side
    (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore) :
    IsProperSide si.input.planeGraph si.side :=
  fun e h => hs e (Bool.not_inj h)

/-- The left vertices numbered in increasing order. -/
def PinnedShoreInput.leftEquiv :
    Fin (leftVertexCount si.input.planeGraph si.side) ≃ {v // si.shore v = true} :=
  ((leftVertexSet si.input.planeGraph si.side).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun v => by simp [leftVertexSet, PinnedShoreInput.side])

/-- The right vertices numbered in increasing order. -/
def PinnedShoreInput.rightEquiv :
    Fin (rightVertexCount si.input.planeGraph si.side) ≃ {v // si.shore v = false} :=
  (((leftVertexSet si.input.planeGraph si.side)ᶜ).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun v => by simp [leftVertexSet, PinnedShoreInput.side])

theorem PinnedShoreInput.leftEquiv_val (k : Fin (leftVertexCount si.input.planeGraph si.side)) :
    (si.leftEquiv k).1 = shoreNumbering si.input.planeGraph si.side (Sum.inl k) := by
  simp only [PinnedShoreInput.leftEquiv, shoreNumbering, finSumEquivOfFinset]
  rfl

theorem PinnedShoreInput.rightEquiv_val (k : Fin (rightVertexCount si.input.planeGraph si.side)) :
    (si.rightEquiv k).1 = shoreNumbering si.input.planeGraph si.side (Sum.inr k) := by
  simp only [PinnedShoreInput.rightEquiv, shoreNumbering, finSumEquivOfFinset]
  rfl

theorem PinnedShoreInput.shoreTag_left (w : {v // si.shore v = true}) :
    shoreTag si.input.planeGraph si.side w.1 = Sum.inl (si.leftEquiv.symm w) := by
  unfold shoreTag
  rw [Equiv.symm_apply_eq, ← PinnedShoreInput.leftEquiv_val, Equiv.apply_symm_apply]

theorem PinnedShoreInput.shoreTag_right (w : {v // si.shore v = false}) :
    shoreTag si.input.planeGraph si.side w.1 = Sum.inr (si.rightEquiv.symm w) := by
  unfold shoreTag
  rw [Equiv.symm_apply_eq, ← PinnedShoreInput.rightEquiv_val, Equiv.apply_symm_apply]

variable (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore)

theorem PinnedShoreInput.oriented_src (e : Fin si.input.graph.edges.length) :
    (orientedGraph si.input.planeGraph si.side).src e =
      (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs e).1 := by
  have hY : si.shore ((si.input.planeGraph.val.toGraph
      (Classical.choose si.input.planeGraph.property)).src e) =
      si.shore ((codeGraph si.input.graph si.input.valid).src e) := rfl
  unfold orientedGraph edgeFlip MultiGraph.reorient leftEnd PinnedShoreInput.side
  simp only [hY]
  by_cases hX : si.shore ((codeGraph si.input.graph si.input.valid).src e) = true <;> simp [hX] <;>
      rfl


theorem PinnedShoreInput.oriented_dst (e : Fin si.input.graph.edges.length) :
    (orientedGraph si.input.planeGraph si.side).dst e =
      (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs e).1 := by
  have hY : si.shore ((si.input.planeGraph.val.toGraph
      (Classical.choose si.input.planeGraph.property)).src e) =
      si.shore ((codeGraph si.input.graph si.input.valid).src e) := rfl
  unfold orientedGraph edgeFlip MultiGraph.reorient rightEnd PinnedShoreInput.side
  simp only [hY]
  by_cases hX : si.shore ((codeGraph si.input.graph si.input.valid).src e) = true <;> simp [hX] <;>
      rfl

/-- The two-sorted plane input of a pinned input with a proper shore. -/
def PinnedShoreInput.twoSorted : PlaneInput :=
  numberedPlaneInput si.input.planeGraph si.side (si.is_proper_side hs)

theorem PinnedShoreInput.twoSorted_edge (e : Fin si.input.graph.edges.length) :
    (si.twoSorted hs).val.edges.get (numberedEdgeEquiv si.input.planeGraph si.side e) =
      ((si.leftEquiv.symm (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs e)).val,
        (si.rightEquiv.symm (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs
            e)).val) := by
  refine (List.get_ofFn _ _).trans ?_
  change (leftTagNumber (shoreTag _ _ ((orientedGraph si.input.planeGraph si.side).src e)),
    rightTagNumber (shoreTag _ _ ((orientedGraph si.input.planeGraph si.side).dst e))) = _
  rw [si.oriented_src hs, si.oriented_dst hs, si.shoreTag_left, si.shoreTag_right]
  rfl

end Shores

/-! ### The pinned input of a pinned input with shores -/

section Value

variable {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)
variable (si : PinnedShoreInput l r)

/-- The pin of a left vertex as a left colour, if any. -/
def PinnedShoreInput.leftPin (w : {v // si.shore v = true}) : Option (Fin l) :=
  (si.input.firstPin w.1).bind fun c => (finSumFinEquiv.symm c).getLeft?

/-- The pin of a right vertex as a right colour, if any. -/
def PinnedShoreInput.rightPin (w : {v // si.shore v = false}) : Option (Fin r) :=
  (si.input.firstPin w.1).bind fun c => (finSumFinEquiv.symm c).getRight?

variable (hs : IsProperShore (codeGraph si.input.graph si.input.valid) si.shore)

/-- **The pinned input of a pinned input with a proper shore**: the numbered
two-sorted graph, and at every vertex the point indicator of its pin, if any. -/
def PinnedShoreInput.toPinned : PinnedInput D :=
  ⟨{ graph := si.twoSorted hs
     leftMarks := fun k => (si.leftPin (si.leftEquiv k)).toList.map
         (Fin.cast (pointedPin_leftFields_length D).symm)
     rightMarks := fun k =>
       (si.rightPin (si.rightEquiv k)).toList.map
           (Fin.cast (pointedPin_rightFields_length D).symm) },
    fun k => by simp only [List.length_map]; exact Option.length_toList_le,
    fun k => by simp only [List.length_map]; exact Option.length_toList_le⟩

theorem pinsLeft_agree_iff (agree : si.input.PinsAgree) (σL : {v // si.shore v = true} → Fin l) :
    (∀ p ∈ pinsLeft si.shore si.input.pins, σL p.1 = p.2) ↔ ∀ w, ∀ x ∈ si.leftPin w, σL w = x := by
  constructor
  · intro h w x hx
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    apply h ⟨w, x⟩
    refine List.mem_filterMap.mpr ⟨(w.1, c), si.input.firstPin_mem hc, ?_⟩
    simp only [w.2, dite_true, hx, Option.map_some]
  · intro h p hp
    obtain ⟨p₀, hp₀, hmap⟩ := List.mem_filterMap.mp hp
    by_cases h₀ : si.shore p₀.1 = true
    · rw [dite_eq_left h₀] at hmap
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hmap
      refine h ⟨p₀.1, h₀⟩ x ?_
      change (si.input.firstPin p₀.1).bind _ = some x
      rw [si.input.firstPin_of_mem agree hp₀]
      exact hx
    · rw [dite_eq_right h₀] at hmap
      cases hmap

theorem pinsRight_agree_iff (agree : si.input.PinsAgree) (σR : {v // si.shore v = false} → Fin r) :
    (∀ p ∈ pinsRight si.shore si.input.pins, σR p.1 = p.2) ↔ ∀ w, ∀ x ∈ si.rightPin w, σR w =
        x := by
  constructor
  · intro h w x hx
    obtain ⟨c, hc, hx⟩ := Option.bind_eq_some_iff.mp hx
    apply h ⟨w, x⟩
    refine List.mem_filterMap.mpr ⟨(w.1, c), si.input.firstPin_mem hc, ?_⟩
    simp only [w.2, dite_true, hx, Option.map_some]
  · intro h p hp
    obtain ⟨p₀, hp₀, hmap⟩ := List.mem_filterMap.mp hp
    by_cases h₀ : si.shore p₀.1 = false
    · rw [dite_eq_left h₀] at hmap
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hmap
      refine h ⟨p₀.1, h₀⟩ x ?_
      change (si.input.firstPin p₀.1).bind _ = some x
      rw [si.input.firstPin_of_mem agree hp₀]
      exact hx
    · rw [dite_eq_right h₀] at hmap
      cases hmap

theorem pinIndicator_eq_ite {K X : Type*} [CommSemiring K] [DecidableEq X] (o : Option X) (x : X) :
    (pinIndicator o x : K) = if ∀ a ∈ o, x = a then 1 else 0 := by
  cases o <;> simp [pinIndicator]

theorem ite_forall_eq_prod {K V X : Type*} [CommSemiring K] [Fintype V] [DecidableEq X]
    (o : V → Option X) (σ : V → X) :
    (if ∀ w, ∀ x ∈ o w, σ w = x then (1 : K) else 0) = ∏ w, pinIndicator (o w) (σ w) := by
  simp_rw [pinIndicator_eq_ite]
  rw [Finset.prod_boole]
  simp

end Value

/-! ### The value identity -/

section Identity

variable {F : ExactFieldPresentation} {q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- The weighted value of a two-sorted graph read through bijections of both
shores and of the edges. -/
theorem weightedBaseValue_reindex {K L R : Type} [CommSemiring K] [Fintype L] [Fintype R]
    (g : SymPlGH.TwoSorted.GraphCode) (valid : g.Valid) (kernel : L → R → K)
    (fL : Fin g.leftVertices → L → K) (fR : Fin g.rightVertices → R → K)
    {A B E : Type} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
    (eA : Fin g.leftVertices ≃ A) (eB : Fin g.rightVertices ≃ B) (eE : E ≃ Fin g.edges.length)
    (srcA : E → A) (dstB : E → B)
    (hsrc : ∀ e, eA ⟨(g.edges.get (eE e)).1, (valid (eE e)).1⟩ = srcA e)
    (hdst : ∀ e, eB ⟨(g.edges.get (eE e)).2, (valid (eE e)).2⟩ = dstB e) :
    g.weightedBaseValue valid kernel fL fR =
      ∑ σA : A → L, ∑ σB : B → R, (∏ e, kernel (σA (srcA e)) (σB (dstB e))) *
        (∏ a, fL (eA.symm a) (σA a)) * ∏ b, fR (eB.symm b) (σB b) := by
  unfold GraphCode.weightedBaseValue
  refine Fintype.sum_equiv (eA.arrowCongr (Equiv.refl L)) _ _ fun la => ?_
  refine Fintype.sum_equiv (eB.arrowCongr (Equiv.refl R)) _ _ fun ra => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  congr 1
  congr 1
  · refine (Fintype.prod_equiv eE.symm _ _ fun e' => ?_)
    rw [← hsrc, ← hdst]
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  · exact Fintype.prod_equiv eA (fun v => fL v (la v)) (fun x => fL (eA.symm x) (la (eA.symm x)))
      (fun v => by simp only [Equiv.symm_apply_apply])
  · exact Fintype.prod_equiv eB (fun v => fR v (ra v)) (fun x => fR (eB.symm x) (ra (eB.symm x)))
      (fun v => by simp only [Equiv.symm_apply_apply])

variable (si : PinnedShoreInput l r) (hs : IsProperShore
    (codeGraph si.input.graph si.input.valid) si.shore)

theorem prod_pinMarks_left (o : Option (Fin l)) (x : Fin l) :
    ((o.toList.map (Fin.cast (pointedPin_leftFields_length D).symm)).map
      fun label => (pointedPinPresentation D).leftFields.get label x).prod =
          (pinIndicator o x : F.K) := by
  cases o with
  | none => rfl
  | some a =>
    erw [Option.toList_some, List.map_singleton]
    exact List.prod_singleton.trans ((pointedPin_leftFields_get D _ x).trans
      (by
          simp only [Fin.cast_cast, Fin.cast_eq_self, pinIndicator, colourIndicator]
          split_ifs <;> rfl))

theorem prod_pinMarks_right (o : Option (Fin r)) (y : Fin r) :
    ((o.toList.map (Fin.cast (pointedPin_rightFields_length D).symm)).map
      fun label => (pointedPinPresentation D).rightFields.get label y).prod =
          (pinIndicator o y : F.K) := by
  cases o with
  | none => rfl
  | some a =>
    erw [Option.toList_some, List.map_singleton]
    exact List.prod_singleton.trans ((pointedPin_rightFields_get D _ y).trans
      (by
          simp only [Fin.cast_cast, Fin.cast_eq_self, pinIndicator, colourIndicator]
          split_ifs <;> rfl))

/-- **A pinned input with shores as a pinned input of the phased block**
(Section 48). If the shore is proper, every pin names a colour of the
shore of its vertex and two pins at one vertex agree, the value of `B = κ · M`,
`M` the phased block of `D`, is `κ^{|E|}` times the pinned value of the
numbered two-sorted input with the point indicators of the pins. -/
theorem shorePinnedValue_eq_pinnedPhysicalValue (B : Fin l → Fin r → F.K) (κ : F.K)
    (hB : ∀ x y, B x y = κ * phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase x
        y)
    (compatible : ∀ p ∈ si.input.pins, isLeftColour p.2 = si.shore p.1)
        (agree : si.input.PinsAgree) :
    shorePinnedValue B si = κ ^ si.input.graph.edges.length * pinnedPhysicalValue D
        (si.toPinned D hs) := by
  have hl : ∀ (σA : {v // si.shore v = true} → Fin l) a,
      (((si.toPinned D hs).val.leftMarks (si.leftEquiv.symm a)).map
        fun label => (pointedPinPresentation D).leftFields.get label (σA a)).prod =
        (pinIndicator (si.leftPin a) (σA a) : F.K) := by
    intro σA a
    change (((si.leftPin (si.leftEquiv (si.leftEquiv.symm a))).toList.map _).map _).prod = _
    rw [Equiv.apply_symm_apply]
    exact prod_pinMarks_left D _ _
  have hr : ∀ (σB : {v // si.shore v = false} → Fin r) b,
      (((si.toPinned D hs).val.rightMarks (si.rightEquiv.symm b)).map
        fun label => (pointedPinPresentation D).rightFields.get label (σB b)).prod =
        (pinIndicator (si.rightPin b) (σB b) : F.K) := by
    intro σB b
    change (((si.rightPin (si.rightEquiv (si.rightEquiv.symm b))).toList.map _).map _).prod = _
    rw [Equiv.apply_symm_apply]
    exact prod_pinMarks_right D _ _
  have hv : pinnedPhysicalValue D (si.toPinned D hs) =
      ∑ σA : {v // si.shore v = true} → Fin l, ∑ σB : {v // si.shore v = false} → Fin r,
        (∏ e, phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase
          (σA (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs e))
          (σB (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs e))) *
        (∏ a, (pinIndicator (si.leftPin a) (σA a) : F.K)) *
        ∏ b, (pinIndicator (si.rightPin b) (σB b) : F.K) := by
    refine (fieldedValue_eq_weightedBaseValue _ _).trans
        ((weightedBaseValue_reindex _ _ _ _ _ si.leftEquiv
      si.rightEquiv (numberedEdgeEquiv si.input.planeGraph si.side)
      (leftEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
      (rightEnd (codeGraph si.input.graph si.input.valid) si.shore hs)
      (fun e => by
        have h := congrArg Prod.fst (si.twoSorted_edge hs e)
        rw [← Equiv.apply_symm_apply si.leftEquiv (leftEnd _ _ hs e)]
        congr 1
        exact Fin.ext h)
      (fun e => by
        have h := congrArg Prod.snd (si.twoSorted_edge hs e)
        rw [← Equiv.apply_symm_apply si.rightEquiv (rightEnd _ _ hs e)]
        congr 1
        exact Fin.ext h)).trans ?_)
    refine Finset.sum_congr rfl fun σA _ => Finset.sum_congr rfl fun σB _ => ?_
    exact congrArg₂ _ (congrArg₂ _ rfl (Finset.prod_congr rfl fun a _ => hl σA a))
      (Finset.prod_congr rfl fun b _ => hr σB b)
  rw [shorePinnedValue_eq_sideSum B si hs compatible, hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σR _ => ?_
  rw [← ite_forall_eq_prod (K := F.K) si.leftPin σL, ← ite_forall_eq_prod (K := F.K) si.rightPin σR]
  simp only [pinsLeft_agree_iff si agree, pinsRight_agree_iff si agree]
  by_cases hL : ∀ w, ∀ x ∈ si.leftPin w, σL w = x
  · by_cases hR : ∀ w, ∀ x ∈ si.rightPin w, σR w = x
    · simp only [eq_true hL, eq_true hR, and_self, ite_true]
      simp only [hB, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_one]
    · simp only [hR, and_false, ite_false, mul_zero]
  · simp only [hL, false_and, ite_false, mul_zero, zero_mul]

end Identity

end SymPlGH.Paper.Witnesses
