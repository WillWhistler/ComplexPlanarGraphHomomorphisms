module

public import SymPlGH.Paper.Section15LegSurgery
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation

/-!
# Lemma 15.6(a): legs and diagrams, for each list of sides and degrees

The diagrams of Section 15 are read as ordered cyclic gadgets (`CyclicBoundaryGadget`): every vertex carries weights tagged by degrees modulo the period
`T`, and the leg at a terminal has the degree of the terminal less the tags of its weights
(`CyclicBoundaryGadget.terminalTag`). The gadgets of the instance problem are the ordered
gadgets whose terminals carry no weights; the class of the degree of a terminal modulo the
order of its side is its charge (`ResidueBoundaryGadget.charge`).

For each word of sides and each list `tags` of degrees modulo the period, the lines of the
nonzero values of the diagrams with these legs are exactly the lines of the nonzero values of
the gadgets with unweighted terminals whose charges are the classes of `tags`
(`FramedCyclicPresentation.raysAt_eq_unmarkedRaysAt`). One inclusion closes each terminal
with a weight of value one; the other is the surgery of `Section15LegSurgery`, which needs
the bundle identity of the normalised Hadamard block (`FramedCyclicPresentation.bundleIdentity`:
orthogonality of the rows and columns of the unitary block). Passing from the normalised
block to the original local palette keeps the charges. Hence finite type at each list of legs
is the same in both descriptions (`FramedCyclicPresentation.finite_raysAt_iff_local`), and
together with the two closed queries (`toLocalFiniteQuery`, `exists_fromLocalFiniteQuery`) this is
Lemma 15.6(a)
(`FramedCyclicPresentation.legs_perList`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

theorem val_mpr_fin {a b : ℕ} (e : Fin a = Fin b) (same : a = b) (x : Fin b) : (e.mpr x).val = x.val := by
  subst same
  rfl

/-- The charge of a terminal is its degree modulo the order of its side. -/
theorem charge_val (G : ResidueBoundaryGadget R word) (i : Fin n) :
    ((G.charge i : Fin _) : ℕ) = Sum.elim (fun v => G.input.graph.val.leftDegree v % R.leftOrder)
      (fun v => G.input.graph.val.rightDegree v % R.rightOrder) (G.ports i) := by
  unfold charge
  dsimp only
  generalize_proofs h1 h2 h3 h4 h5 h6 h7
  have typed := G.typed i
  generalize hp : G.ports i = p at h1 h3 h4 h5 h7 typed ⊢
  cases p with
  | inl v =>
    have hw : word i = false := by simpa [shoreSide] using typed.symm
    exact val_mpr_fin _ (by rw [hw]) _
  | inr v =>
    have hw : word i = true := by simpa [shoreSide] using typed.symm
    exact val_mpr_fin _ (by rw [hw]) _


/-- The charge word with the classes of the given degrees modulo the orders of the sides. -/
def tagCharge (R : ResiduePalette P) (word : Fin n → Bool) (d : Fin n → ℕ) : ChargeWord R word :=
  fun i => ⟨d i % (if word i then R.rightOrder else R.leftOrder),
    Nat.mod_lt _ (by split <;> [exact R.rightPositive; exact R.leftPositive])⟩

/-- An ordered gadget whose terminals carry no weights and have legs of the degrees `d` has
the charges of `d`. -/
theorem charge_eq_tagCharge (F : ResidueBoundaryGadget R word) (bare : F.UnmarkedTerminals)
    (d : Fin n → ℕ) (legs : LegRelay.LegsAt F d) : F.charge = tagCharge R word d := by
  funext i
  apply Fin.ext
  rw [charge_val]
  have leg := legs i
  have typed := F.typed i
  change R.CurrentNeutral (word i) (R.vertexCurrent F.input (F.ports i) - R.currentAt (d i) [] []) at leg
  rcases h : F.ports i with v | v
  · rw [h] at typed leg
    have side : word i = false := by simpa [shoreSide] using typed.symm
    have marks : F.input.leftMarks v = [] := bare.1 v ⟨i, h⟩
    rw [side] at leg
    simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ite_false, ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt, Sum.elim_inl, marks, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero,
      Prod.fst_sub, TwinPhaseCompletionData.boundaryVertexDegree, sub_eq_zero] at leg
    simp only [Sum.elim_inl, tagCharge, side, Bool.false_eq_true, ite_false]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp leg
  · rw [h] at typed leg
    have side : word i = true := by simpa [shoreSide] using typed.symm
    have marks : F.input.rightMarks v = [] := bare.2 v ⟨i, h⟩
    rw [side] at leg
    simp only [ResiduePalette.CurrentNeutral, ite_true, ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt, Sum.elim_inr, marks, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero,
      Prod.snd_sub, TwinPhaseCompletionData.boundaryVertexDegree, sub_eq_zero] at leg
    simp only [Sum.elim_inr, tagCharge, side, ite_true]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp leg

/-! ## Coefficient extension at one charge -/

/-- The nonzero values of the gadgets with unweighted terminals at one charge. -/
def unmarkedNonzeroTensorsAt (R : ResiduePalette P) (word : Fin n → Bool) (c : ChargeWord R word) :
    Set ((Fin n → Fin l ⊕ Fin r) → P.field.K) :=
  {f | ∃ G : ResidueBoundaryGadget R word, G.UnmarkedTerminals ∧ G.charge = c ∧ G.tensor ≠ 0 ∧ G.tensor = f}

theorem unmarkedRaysAt_eq_image (R : ResiduePalette P) (word : Fin n → Bool) (c : ChargeWord R word) :
    unmarkedRaysAt R word c = projectiveRay P.field.K '' unmarkedNonzeroTensorsAt R word c := by
  ext ray
  constructor
  · rintro ⟨G, bare, charge, live, rfl⟩
    exact ⟨G.tensor, ⟨G, bare, charge, live, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨G, bare, charge, live, rfl⟩, rfl⟩
    exact ⟨G, bare, charge, live, rfl⟩

section Coefficient

open PlanarCounting.Statement (ExactFieldPresentation)

variable {F : ExactFieldPresentation} (embed : P.field.K →+* F.K)

theorem coefficientExtend_charge (G : ResidueBoundaryGadget R word) :
    (G.coefficientExtend embed).charge = G.charge := by
  funext i
  apply Fin.ext
  rw [charge_val, charge_val]
  rfl

theorem tensorsAt_coefficientExtend (c : ChargeWord R word) :
    unmarkedNonzeroTensorsAt (R.coefficientExtend embed) word c =
      (fun f => embed ∘ f) '' unmarkedNonzeroTensorsAt R word c := by
  have read (G : ResidueBoundaryGadget R word) :
      (G.coefficientExtend embed).tensor = embed ∘ G.tensor :=
    funext (G.coefficientExtend_tensor embed)
  have live (f : (Fin n → Fin l ⊕ Fin r) → P.field.K) : embed ∘ f ≠ 0 ↔ f ≠ 0 := by
    constructor
    · intro nonzero zero
      apply nonzero
      rw [zero]
      exact funext (fun _ => map_zero embed)
    · intro nonzero zero
      apply nonzero
      funext colour
      apply embed.injective
      exact (congrFun zero colour).trans (map_zero embed).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨H, bare, charge, nonzero, rfl⟩
    obtain ⟨G, rfl⟩ := coefficientExtend_surjective embed H
    exact ⟨G.tensor, ⟨G, (G.coefficientExtend_unmarked_iff embed).mp bare,
      (coefficientExtend_charge embed G).symm.trans charge, (live _).mp (read G ▸ nonzero), rfl⟩, (read G).symm⟩
  · rintro _ ⟨_, ⟨G, bare, charge, nonzero, rfl⟩, rfl⟩
    exact ⟨G.coefficientExtend embed, (G.coefficientExtend_unmarked_iff embed).mpr bare,
      (coefficientExtend_charge embed G).trans charge, (read G).symm ▸ (live _).mpr nonzero, read G⟩

/-- At one charge, the gadgets with unweighted terminals have finitely many lines in either
coefficient field. -/
theorem finite_unmarkedRaysAt_coefficientExtend_iff (c : ChargeWord R word) :
    (unmarkedRaysAt (R.coefficientExtend embed) word c).Finite ↔ (unmarkedRaysAt R word c).Finite := by
  rw [unmarkedRaysAt_eq_image, unmarkedRaysAt_eq_image, tensorsAt_coefficientExtend]
  refine ⟨finite_projectiveRays_of_coefficientMap embed _, fun finite => ?_⟩
  let lift (ray : Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)) :
      Submodule F.K ((Fin n → Fin l ⊕ Fin r) → F.K) :=
    Submodule.span F.K ((fun f => embed ∘ f) '' (ray : Set _))
  have same : projectiveRay F.K '' ((fun f => embed ∘ f) '' unmarkedNonzeroTensorsAt R word c) =
      lift '' (projectiveRay P.field.K '' unmarkedNonzeroTensorsAt R word c) := by
    rw [Set.image_image, Set.image_image]
    congr 1
    funext f
    exact (span_coefficientMap_ray embed f).symm
  exact same.symm ▸ finite.image lift

end Coefficient

/-- At one charge, the unitary normalisation keeps finiteness of the lines. -/
theorem finite_unmarkedRaysAt_unitaryNormalized_iff {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    {L : PlanarCounting.Statement.ExactFieldPresentation} (embed : P.field.K →ₐ[ℚ] L.K) (root : L.K)
    (live : root ≠ 0) {word : Fin n → Bool} (c : ChargeWord R word) :
    (unmarkedRaysAt (R.unitaryNormalized embed root) word c).Finite ↔ (unmarkedRaysAt R word c).Finite := by
  rw [show unmarkedRaysAt (R.unitaryNormalized embed root) word c =
      unmarkedRaysAt (R.coefficientExtend embed.toRingHom) word c from
    edgeScaled_unmarkedRaysAt_eq (R := R.coefficientExtend embed.toRingHom) root⁻¹ (inv_ne_zero live) c]
  exact finite_unmarkedRaysAt_coefficientExtend_iff embed.toRingHom c

end SymPlGH.TwoSorted.ResidueBoundaryGadget

namespace SymPlGH.TwoSorted.CyclicBoundaryGadget

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {T : ℕ} {word : Fin n → Bool}

theorem tag_cast (degree mass : ℕ) {T : ℕ} (positive : 0 < T) (o : ℕ) (divides : o ∣ T) :
    (((degree + T - mass % T) % T : ℕ) : ZMod o) = degree - mass := by
  have reduce : (((degree + T - mass % T) % T : ℕ) : ZMod o) = ((degree + T - mass % T : ℕ) : ZMod o) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ T).of_dvd divides)
  have small : mass % T ≤ degree + T := (Nat.mod_lt _ positive).le.trans (Nat.le_add_left _ _)
  have mass' : ((mass % T : ℕ) : ZMod o) = (mass : ZMod o) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ T).of_dvd divides)
  have period : (T : ZMod o) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr divides
  rw [reduce, Nat.cast_sub small, Nat.cast_add, mass', period, add_zero]

theorem grades_cast {A : Type*} (grade : A → ℕ) (o : ℕ) (row : List (A × Fin T))
    (lift : ∀ e ∈ row, e.2.val ≡ grade e.1 [MOD o]) :
    ((((row.map Prod.fst).map grade).sum : ℕ) : ZMod o) = (((row.map fun e => e.2.val).sum : ℕ) : ZMod o) := by
  rw [Nat.cast_list_sum, Nat.cast_list_sum, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (lift e he)).symm

/-- The terminals of the local reading of a diagram have legs of the degrees of its tags. -/
theorem legsAt_toLocal (G : CyclicBoundaryGadget R T word) (positive : 0 < T)
    (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T) :
    LegRelay.LegsAt (G.toLocal leftDivides rightDivides) (fun j => (G.terminalTag positive j).val) := by
  intro j
  have typed := G.typed j
  change R.CurrentNeutral (word j) (R.vertexCurrent (G.toLocal leftDivides rightDivides).input (G.ports j) -
    R.currentAt (G.terminalTag positive j).val [] [])
  rcases h : G.ports j with v | v
  · rw [h] at typed
    have side : word j = false := by simpa [shoreSide] using typed.symm
    have tagv : (G.terminalTag positive j).val =
        (G.graph.val.leftDegree v + T - ((G.left v).map fun e => e.2.val).sum % T) % T := by
      simp only [terminalTag, h]
      rfl
    rw [side, tagv]
    simp only [ResiduePalette.CurrentNeutral, Bool.false_eq_true, ite_false, ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt, Sum.elim_inl, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero,
      Prod.fst_sub, TwinPhaseCompletionData.boundaryVertexDegree]
    change (G.graph.val.leftDegree v : ZMod R.leftOrder) - ((((G.left v).map Prod.fst).map R.left_grade).sum : ℕ) -
      _ = 0
    rw [tag_cast _ _ positive _ leftDivides, grades_cast _ _ _ (G.leftLift v)]
    ring
  · rw [h] at typed
    have side : word j = true := by simpa [shoreSide] using typed.symm
    have tagv : (G.terminalTag positive j).val =
        (G.graph.val.rightDegree v + T - ((G.right v).map fun e => e.2.val).sum % T) % T := by
      simp only [terminalTag, h]
      rfl
    rw [side, tagv]
    simp only [ResiduePalette.CurrentNeutral, ite_true, ResiduePalette.vertexCurrent,
      ResiduePalette.currentAt, Sum.elim_inr, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero,
      Prod.snd_sub, TwinPhaseCompletionData.boundaryVertexDegree]
    change (G.graph.val.rightDegree v : ZMod R.rightOrder) - ((((G.right v).map Prod.fst).map R.right_grade).sum : ℕ) -
      _ = 0
    rw [tag_cast _ _ positive _ rightDivides, grades_cast _ _ _ (G.rightLift v)]
    ring

theorem tag_inverse (degree x : ℕ) {T : ℕ} (positive : 0 < T) (small : x < T) :
    (degree + T - ((degree + T - x) % T) % T) % T = x := by
  rw [Nat.mod_mod]
  have bound : (degree + T - x) % T ≤ degree + T := (Nat.mod_lt _ positive).le.trans (Nat.le_add_left _ _)
  have reduce : (((degree + T - x) % T : ℕ) : ZMod T) = ((degree + T - x : ℕ) : ZMod T) := ZMod.natCast_mod _ _
  have : ((degree + T - (degree + T - x) % T : ℕ) : ZMod T) = (x : ZMod T) := by
    rw [Nat.cast_sub bound, reduce, Nat.cast_sub (by omega)]
    ring
  rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp this, Nat.mod_eq_of_lt small]

variable (R)

/-- The tag at the terminal of a gadget that makes its leg have the degree `t`. -/
def closingTag (positive : 0 < T) (degree t : ℕ) : Fin T := ⟨(degree + T - t) % T, Nat.mod_lt _ positive⟩

/-- Close every terminal of an ordered gadget with unweighted terminals by one weight of value
one, tagged so that the legs get the degrees `tags`; the inner vertices keep their weights with
tags closing at the period. -/
def ofUnmarked (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (a : Fin P.leftFields.length) (b : Fin P.rightFields.length)
    (left_grade : R.left_grade a = 0) (right_grade : R.right_grade b = 0)
    (H : ResidueBoundaryGadget R word) (tags : Fin n → Fin T)
    (charge : H.charge = tagCharge R word fun i => (tags i).val) : CyclicBoundaryGadget R T word where
  graph := H.input.graph
  ports := H.ports
  typed := H.typed
  ordered := H.ordered
  left v := if hv : Sum.inl v ∈ Set.range H.ports then
      [(a, closingTag positive (H.input.graph.val.leftDegree v) (tags (Classical.choose hv)).val)]
    else cyclicTaggedWord R.left_grade a positive R.leftPositive leftDivides
      (H.input.graph.val.leftDegree v) (H.input.leftMarks v)
  right v := if hv : Sum.inr v ∈ Set.range H.ports then
      [(b, closingTag positive (H.input.graph.val.rightDegree v) (tags (Classical.choose hv)).val)]
    else cyclicTaggedWord R.right_grade b positive R.rightPositive rightDivides
      (H.input.graph.val.rightDegree v) (H.input.rightMarks v)
  leftLift v e he := by
    by_cases hv : Sum.inl v ∈ Set.range H.ports
    · rw [dif_pos hv, List.mem_singleton] at he
      subst he
      rw [left_grade]
      have hj := Classical.choose_spec hv
      have read := congrArg Fin.val (congrFun charge (Classical.choose hv))
      rw [charge_val, hj] at read
      have typed := H.typed (Classical.choose hv)
      rw [hj] at typed
      have side : word (Classical.choose hv) = false := by simpa [shoreSide] using typed.symm
      simp only [Sum.elim_inl, tagCharge, side, Bool.false_eq_true, ite_false] at read
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      change (((H.input.graph.val.leftDegree v + T - (tags (Classical.choose hv)).val) % T : ℕ) :
        ZMod R.leftOrder) = ((0 : ℕ) : ZMod R.leftOrder)
      have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr read
      have reduce : (((H.input.graph.val.leftDegree v + T - (tags (Classical.choose hv)).val) % T : ℕ) :
          ZMod R.leftOrder) = ((H.input.graph.val.leftDegree v + T - (tags (Classical.choose hv)).val : ℕ) :
            ZMod R.leftOrder) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ T).of_dvd leftDivides)
      have period : (T : ZMod R.leftOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr leftDivides
      rw [reduce, Nat.cast_sub (by have := (tags (Classical.choose hv)).isLt; omega), Nat.cast_add, eq,
        period, Nat.cast_zero]
      ring
    · rw [dif_neg hv] at he
      exact (cyclicTaggedWord_legal R.left_grade a positive R.leftPositive leftDivides left_grade _ _
        (H.legal.1 v hv)).1 e he
  rightLift v e he := by
    by_cases hv : Sum.inr v ∈ Set.range H.ports
    · rw [dif_pos hv, List.mem_singleton] at he
      subst he
      rw [right_grade]
      have hj := Classical.choose_spec hv
      have read := congrArg Fin.val (congrFun charge (Classical.choose hv))
      rw [charge_val, hj] at read
      have typed := H.typed (Classical.choose hv)
      rw [hj] at typed
      have side : word (Classical.choose hv) = true := by simpa [shoreSide] using typed.symm
      simp only [Sum.elim_inr, tagCharge, side, ite_true] at read
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      change (((H.input.graph.val.rightDegree v + T - (tags (Classical.choose hv)).val) % T : ℕ) :
        ZMod R.rightOrder) = ((0 : ℕ) : ZMod R.rightOrder)
      have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr read
      have reduce : (((H.input.graph.val.rightDegree v + T - (tags (Classical.choose hv)).val) % T : ℕ) :
          ZMod R.rightOrder) = ((H.input.graph.val.rightDegree v + T - (tags (Classical.choose hv)).val : ℕ) :
            ZMod R.rightOrder) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq _ T).of_dvd rightDivides)
      have period : (T : ZMod R.rightOrder) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr rightDivides
      rw [reduce, Nat.cast_sub (by have := (tags (Classical.choose hv)).isLt; omega), Nat.cast_add, eq,
        period, Nat.cast_zero]
      ring
    · rw [dif_neg hv] at he
      exact (cyclicTaggedWord_legal R.right_grade b positive R.rightPositive rightDivides right_grade _ _
        (H.legal.2 v hv)).1 e he
  leftClosed v off := by
    rw [dif_neg off]
    exact (cyclicTaggedWord_legal R.left_grade a positive R.leftPositive leftDivides left_grade _ _
      (H.legal.1 v off)).2
  rightClosed v off := by
    rw [dif_neg off]
    exact (cyclicTaggedWord_legal R.right_grade b positive R.rightPositive rightDivides right_grade _ _
      (H.legal.2 v off)).2

variable {R}

theorem ofUnmarked_terminalTag (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (a : Fin P.leftFields.length) (b : Fin P.rightFields.length)
    (left_grade : R.left_grade a = 0) (right_grade : R.right_grade b = 0)
    (H : ResidueBoundaryGadget R word) (tags : Fin n → Fin T)
    (charge : H.charge = tagCharge R word fun i => (tags i).val) :
    (ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags charge).terminalTag positive =
      tags := by
  funext j
  apply Fin.ext
  rcases h : H.ports j with v | v
  · have hv : Sum.inl v ∈ Set.range H.ports := ⟨j, h⟩
    have same : Classical.choose hv = j := H.ports.injective ((Classical.choose_spec hv).trans h.symm)
    change (TwinPhaseCompletionData.boundaryVertexDegree H.input.graph.val (H.ports j) + T -
      (Sum.elim (fun v => (((ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags
        charge).left v).map fun mark => mark.2.val).sum)
        (fun v => (((ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags
        charge).right v).map fun mark => mark.2.val).sum) (H.ports j)) % T) % T = _
    rw [h]
    simp only [TwinPhaseCompletionData.boundaryVertexDegree, Sum.elim_inl, ofUnmarked, dif_pos hv, same,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, closingTag]
    exact tag_inverse _ _ positive (tags j).isLt
  · have hv : Sum.inr v ∈ Set.range H.ports := ⟨j, h⟩
    have same : Classical.choose hv = j := H.ports.injective ((Classical.choose_spec hv).trans h.symm)
    change (TwinPhaseCompletionData.boundaryVertexDegree H.input.graph.val (H.ports j) + T -
      (Sum.elim (fun v => (((ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags
        charge).left v).map fun mark => mark.2.val).sum)
        (fun v => (((ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags
        charge).right v).map fun mark => mark.2.val).sum) (H.ports j)) % T) % T = _
    rw [h]
    simp only [TwinPhaseCompletionData.boundaryVertexDegree, Sum.elim_inr, ofUnmarked, dif_pos hv, same,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, closingTag]
    exact tag_inverse _ _ positive (tags j).isLt

set_option backward.isDefEq.respectTransparency false in
theorem ofUnmarked_tensor (positive : 0 < T) (leftDivides : R.leftOrder ∣ T)
    (rightDivides : R.rightOrder ∣ T) (a : Fin P.leftFields.length) (b : Fin P.rightFields.length)
    (left_grade : R.left_grade a = 0) (right_grade : R.right_grade b = 0)
    (leftValue : P.leftFields.get a = 1) (rightValue : P.rightFields.get b = 1)
    (H : ResidueBoundaryGadget R word) (bare : H.UnmarkedTerminals) (tags : Fin n → Fin T)
    (charge : H.charge = tagCharge R word fun i => (tags i).val) :
    ((ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags charge).toLocal
      leftDivides rightDivides).tensor = H.tensor := by
  let G := (ofUnmarked R positive leftDivides rightDivides a b left_grade right_grade H tags charge).toLocal
    leftDivides rightDivides
  have left (v : Fin H.input.graph.val.leftVertices) :
      gradedProductTable P.leftFields (G.input.leftMarks v) =
        gradedProductTable P.leftFields (H.input.leftMarks v) := by
    funext x
    by_cases hv : Sum.inl v ∈ Set.range H.ports
    · simp only [G, toLocal, ofUnmarked, dif_pos hv, List.map_cons, List.map_nil, bare.1 v hv,
        gradedProductTable_apply, List.prod_cons, List.prod_nil, mul_one, leftValue, Pi.one_apply]
    · simpa only [G, toLocal, ofUnmarked, dif_neg hv, gradedProductTable_apply, List.map_map,
        Function.comp_def] using
        cyclicTaggedWord_product R.left_grade a positive R.leftPositive leftDivides _ (H.input.leftMarks v)
          (fun mark => P.leftFields.get mark x) (congrFun leftValue x)
  have right (v : Fin H.input.graph.val.rightVertices) :
      gradedProductTable P.rightFields (G.input.rightMarks v) =
        gradedProductTable P.rightFields (H.input.rightMarks v) := by
    funext y
    by_cases hv : Sum.inr v ∈ Set.range H.ports
    · simp only [G, toLocal, ofUnmarked, dif_pos hv, List.map_cons, List.map_nil, bare.2 v hv,
        gradedProductTable_apply, List.prod_cons, List.prod_nil, mul_one, rightValue, Pi.one_apply]
    · simpa only [G, toLocal, ofUnmarked, dif_neg hv, gradedProductTable_apply, List.map_map,
        Function.comp_def] using
        cyclicTaggedWord_product R.right_grade b positive R.rightPositive rightDivides _ (H.input.rightMarks v)
          (fun mark => P.rightFields.get mark y) (congrFun rightValue y)
  funext colour
  rw [G.tensor_eq_weightedRead, H.tensor_eq_weightedRead]
  simp only [left, right]
  rfl

end SymPlGH.TwoSorted.CyclicBoundaryGadget

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.TwoSorted.LegRelay
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {entryPeriod : ℕ} (C : FramedCyclicPresentation D entryPeriod)

/-- The normalised block: the original block in the larger field, divided by `√n`. -/
abbrev normalized := (D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹

theorem embed_block_pow (x y : Fin q) : (C.embed (D.presentation.block x y)) ^ C.tagPeriod = 1 := by
  obtain ⟨k, hk⟩ := C.entryDivides
  rw [← map_pow, hk, pow_mul, C.entryPeriodic, one_pow, map_one]

theorem size_ne_zero (C : FramedCyclicPresentation D entryPeriod) : q ≠ 0 := by
  intro h
  apply C.rootNonzero
  apply C.field.complexEmbedding_injective
  rw [C.readRoot, map_zero, h]
  simp

theorem natCast_size_ne_zero : (q : C.field.K) ≠ 0 := by
  intro h
  have read := congrArg C.field.complexEmbedding h
  rw [map_natCast, map_zero] at read
  exact C.size_ne_zero (by exact_mod_cast read)

/-- The entries of the unitary block. -/
abbrev unitaryEntry (i j : Fin q) : ℂ := C.field.complexEmbedding ((C.normalized).block i j)

theorem read_entry (i j : Fin q) :
    C.field.complexEmbedding (C.embed (D.presentation.block i j)) = (Real.sqrt q : ℂ) * C.unitaryEntry i j := by
  have root : (Real.sqrt q : ℂ) ≠ 0 := by
    rw [← C.readRoot]
    exact fun zero => C.rootNonzero (C.field.complexEmbedding_injective (zero.trans (map_zero _).symm))
  change _ = _ * C.field.complexEmbedding (C.root⁻¹ * C.embed (D.presentation.block i j))
  rw [map_mul, map_inv₀, C.readRoot, ← mul_assoc, mul_inv_cancel₀ root, one_mul]

theorem conj_entry (i j : Fin q) :
    C.field.complexEmbedding (C.embed (D.presentation.block i j)) ^ (C.tagPeriod - 1) =
      star (C.field.complexEmbedding (C.embed (D.presentation.block i j))) :=
  (SymPlGH.GHStatement.finiteOrderPhase_conjugate_eq_power _ _ C.tag_period_positive
    (by rw [← map_pow, C.embed_block_pow, map_one])).symm

theorem sqrt_mul_sqrt : (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = q := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
  simp

/-- Orthogonality of the rows in the original field: `∑_y h(x,y) h(x',y)^(T-1) = n [x = x']`. -/
theorem row_sum (x x' : Fin q) :
    ∑ y, C.embed (D.presentation.block x y) * C.embed (D.presentation.block x' y) ^ (C.tagPeriod - 1) =
      if x = x' then (q : C.field.K) else 0 := by
  apply C.field.complexEmbedding_injective
  have entry : ∑ j, C.unitaryEntry x j * star (C.unitaryEntry x' j) = if x = x' then 1 else 0 := by
    have unitary := Unitary.mul_star_self_of_mem C.unitary
    have e := congrFun (congrFun unitary x) x'
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    exact (Finset.sum_congr rfl fun j _ => rfl).trans e
  rw [map_sum]
  calc ∑ y, C.field.complexEmbedding (C.embed (D.presentation.block x y) *
          C.embed (D.presentation.block x' y) ^ (C.tagPeriod - 1))
      = (q : ℂ) * ∑ y, C.unitaryEntry x y * star (C.unitaryEntry x' y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, map_pow, C.conj_entry, C.read_entry, C.read_entry, star_mul', ← sqrt_mul_sqrt (q := q)]
        ring
    _ = _ := by
        rw [entry]
        split_ifs <;> simp

/-- Orthogonality of the columns in the original field. -/
theorem column_sum (y y' : Fin q) :
    ∑ x, C.embed (D.presentation.block x y) * C.embed (D.presentation.block x y') ^ (C.tagPeriod - 1) =
      if y = y' then (q : C.field.K) else 0 := by
  apply C.field.complexEmbedding_injective
  have entry : ∑ j, star (C.unitaryEntry j y') * C.unitaryEntry j y = if y' = y then 1 else 0 := by
    have unitary := Unitary.star_mul_self_of_mem C.unitary
    have e := congrFun (congrFun unitary y') y
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    exact (Finset.sum_congr rfl fun j _ => rfl).trans e
  rw [map_sum]
  calc ∑ x, C.field.complexEmbedding (C.embed (D.presentation.block x y) *
          C.embed (D.presentation.block x y') ^ (C.tagPeriod - 1))
      = (q : ℂ) * ∑ x, star (C.unitaryEntry x y') * C.unitaryEntry x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul, map_pow, C.conj_entry, C.read_entry, C.read_entry, star_mul', ← sqrt_mul_sqrt (q := q)]
        ring
    _ = _ := by
        rw [entry]
        by_cases h : y = y'
        · subst h
          simp
        · simp [h, Ne.symm h]

theorem bundle_factor (a b : C.field.K) :
    (C.root⁻¹ * a) * (C.root⁻¹ * b) ^ (C.tagPeriod - 1) = C.root⁻¹ ^ C.tagPeriod * (a * b ^ (C.tagPeriod - 1)) := by
  have split : C.root⁻¹ ^ C.tagPeriod = C.root⁻¹ * C.root⁻¹ ^ (C.tagPeriod - 1) := by
    rw [← pow_succ']
    congr 1
    have := C.tag_period_positive
    omega
  rw [split, mul_pow]
  ring

/-- **The bundle identity of the normalised block** (Lemma 6.2 with the orthogonality of the
rows and of the columns): both bundle sums are `n / √n^T` times the bracket of equal colours. -/
def bundleIdentity : BundleIdentity C.normalized C.tagPeriod where
  leftScale := (C.root⁻¹ ^ C.tagPeriod * q : C.field.K)
  leftScale_ne := by
    show (C.root⁻¹ ^ C.tagPeriod * (q : C.field.K)) ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero C.rootNonzero)) C.natCast_size_ne_zero
  left x x' := by
    show (∑ y, (C.root⁻¹ * C.embed (D.presentation.block x y)) *
      (C.root⁻¹ * C.embed (D.presentation.block x' y)) ^ (C.tagPeriod - 1) : C.field.K) =
        (if x = x' then C.root⁻¹ ^ C.tagPeriod * (q : C.field.K) else 0 : C.field.K)
    simp only [bundle_factor, ← Finset.mul_sum, row_sum]
    split_ifs <;> simp only [mul_zero]
  rightScale := (C.root⁻¹ ^ C.tagPeriod * q : C.field.K)
  rightScale_ne := by
    show (C.root⁻¹ ^ C.tagPeriod * (q : C.field.K)) ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero C.rootNonzero)) C.natCast_size_ne_zero
  right y y' := by
    show (∑ x, (C.root⁻¹ * C.embed (D.presentation.block x y)) *
      (C.root⁻¹ * C.embed (D.presentation.block x y')) ^ (C.tagPeriod - 1) : C.field.K) =
        (if y = y' then C.root⁻¹ ^ C.tagPeriod * (q : C.field.K) else 0 : C.field.K)
    simp only [bundle_factor, ← Finset.mul_sum, column_sum]
    split_ifs <;> simp only [mul_zero]

theorem leftDivides' : C.palette.leftOrder ∣ C.tagPeriod :=
  (Nat.gcd_dvd_left D.leftFramedOrder entryPeriod).trans C.leftDivides

theorem rightDivides' : C.palette.rightOrder ∣ C.tagPeriod :=
  (Nat.gcd_dvd_left D.rightFramedOrder entryPeriod).trans C.rightDivides

/-- **The diagrams at one list of legs.** For each word of sides and each list `tags` of
degrees modulo the period, the lines of the nonzero values of the diagrams with these legs
are the lines of the nonzero values of the gadgets with unweighted terminals whose degrees
have the classes of `tags`. -/
theorem raysAt_eq_unmarkedRaysAt {n : ℕ} (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod) :
    CyclicBoundaryGadget.raysAt (R := C.palette) (word := word) C.tag_period_positive C.leftDivides'
        C.rightDivides' tags =
      unmarkedRaysAt C.palette word (tagCharge C.palette word fun i => (tags i).val) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨G, tag, live, rfl⟩
    have legs := G.legsAt_toLocal C.tag_period_positive C.leftDivides' C.rightDivides'
    rw [tag] at legs
    obtain ⟨F, bare, legsF, c, cne, read⟩ := exists_unmarked_of_legs
      (R := C.palette) ⟨C.leftDivides', C.rightDivides'⟩ (by have := C.two_le; omega) C.bundleIdentity
      (G.toLocal C.leftDivides' C.rightDivides') _ legs
    refine ⟨F, bare, charge_eq_tagCharge F bare _ legsF, ?_, ?_⟩
    · rw [read]
      exact smul_ne_zero cne live
    · rw [read, projectiveRay_smul_nonzero _ c cne]
  · rintro _ ⟨H, bare, charge, live, rfl⟩
    obtain ⟨a, b, left_grade, right_grade, leftValue, rightValue⟩ :=
      D.exists_unitaryNormalized_units entryPeriod C.embed C.root
    refine ⟨CyclicBoundaryGadget.ofUnmarked C.palette C.tag_period_positive C.leftDivides' C.rightDivides'
      a b left_grade right_grade H tags charge,
      CyclicBoundaryGadget.ofUnmarked_terminalTag _ _ _ _ _ _ _ H tags charge, ?_, ?_⟩
    · rw [CyclicBoundaryGadget.ofUnmarked_tensor _ _ _ _ _ _ _ leftValue rightValue H bare tags charge]
      exact live
    · rw [CyclicBoundaryGadget.ofUnmarked_tensor _ _ _ _ _ _ _ leftValue rightValue H bare tags charge]

/-- **Finite type at one list of legs, in both descriptions.** For each word of sides and each
list `tags` of degrees modulo the period, the values of the diagrams of the normalised block
with these legs lie on finitely many lines if and only if the values of the gadgets of the
local palette with unweighted terminals of the charges of `tags` do. -/
theorem finite_raysAt_iff_local {n : ℕ} (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod) :
    (CyclicBoundaryGadget.raysAt (R := C.palette) (word := word) C.tag_period_positive C.leftDivides'
        C.rightDivides' tags).Finite ↔
      (unmarkedRaysAt (localPalette D entryPeriod) word
        (tagCharge (localPalette D entryPeriod) word fun i => (tags i).val)).Finite := by
  rw [C.raysAt_eq_unmarkedRaysAt]
  exact finite_unmarkedRaysAt_unitaryNormalized_iff (localPalette D entryPeriod) C.embed C.root
    C.rootNonzero _

abbrev Section15LegsPerList.ValueBits (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation
open Section15LegsPerList

/-- **Lemma 15.6(a).** At each word of sides and each list of leg degrees modulo the period,
finite type holds for the diagrams of the normalised block exactly when it holds for the
gadgets of the local palette with unweighted terminals of the corresponding charges; and the
closed diagrams and the instances of the local palette are each evaluated by one query to the
other. -/
theorem legs_perList :
    (∀ (n : ℕ) (word : Fin n → Bool) (tags : Fin n → Fin C.tagPeriod),
      (CyclicBoundaryGadget.raysAt (R := C.palette) (word := word) C.tag_period_positive C.leftDivides'
          C.rightDivides' tags).Finite ↔
        (unmarkedRaysAt (localPalette D entryPeriod) word
          (tagCharge (localPalette D entryPeriod) word fun i => (tags i).val)).Finite) ∧
    Nonempty (StructuredFiniteQuery C.inputBits (residueInputBits (localPalette D entryPeriod))
      (ValueBits C.field) (ValueBits P.field) C.value (residueValue (localPalette D entryPeriod))) ∧
    Nonempty (StructuredFiniteQuery (residueInputBits (localPalette D entryPeriod)) C.inputBits
      (ValueBits P.field) (ValueBits C.field) (residueValue (localPalette D entryPeriod)) C.value) :=
  ⟨fun _ word tags => C.finite_raysAt_iff_local word tags, ⟨C.toLocalFiniteQuery⟩,
    C.exists_fromLocalFiniteQuery⟩

end SymPlGH.TwoSorted.FramedCyclicPresentation
