module

public import SymPlGH.Paper.EvenWeightsNativeRight
public import SymPlGH.Paper.QuadraticPhaseType

/-!
# Finite type of `i^{xy}` with quadratic weights at a neutral contour

The matrix `C = (i^{xy})` on `ℤ/4` is the pairing `(x, y) ↦ i^{xy}`, a bicharacter of absolute
value one (`isUnitBichar_phase`). If every field of a native presentation of `C` with sides is,
under the embedding, a quadratic mark (zero, or a scalar times a quadratic phase on a coset), then
the value of every gadget at the colours of its ports on one shore is a quadratic mark on the group
`(ℤ/4)^k` of port colourings (`isQuadraticMark_gadgetSum`): it is a sum over the inner colourings
of products of quadratic marks. A family of quadratic marks on a group killed by `4` lies on
finitely many lines (Lemma 11.3(ii), `QuadraticPhase.finite_lines_of_marks`), so the
native gadgets at the four-leg neutral contour of either shore have finitely many rays
(`finite_rays_of_isQuadraticMark`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.EvenWeights

open SymPlGH.TwoSorted SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

/-- **`i^{xy}` is a unit bicharacter** on `ℤ/4 × ℤ/4`. -/
theorem isUnitBichar_phase : IsUnitBichar (A := ZMod 4) (B := ZMod 4) phase where
  norm_one a b := by rw [phase, norm_pow, Complex.norm_I, one_pow]
  add_left a a' b := by rw [phase, phase, phase, add_mul, I_pow_val_add]
  add_right a b b' := by rw [phase, phase, phase, mul_add, I_pow_val_add]

theorem isQuadraticMark_one {A : Type} [AddCommGroup A] : IsQuadraticMark (fun _ : A => (1 : ℂ)) := by
  have h := isQuadraticMark_cosetIndicator (⊤ : AddSubgroup A) 0
  simpa using h

/-- **The quadratic phase `i^{x²}`** on `ℤ/4`. -/
theorem isQuadraticMark_phase_self : IsQuadraticMark (fun x : ZMod 4 => phase x x) :=
  isUnitBichar_phase.isQuadraticMark.comp (AddMonoidHom.mk' (fun x : ZMod 4 => (x, x)) fun _ _ => rfl)

section Core

variable {L R F : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype F]
  (row : F → L) (col : F → R) {k : ℕ} (port : Fin k → L)
  (pin : (Fin k → ZMod 4) → L → Option (ZMod 4))

theorem pinWeight_some (m : ZMod 4 → ℂ) (b x : ZMod 4) :
    pinWeight m (some b) x = (if x = b then 1 else 0) * m x := by
  unfold pinWeight
  by_cases h : x = b
  · rw [ite_eq_left (fun c hc => by rw [Option.mem_def, Option.some.injEq] at hc; rw [h, hc]),
      ite_eq_left h, one_mul]
  · rw [ite_eq_right (fun hc => h (hc b rfl)), ite_eq_right h, zero_mul]

/-- **The value of a bipartite gadget of `i^{xy}` with quadratic weights is a quadratic mark** of
the colours pinned at its ports. -/
theorem isQuadraticMark_gadgetSum
    (pin_port : ∀ a j, pin a (port j) = some (a j))
    (pin_off : ∀ a v, v ∉ Set.range port → pin a v = none)
    {m : L → ZMod 4 → ℂ} (hm : ∀ v, IsQuadraticMark (m v))
    {w : R → ZMod 4 → ℂ} (hw : ∀ c, IsQuadraticMark (w c)) :
    IsQuadraticMark fun a => gadgetSum row col m w (pin a) := by
  let M : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) → ℂ := fun h =>
    edgePhase row col h.2.1 h.2.2 * (∏ v, pinWeight (m v) (pin h.1 v) (h.2.1 v)) *
      ∏ c, w c (h.2.2 c)
  have hM : IsQuadraticMark M := by
    refine IsQuadraticMark.mul (IsQuadraticMark.mul ?_ ?_) ?_
    · refine isQuadraticMark_prod Finset.univ _ fun f _ => ?_
      exact isUnitBichar_phase.isQuadraticMark.comp (AddMonoidHom.mk'
        (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) => (h.2.1 (row f), h.2.2 (col f)))
        fun _ _ => rfl)
    · refine isQuadraticMark_prod Finset.univ _ fun v _ => ?_
      by_cases hv : v ∈ Set.range port
      · obtain ⟨j, rfl⟩ := hv
        have e : (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) =>
            pinWeight (m (port j)) (pin h.1 (port j)) (h.2.1 (port j))) =
            fun h => (if h.2.1 (port j) = h.1 j then 1 else 0) * m (port j) (h.2.1 (port j)) := by
          funext h
          rw [pin_port, pinWeight_some]
        rw [e]
        exact (isQuadraticMark_eqIndicator
          (AddMonoidHom.mk' (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) =>
            h.2.1 (port j)) fun _ _ => rfl)
          (AddMonoidHom.mk' (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) =>
            h.1 j) fun _ _ => rfl)).mul
          ((hm (port j)).comp (AddMonoidHom.mk'
            (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) => h.2.1 (port j))
            fun _ _ => rfl))
      · have e : (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) =>
            pinWeight (m v) (pin h.1 v) (h.2.1 v)) = fun h => m v (h.2.1 v) := by
          funext h
          rw [pin_off _ _ hv]
          unfold pinWeight
          rw [ite_eq_left (by intro b hb; cases hb)]
        rw [e]
        exact (hm v).comp (AddMonoidHom.mk'
          (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) => h.2.1 v) fun _ _ => rfl)
    · refine isQuadraticMark_prod Finset.univ _ fun c _ => ?_
      exact (hw c).comp (AddMonoidHom.mk'
        (fun h : (Fin k → ZMod 4) × ((L → ZMod 4) × (R → ZMod 4)) => h.2.2 c) fun _ _ => rfl)
  have hs := hM.sum_snd
  convert hs using 2 with a
  unfold gadgetSum
  rw [Fintype.sum_prod_type]

end Core

variable {P : Presentation 4 4} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

theorem isQuadraticMark_markWeight {n : ℕ} (read : Fin n → Fin 4 → P.field.K)
    (hread : ∀ i, IsQuadraticMark (fun x : ZMod 4 => embed (read i x))) (marks : List (Fin n)) :
    IsQuadraticMark (markWeight embed read marks) := by
  induction marks with
  | nil =>
    have e : markWeight embed read [] = fun _ => 1 := by
      funext x; simp [markWeight]
    rw [e]; exact isQuadraticMark_one
  | cons a t ih =>
    have e : markWeight embed read (a :: t) = fun x => embed (read a x) * markWeight embed read t x := by
      funext x; simp [markWeight]
    rw [e]; exact (hread a).mul ih

/-- The functions of the port colours of one shore, extended by zero to the other colours. -/
def extendShore (side : Bool) {n : ℕ} : ((Fin n → ZMod 4) → ℂ) →ₗ[ℂ] ((Fin n → Fin 4 ⊕ Fin 4) → ℂ) where
  toFun T c := if ∀ i, shoreSide (c i) = side then T (fun i => Sum.elim id id (c i)) else 0
  map_add' T T' := by funext c; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a T := by funext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem extendShore_injective (side : Bool) {n : ℕ} : Function.Injective (extendShore side (n := n)) := by
  intro T T' h
  funext a
  cases side
  · have := congrFun h (fun i => .inl (a i))
    simp only [extendShore, LinearMap.coe_mk, AddHom.coe_mk] at this
    split_ifs at this with ht
    · exact this
    · exact absurd (fun i => rfl) ht
  · have := congrFun h (fun i => .inr (a i))
    simp only [extendShore, LinearMap.coe_mk, AddHom.coe_mk] at this
    split_ifs at this with ht
    · exact this
    · exact absurd (fun i => rfl) ht

/-- The embedded tensor of a native gadget with all ports on one shore is the extension by zero of
its value at the colours of that shore. -/
theorem embed_tensor_eq_extendShore {n : ℕ} {side : Bool} {word : Fin n → Bool}
    (hword : ∀ i, word i = side) (G : ResidueBoundaryGadget R word) :
    embed ∘ G.tensor = extendShore side (fun a : Fin n → ZMod 4 =>
      embed (G.tensor fun j => if side then .inr (a j) else .inl (a j))) := by
  funext c
  simp only [Function.comp_apply, extendShore, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ht : ∀ i, shoreSide (c i) = side
  · rw [ite_eq_left ht]
    congr 2
    funext j
    have t := ht j
    revert t
    generalize c j = x
    cases side <;> rcases x with x | x <;> simp [shoreSide] <;> rfl
  · rw [ite_eq_right ht]
    unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_right (fun h => ht fun i => (h i).trans (hword i)), map_zero]

/-- **Finite type at the neutral contour from quadratic weights** (Lemma 11.3(ii)): if
the block is `i^{xy}` and every field is a quadratic mark under the embedding, the plane gadgets at
the four-leg neutral contour of either shore have finitely many rays. -/
theorem finite_rays_of_isQuadraticMark (hblock : ∀ x y, embed (P.block x y) = phase x y)
    (hl : ∀ i, IsQuadraticMark (fun x : ZMod 4 => embed (P.leftFields.get i x)))
    (hr : ∀ i, IsQuadraticMark (fun x : ZMod 4 => embed (P.rightFields.get i x))) (side : Bool) :
    (ResidueBoundaryGadget.rays R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side))).Finite := by
  have hword : ∀ i, operatorContour (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side) i = side := by
    intro i; fin_cases i <;> rfl
  -- the values at the colours of the shore are quadratic marks
  have marks : ∀ G : ResidueBoundaryGadget R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side)),
      IsQuadraticMark (fun a : Fin (2 + 2) → ZMod 4 =>
        embed (G.tensor fun j => if side then .inr (a j) else .inl (a j))) := by
    intro G
    cases side
    · have hl' : ∀ j, ∃ v, G.ports j = .inl v := by
        intro j
        have t := G.typed j
        rw [hword] at t
        generalize G.ports j = x at t
        rcases x with v | v
        · exact ⟨v, rfl⟩
        · exact absurd t (by simp [shoreSide])
      choose lp hlp using hl'
      have e : (fun a : Fin (2 + 2) → ZMod 4 =>
          embed (G.tensor fun j => if false = true then .inr (a j) else .inl (a j))) =
          fun a => gadgetSum (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
            (colOf G.input.graph.val (Classical.choose G.input.graph.property))
            (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v))
            (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c)) (leftPinOf G a) := by
        funext a
        exact embed_tensor_left G hword hblock a
      rw [e]
      exact isQuadraticMark_gadgetSum _ _ lp (leftPinOf G) (fun a j => leftPinOf_port G hlp a j)
        (fun a v hv => leftPinOf_off G hlp a v hv) (fun v => isQuadraticMark_markWeight _ hl _)
        (fun c => isQuadraticMark_markWeight _ hr _)
    · have hr' : ∀ j, ∃ v, G.ports j = .inr v := by
        intro j
        have t := G.typed j
        rw [hword] at t
        generalize G.ports j = x at t
        rcases x with v | v
        · exact absurd t (by simp [shoreSide])
        · exact ⟨v, rfl⟩
      choose rp hrp using hr'
      have e : (fun a : Fin (2 + 2) → ZMod 4 =>
          embed (G.tensor fun j => if true = true then .inr (a j) else .inl (a j))) =
          fun a => gadgetSum (colOf G.input.graph.val (Classical.choose G.input.graph.property))
            (rowOf G.input.graph.val (Classical.choose G.input.graph.property))
            (fun c => markWeight embed P.rightFields.get (G.input.rightMarks c))
            (fun v => markWeight embed P.leftFields.get (G.input.leftMarks v)) (rightPinOf G a) := by
        funext a
        exact embed_tensor_right G hword hblock a
      rw [e]
      exact isQuadraticMark_gadgetSum _ _ rp (rightPinOf G) (fun a j => rightPinOf_port G hrp a j)
        (fun a v hv => rightPinOf_off G hrp a v hv) (fun v => isQuadraticMark_markWeight _ hr _)
        (fun c => isQuadraticMark_markWeight _ hl _)
  have kill : ∀ h : Fin (2 + 2) → ZMod 4, 4 • h = 0 := by
    intro h
    funext i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    rw [show ((4 : ℕ) : ZMod 4) = 0 from rfl, zero_mul]
  have lines := (finite_lines_of_marks {T : (Fin (2 + 2) → ZMod 4) → ℂ | IsQuadraticMark T}
    (fun _ h => h) 4 (by norm_num) kill).image (fun ray => ray.map (extendShore side))
  refine (finite_projectiveRays_of_coefficientMap embed
    {f | ∃ G : ResidueBoundaryGadget R (operatorContour
      (MarkedRectangularOperator.neutralChannelWord side)
      (MarkedRectangularOperator.neutralChannelWord side)), f = G.tensor}
    (lines.subset ?_)).subset ?_
  · rintro _ ⟨_, ⟨_, ⟨G, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, marks G, rfl⟩, ?_⟩
    change Submodule.map _ (Submodule.span ℂ _) = Submodule.span ℂ _
    rw [Submodule.map_span, Set.image_singleton]
    exact congrArg (fun f => Submodule.span ℂ {f}) (embed_tensor_eq_extendShore hword G).symm
  · rintro _ ⟨G, -, rfl⟩
    exact ⟨G.tensor, ⟨G, rfl⟩, rfl⟩

end SymPlGH.Paper.EvenWeights
