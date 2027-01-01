module

public import SymPlGH.Paper.RealHadamard.PrefixSumsStages
public import SymPlGH.Paper.RealHadamard.PrefixSumsSplit

/-!
# The zero sheet with pins as a pinned input

For Lemma 49.4: the label stage. On a plane two-sorted input `g`, the zero sheet `D` over the
colourings pinned at some vertices is the pinned physical value of the pinned input with those
pins (`pinnedPhysicalValue_pinInput`). With the classes read at some vertices, the sheet is the
product of the class ratios times the pinned value with every read vertex pinned to the
representative of its class (`sheetSum_classPins_pinInput`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Witnesses
open scoped BigOperators

variable {F : ExactFieldPresentation} {l' r' q : ℕ} (D : TwinPhaseCompletionData F l' r' q q)
  (g : PlaneInput)

/-- The pinned input of `D` on `g` with the pins `pL`, `pR`. -/
def pinInput (pL : Fin g.val.leftVertices → Option (Fin l')) (pR : Fin g.val.rightVertices → Option (Fin r')) :
    PinnedInput D :=
  ⟨{ graph := g
     leftMarks := fun v => (pL v).toList.map (Fin.cast (pointedPin_leftFields_length D).symm)
     rightMarks := fun v => (pR v).toList.map (Fin.cast (pointedPin_rightFields_length D).symm) },
    ⟨fun v => by cases pL v <;> simp, fun v => by cases pR v <;> simp⟩⟩

theorem leftPin_pinInput (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) (v : Fin g.val.leftVertices) :
    leftPin D (pinInput D g pL pR).val v = pL v := by
  unfold leftPin pinInput
  cases h : pL v <;> simp [h]

theorem rightPin_pinInput (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) (v : Fin g.val.rightVertices) :
    rightPin D (pinInput D g pL pR).val v = pR v := by
  unfold rightPin pinInput
  cases h : pR v <;> simp [h]

theorem prod_ite_one_zero {ι K : Type} [Fintype ι] [CommRing K] (P : ι → Prop) [DecidablePred P] :
    (∏ i, (if P i then (1 : K) else 0)) = if ∀ i, P i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

open Classical in
/-- **The pinned value of a pinned input is the zero sheet with pins.** -/
theorem pinnedPhysicalValue_pinInput (pL : Fin g.val.leftVertices → Option (Fin l'))
    (pR : Fin g.val.rightVertices → Option (Fin r')) :
    pinnedPhysicalValue D (pinInput D g pL pR) =
      sheetPhys D (edgeLeft g) (edgeRight g) (fun a y => ∀ y₀, pL a = some y₀ → y = y₀)
        (fun b y => ∀ y₀, pR b = some y₀ → y = y₀) := by
  unfold pinnedPhysicalValue fieldedValue sheetPhys
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  have hL : ∀ v, (((pinInput D g pL pR).val.leftMarks v).map
      (fun label => (pointedPinPresentation D).leftFields.get label (σL v))).prod =
        if ∀ y₀, pL v = some y₀ → σL v = y₀ then 1 else 0 := by
    intro v
    simp only [pinInput]
    cases h : pL v with
    | none => simp
    | some y₀ =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, pointedPin_leftFields_get,
        colourIndicator, Option.some.injEq]
      simp
      erw [List.map_singleton, List.prod_singleton]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact ite_of_iff Iff.rfl _ _
  have hR : ∀ v, (((pinInput D g pL pR).val.rightMarks v).map
      (fun label => (pointedPinPresentation D).rightFields.get label (σR v))).prod =
        if ∀ y₀, pR v = some y₀ → σR v = y₀ then 1 else 0 := by
    intro v
    simp only [pinInput]
    cases h : pR v with
    | none => simp
    | some y₀ =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, pointedPin_rightFields_get,
        colourIndicator, Option.some.injEq]
      simp
      erw [List.map_singleton, List.prod_singleton]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      exact ite_of_iff Iff.rfl _ _
  simp only [hL, hR, prod_ite_one_zero]
  by_cases h1 : ∀ v : Fin (pinInput D g pL pR).val.graph.val.leftVertices, ∀ y₀, pL v = some y₀ → σL v = y₀
  · by_cases h2 : ∀ v : Fin (pinInput D g pL pR).val.graph.val.rightVertices, ∀ y₀,
        pR v = some y₀ → σR v = y₀
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, mul_one, mul_one]
      rfl
    · rw [ite_eq_right h2, mul_zero]
      exact (ite_eq_right fun h : _ ∧ _ => h2 h.2).symm
  · rw [ite_eq_right h1, mul_zero, zero_mul]
    exact (ite_eq_right fun h : _ ∧ _ => h1 h.1).symm

/-- The pins at the representatives of read classes. -/
def repPins {V : Type} {n : ℕ} (cls : Fin n → Fin q) (c : V → Option (Fin q)) (v : V) : Option (Fin n) :=
  (c v).bind (classRep cls)

theorem sheetPhys_congr {Vl Vr E : Type} [Fintype Vl] [Fintype Vr] [Fintype E] [DecidableEq Vl]
    [DecidableEq Vr] [DecidableEq E]
    (srcL : E → Vl) (dstR : E → Vr) {PL PL' : Vl → Fin l' → Prop} {PR PR' : Vr → Fin r' → Prop}
    (hL : ∀ a y, PL a y ↔ PL' a y) (hR : ∀ b y, PR b y ↔ PR' b y) :
    sheetPhys D srcL dstR PL PR = sheetPhys D srcL dstR PL' PR' := by
  unfold sheetPhys
  refine Finset.sum_congr rfl fun τL _ => Finset.sum_congr rfl fun τR _ => ite_of_iff ?_ _ _
  exact and_congr (forall_congr' fun a => hL a _) (forall_congr' fun b => hR b _)

theorem repRestrict_iff {n : ℕ} (cls : Fin n → Fin q) (o : Option (Fin q))
    (ho : ∀ c₀, o = some c₀ → (classRep cls c₀).isSome) (y : Fin n) :
    RepRestrict cls o y ↔ ∀ y₀, o.bind (classRep cls) = some y₀ → y = y₀ := by
  unfold RepRestrict
  cases o with
  | none => simp
  | some c₀ =>
    obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp (ho c₀ rfl)
    simp only [Option.some.injEq, forall_eq', Option.bind_some, hy₁]
    exact eq_comm

/-- **Reading classes, as a pinned input**: the class ratios times the sheet with the read
vertices pinned to representatives equal the class ratios times the pinned physical value of
the pinned input with those pins. -/
theorem ratio_sheetPhys_eq_pinned (cL : Fin g.val.leftVertices → Option (Fin q))
    (cR : Fin g.val.rightVertices → Option (Fin q)) (ρ : F.K)
    (hρ : (∃ a c₀, cL a = some c₀ ∧ classRep D.leftClass c₀ = none) ∨
        (∃ b c₀, cR b = some c₀ ∧ classRep D.rightClass c₀ = none) → ρ = 0) :
    ρ * sheetPhys D (edgeLeft g) (edgeRight g) (fun a => RepRestrict D.leftClass (cL a))
        (fun b => RepRestrict D.rightClass (cR b)) =
      ρ * pinnedPhysicalValue D (pinInput D g (repPins D.leftClass cL) (repPins D.rightClass cR)) := by
  by_cases hall : (∀ a c₀, cL a = some c₀ → (classRep D.leftClass c₀).isSome) ∧
      (∀ b c₀, cR b = some c₀ → (classRep D.rightClass c₀).isSome)
  · rw [pinnedPhysicalValue_pinInput]
    congr 1
    exact sheetPhys_congr D _ _ (fun a y => repRestrict_iff D.leftClass (cL a) (hall.1 a) y)
      (fun b y => repRestrict_iff D.rightClass (cR b) (hall.2 b) y)
  · rw [hρ ?_, zero_mul, zero_mul]
    by_contra hc
    push Not at hc
    apply hall
    refine ⟨fun a c₀ h => ?_, fun b c₀ h => ?_⟩
    · cases hr : classRep D.leftClass c₀ with
      | none => exact absurd hr (hc.1 a c₀ h)
      | some _ => rfl
    · cases hr : classRep D.rightClass c₀ with
      | none => exact absurd hr (hc.2 b c₀ h)
      | some _ => rfl

end SymPlGH.Paper.RealHadamard
