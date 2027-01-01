module

public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv

/-!
# The configuration of the shaded bigon on the state (Lemma 14.9(a), proof of Lemma 14.23)

The configuration of the shaded bigon on the dart code of a record is a black bigon of the state the record describes,
at the dart `sbE₁ d` of the shore `L` (`bbAt_of_applies`). A dart lies in the outer face of the state exactly when its
number lies in the outer face of the record (`outerP_iff`), and the first face holding a dart is the outer face exactly
then (`faceOf_eq_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Translate

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

theorem sb_mem_dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (x : Dt) :
    x ∈ dartsOf e l ↔ (e x).val ∈ l := by
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
    · simp at h
  · intro h
    exact ⟨(e x).val, h, by simp⟩

/-- The enumeration carries the face walk to `F`. -/
theorem sb_enum_face {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) (z : Dt) :
    (e (facePerm st.S z)).val = r.graph.F (e z) := by
  show (e (st.S.left (st.S.right z))).val = r.graph.L (r.graph.R (e z))
  rw [hL, hR]
  rfl

/-- The face walk on the darts is the walk `F` of the code, at every power. -/
theorem sb_enum_face_pow {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) (k : ℕ) (z : Dt) :
    (e ((facePerm st.S ^ k) z)).val = r.graph.F^[k] (e z) :=
  enum_pow e (facePerm st.S) r.graph.F (sb_enum_face hL hR) k z

/-- Two darts on one face are on one cycle of `F`. -/
theorem sb_sameCycle_code {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) {a b : Dt}
    (h : (facePerm st.S).SameCycle a b) : r.graph.SameCycle r.graph.F (e a) (e b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hcard : Fintype.card Dt = r.graph.count := by simpa using Fintype.card_congr e
  set p := Function.minimalPeriod (facePerm st.S) a
  have hp : p ≤ r.graph.count := hcard ▸ Function.minimalPeriod_le_card
  have hper : Function.IsPeriodicPt (facePerm st.S) (orderOf (facePerm st.S)) a := by
    show (⇑(facePerm st.S))^[orderOf (facePerm st.S)] a = a
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hp0 : 0 < p := hper.minimalPeriod_pos (orderOf_pos _)
  have hkm : ((facePerm st.S) ^ (k % p)) a = b := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hk]
  unfold DartCode.SameCycle
  rw [List.any_eq_true]
  refine ⟨k % p, List.mem_range.mpr (by have := Nat.mod_lt k hp0; omega), ?_⟩
  rw [← sb_enum_face_pow hL hR, hkm]
  simp

/-- **A dart lies in the outer face of the state exactly when its number lies in the outer face of the record.** -/
theorem outerP_iff {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st) (z : Dt) :
    st.OuterP z ↔ (e z).val ∈ r.outerDarts := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, -⟩, -⟩ := hd
  obtain ⟨-, j, t, hds, -⟩ := hom
  have ho : r.outerDarts = outer.1 := by simp [Record.outerDarts, hfaces]
  rw [ho]
  constructor
  · rintro ⟨L, hL', hzL⟩
    rw [hp] at hL'
    simp only [facePieces, List.mem_singleton] at hL'
    subst hL'
    rw [hds, List.mem_rotate, sb_mem_dartsOf] at hzL
    exact hzL
  · intro h
    refine ⟨ds₀, by rw [hp]; exact List.mem_singleton_self _, ?_⟩
    rw [hds, List.mem_rotate, sb_mem_dartsOf]
    exact h

/-- **The first face holding a dart is the outer face** exactly when the dart lies in the outer face. -/
theorem faceOf_eq_zero_iff {r : Record} {outer : List ℕ × List (List RItem) × ℕ}
    {inner : List (List ℕ × List (List RItem) × ℕ)} (hfaces : r.faces = outer :: inner) (i : ℕ) :
    faceOf r i = 0 ↔ i ∈ r.outerDarts := by
  have ho : r.outerDarts = outer.1 := by simp [Record.outerDarts, hfaces]
  rw [ho]
  unfold faceOf
  rw [hfaces, List.findIdx_cons]
  by_cases h : i ∈ outer.1
  · simp [h]
  · simp [h]

/-- **The configuration of the shaded bigon on the record is a black bigon of the state** it describes, at the dart
`sbE₁ d` of the shore `L`. -/
theorem bbAt_of_applies {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .shadedBigon d) :
    ∃ x, BigonAt st.S st.OuterP x ∧ st.C.faceColour x = true ∧ st.C.shore x = false ∧
      (e x).val = r.graph.sbE₁ d := by
  have hout' := outerP_iff hd
  obtain ⟨hlt, hFF, hFne, hout, hsh, hsc⟩ := ha
  obtain ⟨-, ⟨hL, hR, hS, hC, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, -⟩, -⟩, -⟩ := hd
  have hF := sb_enum_face hL hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  let y := e.symm ⟨d, hlt⟩
  have hy : (e y).val = d := by simp [y]
  have hcyc := uinv_outer_cycle hu hp
  have hy₁ : facePerm st.S y ≠ y := fun h => hFne (by rw [← hy, ← hF, h])
  have hy₂ : facePerm st.S (facePerm st.S y) = y := hinj _ _ (by rw [hF, hF, hy, hFF])
  have two : TwoDartCycle (facePerm st.S) y := ⟨hy₁.symm, rfl, hy₂⟩
  have hnoty : ¬ st.OuterP y := fun h => hout (by rw [← hy]; exact (hout' y).1 h)
  have hfaces_ne : ¬ (facePerm st.S).SameCycle (st.S.right y) (st.S.right (facePerm st.S y)) := by
    intro h
    apply hsc
    have := sb_sameCycle_code hL hR h
    rwa [hR, hR, hF, hy] at this
  have hblack : st.C.faceColour y = true := by
    rw [hC, hy]
    exact hsh
  by_cases hshore : r.graph.shore.getD d false = false
  · refine ⟨y, ⟨two, hnoty, hfaces_ne⟩, hblack, by rw [hS, hy, hshore], ?_⟩
    rw [hy, DartCode.sbE₁, if_neg (by rw [hshore]; decide)]
  · have hshy : st.C.shore y = true := by rw [hS, hy]; simpa using hshore
    refine ⟨facePerm st.S y, ⟨two.next, fun ho => ?_, ?_⟩, by rw [st.C.colourAtFace, hblack], ?_, ?_⟩
    · obtain ⟨L, hL', hzL⟩ := ho
      apply hnoty
      refine ⟨L, hL', ?_⟩
      rw [hp] at hL'
      simp only [facePieces, List.mem_singleton] at hL'
      subst hL'
      rw [← hy₂]
      exact hcyc.apply_mem hzL
    · rw [hy₂]
      exact fun h => hfaces_ne h.symm
    · rw [st.C.shore_at_next_face, hshy]
      rfl
    · rw [hF, hy, DartCode.sbE₁, if_pos (by simpa using hshore)]

end Translate

end SymPlGH.Paper.Section14Record
