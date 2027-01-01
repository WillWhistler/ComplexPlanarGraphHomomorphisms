module

public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq

/-!
# The steps of the ledger evaluator

Lemma 14.37. A full row is kept as an entry: `none` (undefined),
`some none` (zero) or `some (some (g, r))` (the ledger `g` times the representative `r`). The composite step
(`compE`) reads the second child at the output column of the first child's representative. The tensor step
(`tensE`) reads the first child at the input block of the second child's representative. The root step
(`rootE`) reads the root table. Each step represents the corresponding map of full rows when its inputs
do and its result lies in the lines (`compE_spec`, `tensE_spec`, `rootE_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

namespace MoritaLines

/-- The composite map is homogeneous in the first row. -/
theorem compMap_smul_left (x : M.FullRow) (Y : Fin M.blocks → M.FullRow) (s : L.K) :
    M.compMap hsize (s • x) Y = s • M.compMap hsize x Y := by
  funext q
  simp only [compMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The composite map with a zero first row is zero. -/
theorem compMap_zero_left (Y : Fin M.blocks → M.FullRow) : M.compMap hsize 0 Y = 0 := by
  funext q; simp [compMap]

/-- The composite map with a constant column `t y` is `t` times the composite map with the constant
    column `y`. -/
theorem compMap_const_smul (x y : M.FullRow) (t : L.K) :
    M.compMap hsize x (fun _ => t • y) = t • M.compMap hsize x (fun _ => y) := by
  funext q
  simp only [compMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The composite map reads the second family only at the output columns of the first row. -/
theorem compMap_of_support (x : M.FullRow) (Y : Fin M.blocks → M.FullRow) (c₀ : Fin M.blocks)
    (hx : ∀ q, x q ≠ 0 → q.2.2.1 = c₀) : M.compMap hsize x Y = M.compMap hsize x (fun _ => Y c₀) := by
  funext q
  obtain ⟨q₁,q₂,⟨c,k⟩⟩ := q
  unfold compMap
  by_cases hq : c = c₀
  · subst hq; rfl
  · refine Finset.sum_congr rfl fun p _ => ?_
    have : x (q₁,(p,⟨c,k⟩)) = 0 := by
      by_contra hne
      exact hq (hx (q₁,(p,⟨c,k⟩)) hne)
    rw [this, mul_zero, mul_zero]

/-- The tensor map is homogeneous in both rows. -/
theorem tensMap_smul (c₁ : Fin M.blocks) (x y : M.FullRow) (s t : L.K) :
    M.tensMap hsize c₁ (s • x) (t • y) = (s * t) • M.tensMap hsize c₁ x y := by
  funext q
  simp only [tensMap, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The tensor map with a zero second row is zero. -/
theorem tensMap_zero_right (c₁ : Fin M.blocks) (x : M.FullRow) : M.tensMap hsize c₁ x 0 = 0 := by
  funext q; simp [tensMap]

/-- Only the middle block of the second row's input contributes. -/
theorem sum_tensMap_of_support (X : Fin M.blocks → M.FullRow) (y : M.FullRow) (c₀ : Fin M.blocks)
    (hy : ∀ q, y q ≠ 0 → q.1.1 = c₀) :
    ∑ c₁, M.tensMap hsize c₁ (X c₁) y = M.tensMap hsize c₀ (X c₀) y := by
  rw [Finset.sum_eq_single c₀]
  · intro c₁ _ hc
    funext q
    simp only [tensMap, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => ?_
    have : y (⟨c₁,⟨0,hsize c₁⟩⟩,(p,q.2.2)) = 0 := by
      by_contra hne
      exact hc (hy _ hne)
    rw [this, mul_zero]
  · simp

/-- The root reading is homogeneous. -/
theorem rootRead_smul (c : Fin M.blocks) (x : M.FullRow) (s : L.K) :
    M.rootRead hsize c (s • x) = s * M.rootRead hsize c x := by
  simp only [rootRead, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The root reading of zero is zero. -/
theorem rootRead_zero (c : Fin M.blocks) : M.rootRead hsize c 0 = 0 := by
  simp [rootRead]

end MoritaLines

/-- If a nonzero multiple of a row lies in the lines, so does the row. -/
theorem inLines_smul {n : ℕ} {rep : Fin n → M.FullRow} {x : M.FullRow} {s : L.K} (hs : s ≠ 0)
    (h : InLines rep (s • x)) : InLines rep x := by
  rcases h with h0 | ⟨t,r,ht,e⟩
  · left
    funext q
    have := congrFun h0 q
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 hs
    · exact h1
  · right
    refine ⟨s⁻¹ * t, r, mul_ne_zero (inv_ne_zero hs) ht, ?_⟩
    funext q
    have := congrFun e q
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    field_simp
    rw [mul_comm, this]

namespace EvenTables

variable (T : EvenTables M hsize Λ val)

/-- An entry of the evaluator. -/
abbrev Entry := Option (Option (Λ × Fin T.n))

/-- The full row of an entry. -/
def entryVal : T.Entry → M.FullRow
  | some (some (g,r)) => ((val g : L.Kˣ) : L.K) • T.rep r
  | _ => 0

/-- An entry represents a full row: it is defined and has that value. -/
def Represents (x : T.Entry) (v : M.FullRow) : Prop := x ≠ none ∧ T.entryVal x = v

/-- **The composite step.** -/
def compE (x : T.Entry) (y : Fin M.blocks → T.Entry) : T.Entry :=
  match x with
  | none => none
  | some none => some none
  | some (some (g₁,r)) =>
      match y (T.outCol r) with
      | none => none
      | some none => some none
      | some (some (g₂,r')) =>
          match T.comp r r' with
          | none => none
          | some none => some none
          | some (some (g₃,r'')) => some (some (g₁ * g₂ * g₃,r''))

/-- **The tensor step**, the second child given. -/
def tensE (x : Fin M.blocks → T.Entry) (y : T.Entry) : T.Entry :=
  match y with
  | none => none
  | some none => some none
  | some (some (g₂,r')) =>
      match x (T.inBlock r') with
      | none => none
      | some none => some none
      | some (some (g₁,r)) =>
          match T.tens (T.inBlock r') r r' with
          | none => none
          | some none => some none
          | some (some (g₃,r'')) => some (some (g₁ * g₂ * g₃,r''))

/-- **The root step.** -/
def rootE (c : Fin M.blocks) (x : T.Entry) : Option (Option Λ) :=
  match x with
  | none => none
  | some none => some none
  | some (some (g,r)) =>
      match T.root c r with
      | none => none
      | some none => some none
      | some (some g') => some (some (g * g'))

/-- The value of a triple product is the product of the values. -/
theorem val_mul3 (g₁ g₂ g₃ : Λ) :
    ((val (g₁ * g₂ * g₃) : L.Kˣ) : L.K) = ((val g₁ : L.Kˣ) : L.K) * ((val g₂ : L.Kˣ) : L.K) * ((val g₃ : L.Kˣ) : L.K) := by
  simp [map_mul]

/-- Values of group elements are nonzero. -/
theorem val_ne (g : Λ) : ((val g : L.Kˣ) : L.K) ≠ 0 := (val g).ne_zero

/-- A scaled representative row is supported on its output column. -/
theorem support_outCol (r : Fin T.n) (s : L.K) : ∀ q, (s • T.rep r) q ≠ 0 → q.2.2.1 = T.outCol r := by
  intro q hq
  refine T.rep_outCol r q fun h => hq ?_
  simp [h]

/-- A scaled representative row is supported on its input block. -/
theorem support_inBlock (r : Fin T.n) (s : L.K) : ∀ q, (s • T.rep r) q ≠ 0 → q.1.1 = T.inBlock r := by
  intro q hq
  refine T.rep_inBlock r q fun h => hq ?_
  simp [h]

/-- **The composite step represents the composite map.** -/
theorem compE_spec {x : T.Entry} {vx : M.FullRow} {y : Fin M.blocks → T.Entry} {vy : Fin M.blocks → M.FullRow}
    (hx : T.Represents x vx) (hy : ∀ c, T.Represents (y c) (vy c)) (hin : InLines T.rep (M.compMap hsize vx vy)) :
    T.Represents (T.compE x y) (M.compMap hsize vx vy) := by
  obtain ⟨hxn,hxv⟩ := hx
  rcases x with _ | _ | ⟨g₁,r⟩
  · exact absurd rfl hxn
  · subst hxv
    exact ⟨by simp [compE], by simp [compE, entryVal, MoritaLines.compMap_zero_left]⟩
  · subst hxv
    simp only [entryVal] at hin ⊢
    rw [MoritaLines.compMap_of_support _ _ (T.outCol r) (T.support_outCol r _)] at hin ⊢
    obtain ⟨hyn,hyv⟩ := hy (T.outCol r)
    generalize hyc : y (T.outCol r) = yc at hyn hyv
    rcases yc with _ | _ | ⟨g₂,r'⟩
    · exact absurd rfl hyn
    · rw [← hyv]
      refine ⟨by simp [compE, hyc], ?_⟩
      simp only [compE, hyc, entryVal]
      funext q
      simp [MoritaLines.compMap]
    · rw [← hyv] at hin ⊢
      simp only [entryVal] at hin ⊢
      rw [MoritaLines.compMap_const_smul, MoritaLines.compMap_smul_left, smul_smul] at hin ⊢
      have hin' := inLines_smul (mul_ne_zero (val_ne _) (val_ne _)) hin
      generalize hT : T.comp r r' = t
      rcases t with _ | _ | ⟨g₃,r''⟩
      · exact absurd hT (T.comp_defined r r' hin')
      · refine ⟨by simp [compE, hyc, hT], ?_⟩
        simp only [compE, hyc, hT, entryVal]
        rw [T.comp_zero r r' hT, smul_zero]
      · refine ⟨by simp [compE, hyc, hT], ?_⟩
        simp only [compE, hyc, hT, entryVal]
        rw [T.comp_line r r' g₃ r'' hT, smul_smul, val_mul3]
        congr 1
        ring

/-- **The tensor step represents the sum of the tensor maps.** -/
theorem tensE_spec {x : Fin M.blocks → T.Entry} {vx : Fin M.blocks → M.FullRow} {y : T.Entry} {vy : M.FullRow}
    (hx : ∀ c, T.Represents (x c) (vx c)) (hy : T.Represents y vy)
    (hin : InLines T.rep (∑ c₁, M.tensMap hsize c₁ (vx c₁) vy)) :
    T.Represents (T.tensE x y) (∑ c₁, M.tensMap hsize c₁ (vx c₁) vy) := by
  obtain ⟨hyn,hyv⟩ := hy
  rcases y with _ | _ | ⟨g₂,r'⟩
  · exact absurd rfl hyn
  · subst hyv
    refine ⟨by simp [tensE], ?_⟩
    simp [tensE, entryVal, MoritaLines.tensMap_zero_right]
  · subst hyv
    simp only [entryVal] at hin ⊢
    rw [MoritaLines.sum_tensMap_of_support _ _ (T.inBlock r') (T.support_inBlock r' _)] at hin ⊢
    obtain ⟨hxn,hxv⟩ := hx (T.inBlock r')
    generalize hxc : x (T.inBlock r') = xc at hxn hxv
    rcases xc with _ | _ | ⟨g₁,r⟩
    · exact absurd rfl hxn
    · rw [← hxv]
      refine ⟨by simp [tensE, hxc], ?_⟩
      simp only [tensE, hxc, entryVal]
      funext q
      simp [MoritaLines.tensMap]
    · rw [← hxv] at hin ⊢
      simp only [entryVal] at hin ⊢
      rw [MoritaLines.tensMap_smul] at hin ⊢
      have hin' := inLines_smul (mul_ne_zero (val_ne _) (val_ne _)) hin
      generalize hT : T.tens (T.inBlock r') r r' = t
      rcases t with _ | _ | ⟨g₃,r''⟩
      · exact absurd hT (T.tens_defined _ r r' hin')
      · refine ⟨by simp [tensE, hxc, hT], ?_⟩
        simp only [tensE, hxc, hT, entryVal]
        rw [T.tens_zero _ r r' hT, smul_zero]
      · refine ⟨by simp [tensE, hxc, hT], ?_⟩
        simp only [tensE, hxc, hT, entryVal]
        rw [T.tens_line _ r r' g₃ r'' hT, smul_smul, val_mul3]

/-- The value of a root entry. -/
def rootVal (val : Λ →* L.Kˣ) : Option (Option Λ) → L.K
  | some (some g) => ((val g : L.Kˣ) : L.K)
  | _ => 0

/-- **The root step reads the root.** -/
theorem rootE_spec (c : Fin M.blocks) {x : T.Entry} {v : M.FullRow} (hx : T.Represents x v) :
    T.rootE c x ≠ none ∧ rootVal val (T.rootE c x) = M.rootRead hsize c v := by
  obtain ⟨hxn,hxv⟩ := hx
  rcases x with _ | _ | ⟨g,r⟩
  · exact absurd rfl hxn
  · subst hxv
    exact ⟨by simp [rootE], by simp [rootE, rootVal, entryVal, MoritaLines.rootRead_zero]⟩
  · subst hxv
    simp only [entryVal]
    rw [MoritaLines.rootRead_smul]
    generalize hT : T.root c r = t
    rcases t with _ | _ | g'
    · exact absurd hT (T.root_total c r)
    · refine ⟨by simp [rootE, hT], ?_⟩
      simp only [rootE, hT, rootVal]
      rw [T.root_zero c r hT, mul_zero]
    · refine ⟨by simp [rootE, hT], ?_⟩
      simp only [rootE, hT, rootVal]
      rw [T.root_unit c r g' hT]
      simp [map_mul]

end EvenTables

end SymPlGH.Evaluation.Odd.Record
