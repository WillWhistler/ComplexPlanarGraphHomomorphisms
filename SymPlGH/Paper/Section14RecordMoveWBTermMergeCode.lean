module

public import SymPlGH.Paper.Section14RecordMoveWBCode

/-!
# The dart code after the merge of the unshaded bigon, read on the state (Theorem 14.10)

The state after the merge of the unshaded bigon at `d` is enumerated by `wbCode` (the code of the surviving darts,
the two merged black corners named as the surviving `P` and `Q`).

* `wbName`, `wbCode_cornerNames_rank`: the names of `wbCode` at the ranks of the survivors.
* `DartCode.Linv_enum`, `DartCode.F_enum`, `wbName_enum`: the inverse rotation, the face walk and the names after the
  merge, read through an enumeration.
* `wbCode_cut`: the state after the merge is enumerated by `wbCode`, its corner names included.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Decision.Even.Open

/-! ## The names of `wbCode` -/

/-- The name of the corner at the dart `j` after the merge of the unshaded bigon at `i`. -/
def wbName (c : DartCode) (i j : ℕ) : ℕ :=
  if j = c.Linv (c.Linv i) then c.cornerNames.getD i 0
  else if j = c.Linv (c.R i) then c.cornerNames.getD (c.F i) 0
  else c.cornerNames.getD j 0

/-- **The names of `wbCode` at the rank of a survivor**, when the two merged corners survive. -/
theorem wbCode_cornerNames_rank (c : DartCode) (i : ℕ) {j : ℕ} (hj : j < c.count) (hk : ubKeep c i j = true)
    (hz : c.Linv (c.Linv i) < c.count ∧ ubKeep c i (c.Linv (c.Linv i)) = true)
    (hb : c.Linv (c.R i) < c.count ∧ ubKeep c i (c.Linv (c.R i)) = true) :
    (wbCode c i).cornerNames.getD (rankBelow (ubKeep c i) j) 0 = wbName c i j := by
  have hlen : rankBelow (ubKeep c i) j < (ubCode c i).cornerNames.length := by
    have := rankBelow_lt (ubKeep c i) hj hk
    simpa [ubCode, DartCode.restrict] using this
  have hold : (ubCode c i).cornerNames.getD (rankBelow (ubKeep c i) j) 0 = c.cornerNames.getD j 0 :=
    getD_restrict_map (ubKeep c i) c.count _ 0 hj hk
  have hinj : ∀ {a : ℕ}, ubKeep c i a = true →
      (rankBelow (ubKeep c i) a = rankBelow (ubKeep c i) j ↔ a = j) := fun ha =>
    ⟨fun h => rankBelow_injective _ ha hk h, fun h => by rw [h]⟩
  rw [wbCode_cornerNames]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set] at hold ⊢
  unfold wbName
  by_cases h₁ : j = c.Linv (c.Linv i)
  · subst h₁
    simp [hlen]
  · have e₁ : ¬ rankBelow (ubKeep c i) (c.Linv (c.Linv i)) = rankBelow (ubKeep c i) j := by
      rw [hinj hz.2]; exact fun h => h₁ h.symm
    rw [if_neg e₁, if_neg h₁]
    by_cases h₂ : j = c.Linv (c.R i)
    · subst h₂
      simp [hlen]
    · have e₂ : ¬ rankBelow (ubKeep c i) (c.Linv (c.R i)) = rankBelow (ubKeep c i) j := by
        rw [hinj hb.2]; exact fun h => h₂ h.symm
      rw [if_neg e₂, if_neg h₂]
      exact hold

/-! ## Reading through an enumeration -/

section Enum

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt} {c : DartCode}
  (e : Dt ≃ Fin c.count)

/-- **The inverse rotation of the code is read through an enumeration** that carries the rotation. -/
theorem DartCode.Linv_enum (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (x : Dt) :
    c.Linv (e x).val = (e (S.left⁻¹ x)).val := by
  have hj₀ : c.L (e (S.left⁻¹ x)).val = (e x).val := by
    show c.left.getD (e (S.left⁻¹ x)) 0 = _
    rw [← hL]
    simp
  have hmem : (e (S.left⁻¹ x)).val ∈ List.range c.count := List.mem_range.mpr (e _).isLt
  unfold DartCode.Linv
  cases hf : (List.range c.count).find? (fun j => decide (c.L j = (e x).val)) with
  | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simpa using hj₀) (hf _ hmem)
  | some j =>
      have hjL : c.L j = (e x).val := by simpa using List.find?_some hf
      have hjr : j < c.count := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      simp only [Option.getD_some]
      -- `j` is the number of a dart rotated onto `x`
      set z := e.symm ⟨j, hjr⟩ with hz
      have hez : (e z).val = j := by rw [hz]; simp
      have hlz : (e (S.left z)).val = (e x).val := by
        rw [hL, hez]
        exact hjL
      have hzx : S.left z = x := e.injective (Fin.ext hlz)
      rw [← hez, ← hzx]
      simp

/-- The rotation of the code at the pairing of a dart is the face walk. -/
theorem DartCode.F_enum (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0)
    (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0) (x : Dt) :
    c.F (e x).val = (e (facePerm S x)).val := by
  show c.L (c.R (e x)) = (e (S.left (S.right x))).val
  rw [hL, hR]
  rfl

/-- **The names after the merge, read through an enumeration**: at the deleted `P` the name of the corner at `d`, at
the deleted `Q` that of the corner at `φ d`, elsewhere the old name. -/
theorem wbName_enum (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0)
    (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0) (d x : Dt) :
    wbName c (e d).val (e x).val =
      if x = S.left⁻¹ (S.left⁻¹ d) then c.cornerNames.getD (e d).val 0
      else if x = S.left⁻¹ (S.right d) then c.cornerNames.getD (e (facePerm S d)).val 0
      else c.cornerNames.getD (e x).val 0 := by
  have hinj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
    ⟨fun h => e.injective (Fin.ext h), fun h => by rw [h]⟩
  have h₁ : c.Linv (c.Linv (e d).val) = (e (S.left⁻¹ (S.left⁻¹ d))).val := by
    rw [DartCode.Linv_enum e hL, DartCode.Linv_enum e hL]
  have h₂ : c.Linv (c.R (e d).val) = (e (S.left⁻¹ (S.right d))).val := by
    have : c.R (e d).val = (e (S.right d)).val := (hR d).symm
    rw [this, DartCode.Linv_enum e hL]
  unfold wbName
  rw [h₁, h₂, DartCode.F_enum e hL hR]
  simp only [hinj]

end Enum

/-! ## The state after the merge -/

/-- **The state after the merge is enumerated by `wbCode`**, at either dart of the bigon: by rank among the survivors,
with the rotation, pairing, shores and colours of the cut, and the names after the merge (`wbName`) at the ranks. -/
theorem wbCode_cut {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : PermutationSystem Dt}
    {C : S.CheckerboardColouring} {outer : Dt → Prop} {x₀ : Dt} (move : BigonAt S outer x₀) (c : DartCode)
    (e : Dt ≃ Fin c.count)
    (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)
    (hS : ∀ x, C.shore x = c.shore.getD (e x) false) (hC : ∀ x, C.faceColour x = c.shaded.getD (e x) false)
    {d : ℕ} (hd : (e x₀).val = d ∨ (e (facePerm S x₀)).val = d)
    (hz : c.Linv (c.Linv d) < c.count ∧ ubKeep c d (c.Linv (c.Linv d)) = true)
    (hb : c.Linv (c.R d) < c.count ∧ ubKeep c d (c.Linv (c.R d)) = true) :
    ∃ e' : (BigonAt.cut C move).Dart ≃ Fin (wbCode c d).count,
      (∀ y, (e' y).val = rankBelow (ubKeep c d) (e ((BigonAt.cut C move).flag y))) ∧
      (∀ y, (e' ((BigonAt.cut C move).map.left y)).val = (wbCode c d).left.getD (e' y) 0) ∧
      (∀ y, (e' ((BigonAt.cut C move).map.right y)).val = (wbCode c d).right.getD (e' y) 0) ∧
      (∀ y, (BigonAt.cut C move).colouring.shore y = (wbCode c d).shore.getD (e' y) false) ∧
      (∀ y, (BigonAt.cut C move).colouring.faceColour y = (wbCode c d).shaded.getD (e' y) false) ∧
      (∀ y, (wbCode c d).cornerNames.getD (e' y) 0 = wbName c d (e ((BigonAt.cut C move).flag y))) := by
  obtain ⟨e', h₁, h₂, h₃, h₄, h₅⟩ := ubCode_cut move c e hL hR hS hC hd
  refine ⟨e', h₁, h₂, h₃, h₄, h₅, fun y => ?_⟩
  have hk : ubKeep c d (e ((BigonAt.cut C move).flag y)) = true :=
    (ubKeep_flag move c e hL hR hd _).1 ⟨y, rfl⟩
  have := wbCode_cornerNames_rank c d (e _).isLt hk hz hb
  rw [← h₁ y] at this
  exact this

end SymPlGH.Paper.Section14Record
