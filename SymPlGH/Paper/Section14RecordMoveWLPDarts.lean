module

public import SymPlGH.Paper.Section14RecordMoveWLP
public import SymPlGH.Decision.Even.Open.StateWLPStep

/-!
# The dart code after the move at a doubled leaf (Lemma 14.23)

If the darts of a map are enumerated by a dart code, with its rotation, pairing, shores and face colours, then the
darts that survive the deletion of a doubled leaf at `d` (`LeafAt.cut`) are enumerated by the dart code after the move
(`DartCode.leafGraph`), each surviving dart at its rank among the survivors (`leafGraph_enum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Source SymPlGH.Decision.Even.Open

theorem perm_apply_inv {α : Type} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x := f.apply_symm_apply x

theorem perm_inv_apply {α : Type} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x := f.symm_apply_apply x

section Enum

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : SymPlGH.Source.PermutationSystem Dt}
  {C : S.CheckerboardColouring} {c : DartCode} (e : Dt ≃ Fin c.count)
  (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)

include hL hR in
/-- The survivors of the move are the darts that the dart code keeps. -/
theorem leafKeep_iff {outer marked : Dt → Prop} {d : Dt} (move : LeafAt S outer marked d) (x : Dt) :
    (∃ y, (move.cut C).flag y = x) ↔ c.leafKeep (e d) (e x) = true := by
  rw [LeafAt.cut_flag_iff]
  have hl : ∀ z, c.L (e z) = (e (S.left z)).val := fun z => (hL z).symm
  have hr : ∀ z, c.R (e z) = (e (S.right z)).val := fun z => (hR z).symm
  have inj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
    ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
  simp only [DartCode.leafKeep, DartCode.leafGone, hl, hr, inj, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not]
  tauto

include hL hR in
/-- **The cut of the doubled leaf is enumerated by the dart code after the move**, each dart at its rank. -/
theorem leafGraph_enum (hs : ∀ x, C.shore x = c.shore.getD (e x) false)
    (hf : ∀ x, C.faceColour x = c.shaded.getD (e x) false) {outer marked : Dt → Prop} {d : Dt}
    (move : LeafAt S outer marked d) :
    ∃ e' : (move.cut C).Dart ≃ Fin (c.leafGraph (e d)).count,
      (∀ y, (e' y).val = c.leafRank (e d) (e ((move.cut C).flag y))) ∧
      (∀ y, (e' ((move.cut C).map.left y)).val = (c.leafGraph (e d)).left.getD (e' y) 0) ∧
      (∀ y, (e' ((move.cut C).map.right y)).val = (c.leafGraph (e d)).right.getD (e' y) 0) ∧
      (∀ y, (move.cut C).colouring.shore y = (c.leafGraph (e d)).shore.getD (e' y) false) ∧
      (∀ y, (move.cut C).colouring.faceColour y = (c.leafGraph (e d)).shaded.getD (e' y) false) := by
  set K := move.cut C
  obtain ⟨e₀, he₀⟩ := DartCode.restrict_enum c e K.flag (c.leafKeep (e d)) (c.leafLeft (e d)) c.R
    (leafKeep_iff e hL hR move)
  let e' : K.Dart ≃ Fin (c.leafGraph (e d)).count := e₀
  have he' : ∀ y, (e' y).val = c.leafRank (e d) (e (K.flag y)) := he₀
  have keep : ∀ y, c.leafKeep (e d) (e (K.flag y)) = true := fun y => (leafKeep_iff e hL hR move _).1 ⟨y, rfl⟩
  have hl : ∀ z, c.L (e z) = (e (S.left z)).val := fun z => (hL z).symm
  have hr : ∀ z, c.R (e z) = (e (S.right z)).val := fun z => (hR z).symm
  have gd := fun y => DartCode.restrict_getD c (c.leafKeep (e d)) (c.leafLeft (e d)) c.R (e (K.flag y)).isLt
    (keep y)
  refine ⟨e', he', fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  · rw [he', he', show (c.leafGraph (e d)).left =
      (c.restrict (c.leafKeep (e d)) (c.leafLeft (e d)) c.R).left from rfl]
    unfold DartCode.leafRank
    rw [(gd y).1]
    congr 1
    rw [LeafAt.cut_left]
    unfold DartCode.leafLeft
    simp only [hl, hr]
    have inj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
      ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
    by_cases h : S.left (K.flag y) = S.right d
    · rw [if_pos h, if_pos ((inj _ _).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((inj _ _).1 h'))]
  · rw [he', he', show (c.leafGraph (e d)).right =
      (c.restrict (c.leafKeep (e d)) (c.leafLeft (e d)) c.R).right from rfl]
    unfold DartCode.leafRank
    rw [(gd y).2.1, K.mate, hr]
  · rw [he', show (c.leafGraph (e d)).shore =
      (c.restrict (c.leafKeep (e d)) (c.leafLeft (e d)) c.R).shore from rfl]
    unfold DartCode.leafRank
    rw [(gd y).2.2.1, K.shore, hs]
  · rw [he', show (c.leafGraph (e d)).shaded =
      (c.restrict (c.leafKeep (e d)) (c.leafLeft (e d)) c.R).shaded from rfl]
    unfold DartCode.leafRank
    rw [(gd y).2.2.2, K.faceColour, hf]

end Enum

/-- The inverse of the rotation of a dart code at a dart onto which exactly one dart is rotated. -/
theorem DartCode.Linv_eq (c : DartCode) {i j : ℕ} (hj : j < c.count) (hLj : c.L j = i)
    (huniq : ∀ j' < c.count, c.L j' = i → j' = j) : c.Linv i = j := by
  unfold DartCode.Linv
  cases h : (List.range c.count).find? (fun j => decide (c.L j = i)) with
  | none =>
      rw [List.find?_eq_none] at h
      exact absurd (decide_eq_true hLj) (h j (List.mem_range.mpr hj))
  | some x =>
      have hx := List.find?_some h
      have hm := List.mem_of_find?_eq_some h
      exact huniq x (List.mem_range.mp hm) (of_decide_eq_true hx)

theorem getD_set_nat (l : List ℕ) (n m v : ℕ) :
    (l.set n v).getD m 0 = if m = n ∧ n < l.length then v else l.getD m 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h₁ : n = m
  · subst h₁
    by_cases h₂ : n < l.length
    · simp [h₂]
    · simp [h₂, List.getElem?_eq_none (by omega : l.length ≤ n)]
  · simp [h₁, Ne.symm h₁]

section Names

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt] {S : SymPlGH.Source.PermutationSystem Dt}
  {C : S.CheckerboardColouring} {c : DartCode} (e : Dt ≃ Fin c.count)
  (hL : ∀ x, (e (S.left x)).val = c.left.getD (e x) 0) (hR : ∀ x, (e (S.right x)).val = c.right.getD (e x) 0)

include hL in
/-- The dart before a dart at its vertex is read by the inverse of the rotation of the dart code. -/
theorem Linv_enum (x : Dt) : c.Linv (e x) = e (S.left⁻¹ x) := by
  refine DartCode.Linv_eq c (e _).isLt ?_ fun j' hj' h => ?_
  · show c.left.getD _ 0 = _
    rw [← hL, perm_apply_inv]
  · have h' : (e (S.left (e.symm ⟨j', hj'⟩))).val = (e x).val := by
      rw [hL, Equiv.apply_symm_apply]; exact h
    have := e.injective (Fin.ext h')
    rw [← this, perm_inv_apply, Equiv.apply_symm_apply]

include hL hR in
/-- The corner `P_z` of the hub, read on the dart code. -/
theorem leafKi_enum (d : Dt) : c.leafKi (e d) = e (S.left⁻¹ (S.right d)) := by
  unfold DartCode.leafKi
  rw [show c.R (e d) = (e (S.right d)).val from (hR d).symm, Linv_enum e hL]

include hL hR in
/-- **The corner names after the move**: the corner at `P_z` takes the name of `P_x`, the others keep theirs. -/
theorem leafGraph_cornerNames {outer marked : Dt → Prop} {d : Dt} (move : LeafAt S outer marked d)
    (hki : S.left⁻¹ (S.right d) ≠ S.right (S.left d)) (e' : (move.cut C).Dart ≃ Fin (c.leafGraph (e d)).count)
    (he' : ∀ y, (e' y).val = c.leafRank (e d) (e ((move.cut C).flag y))) (y : (move.cut C).Dart) :
    (c.leafGraph (e d)).cornerNames.getD (e' y) 0 =
      if (move.cut C).flag y = S.left⁻¹ (S.right d) then c.cornerNames.getD (e (S.right (S.left d))) 0
      else c.cornerNames.getD (e ((move.cut C).flag y)) 0 := by
  have keepI : ∀ x, (∃ y, (move.cut C).flag y = x) ↔ c.leafKeep (e d) (e x) = true := leafKeep_iff e hL hR move
  have hkiK : c.leafKeep (e d) (e (S.left⁻¹ (S.right d))) = true := by
    rw [← keepI, LeafAt.cut_flag_iff]
    have shv : ∀ x, C.shore (S.left⁻¹ x) = C.shore x := fun x => by
      conv_rhs => rw [← perm_apply_inv S.left x]
      rw [C.shoreAtVertex]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, hki⟩
    · have := congrArg C.shore h
      rw [shv, C.shoreAcrossEdge] at this
      cases hc : C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
    · have := congrArg C.shore h
      rw [shv, C.shoreAcrossEdge, C.shoreAtVertex] at this
      cases hc : C.shore d <;> rw [hc] at this <;> exact absurd this (by decide)
    · have h' := congrArg S.left h
      rw [perm_apply_inv, move.2.2.1] at h'
      exact move.1.distinct (S.right.injective h')
  have r₂e : c.leafR₂ (e d) = (e (S.right (S.left d))).val := by
    unfold DartCode.leafR₂
    rw [show c.L (e d) = (e (S.left d)).val from (hL d).symm, show c.R (e (S.left d)) = _ from (hR _).symm]
  have keepY := (keepI _).1 ⟨y, rfl⟩
  show ((c.restrict (c.leafKeep (e d)) (c.leafLeft (e d)) c.R).cornerNames.set (c.leafRank (e d) (c.leafKi (e d)))
    (c.cornerNames.getD (c.leafR₂ (e d)) 0)).getD (e' y) 0 = _
  rw [getD_set_nat, he', leafKi_enum e hL hR, r₂e]
  have hlen : c.leafRank (e d) (e (S.left⁻¹ (S.right d))) < (c.restrict (c.leafKeep (e d)) (c.leafLeft (e d))
      c.R).cornerNames.length := by
    simp only [DartCode.restrict, List.length_map]
    exact rankBelow_lt _ (e _).isLt hkiK
  by_cases hy : (move.cut C).flag y = S.left⁻¹ (S.right d)
  · rw [if_pos hy, if_pos ⟨by rw [hy], hlen⟩]
  · rw [if_neg hy, if_neg (fun h => hy ?_)]
    · exact DartCode.restrict_cornerNames c _ _ _ (e _).isLt keepY
    · have := rankBelow_injective _ keepY hkiK h.1
      exact e.injective (Fin.ext this)

end Names

end SymPlGH.Paper.Section14Record
