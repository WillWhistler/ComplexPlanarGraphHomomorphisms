module

public import SymPlGH.Source.Permutation.PermutationLoopEdgeDeletionPlanarity
public import SymPlGH.Source.Permutation.PermutationSwapOrbit
public import SymPlGH.Source.Permutation.PermutationPairedEdgeDeletionComponents
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# Deleting an edge between two vertices of a plane map

Lemma 14.21 (the exterior is coloured white): an edge `{a, b}` joining two distinct vertices, each with
another dart, is deleted by bypassing its two darts in their vertex cycles (`PermutationSystem.erasePairedEdge`). The
face permutation of the result is the deletion of `a, b` from the face permutation twisted by the transposition of
`a, b` (`erasePairedEdge_face`), so the deletion keeps the vertex orbits and changes the face orbits by one. When the
components are kept, the Euler measure of a plane map cannot fall below zero, so the two faces at the edge were
distinct and merge into one face (`erasePairedEdge_plane`), and that face runs through both ends
(`erasePairedEdge_face_sameCycle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Source SymPlGH.Source.Permutation

section Cut

variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Deleting two points, at a point whose image is the first: the value is the image of the first. -/
theorem erasePair_val_of_first (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) (x : PairSurvivor a b)
    (hx : p x.val = a) (ha : p a ≠ b) : (erasePair p a b hab x).val = p a := by
  have hx' : p (pairSurvivorAfterFirst x).val = a := hx
  have h1 : (erasePoint p a (pairSurvivorAfterFirst x)).val = p a := by
    rw [erasePoint_apply_val, ite_eq_left hx']
  have hne : erasePoint p a (pairSurvivorAfterFirst x) ≠ secondAfterFirst hab := fun h =>
    ha (h1.symm.trans (congrArg Subtype.val h))
  rw [erasePair_apply_val, ite_eq_right hne, h1]

omit [Fintype α] in
/-- Deleting two points, at a point whose image is the second: the value is the image of the second. -/
theorem erasePair_val_of_second (p : Equiv.Perm α) {a b : α} (hab : a ≠ b) (x : PairSurvivor a b)
    (hx : p x.val = b) (hb : p b ≠ a) : (erasePair p a b hab x).val = p b := by
  have hx' : p (pairSurvivorAfterFirst x).val = b := hx
  have h1 : erasePoint p a (pairSurvivorAfterFirst x) = secondAfterFirst hab := by
    apply Subtype.ext
    rw [erasePoint_apply_val, ite_eq_right (by rw [hx']; exact hab.symm), hx']
    rfl
  rw [erasePair_apply_val, ite_eq_left h1, erasePoint_apply_val]
  exact ite_eq_right hb

variable (S : PermutationSystem α) {a b : α} (hab : a ≠ b) (hpair : S.right a = b)
  (hinv : Function.Involutive S.right) (ha : S.left a ≠ a) (hb : S.left b ≠ b) (ha' : S.left a ≠ b)
  (hb' : S.left b ≠ a)

omit [Fintype α] in
include hpair hinv ha hb ha' hb' in
/-- **The faces after deleting an edge**: the face permutation without the edge `{a, b}` is the deletion of `a, b`
from the face permutation twisted by the transposition of `a, b`. -/
theorem erasePairedEdge_face :
    (S.erasePairedEdge a b hab).left * (S.erasePairedEdge a b hab).right =
      erasePair (Equiv.swap a b * (S.left * S.right)) a b hab := by
  have hback : S.right b = a := by rw [← hpair]; exact hinv a
  ext x
  set y := erasePair S.right a b hab x with hy
  have hyv : y.val = S.right x.val := erasePair_paired_apply_val S.right a b hab hpair hinv x
  change (erasePair S.left a b hab y).val = _
  have hφ : (Equiv.swap a b * (S.left * S.right)) x.val = Equiv.swap a b (S.left y.val) := by
    rw [hyv]; rfl
  have hφa : (Equiv.swap a b * (S.left * S.right)) a = S.left b := by
    change Equiv.swap a b (S.left (S.right a)) = _
    rw [hpair]; exact Equiv.swap_apply_of_ne_of_ne hb' hb
  have hφb : (Equiv.swap a b * (S.left * S.right)) b = S.left a := by
    change Equiv.swap a b (S.left (S.right b)) = _
    rw [hback]; exact Equiv.swap_apply_of_ne_of_ne ha ha'
  by_cases h₁ : S.left y.val = a
  · rw [erasePair_val_of_first S.left hab y h₁ ha']
    have hx : (Equiv.swap a b * (S.left * S.right)) x.val = b := by rw [hφ, h₁, Equiv.swap_apply_left]
    rw [erasePair_val_of_second _ hab x hx (by rw [hφb]; exact ha), hφb]
  · by_cases h₂ : S.left y.val = b
    · rw [erasePair_val_of_second S.left hab y h₂ hb']
      have hx : (Equiv.swap a b * (S.left * S.right)) x.val = a := by rw [hφ, h₂, Equiv.swap_apply_right]
      rw [erasePair_val_of_first _ hab x hx (by rw [hφa]; exact hb), hφa]
    · rw [erasePair_apply_of_image_ne S.left a b hab y h₁ h₂]
      have hx : (Equiv.swap a b * (S.left * S.right)) x.val = S.left y.val := by
        rw [hφ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      rw [erasePair_apply_of_image_ne _ a b hab x (by rw [hx]; exact h₁) (by rw [hx]; exact h₂)]
      exact hx.symm

include hpair hinv ha hb ha' hb' in
/-- The deletion keeps the face orbits of the twisted face permutation. -/
theorem orbitCount_erasePairedEdge_face :
    orbitCount ((S.erasePairedEdge a b hab).left * (S.erasePairedEdge a b hab).right) =
      orbitCount (Equiv.swap a b * (S.left * S.right)) := by
  have hback : S.right b = a := by rw [← hpair]; exact hinv a
  have hφa : (Equiv.swap a b * (S.left * S.right)) a = S.left b := by
    change Equiv.swap a b (S.left (S.right a)) = _
    rw [hpair]; exact Equiv.swap_apply_of_ne_of_ne hb' hb
  have hφb : (Equiv.swap a b * (S.left * S.right)) b = S.left a := by
    change Equiv.swap a b (S.left (S.right b)) = _
    rw [hback]; exact Equiv.swap_apply_of_ne_of_ne ha ha'
  rw [erasePairedEdge_face S hab hpair hinv ha hb ha' hb']
  have h := orbitCount_erasePair_add_losses (Equiv.swap a b * (S.left * S.right)) a b hab
  have l₁ : erasedOrbitLoss (Equiv.swap a b * (S.left * S.right)) a = 0 := by
    unfold erasedOrbitLoss
    rw [hφa]
    exact ite_eq_right hb'
  have l₂ : erasedOrbitLoss (erasePoint (Equiv.swap a b * (S.left * S.right)) a) (secondAfterFirst hab) = 0 := by
    unfold erasedOrbitLoss
    refine ite_eq_right fun h => ha' ?_
    have := congrArg Subtype.val h
    have e₁ : (secondAfterFirst hab).val = b := rfl
    rw [erasePoint_apply_val, e₁, hφb, ite_eq_right ha] at this
    exact this
  omega

include ha hb hb' in
/-- The deletion keeps the vertex orbits. -/
theorem orbitCount_erasePairedEdge_left :
    orbitCount (S.erasePairedEdge a b hab).left = orbitCount S.left := by
  have h := orbitCount_erasePair_add_losses S.left a b hab
  have l₁ : erasedOrbitLoss S.left a = 0 := by
    unfold erasedOrbitLoss
    exact ite_eq_right ha
  have l₂ : erasedOrbitLoss (erasePoint S.left a) (secondAfterFirst hab) = 0 := by
    unfold erasedOrbitLoss
    refine ite_eq_right fun h => hb ?_
    have := congrArg Subtype.val h
    have e₁ : (secondAfterFirst hab).val = b := rfl
    rw [erasePoint_apply_val, e₁, ite_eq_right hb'] at this
    exact this
  change orbitCount (erasePair S.left a b hab) = _
  omega

include hpair hinv ha hb ha' hb' in
/-- **Deleting an edge between two vertices of a plane map** keeps it plane when the components are kept, and the two
faces at the edge were distinct. -/
theorem erasePairedEdge_plane (hfree : ∀ x, S.right x ≠ x)
    (hcomp : (S.erasePairedEdge a b hab).componentCount = S.componentCount) (hplane : S.planarEulerMeasure = 0) :
    (S.erasePairedEdge a b hab).planarEulerMeasure = 0 ∧ ¬ (S.left * S.right).SameCycle a b := by
  have hface := orbitCount_erasePairedEdge_face S hab hpair hinv ha hb ha' hb'
  have hvert := orbitCount_erasePairedEdge_left S hab ha hb hb'
  have hcard := card_pairSurvivor_add_two a b hab
  have hinv' : Function.Involutive (S.erasePairedEdge a b hab).right := fun x => by
    apply Subtype.ext
    change (erasePair S.right a b hab (erasePair S.right a b hab x)).val = x.val
    rw [erasePair_paired_apply_val S.right a b hab hpair hinv, erasePair_paired_apply_val S.right a b hab hpair hinv]
    exact hinv x.val
  have hfree' : ∀ x, (S.erasePairedEdge a b hab).right x ≠ x := fun x h => hfree x.val (by
    have := congrArg Subtype.val h
    change (erasePair S.right a b hab x).val = x.val at this
    rwa [erasePair_paired_apply_val S.right a b hab hpair hinv] at this)
  have hnn : 0 ≤ (S.erasePairedEdge a b hab).planarEulerMeasure := by
    let e := Fintype.equivFin (PairSurvivor a b)
    let T : PermutationSystem (Fin (Fintype.card (PairSurvivor a b))) :=
      ⟨e.permCongr (S.erasePairedEdge a b hab).left, e.permCongr (S.erasePairedEdge a b hab).right⟩
    let iso : (S.erasePairedEdge a b hab).Isomorphism T :=
      ⟨e, fun x => by simp [T, Equiv.permCongr_apply], fun x => by simp [T, Equiv.permCongr_apply]⟩
    rw [iso.planarEulerMeasure_eq]
    refine PermutationSystem.planarEulerMeasure_nonnegative T (fun x => ?_) (fun x hx => ?_)
    · simp only [T, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rw [hinv' (e.symm x), Equiv.apply_symm_apply]
    · simp only [T, Equiv.permCongr_apply] at hx
      exact hfree' (e.symm x) (e.injective (hx.trans (e.apply_symm_apply x).symm))
  have hm := hplane
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential at hm hnn ⊢
  rw [hcomp, hvert] at hnn ⊢
  have hhalf : Fintype.card (PairSurvivor a b) / 2 + 1 = Fintype.card α / 2 := by omega
  by_cases hs : (S.left * S.right).SameCycle a b
  · have h1 := orbitCount_swap_mul_of_sameCycle hab hs
    exfalso
    change 0 ≤ 2 * (S.componentCount : ℤ) - (orbitCount S.left : ℤ) -
      (orbitCount ((S.erasePairedEdge a b hab).left * (S.erasePairedEdge a b hab).right) : ℤ) +
      ((Fintype.card (PairSurvivor a b) / 2 : ℕ) : ℤ) at hnn
    rw [hface, h1] at hnn
    push_cast at hnn hm
    omega
  · have h1 := orbitCount_swap_mul_of_not_sameCycle hs
    refine ⟨?_, hs⟩
    rw [hface]
    push_cast at hm ⊢
    omega

include hpair hinv ha hb ha' hb' in
/-- **The merged face runs through both ends of the deleted edge**: the images of `a` and `b` under the vertex
rotation lie on one face after the deletion. -/
theorem erasePairedEdge_face_sameCycle (hsep : ¬ (S.left * S.right).SameCycle a b) :
    ((S.erasePairedEdge a b hab).left * (S.erasePairedEdge a b hab).right).SameCycle ⟨S.left a, ha, ha'⟩
      ⟨S.left b, hb', hb⟩ := by
  have hback : S.right b = a := by rw [← hpair]; exact hinv a
  rw [erasePairedEdge_face S hab hpair hinv ha hb ha' hb', sameCycle_erasePair_iff]
  have hφa : (Equiv.swap a b * (S.left * S.right)) a = S.left b := by
    change Equiv.swap a b (S.left (S.right a)) = _
    rw [hpair]; exact Equiv.swap_apply_of_ne_of_ne hb' hb
  have hφb : (Equiv.swap a b * (S.left * S.right)) b = S.left a := by
    change Equiv.swap a b (S.left (S.right b)) = _
    rw [hback]; exact Equiv.swap_apply_of_ne_of_ne ha ha'
  have hj := sameCycle_swap_mul_of_not_sameCycle hsep
  have ha₁ : (Equiv.swap a b * (S.left * S.right)).SameCycle a (S.left b) := by
    rw [← hφa]; exact Equiv.Perm.SameCycle.refl _ _ |>.trans ⟨1, by simp⟩
  have hb₁ : (Equiv.swap a b * (S.left * S.right)).SameCycle b (S.left a) := by
    rw [← hφb]; exact ⟨1, by simp⟩
  exact (hb₁.symm.trans hj.symm).trans ha₁

end Cut

end SymPlGH.Decision.Even.Open
