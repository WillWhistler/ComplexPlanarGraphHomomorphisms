module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCycle
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# The bounded window of the three-cycle tests

Lemma 15.24 (the three neutral inputs are carried along
the word to their actions, the remaining inputs passing the earlier letters by their supplied passages, so that at
most three moving factors are needed; every interval cut keeps its two end indices and those of the at
most two other moving inputs).

* `cycleState_factor`: the state of a three-cycle `g` of `A ++ B` moving equal letters is `(1_{H_A} ⊗ z₀) y` for an
  actual state `y` of `A W` and a neutral uncut `z₀ : H_W → H_B`, `W` the letters of the moved positions of `B`
  (at most three). It is checked in `ω` (faithful): `y` is the placed three-cycle of `A ++ W` on the images of the
  moved positions, `z₀` the routing of `B` from `W` and the units of the rest (`cycRoute_identity`).
* `cycleWindow`: `CycleWindow V (wireBound V)`, the window `|R|²` times the largest coordinate dimension of a word
  of at most three letter algebras.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv Equiv.Perm
open RecordDatum
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}
open VerificationData (appendFun shiftFun)

/-- The identity of a word in front of a routing. -/
theorem routeValid_appendId : ∀ (A : List (Fin V.pieces)) {W U : List (Fin V.pieces)} {f : ℕ → ℕ},
    RouteValid W U f → RouteValid (A ++ W) (A ++ U) (appendFun A.length (fun p => p) f)
  | [], W, U, f, hv => hv.congr fun p _ => by simp [appendFun]
  | u :: A, W, U, f, hv => by
    refine ((routeValid_appendId A hv).shift u).congr fun p _ => ?_
    rcases p with _ | p
    · simp [shiftFun, appendFun]
    · simp only [shiftFun, appendFun, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
      split_ifs <;> omega

end VerShared

namespace VerificationData
open VerShared (mem_selIdx selIdx selIdx_nodup)

open VerShared (RouteValid gradedRoute gradedRoute_append gradedRoute_congr gradedRoute_conjTranspose gradedRoute_id
  gradedRoute_mul opCoords permFun permOp permOp_eq_gradedRoute routeValid_permFun siteKron_opCoords)
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-- The points of a three-cycle. -/
theorem threeCycle_points {n : ℕ} (g : Perm (Fin n)) (hg : g.IsThreeCycle) :
    ∃ x, x ≠ g x ∧ g x ≠ g (g x) ∧ x ≠ g (g x) ∧ g (g (g x)) = x ∧
      ∀ y, g y ≠ y → y = x ∨ y = g x ∨ y = g (g x) := by
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ i := by
    by_contra h
    exact hg.ne_one (Equiv.ext fun x => by
      by_contra hx
      exact h ⟨x, hx⟩)
  have h3 : ∀ x, g (g (g x)) = x := by
    intro x
    have h1 := pow_orderOf_eq_one g
    rw [hg.orderOf] at h1
    have h2 := congrArg (fun σ : Equiv.Perm (Fin n) => σ x) h1
    simpa [pow_succ, Equiv.Perm.mul_apply] using h2
  have hij : i ≠ g i := fun h => hi h.symm
  have hjk : g i ≠ g (g i) := fun h => hij (g.injective h)
  have hik : i ≠ g (g i) := by
    intro h
    have := h3 i
    rw [← h] at this
    exact hi this
  refine ⟨i, hij, hjk, hik, h3 i, fun x hx => ?_⟩
  by_contra hne
  push Not at hne
  have hsub : ({x, i, g i, g (g i)} : Finset (Fin n)) ⊆ g.supportFinset := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Equiv.Perm.mem_supportFinset_iff]
    rcases hy with rfl | rfl | rfl | rfl
    · exact hx
    · exact hi
    · exact fun h => hij (g.injective h).symm
    · rw [h3]
      exact hik
  have hcard := Finset.card_le_card hsub
  rw [hg.card_supportFinset, Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1, hne.2.2]),
    Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk] at hcard
  omega

/-- At most three positions of `B` are moved by a three-cycle. -/
theorem cycK_le (A B : List (Fin V.pieces)) (g : Perm (Fin (A ++ B).length)) (hg : g.IsThreeCycle) :
    cycK A B g ≤ 3 := by
  have hnd : ((selIdx B (cycSel A B g)).map (posB A B)).Nodup :=
    (selIdx_nodup B _).map (fun a b h => Fin.ext (by simpa [posB] using congrArg Fin.val h))
  have hsub : ((selIdx B (cycSel A B g)).map (posB A B)).toFinset ⊆ g.supportFinset := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    rw [Equiv.Perm.mem_supportFinset_iff]
    simpa [cycSel] using (mem_selIdx B _ b).1 hb
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hg.card_supportFinset] at this
  exact this

end VerificationData

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}
open VerificationData (appendFun)

/-- A routing on the first part of a word, the identity on the rest. -/
theorem routeValid_appendFun_id (X Y : List (Fin V.pieces)) {f : ℕ → ℕ} (hf : RouteValid X X f) :
    RouteValid (X ++ Y) (X ++ Y) (appendFun X.length f (fun p => p)) where
  len := rfl
  lt p hp := by
    have hp' : p < X.length + Y.length := by simpa using hp
    by_cases h : p < X.length
    · have := hf.lt p h
      simp only [appendFun, h, ite_true, List.length_append]
      omega
    · simp only [appendFun, h, ite_false, List.length_append]
      omega
  inj p hp p' hp' e := by
    by_cases h : p < X.length <;> by_cases h' : p' < X.length
    · simp only [appendFun, h, h', ite_true] at e
      exact hf.inj p h p' h' e
    · have := hf.lt p h
      simp only [appendFun, h, h', ite_true, ite_false] at e
      omega
    · have := hf.lt p' h'
      simp only [appendFun, h, h', ite_true, ite_false] at e
      omega
    · simp only [appendFun, h, h', ite_false] at e
      omega
  letter p hp := by
    by_cases h : p < X.length
    · simp only [appendFun, h, ite_true]
      rw [List.getElem?_append_left (hf.lt p h), List.getElem?_append_left h, hf.letter p h]
    · simp only [appendFun, h, ite_false]
      congr 1
      omega

end VerShared

namespace VerificationData
open VerShared (restWord selInv selRoute_selInv selWord)

open VerShared (RouteValid gradedRoute gradedRoute_append gradedRoute_congr gradedRoute_conjTranspose gradedRoute_id
  gradedRoute_mul opCoords permFun permOp permOp_eq_gradedRoute routeValid_permFun siteKron_opCoords)
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-- The cyclic route undoes its inverse. -/
theorem cycF_cycFinv (A B : List (Fin V.pieces)) (g : Perm (Fin (A ++ B).length)) (q : ℕ)
    (hq : q < (A ++ (selWord B (cycSel A B g) ++ restWord B (cycSel A B g))).length) :
    cycF A B g (cycFinv A B g q) = q := by
  unfold cycF cycFinv appendFun
  by_cases h : q < A.length
  · simp [h]
  · have hq' : q - A.length < (selWord B (cycSel A B g) ++ restWord B (cycSel A B g)).length := by
      simp only [List.length_append] at hq ⊢
      omega
    simp only [h, ite_false, show ¬ (A.length + selInv B (cycSel A B g) (q - A.length) < A.length) by omega,
      Nat.add_sub_cancel_left, selRoute_selInv B _ _ hq']
    omega

end VerificationData

namespace VerShared

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws}

/-- The letters of a word are kept by the inverse of a permutation that keeps them at its moved positions. -/
theorem letters_inv_of_moved (U : List (Fin V.pieces)) (σ : Perm (Fin U.length))
    (h : ∀ i, σ i ≠ i → U.get (σ i) = U.get i) : ∀ i, U.get (σ⁻¹ i) = U.get i := by
  intro i
  by_cases hi : σ⁻¹ i = i
  · rw [hi]
  · have e1 : σ (σ⁻¹ i) = i := by simp
    have h1 : σ (σ⁻¹ i) ≠ σ⁻¹ i := by
      rw [e1]
      exact fun e => hi e.symm
    have := h (σ⁻¹ i) h1
    rw [e1] at this
    exact this.symm

end VerShared

namespace VerificationData
open VerShared (letters_inv_of_moved restWord routeValid_appendFun_id routeValid_appendId routeValid_selInv
  routeValid_selRoute selRoute selWord)

open VerShared (RouteValid gradedRoute gradedRoute_append gradedRoute_congr gradedRoute_conjTranspose gradedRoute_id
  gradedRoute_mul opCoords permFun permOp permOp_eq_gradedRoute routeValid_permFun siteKron_opCoords)
variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

/-- The wires of the carried three-cycle: the letters of the moved positions of `B`. -/
abbrev cycW (A B : List (Fin V.pieces)) (g : Perm (Fin (A ++ B).length)) : List (Fin V.pieces) :=
  selWord B (cycSel A B g)

/-- The other letters of `B`. -/
abbrev cycRest (A B : List (Fin V.pieces)) (g : Perm (Fin (A ++ B).length)) : List (Fin V.pieces) :=
  restWord B (cycSel A B g)

/-- **The fibre image of the carried three-cycle** (Section 15): on a word `A ++ B` of live pieces, with `y` the
placed three-cycle of `A ++ W` on the images of the moved positions, `φ` the routing of `B` from `W ++ rest` and `η`
the units of the rest, `(1_A ⊗ φ(1_W ⊗ η)) y` reads as the graded place permutation of `g`. -/
theorem ω_cycleCarried (A B : List (Fin V.pieces)) (hl : V.LiveWord (A ++ B)) (g : Perm (Fin (A ++ B).length))
    (hlet : ∀ i, g i ≠ i → (A ++ B).get (g i) = (A ++ B).get i)
    (X Y Z : Fin (A ++ cycW A B g).length)
    (hroute : ∀ p (hp : p < (A ++ B).length),
      cycFinv A B g (appendFun (A ++ cycW A B g).length
        (fun q => if h : q < (A ++ cycW A B g).length then
          ((swap X Z * swap X Y)⁻¹ ⟨q, h⟩).val else q) (fun q => q) (cycF A B g p)) = (g⁻¹ ⟨p, hp⟩).val)
    (hlet' : ∀ i, (swap X Z * swap X Y) i ≠ i →
      (A ++ cycW A B g).get ((swap X Z * swap X Y) i) = (A ++ cycW A B g).get i)
    (y : V.NMor [] (A ++ cycW A B g))
    (hy : y.ω = opCoords _ (V.permOp _ (swap X Z * swap X Y)))
    (φ : V.NMor (cycW A B g ++ cycRest A B g) B)
    (hv : RouteValid (cycW A B g ++ cycRest A B g) B (selRoute B (cycSel A B g)))
    (hc : ConjBy φ (selRoute B (cycSel A B g))) :
    (((NMor.id V A).tensor (φ.comp (NMor.castSrc V (List.append_nil _).symm
        ((NMor.id V (cycW A B g)).tensor (NMor.unitWord V (cycRest A B g)))))).comp y).ω =
      opCoords (A ++ B) (V.permOp (A ++ B) g) := by
  have hWR : V.LiveWord (cycW A B g ++ cycRest A B g) := hv.liveWord_src (VerComp.LiveWord.right hl)
  have hσ' := letters_inv_of_moved (A ++ cycW A B g) _ hlet'
  have hvp : RouteValid (A ++ cycW A B g) (A ++ cycW A B g)
      (permFun (A ++ cycW A B g) (swap X Z * swap X Y)⁻¹) := routeValid_permFun _ _ hσ'
  -- the state with the units of the rest
  have hYη : (y.tensor (NMor.unitWord V (cycRest A B g))).ω = opCoords ((A ++ cycW A B g) ++ cycRest A B g)
      (gradedRoute _ _ (appendFun (A ++ cycW A B g).length (permFun (A ++ cycW A B g) (swap X Z * swap X Y)⁻¹)
        (fun q => q))) := by
    rw [NMor.ω_tensor, hy, NMor.ω_unitWord_eq _ (VerComp.LiveWord.right hWR),
      siteKron_opCoords _ _ _ _ (fun r c h => by
      rw [Matrix.one_apply] at h
      split_ifs at h with hrc
      · rw [hrc]
      · exact absurd rfl h)]
    rw [permOp_eq_gradedRoute _ _ hσ', gradedRoute_append (A ++ cycW A B g) (cycRest A B g) hvp,
      gradedRoute_id (cycRest A B g) (f := fun q => q) (fun _ _ => rfl)]
    rfl
  have hY2 := ω_of_heq (List.append_assoc A (cycW A B g) (cycRest A B g))
    (y.tensor (NMor.unitWord V (cycRest A B g)))
    (((NMor.id V A).tensor (NMor.castSrc V (List.append_nil (cycW A B g)).symm
      ((NMor.id V (cycW A B g)).tensor (NMor.unitWord V (cycRest A B g))))).comp y)
    (heq_idTensor_unit_comp A (cycW A B g) (cycRest A B g) y (NMor.unitWord V (cycRest A B g))).symm _ hYη
  rw [gradedRoute_cast (List.append_assoc A (cycW A B g) (cycRest A B g))] at hY2
  -- the routing behind `A`
  obtain ⟨hvF, hcF⟩ := ConjBy.idTensorWord A hv hc
  have hvG : RouteValid (A ++ (cycW A B g ++ cycRest A B g)) (A ++ (cycW A B g ++ cycRest A B g))
      (appendFun (A ++ cycW A B g).length (permFun (A ++ cycW A B g) (swap X Z * swap X Y)⁻¹) (fun q => q)) := by
    have h := routeValid_appendFun_id (A ++ cycW A B g) (cycRest A B g) hvp
    rw [List.append_assoc] at h
    exact h
  have hvInv : RouteValid (A ++ B) (A ++ (cycW A B g ++ cycRest A B g)) (cycFinv A B g) :=
    routeValid_appendId A (routeValid_selInv B (cycSel A B g))
  rw [NMor.id_tensor_comp, NMor.ω_comp, NMor.ω_comp, Matrix.mul_assoc, ← NMor.ω_comp, hY2,
    hcF (VerComp.LiveWord.append (VerComp.LiveWord.left hl) hWR),
    gradedRoute_conjTranspose hvF hvInv (fun p hp => cycFinv_cycF A B g p hp) (fun q hq => cycF_cycFinv A B g q hq),
    gradedRoute_mul hvG hvF, gradedRoute_mul hvInv (hvG.comp hvF),
    permOp_eq_gradedRoute _ g (letters_inv_of_moved (A ++ B) g hlet)]
  congr 1
  apply gradedRoute_congr
  intro p hp
  rw [dite_eq_left hp]
  exact hroute p hp

end VerificationData

end SymPlGH.Evaluation.Odd.Record
