module

public import SymPlGH.Even.Direct.GateBend
public import SymPlGH.Even.Direct.StripRange

/-!
# The range of the gate of a letter at its far and dual letters

Lemma 14.37 (on the selected lines the map D is unitary between these spaces, the gate and chi by Lemma 14.34, so T_c
is a unitary image of the column t_b tensored with a nonzero map; the gate of a letter on the
enlarged leg), Lemma 14.23 (a genuine cup intertwines Theta_i with its mate, Lemma 13.23).

The gate of a letter `y` on a leg `[r₁, r₂, r₃]` (`genGate`, the shape of `gateY` with the strands on the two sides of
the letter independent) is the composite of two layers. The first (`gateIn`) inserts the leg `legMidG`: the cup of
`y y'` and the strand `r₂` passing `y'` (`mid`). The second (`gateOut`) passes `y` by the strand `r₁` from the left
(`lp`) and `y'` by the strand `r₃` from the right (`rp`): `[r₁, r₂, r₃] → [y, r₁', r₂', r₃', y']`.

Read with the letter at the slot `i` and the dual letter at the slot `j`, the passages carry the readers to the two legs
of the cup: the second layer squares the readers (`RecordDatum.gateOut_square`), and so does the passage `mid` inside
the leg. A tensor product of maps with right inverses has a right inverse (`RecordDatum.unitOf_tensor_rightInv`, the
tensor rule being the product of the two identity extensions, `tensorConj_eq_firstOnR_mul_passOnR`). A factorization
`E_A (U₁ Z) = E_A` passes a layer `U₂` with `U₂ E_A = E_B U₂` and a right inverse (`factor_comp_of_square`), and a
vanishing `E_A U₁ = 0` passes a layer squaring the readers (`kill_comp_of_square`); both pass tensor products with
identities. So:

* when the readers of the cup word at `(i, j)` factor through the cup (at `j = i`, Lemma 13.23), the readers of the
  output factor through the gate, `E (U Z) = E` (`RecordDatum.genGate_range`);
* when they kill the cup (at `j ≠ i`, Lemma 14.23), they kill the gate, `E U = 0` (`RecordDatum.genGate_kill`).

The summed readers of the selected words with the letter at `i` and the dual letter at `j` absorb these readers
(`RecordDatum.selOn_mul_selAtO`, `RecordDatum.subPos_endSelP`), so the two statements hold for the summed readers
(`RecordDatum.genGate_selOn_range`, `RecordDatum.genGate_selOn_kill`): the hypothesis `hZ` of
`MultLines.compP_eq_zero_of_endRange` and the vanishing of `MultLines.compProgram_eq_zero_of_kill`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Rect

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The tensor rule as the product of its two identity extensions**: `(U_f ⊗ I)(I ⊗ U_g)`, the second through the
passage of the first input word. -/
theorem tensorConj_eq_firstOnR_mul_passOnR {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConj A PY Z X = firstOnR (atUnit A Z) V' * passOnR PY (atUnit A X) := by
  rw [tensorConj_eq, ← onFirst_passFirst_eq_firstOnR]
  unfold passOnR
  rw [show onFirst (atUnit A Z * PY.cinv) V' * passFirst PY V' *
      (passFirstInv PY V' * onSecond Y (atUnit A X) * passFirst PY Y') =
      onFirst (atUnit A Z * PY.cinv) V' * (passFirst PY V' * passFirstInv PY V') * onSecond Y (atUnit A X) *
        passFirst PY Y' by simp only [Matrix.mul_assoc],
    passFirst_mul_inv, Matrix.mul_one]

end Rect

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A tensor product of maps with right inverses has a right inverse.** -/
theorem unitOf_tensor_rightInv (laws : R.Laws) {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (Wf : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K)
    (Wg : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim v') L.K)
    (hf : R.unitOf laws f ℓ.2.1 * Wf = 1) (hg : R.unitOf laws g ℓ.2.2 * Wg = 1) :
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim (u ++ u')) (R.Reg × WordIdx R.letterDim (v ++ v')) L.K,
      R.unitOf laws (Expr.tensor f g) ℓ * W = 1 := by
  refine ⟨(passOnR (wordPassage (R.refPassage laws) u) Wg * firstOnR Wf (WordIdx R.letterDim v')).submatrix
    (catEquiv u u') (catEquiv v v'), ?_⟩
  rw [R.unitOf_tensor laws f g ℓ hc, tensorConj_eq_firstOnR_mul_passOnR, Matrix.submatrix_mul_equiv]
  have hf' : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) * Wf = 1 := hf
  have hg' : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) * Wg = 1 := hg
  rw [show firstOnR (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1)) (WordIdx R.letterDim v') *
      passOnR (wordPassage (R.refPassage laws) u) (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2)) *
      (passOnR (wordPassage (R.refPassage laws) u) Wg * firstOnR Wf (WordIdx R.letterDim v')) =
      firstOnR (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1)) (WordIdx R.letterDim v') *
        (passOnR (wordPassage (R.refPassage laws) u) (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2)) *
          passOnR (wordPassage (R.refPassage laws) u) Wg) * firstOnR Wf (WordIdx R.letterDim v') by
        simp only [Matrix.mul_assoc],
    passOnR_mul, hg', passOnR_one, Matrix.mul_one, firstOnR_mul, hf', firstOnR_one, Matrix.submatrix_one_equiv]

end RecordDatum

section Chain

variable {K : Type} [CommRing K] {A B C : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]

/-- **A factorization passes a layer squaring the readers and having a right inverse**: from `U₂ E_A = E_B U₂`,
`U₂ W = 1` and `E_A (U₁ Z) = E_A`, `E_B (U₂ U₁ (Z W)) = E_B`. -/
theorem factor_comp_of_square (U₂ : Matrix B A K) (U₁ : Matrix A C K) (E_B : Matrix B B K) (E_A : Matrix A A K)
    (hsq : U₂ * E_A = E_B * U₂) (hW : ∃ W : Matrix A B K, U₂ * W = 1)
    (h : ∃ Z : Matrix C A K, E_A * (U₁ * Z) = E_A) : ∃ Z : Matrix C B K, E_B * (U₂ * U₁ * Z) = E_B := by
  obtain ⟨W, hW⟩ := hW
  obtain ⟨Z, hZ⟩ := h
  refine ⟨Z * W, ?_⟩
  calc E_B * (U₂ * U₁ * (Z * W)) = E_B * U₂ * (U₁ * Z) * W := by simp only [Matrix.mul_assoc]
    _ = U₂ * (E_A * (U₁ * Z)) * W := by rw [← hsq]; simp only [Matrix.mul_assoc]
    _ = E_B * (U₂ * W) := by rw [hZ, hsq, Matrix.mul_assoc]
    _ = E_B := by rw [hW, Matrix.mul_one]

/-- **A vanishing passes a layer squaring the readers**: from `U₂ E_A = E_B U₂` and `E_A U₁ = 0`,
`E_B (U₂ U₁) = 0`. -/
theorem kill_comp_of_square (U₂ : Matrix B A K) (U₁ : Matrix A C K) (E_B : Matrix B B K) (E_A : Matrix A A K)
    (hsq : U₂ * E_A = E_B * U₂) (h : E_A * U₁ = 0) : E_B * (U₂ * U₁) = 0 := by
  rw [← Matrix.mul_assoc, ← hsq, Matrix.mul_assoc, h, Matrix.mul_zero]

end Chain

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A factorization of the readers passes a tensor product with an identity second map.** -/
theorem exists_factor_sel_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p : ℕ → Option ℕ)
    (h : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
      R.selAtO laws v p * (R.unitOf laws f ℓ.2.1 * Z) = R.selAtO laws v p) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (u ++ w)) (R.Reg × WordIdx R.letterDim (v ++ w)) L.K,
      R.selAtO laws (v ++ w) (R.appendPosO v p fun _ => none) *
          (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ * Z) =
        R.selAtO laws (v ++ w) (R.appendPosO v p fun _ => none) := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨(firstOnR Z (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w), ?_⟩
  rw [R.selAtO_append_none_right laws]
  exact R.factor_tensor_id_right laws f w ℓ hc _ Z hZ

/-- **A factorization of the readers passes a tensor product with an identity first map.** -/
theorem exists_factor_sel_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (p : ℕ → Option ℕ)
    (h : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim v') L.K,
      R.selAtO laws v' p * (R.unitOf laws g ℓ.2.2 * Z) = R.selAtO laws v' p) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (w ++ u')) (R.Reg × WordIdx R.letterDim (w ++ v')) L.K,
      R.selAtO laws (w ++ v') (R.appendPosO w (fun _ => none) p) *
          (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ * Z) =
        R.selAtO laws (w ++ v') (R.appendPosO w (fun _ => none) p) := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨(passOnR (wordPassage (R.refPassage laws) w) Z).submatrix (catEquiv w u') (catEquiv w v'), ?_⟩
  rw [R.selAtO_append_none_left laws]
  exact R.factor_tensor_id_left laws w g ℓ hc _ Z hZ

/-- **A vanishing of the readers passes a tensor product with an identity second map.** -/
theorem kill_sel_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (p : ℕ → Option ℕ)
    (h : R.selAtO laws v p * R.unitOf laws f ℓ.2.1 = 0) :
    R.selAtO laws (v ++ w) (R.appendPosO v p fun _ => none) * R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ = 0 := by
  rw [R.selAtO_append_none_right laws]
  exact R.kill_tensor_id_right laws f w ℓ hc _ h

/-- **A vanishing of the readers passes a tensor product with an identity first map.** -/
theorem kill_sel_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (p : ℕ → Option ℕ)
    (h : R.selAtO laws v' p * R.unitOf laws g ℓ.2.2 = 0) :
    R.selAtO laws (w ++ v') (R.appendPosO w (fun _ => none) p) *
      R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ = 0 := by
  rw [R.selAtO_append_none_left laws]
  exact R.kill_tensor_id_left laws w g ℓ hc _ h

/-- **The summed readers of the selected words absorb the readers at some of the positions of each.** -/
theorem selOn_mul_selAtO (laws : R.Laws) (v : List (Fin R.letters)) (P : SelOver R v → Prop) (o : ℕ → Option ℕ)
    (h : ∀ s, P s → SubPos v (R.posOf s.1) o) : R.selOn laws v P * R.selAtO laws v o = R.selOn laws v P := by
  simp only [selOn, Finset.sum_mul, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · exact R.selAt_mul_selAtO laws v _ o (h s hs)
  · rfl

/-- The selected words of five letters with the far letter at `sf` and the dual letter at `sd` are read at `sf` at
the first letter and at `sd` at the last. -/
theorem subPos_endSelP {y a b c y' : Fin R.letters} (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (s : SelOver R [y, a, b, c, y']) (hs : EndSelP y y' sf sd [y, a, b, c, y'] s) :
    SubPos [y, a, b, c, y'] (R.posOf s.1) (optPos [some sf.val, none, none, none, some sd.val]) := by
  obtain ⟨σ, hσ⟩ := hs
  have hlen : σ.length = 3 := by
    have h2 := congrArg List.length s.2
    rw [hσ] at h2
    simp at h2
    omega
  intro k hk
  rcases k with _ | _ | _ | _ | _ | k
  · right
    simp [optPos, RecordDatum.posOf, hσ]
  · left; rfl
  · left; rfl
  · left; rfl
  · right
    simp [optPos, RecordDatum.posOf, hσ, hlen]
  · simp only [List.length_cons, List.length_nil] at hk
    omega

end RecordDatum

/-! ## The gate shape -/

section Shape

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The leg of a strip on a letter**: `[r₂] → [y, r₂', y']`, the cup of `y y'`, then the strand `r₂` passing `y'`. -/
def legMidG {y y' r₂ r₂' : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) : Expr R.signature ([] ++ [r₂]) ([y] ++ [r₂', y']) :=
  Expr.comp (u := [] ++ [r₂]) (v := [y, y'] ++ [r₂]) (w := [y] ++ [r₂', y'])
    (Expr.tensor (u := []) (v := [y, y']) (u' := [r₂]) (v' := [r₂]) cup (Expr.id [r₂]))
    (Expr.tensor (u := [y]) (v := [y]) (u' := [y', r₂]) (v' := [r₂', y']) (Expr.id [y]) mid)

/-- **The first layer of the gate**: the leg of the strip on the middle strand beside the identities of the outer
strands, `[r₁, r₂, r₃] → [r₁, y, r₂', y', r₃]`. -/
def gateIn {y y' r₁ r₂ r₂' r₃ : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) :
    Expr R.signature ([r₁] ++ ([r₂] ++ [r₃])) ([r₁] ++ ([y, r₂', y'] ++ [r₃])) :=
  Expr.tensor (u := [r₁]) (v := [r₁]) (u' := [r₂] ++ [r₃]) (v' := [y, r₂', y'] ++ [r₃]) (Expr.id [r₁])
    (Expr.tensor (u := [r₂]) (v := [y, r₂', y']) (u' := [r₃]) (v' := [r₃]) (legMidG cup mid) (Expr.id [r₃]))

/-- **The second layer of the gate**: the outer strands passing the letter and its dual beside the identity of the
middle strand, `[r₁, y, r₂', y', r₃] → [y, r₁', r₂', r₃', y']`. -/
def gateOut {y y' r₁ r₁' r₂' r₃ r₃' : Fin R.letters} (lp : Expr R.signature [r₁, y] [y, r₁'])
    (rp : Expr R.signature [y', r₃] [r₃', y']) :
    Expr R.signature ([r₁, y] ++ ([r₂'] ++ [y', r₃])) ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) :=
  Expr.tensor (u := [r₁, y]) (v := [y, r₁']) (u' := [r₂'] ++ [y', r₃]) (v' := [r₂'] ++ [r₃', y']) lp
    (Expr.tensor (u := [r₂']) (v := [r₂']) (u' := [y', r₃]) (v' := [r₃', y']) (Expr.id [r₂']) rp)

/-- **The gate of a letter on a leg** (the shape of `gateY`, the strands on the two sides of the letter independent):
`[r₁, r₂, r₃] → [y, r₁', r₂', r₃', y']`. -/
def genGate {y y' r₁ r₁' r₂ r₂' r₃ r₃' : Fin R.letters} (lp : Expr R.signature [r₁, y] [y, r₁'])
    (cup : Expr R.signature [] [y, y']) (mid : Expr R.signature [y', r₂] [r₂', y'])
    (rp : Expr R.signature [y', r₃] [r₃', y']) :
    Expr R.signature ([r₁] ++ ([r₂] ++ [r₃])) ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) :=
  Expr.comp (u := [r₁] ++ ([r₂] ++ [r₃])) (v := [r₁] ++ ([y, r₂', y'] ++ [r₃]))
    (w := [y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (gateIn (r₁ := r₁) (r₃ := r₃) cup mid) (gateOut (r₂' := r₂') lp rp)

end Shape

/-! ## The range of the gate -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The leg covers the readers of the letter and its dual** (Lemma 13.23 at the leg): when the strand passing the
dual letter carries its reader at `j` and has a right inverse, and the readers of the cup word at `(i, j)` factor
through the cup, the readers of the leg at `(i, j)` factor through the leg. -/
theorem legMidG_range (laws : R.Laws) {y y' r₂ r₂' : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (ℓ : Expr.Labels R.Perms R.readerCount (legMidG cup mid))
    (hc : R.ConsistentNode laws (legMidG cup mid) ℓ) (hF : SymPlGH.Record.Direct.Forced R laws mid) (i j : ℕ)
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hWmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₂])
      (R.Reg × WordIdx R.letterDim [r₂', y']) L.K, R.unitOf laws mid ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [y, y']) L.K, R.selAtO laws [y, y'] (optPos [some i, some j]) *
        (R.unitOf laws cup ℓ' * Z) = R.selAtO laws [y, y'] (optPos [some i, some j])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim ([] ++ [r₂])) (R.Reg × WordIdx R.letterDim ([y] ++ [r₂', y'])) L.K,
      R.selAtO laws ([y] ++ [r₂', y']) (optPos [some i, none, some j]) * (R.unitOf laws (legMidG cup mid) ℓ * Z) =
        R.selAtO laws ([y] ++ [r₂', y']) (optPos [some i, none, some j]) := by
  have hcA := hc.1
  have hcB := hc.2.1
  set UA : Matrix (R.Reg × WordIdx R.letterDim [y, y', r₂]) (R.Reg × WordIdx R.letterDim [r₂]) L.K :=
    R.unitOf laws (Expr.tensor (u := []) (v := [y, y']) (u' := [r₂]) (v' := [r₂]) cup (Expr.id [r₂])) ℓ.2.1 with hUA
  set UB : Matrix (R.Reg × WordIdx R.letterDim [y, r₂', y']) (R.Reg × WordIdx R.letterDim [y, y', r₂]) L.K :=
    R.unitOf laws (Expr.tensor (u := [y]) (v := [y]) (u' := [y', r₂]) (v' := [r₂', y']) (Expr.id [y]) mid) ℓ.2.2
    with hUB
  have hsq : UB * R.selAtO laws [y, y', r₂] (optPos [some i, some j, none]) =
      R.selAtO laws [y, r₂', y'] (optPos [some i, none, some j]) * UB := by
    have S := R.unitOf_tensor_square laws (Expr.id [y]) mid ℓ.2.2 hcB
      (SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) mid hF _ hcB.2.1) (p := optPos [some i])
      (q := optPos [some i]) (p' := optPos [some j, none]) (q' := optPos [none, some j])
      (R.unitOf_id_square laws [y] _ hcB.1 _) (hmid _ hcB.2.1)
    rw [R.appendPosO_optPos [y] [some i] [some j, none] rfl, R.appendPosO_optPos [y] [some i] [none, some j] rfl] at S
    exact S
  have hW : ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y, y', r₂]) (R.Reg × WordIdx R.letterDim [y, r₂', y']) L.K,
      UB * W = 1 := by
    obtain ⟨Wm, hWm⟩ := hWmid _ hcB.2.1
    exact R.unitOf_tensor_rightInv laws (Expr.id [y]) mid ℓ.2.2 hcB 1 Wm
      (by rw [R.unitOf_id laws [y] _ hcB.1, Matrix.one_mul]) hWm
  have hA : ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [r₂]) (R.Reg × WordIdx R.letterDim [y, y', r₂]) L.K,
      R.selAtO laws [y, y', r₂] (optPos [some i, some j, none]) * (UA * Z) =
        R.selAtO laws [y, y', r₂] (optPos [some i, some j, none]) := by
    have S := R.exists_factor_sel_tensor_id_right laws cup [r₂] ℓ.2.1 hcA _ (hcup _ hcA.1)
    rw [show R.appendPosO [y, y'] (optPos [some i, some j]) (fun _ => none) = optPos [some i, some j, none] by
      funext k; rcases k with _ | _ | _ | k <;> simp [appendPosO, optPos]] at S
    exact S
  rw [show R.unitOf laws (legMidG cup mid) ℓ = _ from R.unitOf_comp laws _ _ ℓ hc]
  exact factor_comp_of_square UB UA _ _ hsq hW hA

/-- **The leg kills the readers of the letter and its dual at different slots** (Lemma 14.23 at the leg): when the
strand passing the dual letter carries its reader at `j` and the readers of the cup word at `(i, j)` kill the cup, the
readers of the leg at `(i, j)` kill the leg. -/
theorem legMidG_kill (laws : R.Laws) {y y' r₂ r₂' : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (ℓ : Expr.Labels R.Perms R.readerCount (legMidG cup mid))
    (hc : R.ConsistentNode laws (legMidG cup mid) ℓ) (hF : SymPlGH.Record.Direct.Forced R laws mid) (i j : ℕ)
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' →
      R.selAtO laws [y, y'] (optPos [some i, some j]) * R.unitOf laws cup ℓ' = 0) :
    R.selAtO laws ([y] ++ [r₂', y']) (optPos [some i, none, some j]) * R.unitOf laws (legMidG cup mid) ℓ = 0 := by
  have hcA := hc.1
  have hcB := hc.2.1
  set UA : Matrix (R.Reg × WordIdx R.letterDim [y, y', r₂]) (R.Reg × WordIdx R.letterDim [r₂]) L.K :=
    R.unitOf laws (Expr.tensor (u := []) (v := [y, y']) (u' := [r₂]) (v' := [r₂]) cup (Expr.id [r₂])) ℓ.2.1 with hUA
  set UB : Matrix (R.Reg × WordIdx R.letterDim [y, r₂', y']) (R.Reg × WordIdx R.letterDim [y, y', r₂]) L.K :=
    R.unitOf laws (Expr.tensor (u := [y]) (v := [y]) (u' := [y', r₂]) (v' := [r₂', y']) (Expr.id [y]) mid) ℓ.2.2
    with hUB
  have hsq : UB * R.selAtO laws [y, y', r₂] (optPos [some i, some j, none]) =
      R.selAtO laws [y, r₂', y'] (optPos [some i, none, some j]) * UB := by
    have S := R.unitOf_tensor_square laws (Expr.id [y]) mid ℓ.2.2 hcB
      (SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) mid hF _ hcB.2.1) (p := optPos [some i])
      (q := optPos [some i]) (p' := optPos [some j, none]) (q' := optPos [none, some j])
      (R.unitOf_id_square laws [y] _ hcB.1 _) (hmid _ hcB.2.1)
    rw [R.appendPosO_optPos [y] [some i] [some j, none] rfl, R.appendPosO_optPos [y] [some i] [none, some j] rfl] at S
    exact S
  have hA : R.selAtO laws [y, y', r₂] (optPos [some i, some j, none]) * UA = 0 := by
    have S := R.kill_sel_tensor_id_right laws cup [r₂] ℓ.2.1 hcA _ (hcup _ hcA.1)
    rw [show R.appendPosO [y, y'] (optPos [some i, some j]) (fun _ => none) = optPos [some i, some j, none] by
      funext k; rcases k with _ | _ | _ | k <;> simp [appendPosO, optPos]] at S
    exact S
  rw [show R.unitOf laws (legMidG cup mid) ℓ = _ from R.unitOf_comp laws _ _ ℓ hc]
  exact kill_comp_of_square UB UA _ _ hsq hA

/-- The optional positions of the gate input are `none`, `some i`, `none`, `some j`, `none`. -/
theorem appendPosO_gateIn {r₁ y r₂' y' : Fin R.letters} (i j : ℕ) :
    R.appendPosO [r₁] (fun _ => none) (R.appendPosO [y, r₂', y'] (optPos [some i, none, some j]) fun _ => none) =
      optPos [none, some i, none, some j, none] := by
  funext k; rcases k with _ | _ | _ | _ | _ | k <;> simp [appendPosO, optPos]

/-- **The first layer of the gate covers the readers of the letter and its dual.** -/
theorem gateIn_range (laws : R.Laws) {y y' r₁ r₂ r₂' r₃ : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (gateIn (r₁ := r₁) (r₃ := r₃) cup mid))
    (hc : R.ConsistentNode laws (gateIn cup mid) ℓ) (hF : SymPlGH.Record.Direct.Forced R laws mid) (i j : ℕ)
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hWmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₂])
      (R.Reg × WordIdx R.letterDim [r₂', y']) L.K, R.unitOf laws mid ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [y, y']) L.K, R.selAtO laws [y, y'] (optPos [some i, some j]) *
        (R.unitOf laws cup ℓ' * Z) = R.selAtO laws [y, y'] (optPos [some i, some j])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim ([r₁] ++ ([r₂] ++ [r₃])))
        (R.Reg × WordIdx R.letterDim ([r₁] ++ ([y, r₂', y'] ++ [r₃]))) L.K,
      R.selAtO laws ([r₁] ++ ([y, r₂', y'] ++ [r₃])) (optPos [none, some i, none, some j, none]) *
          (R.unitOf laws (gateIn cup mid) ℓ * Z) =
        R.selAtO laws ([r₁] ++ ([y, r₂', y'] ++ [r₃])) (optPos [none, some i, none, some j, none]) := by
  have h := R.exists_factor_sel_tensor_id_left laws [r₁] _ ℓ hc _
    (R.exists_factor_sel_tensor_id_right laws _ [r₃] ℓ.2.2 hc.2.1 _
      (R.legMidG_range laws cup mid ℓ.2.2.2.1 hc.2.1.1 hF i j hmid hWmid hcup))
  rw [R.appendPosO_gateIn i j] at h
  exact h

/-- **The first layer of the gate kills the readers of the letter and its dual at different slots.** -/
theorem gateIn_kill (laws : R.Laws) {y y' r₁ r₂ r₂' r₃ : Fin R.letters} (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (gateIn (r₁ := r₁) (r₃ := r₃) cup mid))
    (hc : R.ConsistentNode laws (gateIn cup mid) ℓ) (hF : SymPlGH.Record.Direct.Forced R laws mid) (i j : ℕ)
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' →
      R.selAtO laws [y, y'] (optPos [some i, some j]) * R.unitOf laws cup ℓ' = 0) :
    R.selAtO laws ([r₁] ++ ([y, r₂', y'] ++ [r₃])) (optPos [none, some i, none, some j, none]) *
      R.unitOf laws (gateIn cup mid) ℓ = 0 := by
  have h := R.kill_sel_tensor_id_left laws [r₁] _ ℓ hc _
    (R.kill_sel_tensor_id_right laws _ [r₃] ℓ.2.2 hc.2.1 _
      (R.legMidG_kill laws cup mid ℓ.2.2.2.1 hc.2.1.1 hF i j hmid hcup))
  rw [R.appendPosO_gateIn i j] at h
  exact h

/-- **The second layer of the gate carries the readers of the letter and its dual to the ends**
(Lemmas 14.34 and 14.37): the left strand carries the reader of the letter at `i` to the first
position, the right strand the reader of
the dual letter at `j` to the last. -/
theorem gateOut_square (laws : R.Laws) {y y' r₁ r₁' r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (gateOut (r₂' := r₂') lp rp))
    (hc : R.ConsistentNode laws (gateOut lp rp) ℓ) (hF : SymPlGH.Record.Direct.Forced R laws rp) (i j : ℕ)
    (hlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' →
      R.unitOf laws lp ℓ' * R.selAtO laws [r₁, y] (optPos [none, some i]) =
        R.selAtO laws [y, r₁'] (optPos [some i, none]) * R.unitOf laws lp ℓ')
    (hrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' →
      R.unitOf laws rp ℓ' * R.selAtO laws [y', r₃] (optPos [some j, none]) =
        R.selAtO laws [r₃', y'] (optPos [none, some j]) * R.unitOf laws rp ℓ') :
    R.unitOf laws (gateOut lp rp) ℓ * R.selAtO laws ([r₁, y] ++ ([r₂'] ++ [y', r₃]))
        (optPos [none, some i, none, some j, none]) =
      R.selAtO laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (optPos [some i, none, none, none, some j]) *
        R.unitOf laws (gateOut lp rp) ℓ := by
  have S1 := R.unitOf_tensor_square laws (Expr.id [r₂']) rp ℓ.2.2 hc.2.1
    (SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) rp hF _ hc.2.1.2.1)
    (p := fun _ => none) (q := fun _ => none) (p' := optPos [some j, none]) (q' := optPos [none, some j])
    (R.unitOf_none_square laws (Expr.id [r₂']) _) (hrp _ hc.2.1.2.1)
  have S := R.unitOf_tensor_square laws lp
    (Expr.tensor (u := [r₂']) (v := [r₂']) (u' := [y', r₃]) (v' := [r₃', y']) (Expr.id [r₂']) rp) ℓ hc
    (SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws)
      (Expr.tensor (u := [r₂']) (v := [r₂']) (u' := [y', r₃]) (v' := [r₃', y']) (Expr.id [r₂']) rp)
      ⟨trivial, hF⟩ _ hc.2.1)
    (p := optPos [none, some i]) (q := optPos [some i, none]) (hlp _ hc.1) S1
  rw [show R.appendPosO [r₁, y] (optPos [none, some i]) (R.appendPosO [r₂'] (fun _ => none) (optPos [some j, none]))
      = optPos [none, some i, none, some j, none] by
        funext k; rcases k with _ | _ | _ | _ | _ | k <;> simp [appendPosO, optPos],
    show R.appendPosO [y, r₁'] (optPos [some i, none]) (R.appendPosO [r₂'] (fun _ => none) (optPos [none, some j]))
      = optPos [some i, none, none, none, some j] by
        funext k; rcases k with _ | _ | _ | _ | _ | k <;> simp [appendPosO, optPos]] at S
  exact S

/-- **The second layer of the gate has a right inverse** when the two passing strands have. -/
theorem gateOut_rightInv (laws : R.Laws) {y y' r₁ r₁' r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (gateOut (r₂' := r₂') lp rp))
    (hc : R.ConsistentNode laws (gateOut lp rp) ℓ)
    (hWlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [r₁, y])
      (R.Reg × WordIdx R.letterDim [y, r₁']) L.K, R.unitOf laws lp ℓ' * W = 1)
    (hWrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₃])
      (R.Reg × WordIdx R.letterDim [r₃', y']) L.K, R.unitOf laws rp ℓ' * W = 1) :
    ∃ W : Matrix (R.Reg × WordIdx R.letterDim ([r₁, y] ++ ([r₂'] ++ [y', r₃])))
        (R.Reg × WordIdx R.letterDim ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) L.K,
      R.unitOf laws (gateOut lp rp) ℓ * W = 1 := by
  obtain ⟨Wl, hWl⟩ := hWlp _ hc.1
  obtain ⟨Wr, hWr⟩ := hWrp _ hc.2.1.2.1
  obtain ⟨W', hW'⟩ := R.unitOf_tensor_rightInv laws (Expr.id [r₂']) rp ℓ.2.2 hc.2.1 1 Wr
    (by rw [R.unitOf_id laws [r₂'] _ hc.2.1.1, Matrix.one_mul]) hWr
  exact R.unitOf_tensor_rightInv laws lp _ ℓ hc Wl W' hWl hW'

/-- **The gate covers the readers of the letter and its dual** (Lemmas 13.23 and 14.37): when the left strand carries
the reader of the letter at `i`, the middle and right strands carry the reader of the dual letter at `j`, the three
have right inverses and the readers of the cup word at `(i, j)` factor through the cup, the readers of the output of
the gate with the letter at `i` and the dual letter at `j` factor through the gate. -/
theorem genGate_range (laws : R.Laws) {y y' r₁ r₁' r₂ r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (genGate lp cup mid rp))
    (hc : R.ConsistentNode laws (genGate lp cup mid rp) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (genGate lp cup mid rp)) (i j : ℕ)
    (hlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' →
      R.unitOf laws lp ℓ' * R.selAtO laws [r₁, y] (optPos [none, some i]) =
        R.selAtO laws [y, r₁'] (optPos [some i, none]) * R.unitOf laws lp ℓ')
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' →
      R.unitOf laws rp ℓ' * R.selAtO laws [y', r₃] (optPos [some j, none]) =
        R.selAtO laws [r₃', y'] (optPos [none, some j]) * R.unitOf laws rp ℓ')
    (hWlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [r₁, y])
      (R.Reg × WordIdx R.letterDim [y, r₁']) L.K, R.unitOf laws lp ℓ' * W = 1)
    (hWmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₂])
      (R.Reg × WordIdx R.letterDim [r₂', y']) L.K, R.unitOf laws mid ℓ' * W = 1)
    (hWrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₃])
      (R.Reg × WordIdx R.letterDim [r₃', y']) L.K, R.unitOf laws rp ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [y, y']) L.K, R.selAtO laws [y, y'] (optPos [some i, some j]) *
        (R.unitOf laws cup ℓ' * Z) = R.selAtO laws [y, y'] (optPos [some i, some j])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim ([r₁] ++ ([r₂] ++ [r₃])))
        (R.Reg × WordIdx R.letterDim ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) L.K,
      R.selAtO laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (optPos [some i, none, none, none, some j]) *
          (R.unitOf laws (genGate lp cup mid rp) ℓ * Z) =
        R.selAtO laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (optPos [some i, none, none, none, some j]) := by
  obtain ⟨⟨-, ⟨-, -, hFmid⟩, -⟩, -, -, hFrp⟩ := hF
  rw [show R.unitOf laws (genGate lp cup mid rp) ℓ = _ from R.unitOf_comp laws _ _ ℓ hc]
  exact factor_comp_of_square _ _ _ _ (R.gateOut_square laws lp rp ℓ.2.2 hc.2.1 hFrp i j hlp hrp)
    (R.gateOut_rightInv laws lp rp ℓ.2.2 hc.2.1 hWlp hWrp)
    (R.gateIn_range laws cup mid ℓ.2.1 hc.1 hFmid i j hmid hWmid hcup)

/-- **The gate kills the readers of the letter and its dual at different slots** (Lemmas 14.23 and 14.37): when the
strands carry the readers as in `genGate_range` and the readers of the cup word at `(i, j)` kill the cup, the readers
of the output of the gate with the letter at `i` and the dual letter at `j` kill the gate. -/
theorem genGate_kill (laws : R.Laws) {y y' r₁ r₁' r₂ r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (genGate lp cup mid rp))
    (hc : R.ConsistentNode laws (genGate lp cup mid rp) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (genGate lp cup mid rp)) (i j : ℕ)
    (hlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' →
      R.unitOf laws lp ℓ' * R.selAtO laws [r₁, y] (optPos [none, some i]) =
        R.selAtO laws [y, r₁'] (optPos [some i, none]) * R.unitOf laws lp ℓ')
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some j, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some j]) * R.unitOf laws mid ℓ')
    (hrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' →
      R.unitOf laws rp ℓ' * R.selAtO laws [y', r₃] (optPos [some j, none]) =
        R.selAtO laws [r₃', y'] (optPos [none, some j]) * R.unitOf laws rp ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' →
      R.selAtO laws [y, y'] (optPos [some i, some j]) * R.unitOf laws cup ℓ' = 0) :
    R.selAtO laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (optPos [some i, none, none, none, some j]) *
      R.unitOf laws (genGate lp cup mid rp) ℓ = 0 := by
  obtain ⟨⟨-, ⟨-, -, hFmid⟩, -⟩, -, -, hFrp⟩ := hF
  rw [show R.unitOf laws (genGate lp cup mid rp) ℓ = _ from R.unitOf_comp laws _ _ ℓ hc]
  exact kill_comp_of_square _ _ _ _ (R.gateOut_square laws lp rp ℓ.2.2 hc.2.1 hFrp i j hlp hrp)
    (R.gateIn_kill laws cup mid ℓ.2.1 hc.1 hFmid i j hmid hcup)

/-- **The gate covers the readers, in the summed form** (Lemma 14.37): the summed readers of the selected words with
the letter at the slot `sf` and the dual letter at the slot `sd` factor through the gate, the hypothesis `hZ` of
`MultLines.compP_eq_zero_of_endRange`. -/
theorem genGate_selOn_range (laws : R.Laws) {y y' r₁ r₁' r₂ r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (genGate lp cup mid rp))
    (hc : R.ConsistentNode laws (genGate lp cup mid rp) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (genGate lp cup mid rp))
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' →
      R.unitOf laws lp ℓ' * R.selAtO laws [r₁, y] (optPos [none, some sf.val]) =
        R.selAtO laws [y, r₁'] (optPos [some sf.val, none]) * R.unitOf laws lp ℓ')
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some sd.val, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some sd.val]) * R.unitOf laws mid ℓ')
    (hrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' →
      R.unitOf laws rp ℓ' * R.selAtO laws [y', r₃] (optPos [some sd.val, none]) =
        R.selAtO laws [r₃', y'] (optPos [none, some sd.val]) * R.unitOf laws rp ℓ')
    (hWlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [r₁, y])
      (R.Reg × WordIdx R.letterDim [y, r₁']) L.K, R.unitOf laws lp ℓ' * W = 1)
    (hWmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₂])
      (R.Reg × WordIdx R.letterDim [r₂', y']) L.K, R.unitOf laws mid ℓ' * W = 1)
    (hWrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' → ∃ W : Matrix (R.Reg × WordIdx R.letterDim [y', r₃])
      (R.Reg × WordIdx R.letterDim [r₃', y']) L.K, R.unitOf laws rp ℓ' * W = 1)
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [])
      (R.Reg × WordIdx R.letterDim [y, y']) L.K, R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) *
        (R.unitOf laws cup ℓ' * Z) = R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val])) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim ([r₁] ++ ([r₂] ++ [r₃])))
        (R.Reg × WordIdx R.letterDim ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) L.K,
      R.selOn laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (EndSelP y y' sf sd ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) *
          (R.unitOf laws (genGate lp cup mid rp) ℓ * Z) =
        R.selOn laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (EndSelP y y' sf sd ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) := by
  obtain ⟨Z, hZ⟩ := R.genGate_range laws lp cup mid rp ℓ hc hF sf.val sd.val hlp hmid hrp hWlp hWmid hWrp hcup
  have hab := R.selOn_mul_selAtO laws _ (EndSelP y y' sf sd ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])))
    (optPos [some sf.val, none, none, none, some sd.val]) (fun s hs => R.subPos_endSelP sf sd s hs)
  refine ⟨Z, ?_⟩
  conv_lhs => rw [← hab]
  rw [Matrix.mul_assoc, hZ, hab]

/-- **The gate kills the summed readers at different slots** (Lemma 14.37): the vanishing of
`MultLines.compProgram_eq_zero_of_kill` at the gate. -/
theorem genGate_selOn_kill (laws : R.Laws) {y y' r₁ r₁' r₂ r₂' r₃ r₃' : Fin R.letters}
    (lp : Expr R.signature [r₁, y] [y, r₁']) (cup : Expr R.signature [] [y, y'])
    (mid : Expr R.signature [y', r₂] [r₂', y']) (rp : Expr R.signature [y', r₃] [r₃', y'])
    (ℓ : Expr.Labels R.Perms R.readerCount (genGate lp cup mid rp))
    (hc : R.ConsistentNode laws (genGate lp cup mid rp) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (genGate lp cup mid rp))
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hlp : ∀ ℓ', R.ConsistentNode laws lp ℓ' →
      R.unitOf laws lp ℓ' * R.selAtO laws [r₁, y] (optPos [none, some sf.val]) =
        R.selAtO laws [y, r₁'] (optPos [some sf.val, none]) * R.unitOf laws lp ℓ')
    (hmid : ∀ ℓ', R.ConsistentNode laws mid ℓ' →
      R.unitOf laws mid ℓ' * R.selAtO laws [y', r₂] (optPos [some sd.val, none]) =
        R.selAtO laws [r₂', y'] (optPos [none, some sd.val]) * R.unitOf laws mid ℓ')
    (hrp : ∀ ℓ', R.ConsistentNode laws rp ℓ' →
      R.unitOf laws rp ℓ' * R.selAtO laws [y', r₃] (optPos [some sd.val, none]) =
        R.selAtO laws [r₃', y'] (optPos [none, some sd.val]) * R.unitOf laws rp ℓ')
    (hcup : ∀ ℓ', R.ConsistentNode laws cup ℓ' →
      R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) * R.unitOf laws cup ℓ' = 0) :
    R.selOn laws ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])) (EndSelP y y' sf sd ([y, r₁'] ++ ([r₂'] ++ [r₃', y']))) *
      R.unitOf laws (genGate lp cup mid rp) ℓ = 0 := by
  have hab := R.selOn_mul_selAtO laws _ (EndSelP y y' sf sd ([y, r₁'] ++ ([r₂'] ++ [r₃', y'])))
    (optPos [some sf.val, none, none, none, some sd.val]) (fun s hs => R.subPos_endSelP sf sd s hs)
  rw [← hab, Matrix.mul_assoc, R.genGate_kill laws lp cup mid rp ℓ hc hF sf.val sd.val hlp hmid hrp hcup,
    Matrix.mul_zero]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
