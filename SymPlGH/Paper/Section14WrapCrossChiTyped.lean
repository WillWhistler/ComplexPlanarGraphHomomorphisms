module

public import SymPlGH.Paper.Section14WrapCrossChiWord
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesTyped

/-!
# The typed crossings of the colour wires with a whole string (Lemma 14.51)

At a right lift `κ`, the colour letters having the trivial permutation and the permutations of a string `Y` and of its
dual `Yd` being inverse, the typed image of the bent crossing `crossPinvXW rc E rk` of a whole string is the bent
crossing of the typed pieces (`exists_sigma_typedImage_crossPinvXW`), the string typed from the lift before it and its
dual from `κ`; the typed colour passing the string is `crossRightXW` of the typed bent crossing
(`sigma_typedImage_crossRightXW`), and the typed crossings of a string crossing the branch are `chiGXW` of the typed
colour and dual colour passing it (`sigma_typedImage_chiGXW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedWord

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The bent crossing of a whole string is untwisted when its pieces are. -/
theorem untwisted_crossPinvXW {Y Yd : List (Fin n)} {c c₁ : Fin n} {rc : OExpr S [] (Y ++ Yd)}
    {E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd)} {rk : OExpr S (Yd ++ Y) []} (hrc : Expr.Untwisted T.σ rc)
    (hE : Expr.Untwisted T.σ E) (hrk : Expr.Untwisted T.σ rk) : Expr.Untwisted T.σ (crossPinvXW rc E rk) :=
  ⟨⟨hrc, trivial, trivial⟩, (untwisted_castSource _ _).mpr ⟨⟨trivial, hE, trivial⟩,
    (untwisted_castSource _ _).mpr ⟨trivial, trivial, hrk⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **The typed bent crossing of a whole string** (Lemma 14.51): at the right lift `κ`, the colour letters having the
trivial permutation and the permutations of the string `Y` and of its dual `Yd` being inverse, the typed image of
`crossPinvXW rc E rk` is `crossPinvXW` of the typed pieces: the cup and the crossing at the lift before `Y`, the cap at
`κ`; the string typed from the lift before it, its dual from `κ`. -/
theorem exists_sigma_typedImage_crossPinvXW {Y Yd : List (Fin n)} {c c₁ : Fin n} (rc : OExpr S [] (Y ++ Yd))
    (E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) []) (κ : H) (hc : T.σ c = 1) (hc₁ : T.σ c₁ = 1)
    (hY : wordPerm T.σ Yd * wordPerm T.σ Y = 1) (hrc : Expr.Untwisted T.σ rc) (hE : Expr.Untwisted T.σ E)
    (hrk : Expr.Untwisted T.σ rk) :
    ∃ (rcS : OExpr R.signature [] (T.word Y (leftLift T.σ Y κ) ++ T.word Yd κ))
      (ES : OExpr R.signature (T.word Yd κ ++ [T.lo (leftLift T.σ Y κ) c]) ([T.lo κ c₁] ++ T.word Yd κ))
      (rkS : OExpr R.signature (T.word Yd κ ++ T.word Y (leftLift T.σ Y κ)) []),
      (⟨_, _, rcS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ Y κ) rc hrc⟩ ∧
        (⟨_, _, ES⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ Y κ) E hE⟩ ∧
        (⟨_, _, rkS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ rk hrk⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossPinvXW rc E rk) (untwisted_crossPinvXW hrc hE hrk)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossPinvXW rcS ES rkS⟩ := by
  have hY' : wordPerm T.σ Y * wordPerm T.σ Yd = 1 := by
    rw [eq_inv_of_mul_eq_one_left hY, mul_inv_cancel]
  have hYd : wordPerm T.σ Yd = (wordPerm T.σ Y)⁻¹ := eq_inv_of_mul_eq_one_left hY
  have lc : ∀ ρ : H, leftLift T.σ [c] ρ = ρ := fun ρ => by simp [leftLift, hc]
  have lc₁ : ∀ ρ : H, leftLift T.σ [c₁] ρ = ρ := fun ρ => by simp [leftLift, hc₁]
  have hκ : leftLift T.σ Yd (leftLift T.σ Y κ) = κ := by
    rw [show leftLift T.σ Yd (leftLift T.σ Y κ) = (wordPerm T.σ Yd)⁻¹ * leftLift T.σ Y κ from rfl, hYd, inv_inv,
      wordPerm_mul_leftLift]
  have wrc : T.word (Y ++ Yd) (leftLift T.σ (Y ++ Yd) (leftLift T.σ Y κ)) =
      T.word Y (leftLift T.σ Y κ) ++ T.word Yd κ := by
    rw [leftLift_append, show leftLift T.σ Yd (leftLift T.σ Y κ) = (wordPerm T.σ Yd)⁻¹ * leftLift T.σ Y κ from rfl,
      hYd, inv_inv, wordPerm_mul_leftLift, T.word_append, wordPerm_mul_leftLift]
  have wEi : T.word (Yd ++ [c]) (leftLift T.σ (Yd ++ [c]) (leftLift T.σ Y κ)) =
      T.word Yd κ ++ [T.lo (leftLift T.σ Y κ) c] := by
    rw [leftLift_append, lc, show leftLift T.σ Yd (leftLift T.σ Y κ) = (wordPerm T.σ Yd)⁻¹ * leftLift T.σ Y κ from rfl,
      hYd, inv_inv, wordPerm_mul_leftLift, T.word_append, hYd]
    simp [LiftedLetters.word, leftLift]
  have wEo : T.word ([c₁] ++ Yd) (leftLift T.σ ([c₁] ++ Yd) (leftLift T.σ Y κ)) = [T.lo κ c₁] ++ T.word Yd κ := by
    rw [leftLift_append, show leftLift T.σ Yd (leftLift T.σ Y κ) = (wordPerm T.σ Yd)⁻¹ * leftLift T.σ Y κ from rfl,
      hYd, inv_inv, wordPerm_mul_leftLift, lc₁, T.word_append]
    simp [LiftedLetters.word, hc₁]
  have wrk : T.word (Yd ++ Y) (leftLift T.σ (Yd ++ Y) κ) = T.word Yd κ ++ T.word Y (leftLift T.σ Y κ) := by
    rw [leftLift_append, show leftLift T.σ Yd (leftLift T.σ Y κ) = (wordPerm T.σ Yd)⁻¹ * leftLift T.σ Y κ from rfl,
      hYd, inv_inv, wordPerm_mul_leftLift, T.word_append, hYd]
    rfl
  refine ⟨castTarget wrc (LiftedLetters.typedImage I (leftLift T.σ Y κ) rc hrc),
    castSource wEi (castTarget wEo (LiftedLetters.typedImage I (leftLift T.σ Y κ) E hE)),
    castSource wrk (LiftedLetters.typedImage I κ rk hrk), Record.Direct.sigma_castTarget _ _,
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _),
    Record.Direct.sigma_castSource _ _, ?_⟩
  unfold crossPinvXW
  refine sigma_comp ((sigma_typedImage_tensor I κ rc (Expr.tensor (Expr.id [c]) (Expr.id Y)) ⟨hrc, trivial, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I (by rw [leftLift_append, lc]) rc hrc).trans
      (Record.Direct.sigma_castTarget wrc _).symm)
      ((sigma_typedImage_tensor I κ (Expr.id [c]) (Expr.id Y) ⟨trivial, trivial⟩).trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc])) (sigma_id rfl))))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨⟨trivial, hE, trivial⟩, (untwisted_castSource _ _).mpr ⟨trivial, trivial, hrk⟩⟩
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id Y) (Expr.tensor E (Expr.id Y)) ⟨trivial, hE, trivial⟩).trans
    (sigma_tensor (sigma_id ?_)
      ((sigma_typedImage_tensor I κ E (Expr.id Y) ⟨hE, trivial⟩).trans (sigma_tensor
        ((Record.Direct.sigma_castSource wEi _).trans (Record.Direct.sigma_castTarget wEo _)).symm
        (sigma_id rfl))))) ?_
  · rw [leftLift_append, leftLift_append, hκ, lc₁]
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨trivial, trivial, hrk⟩
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ (Expr.id Y) (Expr.tensor (Expr.id [c₁]) rk) ⟨trivial, trivial, hrk⟩).trans
    (sigma_tensor (sigma_id ?_) ((sigma_typedImage_tensor I κ (Expr.id [c₁]) rk ⟨trivial, hrk⟩).trans
      (sigma_tensor (sigma_id ?_) (Record.Direct.sigma_castSource wrk _).symm)))
  · rw [show leftLift T.σ ([c₁] ++ []) κ = κ by simp [leftLift, hc₁]]
  · simp [LiftedLetters.word, leftLift, hc₁]

/-- The colour passing a whole string from its left is untwisted when its bent crossing is. -/
theorem untwisted_crossRightXW {Y : List (Fin n)} {c c₁ : Fin n} {pinv : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))}
    (hp : Expr.Untwisted T.σ pinv) : Expr.Untwisted T.σ (crossRightXW pinv) :=
  ⟨⟨hp, trivial⟩, (untwisted_castSource _ _).mpr ⟨trivial, trivial⟩⟩

set_option maxHeartbeats 2000000 in
/-- **The typed colour passing a whole string from its left** (Lemma 14.51): at the right lift `κ`, the colour letters
having the trivial permutation, the typed image of `crossRightXW pinv` is `crossRightXW` of the typed bent crossing. -/
theorem sigma_typedImage_crossRightXW {Y : List (Fin n)} {c c₁ : Fin n}
    (pinv : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))) (κ : H) (hc : T.σ c = 1) (hc₁ : T.σ c₁ = 1)
    (hp : Expr.Untwisted T.σ pinv) :
    ∃ pinvS : OExpr R.signature ([] ++ ([T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ)))
        (T.word Y (leftLift T.σ Y κ) ++ ([T.lo κ c₁] ++ [])),
      (⟨_, _, pinvS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ pinv hp⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossRightXW pinv) (untwisted_crossRightXW hp)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossRightXW pinvS⟩ := by
  have wi : T.word ([] ++ ([c] ++ Y)) (leftLift T.σ ([] ++ ([c] ++ Y)) κ) =
      [] ++ ([T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ)) := by
    rw [List.nil_append, List.nil_append, leftLift_append, T.word_append]
    simp [LiftedLetters.word, leftLift, hc]
  have wo : T.word (Y ++ ([c₁] ++ [])) (leftLift T.σ (Y ++ ([c₁] ++ [])) κ) =
      T.word Y (leftLift T.σ Y κ) ++ ([T.lo κ c₁] ++ []) := by
    rw [List.append_nil, leftLift_append, show leftLift T.σ [c₁] κ = κ by simp [leftLift, hc₁], T.word_append,
      wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  refine ⟨castSource wi (castTarget wo (LiftedLetters.typedImage I κ pinv hp)),
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _), ?_⟩
  unfold crossRightXW
  refine sigma_comp ((sigma_typedImage_tensor I κ pinv (Expr.id []) ⟨hp, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I (by simp) pinv hp).trans
      ((Record.Direct.sigma_castSource wi _).trans (Record.Direct.sigma_castTarget wo _)).symm) (sigma_id rfl))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ (by exact ⟨trivial, trivial⟩)).trans ?_
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ (Expr.id Y) (Expr.id [c₁]) ⟨trivial, trivial⟩).trans
    (sigma_tensor (sigma_id ?_) (sigma_id (by simp [LiftedLetters.word, leftLift, hc₁])))
  rw [show leftLift T.σ [c₁] κ = κ by simp [leftLift, hc₁]]

/-- The crossings of a whole string crossing the branch are untwisted when the colour and the dual colour passing it
are. -/
theorem untwisted_chiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n} {XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])}
    {XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁]))}
    {h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁])}
    {h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])}
    (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD) : Expr.Untwisted T.σ (chiGXW XR XD h₁ h₂) :=
  ⟨⟨⟨trivial, trivial⟩, hR⟩, (untwisted_castSource _ _).mpr ⟨⟨trivial, hR, trivial⟩,
    (untwisted_castSource _ _).mpr ⟨hD, trivial, trivial⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **The typed crossings of a whole string crossing the branch** (Lemma 14.51): at the right lift `κ`, the colour
letters having the trivial permutation, the typed image of `chiGXW XR XD` is `chiGXW` of the typed colour and dual
colour passing the string, both at `κ`. -/
theorem sigma_typedImage_chiGXW {Y : List (Fin n)} {c₀ c₁ c'₀ c'₁ : Fin n}
    (XR : OExpr S (([] ++ ([c₀] ++ Y)) ++ []) (Y ++ [c₁])) (XD : OExpr S ([c'₀] ++ (Y ++ [])) ([] ++ (Y ++ [c'₁])))
    (h₁ : [c'₀] ++ ((([] ++ ([c₀] ++ Y)) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ (Y ++ [c₁]))
    (h₂ : ([c'₀] ++ (Y ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ ((Y ++ [c₁]) ++ [c₁])) (κ : H)
    (hc₀ : T.σ c₀ = 1) (hc₁ : T.σ c₁ = 1) (hc'₀ : T.σ c'₀ = 1) (hc'₁ : T.σ c'₁ = 1)
    (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD) :
    ∃ (XRS : OExpr R.signature (([] ++ ([T.lo (leftLift T.σ Y κ) c₀] ++ T.word Y (leftLift T.σ Y κ))) ++ [])
        (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]))
      (XDS : OExpr R.signature ([T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ []))
        ([] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c'₁])))
      (h₁' : [T.lo (leftLift T.σ Y κ) c'₀] ++ ((([] ++ ([T.lo (leftLift T.σ Y κ) c₀] ++ T.word Y (leftLift T.σ Y κ))) ++
          []) ++ [T.lo κ c₁]) =
        ([T.lo (leftLift T.σ Y κ) c'₀] ++ [T.lo (leftLift T.σ Y κ) c₀]) ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]))
      (h₂' : ([T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ [])) ++ ([T.lo κ c₁] ++ [T.lo κ c₁]) =
        [T.lo (leftLift T.σ Y κ) c'₀] ++ ((T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁]) ++ [T.lo κ c₁])),
      (⟨_, _, XRS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (chiGXW XR XD h₁ h₂) (untwisted_chiGXW hR hD)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, chiGXW XRS XDS h₁' h₂'⟩ := by
  have l1 : ∀ (b : Fin n), T.σ b = 1 → ∀ ρ : H, leftLift T.σ [b] ρ = ρ := fun b hb ρ => by simp [leftLift, hb]
  have wRi : T.word (([] ++ ([c₀] ++ Y)) ++ []) (leftLift T.σ (([] ++ ([c₀] ++ Y)) ++ []) κ) =
      ([] ++ ([T.lo (leftLift T.σ Y κ) c₀] ++ T.word Y (leftLift T.σ Y κ))) ++ [] := by
    rw [List.append_nil, List.append_nil, List.nil_append, List.nil_append, leftLift_append, T.word_append]
    simp [LiftedLetters.word, leftLift, hc₀]
  have wRo : T.word (Y ++ [c₁]) (leftLift T.σ (Y ++ [c₁]) κ) = T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c₁] := by
    rw [leftLift_append, l1 c₁ hc₁, T.word_append, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  have wDi : T.word ([c'₀] ++ (Y ++ [])) (leftLift T.σ ([c'₀] ++ (Y ++ [])) κ) =
      [T.lo (leftLift T.σ Y κ) c'₀] ++ (T.word Y (leftLift T.σ Y κ) ++ []) := by
    rw [List.append_nil, List.append_nil, leftLift_append, T.word_append]
    simp [LiftedLetters.word, leftLift, hc'₀]
  have wDo : T.word ([] ++ (Y ++ [c'₁])) (leftLift T.σ ([] ++ (Y ++ [c'₁])) κ) =
      [] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c'₁]) := by
    rw [List.nil_append, List.nil_append, leftLift_append, l1 c'₁ hc'₁, T.word_append, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  refine ⟨castSource wRi (castTarget wRo (LiftedLetters.typedImage I κ XR hR)),
    castSource wDi (castTarget wDo (LiftedLetters.typedImage I κ XD hD)), by simp, by simp,
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _),
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _), ?_⟩
  unfold chiGXW
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR
    ⟨⟨trivial, trivial⟩, hR⟩).trans (sigma_tensor ((sigma_typedImage_tensor I _ (Expr.id [c'₀]) (Expr.id [c₀])
      ⟨trivial, trivial⟩).trans (sigma_tensor (sigma_id ?_) (sigma_id ?_)))
      ((Record.Direct.sigma_castSource wRi _).trans (Record.Direct.sigma_castTarget wRo _)).symm)) ?_
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  refine (sigma_typedImage_castSource' I κ _ _ _ (by exact ⟨⟨trivial, hR, trivial⟩,
    (untwisted_castSource _ _).mpr ⟨hD, trivial, trivial⟩⟩)).trans ?_
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁]))
    ⟨trivial, hR, trivial⟩).trans (sigma_tensor (sigma_id ?_)
      ((sigma_typedImage_tensor I κ XR (Expr.id [c₁]) ⟨hR, trivial⟩).trans (sigma_tensor
        ((sigma_typedImage_lift_congr I (l1 c₁ hc₁ κ) XR hR).trans
          ((Record.Direct.sigma_castSource wRi _).trans (Record.Direct.sigma_castTarget wRo _)).symm)
        (sigma_id ?_))))) ?_
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  refine (sigma_typedImage_castSource' I κ _ _ _ (by exact ⟨hD, trivial, trivial⟩)).trans ?_
  refine Eq.trans ?_ (Record.Direct.sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁])) ⟨hD, trivial, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I (by simp [leftLift, hc₁]) XD hD).trans
      ((Record.Direct.sigma_castSource wDi _).trans (Record.Direct.sigma_castTarget wDo _)).symm)
      ((sigma_typedImage_tensor I κ (Expr.id [c₁]) (Expr.id [c₁]) ⟨trivial, trivial⟩).trans
        (sigma_tensor (sigma_id ?_) (sigma_id ?_))))
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]
  · simp only [leftLift_append, l1 c₀ hc₀, l1 c₁ hc₁, l1 c'₀ hc'₀, l1 c'₁ hc'₁]
    simp [LiftedLetters.word, leftLift, hc₀, hc₁, hc'₀, hc'₁]

end TypedWord

end SymPlGH.Paper.Section14Record
