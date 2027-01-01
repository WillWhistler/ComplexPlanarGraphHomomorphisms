module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand

/-!
# The typed images of the crossings of a wrap by one letter (Lemma 14.51)

At the typed datum of `D⁺` the expansions of the crossings of a wrap by one letter `x` (the bent crossing
`crossPinvX`, the colour passing the letter from either side `crossRightX`, `crossLeftX`, the dual colour passing it
`crossDualX`, and their composites `chiX`, `sideChiX`) are read at a right lift `κ`. The colour letters have the trivial
permutation and the dual letter the inverse one, so the typed image of each shape is the same shape on the typed
letters, its pieces retyped to shared letters: the letter at `s⁻¹ κ`, its dual at `κ`, with `s` the permutation of the
letter (`exists_sigma_typedImage_crossPinvX` and the following). The shapes are untwisted when their pieces are
(`untwisted_crossPinvX` and the following).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section GShapes

variable {n : ℕ} {S : CouponSignature n}

/-- **The dual colour passing a one-letter port, with the dual colour at two letters**: `crossDualX` with the dual
colour `c'₀` at the input and `c'₁` at the output (the typed dual colour at the two lifts). -/
def crossDualGX {a c c₁ c'₀ c'₁ : Fin n} (cA : OExpr S [] [c₁, c'₁]) (L : OExpr S ([] ++ [a, c₁]) ([c] ++ [a]))
    (kA : OExpr S [c'₀, c] []) : OExpr S ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁])) :=
  Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor (Expr.id [a]) cA))
    (castSource (rfl : [c'₀] ++ (([] ++ [a, c₁]) ++ [c'₁]) = [c'₀] ++ ([a] ++ [c₁, c'₁]))
      (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor L (Expr.id [c'₁])))
        (castSource (rfl : [c'₀, c] ++ ([a] ++ [c'₁]) = [c'₀] ++ (([c] ++ [a]) ++ [c'₁]))
          (Expr.tensor kA (Expr.tensor (Expr.id [a]) (Expr.id [c'₁]))))))

theorem crossDualX_eq_GX {a c c₁ c' : Fin n} (cA : OExpr S [] [c₁, c']) (L : OExpr S ([] ++ [a, c₁]) ([c] ++ [a]))
    (kA : OExpr S [c', c] []) : crossDualX cA L kA = crossDualGX cA L kA := rfl

/-- **The crossings of a string of one letter crossing the branch, with the colours at two letters each**: `chiX` with
the colour and the dual colour `c₀`, `c'₀` at the input and `c₁`, `c'₁` at the output. -/
def chiGX {a c₀ c₁ c'₀ c'₁ : Fin n} (XR : OExpr S (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))) :
    OExpr S (([c'₀] ++ [c₀]) ++ (([] ++ ([c₀] ++ [a])) ++ [])) (([] ++ ([a] ++ [c'₁])) ++ ([c₁] ++ [c₁])) :=
  Expr.comp (Expr.tensor (Expr.tensor (Expr.id [c'₀]) (Expr.id [c₀])) XR)
    (castSource (rfl : [c'₀] ++ ((([] ++ ([c₀] ++ [a])) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ ([a] ++ [c₁]))
      (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁])))
        (castSource (rfl : ([c'₀] ++ ([a] ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ (([a] ++ [c₁]) ++ [c₁]))
          (Expr.tensor XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁]))))))

theorem chiX_eq_GX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) : chiX XR XD = chiGX XR XD := rfl

/-- **The crossings of the colour wires of one side, with the colours at two letters each**: `sideChiX` with the
colour and the dual colour `c₀`, `c'₀` at the input and `c₁`, `c'₁` at the output. -/
def sideChiGX {a c₀ c₁ c'₀ c'₁ : Fin n} (XR : OExpr S (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁]))
    (XD : OExpr S ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))) :
    OExpr S ([c'₀] ++ (([] ++ ([c₀] ++ [a])) ++ [])) (([] ++ ([a] ++ [c'₁])) ++ [c₁]) :=
  Expr.comp (Expr.tensor (Expr.id [c'₀]) XR)
    (castSource (rfl : ([c'₀] ++ ([a] ++ [])) ++ [c₁] = [c'₀] ++ ([a] ++ [c₁]))
      (Expr.tensor XD (Expr.id [c₁])))

theorem sideChiX_eq_GX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) : sideChiX XR XD = sideChiGX XR XD := rfl

end GShapes

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The typed image of an expression retyped at its source, with its words. -/
theorem sigma_typedImage_castSource' (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) (h' : Expr.Untwisted T.σ e) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castSource hu e) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e h'⟩ := by
  subst hu
  rfl

/-- **The bent crossing is untwisted** when its cup, crossing and cap are. -/
theorem untwisted_crossPinvX {a a' c c₁ : Fin n} {rc : OExpr S [] [a, a']} {E : OExpr S [a', c] [c₁, a']}
    {rk : OExpr S [a', a] []} (hrc : Expr.Untwisted T.σ rc) (hE : Expr.Untwisted T.σ E)
    (hrk : Expr.Untwisted T.σ rk) : Expr.Untwisted T.σ (crossPinvX rc E rk) :=
  ⟨⟨hrc, trivial, trivial⟩, ⟨trivial, hE, trivial⟩, trivial, trivial, hrk⟩

set_option linter.unusedSimpArgs false in
/-- **The typed bent crossing is a bent crossing** on the typed letters (Lemma 14.51): at the right lift `κ`, the colour
letters having the trivial permutation and the dual letter the inverse one, the typed image of `crossPinvX rc E rk`
is `crossPinvX` of the typed cup, crossing and cap, the letter at `s⁻¹ κ`, the dual letter at `κ`, the input colour at
`s⁻¹ κ` and the output colour at `κ`. -/
theorem exists_sigma_typedImage_crossPinvX {a a' c c₁ : Fin n} (rc : OExpr S [] [a, a']) (E : OExpr S [a', c] [c₁, a'])
    (rk : OExpr S [a', a] []) (κ : H) (hc : T.σ c = 1) (hc₁ : T.σ c₁ = 1) (hmate : T.σ a' = (T.σ a)⁻¹)
    (hrc : Expr.Untwisted T.σ rc) (hE : Expr.Untwisted T.σ E) (hrk : Expr.Untwisted T.σ rk)
    {aT a'T cT c₁T : Fin R.letters} (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT) (ha' : T.lo κ a' = a'T)
    (hcT : T.lo ((T.σ a)⁻¹ * κ) c = cT) (hc₁T : T.lo κ c₁ = c₁T) :
    ∃ (rcS : OExpr R.signature [] [aT, a'T]) (ES : OExpr R.signature [a'T, cT] [c₁T, a'T])
      (rkS : OExpr R.signature [a'T, aT] []),
      (⟨_, _, rcS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ ([c] ++ [a]) κ) rc hrc⟩ ∧
        (⟨_, _, ES⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [a] κ) E hE⟩ ∧
        (⟨_, _, rkS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ rk hrk⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossPinvX rc E rk) (untwisted_crossPinvX hrc hE hrk)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossPinvX rcS ES rkS⟩ := by
  have wc : T.word [a, a'] (leftLift T.σ [a, a'] (leftLift T.σ ([c] ++ [a]) κ)) = [aT, a'T] := by
    rw [← ha, ← ha']
    simp [LiftedLetters.word, leftLift, hc, hmate]
  have wEi : T.word [a', c] (leftLift T.σ [a', c] (leftLift T.σ [a] κ)) = [a'T, cT] := by
    rw [← ha', ← hcT]
    simp [LiftedLetters.word, leftLift, hc, hmate]
  have wEo : T.word [c₁, a'] (leftLift T.σ [c₁, a'] (leftLift T.σ [a] κ)) = [c₁T, a'T] := by
    rw [← ha', ← hc₁T]
    simp [LiftedLetters.word, leftLift, hc₁, hmate]
  have wk : T.word [a', a] (leftLift T.σ [a', a] κ) = [a'T, aT] := by
    rw [← ha', ← ha]
    simp [LiftedLetters.word, leftLift, hmate]
  refine ⟨castTarget wc (LiftedLetters.typedImage I (leftLift T.σ ([c] ++ [a]) κ) rc hrc),
    castSource wEi (castTarget wEo (LiftedLetters.typedImage I (leftLift T.σ [a] κ) E hE)),
    castSource wk (LiftedLetters.typedImage I κ rk hrk), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castSource _ _, ?_⟩
  have hA := (sigma_typedImage_tensor I κ rc (Expr.tensor (Expr.id [c]) (Expr.id [a])) ⟨hrc, trivial, trivial⟩).trans
    (sigma_tensor (sigma_castTarget wc _).symm
      ((sigma_typedImage_tensor I κ (Expr.id [c]) (Expr.id [a]) ⟨trivial, trivial⟩).trans
        (sigma_tensor (sigma_id (w' := [cT]) ?_) (sigma_id (w' := [aT]) ?_))))
  have hB := (sigma_typedImage_tensor I κ (Expr.id [a]) (Expr.tensor E (Expr.id [a])) ⟨trivial, hE, trivial⟩).trans
    (sigma_tensor (sigma_id (w' := [aT]) ?_)
      ((sigma_typedImage_tensor I κ E (Expr.id [a]) ⟨hE, trivial⟩).trans (sigma_tensor
        ((sigma_castSource wEi _).trans (sigma_castTarget wEo _)).symm (sigma_id (w' := [aT]) ?_))))
  have hC := (sigma_typedImage_tensor I κ (Expr.id [c₁]) rk ⟨trivial, hrk⟩).trans
    (sigma_tensor (sigma_id (w' := [c₁T]) ?_) (sigma_castSource wk _).symm)
  have hC' := (sigma_typedImage_tensor I κ (Expr.id [a]) (Expr.tensor (Expr.id [c₁]) rk)
    ⟨trivial, trivial, hrk⟩).trans (sigma_tensor (sigma_id (w' := [aT]) ?_) hC)
  unfold crossPinvX
  refine sigma_comp hA ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨⟨trivial, hE, trivial⟩, trivial, trivial, hrk⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  refine sigma_comp hB ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨trivial, trivial, hrk⟩
  exact hC'.trans (sigma_castSource _ _).symm
  all_goals first
    | (rw [← hcT]; simp [LiftedLetters.word, leftLift, hc, hc₁, hmate])
    | (rw [← ha]; simp [LiftedLetters.word, leftLift, hc, hc₁, hmate])
    | (rw [← hc₁T]; simp [LiftedLetters.word, leftLift, hc, hc₁, hmate])

/-- The colour passing a one-letter port from its left is untwisted when its bent crossing is. -/
theorem untwisted_crossRightX {a c c₁ : Fin n} {pinv : OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ []))}
    (hp : Expr.Untwisted T.σ pinv) : Expr.Untwisted T.σ (crossRightX pinv) :=
  ⟨⟨hp, trivial⟩, trivial, trivial⟩

/-- The colour passing a one-letter port from its right is untwisted when its crossing is. -/
theorem untwisted_crossLeftX {a c c₁ : Fin n} {E : OExpr S [a, c] [c₁, a]} (hE : Expr.Untwisted T.σ E) :
    Expr.Untwisted T.σ (crossLeftX E) :=
  ⟨⟨trivial, hE⟩, trivial, trivial⟩

/-- The dual colour passing a one-letter port is untwisted when its cup, crossing and cap are. -/
theorem untwisted_crossDualGX {a c c₁ c'₀ c'₁ : Fin n} {cA : OExpr S [] [c₁, c'₁]}
    {Lx : OExpr S ([] ++ [a, c₁]) ([c] ++ [a])} {kA : OExpr S [c'₀, c] []} (hcA : Expr.Untwisted T.σ cA)
    (hL : Expr.Untwisted T.σ Lx) (hkA : Expr.Untwisted T.σ kA) : Expr.Untwisted T.σ (crossDualGX cA Lx kA) :=
  ⟨⟨trivial, trivial, hcA⟩, ⟨trivial, hL, trivial⟩, hkA, trivial, trivial⟩

/-- The crossings of a string crossing the branch are untwisted when its two passages are. -/
theorem untwisted_chiGX {a c₀ c₁ c'₀ c'₁ : Fin n} {XR : OExpr S (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr S ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (hR : Expr.Untwisted T.σ XR)
    (hD : Expr.Untwisted T.σ XD) : Expr.Untwisted T.σ (chiGX XR XD) :=
  ⟨⟨⟨trivial, trivial⟩, hR⟩, ⟨trivial, hR, trivial⟩, hD, trivial, trivial⟩

/-- The crossings of the colour wires of a side are untwisted when its two passages are. -/
theorem untwisted_sideChiGX {a c₀ c₁ c'₀ c'₁ : Fin n} {XR : OExpr S (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr S ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (hR : Expr.Untwisted T.σ XR)
    (hD : Expr.Untwisted T.σ XD) : Expr.Untwisted T.σ (sideChiGX XR XD) :=
  ⟨⟨trivial, hR⟩, hD, trivial⟩

set_option linter.unusedSimpArgs false in
/-- **The typed colour passing a one-letter port from its left** (Lemma 14.51): at the right lift `κ`, the colour
letters having the trivial permutation, the typed image of `crossRightX pinv` is `crossRightX` of the typed bent
crossing, the letter and the input colour at `s⁻¹ κ`, the output colour at `κ`. -/
theorem exists_sigma_typedImage_crossRightX {a c c₁ : Fin n} (pinv : OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ [])))
    (κ : H) (hc : T.σ c = 1) (hc₁ : T.σ c₁ = 1) (hp : Expr.Untwisted T.σ pinv) {aT cT c₁T : Fin R.letters}
    (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT) (hcT : T.lo ((T.σ a)⁻¹ * κ) c = cT) (hc₁T : T.lo κ c₁ = c₁T) :
    ∃ pinvS : OExpr R.signature ([] ++ ([cT] ++ [aT])) ([aT] ++ ([c₁T] ++ [])),
      (⟨_, _, pinvS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [] κ) pinv hp⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossRightX pinv) (untwisted_crossRightX hp)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossRightX pinvS⟩ := by
  subst ha hcT hc₁T
  have w1 : T.word ([] ++ ([c] ++ [a])) (leftLift T.σ ([] ++ ([c] ++ [a])) (leftLift T.σ [] κ)) =
      [] ++ ([T.lo ((T.σ a)⁻¹ * κ) c] ++ [T.lo ((T.σ a)⁻¹ * κ) a]) := by
    simp [LiftedLetters.word, leftLift, hc]
  have w2 : T.word ([a] ++ ([c₁] ++ [])) (leftLift T.σ ([a] ++ ([c₁] ++ [])) (leftLift T.σ [] κ)) =
      [T.lo ((T.σ a)⁻¹ * κ) a] ++ ([T.lo κ c₁] ++ []) := by
    simp [LiftedLetters.word, leftLift, hc₁]
  refine ⟨castSource w1 (castTarget w2 (LiftedLetters.typedImage I (leftLift T.σ [] κ) pinv hp)),
    (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  unfold crossRightX
  refine sigma_comp ((sigma_typedImage_tensor I κ pinv (Expr.id []) ⟨hp, trivial⟩).trans
    (sigma_tensor ((sigma_castSource w1 _).trans (sigma_castTarget w2 _)).symm (sigma_id (w' := []) ?_))) ?_
  · simp [LiftedLetters.word]
  refine (sigma_typedImage_castSource' I κ _ (Expr.tensor (Expr.id [a]) (Expr.id [c₁])) _ ⟨trivial, trivial⟩).trans ?_
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ (Expr.id [a]) (Expr.id [c₁]) ⟨trivial, trivial⟩).trans
    (sigma_tensor (sigma_id ?_) (sigma_id ?_))
  · simp [LiftedLetters.word, leftLift, hc, hc₁]
  · simp [LiftedLetters.word, leftLift, hc, hc₁]

set_option linter.unusedSimpArgs false in
/-- **The typed colour passing a one-letter port from its right** (Lemma 14.51): at the right lift `κ`, the colour
letters having the trivial permutation, the typed image of `crossLeftX E` is `crossLeftX` of the typed crossing, the
letter and the output colour at `s⁻¹ κ`, the input colour at `κ`. -/
theorem exists_sigma_typedImage_crossLeftX {a c c₁ : Fin n} (E : OExpr S [a, c] [c₁, a]) (κ : H) (hc : T.σ c = 1)
    (hc₁ : T.σ c₁ = 1) (hE : Expr.Untwisted T.σ E) {aT cT c₁T : Fin R.letters}
    (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT) (hcT : T.lo κ c = cT) (hc₁T : T.lo ((T.σ a)⁻¹ * κ) c₁ = c₁T) :
    ∃ ES : OExpr R.signature [aT, cT] [c₁T, aT],
      (⟨_, _, ES⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ E hE⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossLeftX E) (untwisted_crossLeftX hE)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossLeftX ES⟩ := by
  subst ha hcT hc₁T
  have w1 : T.word [a, c] (leftLift T.σ [a, c] κ) = [T.lo ((T.σ a)⁻¹ * κ) a, T.lo κ c] := by
    simp [LiftedLetters.word, leftLift, hc]
  have w2 : T.word [c₁, a] (leftLift T.σ [c₁, a] κ) = [T.lo ((T.σ a)⁻¹ * κ) c₁, T.lo ((T.σ a)⁻¹ * κ) a] := by
    simp [LiftedLetters.word, leftLift, hc₁]
  refine ⟨castSource w1 (castTarget w2 (LiftedLetters.typedImage I κ E hE)),
    (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  unfold crossLeftX
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id []) E ⟨trivial, hE⟩).trans
    (sigma_tensor (sigma_id (w' := []) ?_) ((sigma_castSource w1 _).trans (sigma_castTarget w2 _)).symm)) ?_
  · simp [LiftedLetters.word]
  refine (sigma_typedImage_castSource' I κ _ (Expr.tensor (Expr.id [c₁]) (Expr.id [a])) _ ⟨trivial, trivial⟩).trans ?_
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  refine (sigma_typedImage_tensor I κ (Expr.id [c₁]) (Expr.id [a]) ⟨trivial, trivial⟩).trans
    (sigma_tensor (sigma_id ?_) (sigma_id ?_))
  · simp [LiftedLetters.word, leftLift, hc, hc₁]
  · simp [LiftedLetters.word, leftLift, hc, hc₁]

/-- The typed image at two equal lifts, with its words. -/
theorem sigma_typedImage_lift_congr {ρ ρ' : H} (hρ : ρ = ρ') {u v : List (Fin n)} (e : OExpr S u v)
    (h : Expr.Untwisted T.σ e) :
    (⟨_, _, LiftedLetters.typedImage I ρ e h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ' e h⟩ := by
  subst hρ
  rfl

set_option linter.unusedSimpArgs false in
/-- **The typed dual colour passing a one-letter port** (Lemma 14.51): at the right lift `κ`, the colour letters having
the trivial permutation, the typed image of `crossDualX cA L kA` is `crossDualGX` of the typed cup, passage and cap of
the colour, the letter, the output colour of the passage and the input dual colour at `s⁻¹ κ`, the input colour of the
passage and the output dual colour at `κ`. -/
theorem exists_sigma_typedImage_crossDualX {a c c₁ c' : Fin n} (cA : OExpr S [] [c₁, c'])
    (Lx : OExpr S ([] ++ [a, c₁]) ([c] ++ [a])) (kA : OExpr S [c', c] []) (κ : H) (hc : T.σ c = 1)
    (hc₁ : T.σ c₁ = 1) (hc' : T.σ c' = 1) (hcA : Expr.Untwisted T.σ cA) (hL : Expr.Untwisted T.σ Lx)
    (hkA : Expr.Untwisted T.σ kA) {aT cT c₁T c'₀T c'₁T : Fin R.letters} (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT)
    (hcT : T.lo ((T.σ a)⁻¹ * κ) c = cT) (hc₁T : T.lo κ c₁ = c₁T) (hc'₀T : T.lo ((T.σ a)⁻¹ * κ) c' = c'₀T)
    (hc'₁T : T.lo κ c' = c'₁T) :
    ∃ (cAS : OExpr R.signature [] [c₁T, c'₁T]) (LS : OExpr R.signature ([] ++ [aT, c₁T]) ([cT] ++ [aT]))
      (kAS : OExpr R.signature [c'₀T, cT] []),
      (⟨_, _, cAS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ cA hcA⟩ ∧
        (⟨_, _, LS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ Lx hL⟩ ∧
        (⟨_, _, kAS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I ((T.σ a)⁻¹ * κ) kA hkA⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (crossDualX cA Lx kA) (untwisted_crossDualGX hcA hL hkA)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, crossDualGX cAS LS kAS⟩ := by
  subst ha hcT hc₁T hc'₀T hc'₁T
  have wcA : T.word [c₁, c'] (leftLift T.σ [c₁, c'] κ) = [T.lo κ c₁, T.lo κ c'] := by
    simp [LiftedLetters.word, leftLift, hc₁, hc']
  have wLi : T.word ([] ++ [a, c₁]) (leftLift T.σ ([] ++ [a, c₁]) κ) =
      [] ++ [T.lo ((T.σ a)⁻¹ * κ) a, T.lo κ c₁] := by
    simp [LiftedLetters.word, leftLift, hc₁]
  have wLo : T.word ([c] ++ [a]) (leftLift T.σ ([c] ++ [a]) κ) =
      [T.lo ((T.σ a)⁻¹ * κ) c] ++ [T.lo ((T.σ a)⁻¹ * κ) a] := by
    simp [LiftedLetters.word, leftLift, hc]
  have wk : T.word [c', c] (leftLift T.σ [c', c] ((T.σ a)⁻¹ * κ)) =
      [T.lo ((T.σ a)⁻¹ * κ) c', T.lo ((T.σ a)⁻¹ * κ) c] := by
    simp [LiftedLetters.word, leftLift, hc, hc']
  have hl1 : leftLift T.σ [c'] κ = κ := by simp [leftLift, hc']
  have hl2 : leftLift T.σ ([a] ++ [c']) κ = (T.σ a)⁻¹ * κ := by simp [leftLift, hc']
  refine ⟨castTarget wcA (LiftedLetters.typedImage I κ cA hcA),
    castSource wLi (castTarget wLo (LiftedLetters.typedImage I κ Lx hL)),
    castSource wk (LiftedLetters.typedImage I ((T.σ a)⁻¹ * κ) kA hkA), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castSource _ _, ?_⟩
  unfold crossDualX crossDualGX
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c']) (Expr.tensor (Expr.id [a]) cA)
    ⟨trivial, trivial, hcA⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc']))
      ((sigma_typedImage_tensor I κ (Expr.id [a]) cA ⟨trivial, hcA⟩).trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc'])) (sigma_castTarget wcA _).symm)))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨⟨trivial, hL, trivial⟩, hkA, trivial, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c']) (Expr.tensor Lx (Expr.id [c']))
    ⟨trivial, hL, trivial⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc']))
      ((sigma_typedImage_tensor I κ Lx (Expr.id [c']) ⟨hL, trivial⟩).trans (sigma_tensor
        ((sigma_typedImage_lift_congr I hl1 Lx hL).trans
          ((sigma_castSource wLi _).trans (sigma_castTarget wLo _)).symm) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc'])))))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨hkA, trivial, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ kA (Expr.tensor (Expr.id [a]) (Expr.id [c'])) ⟨hkA, trivial, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I hl2 kA hkA).trans (sigma_castSource wk _).symm)
      ((sigma_typedImage_tensor I κ (Expr.id [a]) (Expr.id [c'])) ⟨trivial, trivial⟩ |>.trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc'])) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc₁, hc'])))))

set_option linter.unusedSimpArgs false in
/-- **The typed crossings of a string of one letter crossing the branch** (Lemma 14.51): at the right lift `κ`, the
colour letters having the trivial permutation, the typed image of `chiX XR XD` is `chiGX` of the typed passages, the
letter and the input colours at `s⁻¹ κ`, the output colours at `κ`. -/
theorem exists_sigma_typedImage_chiX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) (κ : H) (hc : T.σ c = 1)
    (hc' : T.σ c' = 1) (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD)
    {aT c₀T c₁T c'₀T c'₁T : Fin R.letters} (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT) (hc₀T : T.lo ((T.σ a)⁻¹ * κ) c = c₀T)
    (hc₁T : T.lo κ c = c₁T) (hc'₀T : T.lo ((T.σ a)⁻¹ * κ) c' = c'₀T) (hc'₁T : T.lo κ c' = c'₁T) :
    ∃ (XRS : OExpr R.signature (([] ++ ([c₀T] ++ [aT])) ++ []) ([aT] ++ [c₁T]))
      (XDS : OExpr R.signature ([c'₀T] ++ ([aT] ++ [])) ([] ++ ([aT] ++ [c'₁T]))),
      (⟨_, _, XRS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (chiX XR XD) (untwisted_chiGX hR hD)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, chiGX XRS XDS⟩ := by
  subst ha hc₀T hc₁T hc'₀T hc'₁T
  have wRi : T.word (([] ++ ([c] ++ [a])) ++ []) (leftLift T.σ (([] ++ ([c] ++ [a])) ++ []) κ) =
      ([] ++ ([T.lo ((T.σ a)⁻¹ * κ) c] ++ [T.lo ((T.σ a)⁻¹ * κ) a])) ++ [] := by
    simp [LiftedLetters.word, leftLift, hc]
  have wRo : T.word ([a] ++ [c]) (leftLift T.σ ([a] ++ [c]) κ) = [T.lo ((T.σ a)⁻¹ * κ) a] ++ [T.lo κ c] := by
    simp [LiftedLetters.word, leftLift, hc]
  have wDi : T.word ([c'] ++ ([a] ++ [])) (leftLift T.σ ([c'] ++ ([a] ++ [])) κ) =
      [T.lo ((T.σ a)⁻¹ * κ) c'] ++ ([T.lo ((T.σ a)⁻¹ * κ) a] ++ []) := by
    simp [LiftedLetters.word, leftLift, hc']
  have wDo : T.word ([] ++ ([a] ++ [c'])) (leftLift T.σ ([] ++ ([a] ++ [c'])) κ) =
      [] ++ ([T.lo ((T.σ a)⁻¹ * κ) a] ++ [T.lo κ c']) := by
    simp [LiftedLetters.word, leftLift, hc']
  have hl1 : leftLift T.σ [c] κ = κ := by simp [leftLift, hc]
  have hl2 : leftLift T.σ ([c] ++ [c]) κ = κ := by simp [leftLift, hc]
  refine ⟨castSource wRi (castTarget wRo (LiftedLetters.typedImage I κ XR hR)),
    castSource wDi (castTarget wDo (LiftedLetters.typedImage I κ XD hD)),
    (sigma_castSource _ _).trans (sigma_castTarget _ _), (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  have sR : ∀ ρ (hρ : ρ = κ), (⟨_, _, LiftedLetters.typedImage I ρ XR hR⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, castSource wRi (castTarget wRo (LiftedLetters.typedImage I κ XR hR))⟩ := fun ρ hρ =>
    (sigma_typedImage_lift_congr I hρ XR hR).trans ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm
  unfold chiX chiGX
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.tensor (Expr.id [c']) (Expr.id [c])) XR
    ⟨⟨trivial, trivial⟩, hR⟩).trans (sigma_tensor ((sigma_typedImage_tensor I _ (Expr.id [c']) (Expr.id [c])
      ⟨trivial, trivial⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])))) (sR κ rfl))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨⟨trivial, hR, trivial⟩, hD, trivial, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c']) (Expr.tensor XR (Expr.id [c]))
    ⟨trivial, hR, trivial⟩).trans (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc']))
      ((sigma_typedImage_tensor I κ XR (Expr.id [c]) ⟨hR, trivial⟩).trans
        (sigma_tensor (sR _ hl1) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])))))) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨hD, trivial, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ XD (Expr.tensor (Expr.id [c]) (Expr.id [c])) ⟨hD, trivial, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I hl2 XD hD).trans
        ((sigma_castSource wDi _).trans (sigma_castTarget wDo _)).symm)
      ((sigma_typedImage_tensor I κ (Expr.id [c]) (Expr.id [c]) ⟨trivial, trivial⟩).trans
        (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])))))

set_option linter.unusedSimpArgs false in
/-- **The typed crossings of the colour wires of one side with a one-letter port** (Lemma 14.51): at the right lift
`κ`, the colour letters having the trivial permutation, the typed image of `sideChiX XR XD` is `sideChiGX` of the typed
passages, the letter and the input colours at `s⁻¹ κ`, the output colours at `κ`. -/
theorem exists_sigma_typedImage_sideChiX {a c c' : Fin n} (XR : OExpr S (([] ++ ([c] ++ [a])) ++ []) ([a] ++ [c]))
    (XD : OExpr S ([c'] ++ ([a] ++ [])) ([] ++ ([a] ++ [c']))) (κ : H) (hc : T.σ c = 1)
    (hc' : T.σ c' = 1) (hR : Expr.Untwisted T.σ XR) (hD : Expr.Untwisted T.σ XD)
    {aT c₀T c₁T c'₀T c'₁T : Fin R.letters} (ha : T.lo ((T.σ a)⁻¹ * κ) a = aT) (hc₀T : T.lo ((T.σ a)⁻¹ * κ) c = c₀T)
    (hc₁T : T.lo κ c = c₁T) (hc'₀T : T.lo ((T.σ a)⁻¹ * κ) c' = c'₀T) (hc'₁T : T.lo κ c' = c'₁T) :
    ∃ (XRS : OExpr R.signature (([] ++ ([c₀T] ++ [aT])) ++ []) ([aT] ++ [c₁T]))
      (XDS : OExpr R.signature ([c'₀T] ++ ([aT] ++ [])) ([] ++ ([aT] ++ [c'₁T]))),
      (⟨_, _, XRS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XR hR⟩ ∧
        (⟨_, _, XDS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ XD hD⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (sideChiX XR XD) (untwisted_sideChiGX hR hD)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, sideChiGX XRS XDS⟩ := by
  subst ha hc₀T hc₁T hc'₀T hc'₁T
  have wRi : T.word (([] ++ ([c] ++ [a])) ++ []) (leftLift T.σ (([] ++ ([c] ++ [a])) ++ []) κ) =
      ([] ++ ([T.lo ((T.σ a)⁻¹ * κ) c] ++ [T.lo ((T.σ a)⁻¹ * κ) a])) ++ [] := by
    simp [LiftedLetters.word, leftLift, hc]
  have wRo : T.word ([a] ++ [c]) (leftLift T.σ ([a] ++ [c]) κ) = [T.lo ((T.σ a)⁻¹ * κ) a] ++ [T.lo κ c] := by
    simp [LiftedLetters.word, leftLift, hc]
  have wDi : T.word ([c'] ++ ([a] ++ [])) (leftLift T.σ ([c'] ++ ([a] ++ [])) κ) =
      [T.lo ((T.σ a)⁻¹ * κ) c'] ++ ([T.lo ((T.σ a)⁻¹ * κ) a] ++ []) := by
    simp [LiftedLetters.word, leftLift, hc']
  have wDo : T.word ([] ++ ([a] ++ [c'])) (leftLift T.σ ([] ++ ([a] ++ [c'])) κ) =
      [] ++ ([T.lo ((T.σ a)⁻¹ * κ) a] ++ [T.lo κ c']) := by
    simp [LiftedLetters.word, leftLift, hc']
  have hl1 : leftLift T.σ [c] κ = κ := by simp [leftLift, hc]
  refine ⟨castSource wRi (castTarget wRo (LiftedLetters.typedImage I κ XR hR)),
    castSource wDi (castTarget wDo (LiftedLetters.typedImage I κ XD hD)),
    (sigma_castSource _ _).trans (sigma_castTarget _ _), (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  unfold sideChiX sideChiGX
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [c']) XR ⟨trivial, hR⟩).trans
    (sigma_tensor (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])) ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm)) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨hD, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ XD (Expr.id [c]) ⟨hD, trivial⟩).trans
    (sigma_tensor ((sigma_typedImage_lift_congr I hl1 XD hD).trans
        ((sigma_castSource wDi _).trans (sigma_castTarget wDo _)).symm) (sigma_id (by simp [LiftedLetters.word, leftLift, hc, hc'])))

end Typed

end SymPlGH.Paper.Section14Record
