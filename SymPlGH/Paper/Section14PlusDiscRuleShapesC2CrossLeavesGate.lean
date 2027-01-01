module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesTyped
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-!
# The gate of a crossing wrap by one letter (Lemma 14.51)

The expansion `wrapXE eP rc chiE ed` of a wrap (C2) by one letter regroups as the gate `G₁ ; G₂` followed by the
identities of the two ends of the letter around the wrapped disc (`wrapXE_eq_gate`): `G₁` is the identity `eP` of the
port beside the read cup `rc` of the letter, `G₂` the crossings `chiE` beside the identity of the dual letter
(`gateXE`). The gate is untwisted when its pieces are (`untwisted_gateXE`), it is carried to the signature with mirrors
piece by piece (`mapSig_gateXE`), the labels of the gate read off the labels of the regrouped wrap commute with the
change of signature (`assocGateLabels_labelsMap`), and at a right lift its typed image is the gate of the typed pieces
(`exists_sigma_typedImage_gateXE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Shape

variable {n : ℕ} {S : CouponSignature n}

/-- **The gate of a wrap by one letter**: the identity `eP` of the port beside the read cup `rc` of the letter, then
the crossings `chiE` beside the identity of the dual letter. -/
def gateXE {wP wP' up : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a'])
    (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) : OExpr S (wP ++ []) (([a] ++ up) ++ [a']) :=
  Expr.comp (Expr.tensor eP rc) (castSource (List.append_assoc wP' [a] [a']) (Expr.tensor chiE (Expr.id [a'])))

/-- A source cast of a composite is the cast of its first arm. -/
theorem castSource_comp_gate {u u' v w : List (Fin n)} (h : u = u') (f : OExpr S u v) (g : OExpr S v w) :
    castSource h (Expr.comp f g) = Expr.comp (castSource h f) g := by
  subst h
  rfl

/-- **The expansion of a wrap by one letter is its gate followed by the identities of the two ends of the letter
around the wrapped disc.** -/
theorem wrapXE_eq_gate {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a'])
    (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) :
    wrapXE eP rc chiE ed = Expr.comp (Expr.tensor eP rc)
      (Expr.comp (castSource (List.append_assoc wP' [a] [a']) (Expr.tensor chiE (Expr.id [a'])))
        (castSource (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a'])
          (Expr.tensor (Expr.id [a]) (Expr.tensor ed (Expr.id [a']))))) := by
  unfold wrapXE
  rw [castSource_comp_gate]

/-- The gate with the identities of the two ends of the letter around the wrapped disc, regrouped, is the expansion
of the wrap. -/
theorem gateXE_comp_eq {wP wP' up vd : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a'])
    (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (ed : OExpr S up vd) :
    Expr.comp (Expr.tensor eP rc)
      (Expr.comp (castSource (List.append_assoc wP' [a] [a']) (Expr.tensor chiE (Expr.id [a'])))
        (castSource (rfl : [a] ++ (up ++ [a']) = ([a] ++ up) ++ [a'])
          (Expr.tensor (Expr.id [a]) (Expr.tensor ed (Expr.id [a']))))) = wrapXE eP rc chiE ed :=
  (wrapXE_eq_gate eP rc chiE ed).symm

/-- A change of signature commutes with a source cast. -/
theorem mapSig_castSource_gate {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) {u u' v : List (Fin n)}
    (h : u = u') (e : OExpr S u v) :
    Expr.mapSig f hin hout (castSource h e) = castSource h (Expr.mapSig f hin hout e) := by
  subst h
  rfl

/-- **The gate in another signature is the gate of its pieces** (the signature with mirrors: `toMirrors`). -/
theorem mapSig_gateXE {S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) {wP wP' up : List (Fin n)}
    {a a' : Fin n} (eP : OExpr S wP wP') (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) :
    Expr.mapSig f hin hout (gateXE eP rc chiE) =
      gateXE (Expr.mapSig f hin hout eP) (Expr.mapSig f hin hout rc) (Expr.mapSig f hin hout chiE) := by
  unfold gateXE
  show Expr.comp (Expr.tensor _ _) (Expr.mapSig f hin hout (castSource _ _)) = _
  rw [mapSig_castSource_gate]
  rfl

/-- **The gate of the wrap read in the datum with mirrors is the gate of the pieces read there.** -/
theorem toMirrors_gateXE {L : ExactFieldPresentation} (R : RecordDatum L) {wP wP' up : List (Fin R.letters)}
    {a a' : Fin R.letters} (eP : OExpr R.signature wP wP') (rc : OExpr R.signature [] [a, a'])
    (chiE : OExpr R.signature (wP' ++ [a]) ([a] ++ up)) :
    R.toMirrors (gateXE eP rc chiE) = gateXE (R.toMirrors eP) (R.toMirrors rc) (R.toMirrors chiE) :=
  mapSig_gateXE _ _ _ eP rc chiE

end Shape

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S S' : CouponSignature n} (readers : Fin n → ℕ) (act : H → R.Perms → R.Perms)

/-- **The labels of the gate commute with a change of signature** (the signature with mirrors): reading the labels of
the gate off the labels of `G₁ ; (G₂ ; W)` carried to the new signature gives the labels of the gate carried there. -/
theorem assocGateLabels_labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (ρ : H) {P Q Mw w : List (Fin n)} (G₁ : Expr S P Q)
    (G₂ : Expr S Q Mw) (W : Expr S Mw w) (μ : Expr.Labels R.Perms readers (Expr.comp G₁ (Expr.comp G₂ W))) :
    assocGateLabels T readers act ρ (Expr.mapSig f hin hout G₁) (Expr.mapSig f hin hout G₂)
        (Expr.mapSig f hin hout W) (Expr.labelsMap R.Perms readers f hin hout (Expr.comp G₁ (Expr.comp G₂ W)) μ) =
      Expr.labelsMap R.Perms readers f hin hout (Expr.comp G₁ G₂) (assocGateLabels T readers act ρ G₁ G₂ W μ) := by
  unfold assocGateLabels
  simp only [Expr.labelsMap, Expr.top_labelsMap]

end Labels

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **The gate is untwisted** when its pieces are. -/
theorem untwisted_gateXE {wP wP' up : List (Fin n)} {a a' : Fin n} {eP : OExpr S wP wP'} {rc : OExpr S [] [a, a']}
    {chiE : OExpr S (wP' ++ [a]) ([a] ++ up)} (heP : Expr.Untwisted T.σ eP) (hrc : Expr.Untwisted T.σ rc)
    (hchi : Expr.Untwisted T.σ chiE) : Expr.Untwisted T.σ (gateXE eP rc chiE) :=
  ⟨⟨heP, hrc⟩, (untwisted_castSource _ _).mpr ⟨hchi, trivial⟩⟩

set_option linter.unusedSimpArgs false in
/-- **The typed gate is the gate of the typed pieces** (Lemma 14.51): at the right lift `κ`, the dual letter having the
inverse permutation of the letter and the string `up` after the letter at the target of the crossings the trivial
permutation, the typed image of `gateXE eP rc chiE` is `gateXE` of the typed port identity (at `leftLift [a, a'] κ`), the
typed read cup (at `κ`) and the typed crossings (at `leftLift [a'] κ`), the letter at `κ` and its dual at `s κ`. -/
theorem exists_sigma_typedImage_gateXE {wP wP' up : List (Fin n)} {a a' : Fin n} (eP : OExpr S wP wP')
    (rc : OExpr S [] [a, a']) (chiE : OExpr S (wP' ++ [a]) ([a] ++ up)) (κ : H) (hmate : T.σ a' = (T.σ a)⁻¹)
    (hU : wordPerm T.σ up = 1) (heP : Expr.Untwisted T.σ eP) (hrc : Expr.Untwisted T.σ rc)
    (hchi : Expr.Untwisted T.σ chiE) {aT a'T : Fin R.letters} {wPT wP'T upT : List (Fin R.letters)}
    (ha : T.lo κ a = aT) (ha' : T.lo (T.σ a * κ) a' = a'T)
    (hwP : T.word wP (leftLift T.σ wP (leftLift T.σ [a, a'] κ)) = wPT)
    (hwP' : T.word wP' (leftLift T.σ wP' (leftLift T.σ [a, a'] κ)) = wP'T)
    (hup : T.word up (leftLift T.σ up (leftLift T.σ [a'] κ)) = upT) :
    ∃ (ePS : OExpr R.signature wPT wP'T) (rcS : OExpr R.signature [] [aT, a'T])
      (chiES : OExpr R.signature (wP'T ++ [aT]) ([aT] ++ upT)),
      (⟨_, _, ePS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [a, a'] κ) eP heP⟩ ∧
        (⟨_, _, rcS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ rc hrc⟩ ∧
        (⟨_, _, chiES⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [a'] κ) chiE hchi⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (gateXE eP rc chiE) (untwisted_gateXE heP hrc hchi)⟩ :
          Σ u v, OExpr R.signature u v) = ⟨_, _, gateXE ePS rcS chiES⟩ := by
  subst ha ha' hwP hwP' hup
  have hl1 : leftLift T.σ [a] (leftLift T.σ [a'] κ) = leftLift T.σ [a, a'] κ := (leftLift_append T.σ [a] [a'] κ).symm
  have hl2 : leftLift T.σ [a, a'] κ = κ := by simp [leftLift, hmate]
  have wc : T.word [a, a'] (leftLift T.σ [a, a'] κ) = [T.lo κ a, T.lo (T.σ a * κ) a'] := by
    rw [hl2]
    rfl
  have wI : T.word (wP' ++ [a]) (leftLift T.σ (wP' ++ [a]) (leftLift T.σ [a'] κ)) =
      T.word wP' (leftLift T.σ wP' (leftLift T.σ [a, a'] κ)) ++ [T.lo κ a] := by
    rw [T.word_append, leftLift_append, hl1, wordPerm_mul_leftLift, hl2]
    rfl
  have wO : T.word ([a] ++ up) (leftLift T.σ ([a] ++ up) (leftLift T.σ [a'] κ)) =
      [T.lo κ a] ++ T.word up (leftLift T.σ up (leftLift T.σ [a'] κ)) := by
    rw [T.word_append]
    have hL : leftLift T.σ ([a] ++ up) (leftLift T.σ [a'] κ) = κ := by
      simp [leftLift, wordPerm_append, hU, hmate]
    have hL' : wordPerm T.σ [a] * leftLift T.σ ([a] ++ up) (leftLift T.σ [a'] κ) =
        leftLift T.σ up (leftLift T.σ [a'] κ) := wordPerm_mul_leftLift_append T.σ [a] up _
    rw [hL', hL]
    rfl
  refine ⟨LiftedLetters.typedImage I (leftLift T.σ [a, a'] κ) eP heP,
    castTarget wc (LiftedLetters.typedImage I κ rc hrc),
    castSource wI (castTarget wO (LiftedLetters.typedImage I (leftLift T.σ [a'] κ) chiE hchi)),
    rfl, sigma_castTarget _ _, (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  unfold gateXE
  refine sigma_comp ((sigma_typedImage_tensor I κ eP rc ⟨heP, hrc⟩).trans
    (sigma_tensor rfl (sigma_castTarget wc _).symm)) ?_
  refine (sigma_typedImage_castSource' I κ _ _ _ ?_).trans ?_
  · exact ⟨hchi, trivial⟩
  refine Eq.trans ?_ (sigma_castSource _ _).symm
  exact (sigma_typedImage_tensor I κ chiE (Expr.id [a']) ⟨hchi, trivial⟩).trans
    (sigma_tensor ((sigma_castSource wI _).trans (sigma_castTarget wO _)).symm
      (sigma_id (by simp [LiftedLetters.word, leftLift, hmate])))

end Typed

end SymPlGH.Paper.Section14Record
