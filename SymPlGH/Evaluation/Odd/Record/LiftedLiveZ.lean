module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Even.Direct.Typed.TypedLiveTD

/-!
# Live labellings at the lifts of an anchored network, with compatibility on the domain `Z_*`

Section 12, read in the labelled frame of
Section 14.

A labelling reading a tuple at the coordinates of the variables of a compressed expression reads, at every reader
variable, a slot of its letter (`readsRange_of_agrees`): the label at the coordinate of a variable has the kind of the
variable (`kindIdx_vars`), and the code of a reader label is its slot (`getElem?_encode_of_kindIdx`). The record
vanishes off the domain `Z_*` (Lemma 14.34): a labelling consistent at a lift with a nonzero lifted record reads a
turn tuple reading every strand at its carried position (`compatible_of_liftRecord`), so the text it reads lies in
`Z_*` (`ZStarCL`). When the turn slots are anchored at the lift with no internal slots, every live labelling therefore
reads a turn tuple `t` compatible with the text at the texts of `Z_*` (`liveAgrees_of_anchoredL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsSlots wordCup readCup
  wordCapAt dualLetter kindCode kindIdx_vars)

/-! ## The reader variables of a labelling -/

section Reads

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **The code of a reader label is a slot of its letter**: at a coordinate of kind `a.succ` the code is a slot of
`a`. -/
theorem getElem?_encode_of_kindIdx : ∀ {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) (p : ℕ)
    (a : Fin n), (Expr.kindIdx e)[p]? = some a.succ →
      ∃ t : Fin d, (Expr.encode code hr e ℓ)[p]? = some t ∧ t.val < readers a
  | _, _, .coupon _, _, p, a, h => by
      rcases p with _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp [Expr.kindIdx] at h
  | _, _, .id _, _, p, a, h => by
      rcases p with _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp [Expr.kindIdx] at h
  | _, _, .read b, ℓ, p, a, h => by
      rcases p with _ | _ | p
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · have hb : b = a := Fin.succ_injective _ (Option.some.inj h)
        subst hb
        exact ⟨_, rfl, ℓ.2.isLt⟩
      · simp [Expr.kindIdx] at h
  | _, _, .comp f g, ℓ, p, a, h => by
      rcases p with _ | q
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.encode, List.getElem?_cons_succ]
        have hlf : (Expr.encode code hr f ℓ.2.1).length = (Expr.kindIdx f).length := by
          rw [Expr.length_encode, Expr.length_kindIdx]
        by_cases hq : q < (Expr.kindIdx f).length
        · rw [List.getElem?_append_left hq] at h
          rw [List.getElem?_append_left (hlf ▸ hq)]
          exact getElem?_encode_of_kindIdx f ℓ.2.1 q a h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by omega), hlf]
          exact getElem?_encode_of_kindIdx g ℓ.2.2 _ a h
  | _, _, .tensor f g, ℓ, p, a, h => by
      rcases p with _ | q
      · exact absurd (Option.some.inj h) (Fin.succ_ne_zero a).symm
      · simp only [Expr.kindIdx, List.getElem?_cons_succ] at h
        simp only [Expr.encode, List.getElem?_cons_succ]
        have hlf : (Expr.encode code hr f ℓ.2.1).length = (Expr.kindIdx f).length := by
          rw [Expr.length_encode, Expr.length_kindIdx]
        by_cases hq : q < (Expr.kindIdx f).length
        · rw [List.getElem?_append_left hq] at h
          rw [List.getElem?_append_left (hlf ▸ hq)]
          exact getElem?_encode_of_kindIdx f ℓ.2.1 q a h
        · rw [List.getElem?_append_right (by omega)] at h
          rw [List.getElem?_append_right (by omega), hlf]
          exact getElem?_encode_of_kindIdx g ℓ.2.2 _ a h

end Reads

section ReadsRange

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d) (X : CompressedExpansion R.signature) (ws : WordProgram)

/-- **A labelling reading a tuple at the coordinates of the variables reads slots of the letters at the readers**
(Lemma 14.34), for labels in any group of slot lists. -/
theorem readsRange_of_agrees {c : CExpr R.signature} {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (E, ps)) (ℓ : Expr.Labels G R.readerCount E.2.2) (y : List (Fin d))
    (hag : Agrees code hr E.2.2 ℓ ps y) : ReadsRange c y := by
  obtain ⟨hl1, hg1⟩ := List.forall₂_iff_get.mp (kindIdx_vars X ws c h)
  obtain ⟨hl2, hg2⟩ := List.forall₂_iff_get.mp hag
  refine ⟨by rw [← hl2, ← hl1], fun i a hi => ?_⟩
  have hiK : i < (CExpr.varKinds c).length := (List.getElem?_eq_some_iff.mp hi).1
  have hk : (CExpr.varKinds c).get ⟨i, hiK⟩ = some a := by
    simpa [List.getElem?_eq_getElem hiK] using hi
  have h1 := hg1 i hiK (hl1 ▸ hiK)
  rw [hk] at h1
  obtain ⟨t, ht, hlt⟩ := getElem?_encode_of_kindIdx code hr E.2.2 ℓ _ a h1
  have h2 := hg2 i (hl1 ▸ hiK) (hl2 ▸ hl1 ▸ hiK)
  have hty : t = y.get ⟨i, hl2 ▸ hl1 ▸ hiK⟩ := Option.some.inj (ht.symm.trans h2)
  have hyt : y[i]'(hl2 ▸ hl1 ▸ hiK) = t := by rw [hty, List.get_eq_getElem]
  rw [List.getElem?_eq_getElem (hl2 ▸ hl1 ▸ hiK)]
  simp only [Option.map_some, Option.getD_some]
  rw [hyt]
  exact hlt

end ReadsRange

namespace LiftedLetters

section LiveZ

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **The domain `Z_*` at a lift** (Section 12): the text tuples `y` with a turn tuple, one label per
turn coordinate, reading every strand at its carried position at the lift `ρ`. -/
def ZStarCL (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
    (carries : Fin R₀.signature.coupons → Bool)
    (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
    (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
    (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) : Prop :=
  ∃ t : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length ∧
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t []

/-- **Every live labelling at a lift of an anchored network reads the turn tuple compatible on `Z_*`**
(Sections 12 and 14): when the turn slots are anchored at the lift `ρ` with no
internal slots, every labelling consistent at the lift, reading `y` with a nonzero lifted record, reads at the turn
coordinates a tuple with the property `P`, when the turn tuple `t` has the property `P` and is compatible with `y`
whenever `y` lies in `Z_*`; a live labelling puts `y` in `Z_*` (`compatible_of_liftRecord`). -/
theorem liveAgrees_of_anchoredL
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hbl : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H)
    (hanch : T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
      (fun _ _ _ => []) ρ c)
    (y : List (Fin d)) (t : List (Fin d)) (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hcompatZ : T.ZStarCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    (P : List (Fin d) → Prop) (hP : P t) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0 →
      ∃ t', Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t' ∧ P t' := by
  intro ℓ hc hy hne
  have hyr := readsRange_of_agrees code hr X ws h ℓ y hy
  have hb := wordCoords_lt ws (turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX) c h
  have k := compatible_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h ρ ℓ _ _ hc hy
    (agrees_turnTupleG code hr ℓ _ hb) hne
  refine ⟨t, hlive_of_anchoredL I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h ρ hanch y hyr t ht
    (hcompatZ ⟨_, List.length_map _, k⟩)
    (fun _ _ _ _ k hk => absurd hk (by rw [internalIdx_nil]; exact List.not_mem_nil)) ℓ hc hy hne, hP⟩

end LiveZ

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
