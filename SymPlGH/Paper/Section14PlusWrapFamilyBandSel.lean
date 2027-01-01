module

public import SymPlGH.Paper.Section14PlusWrapFamilyBridge
public import SymPlGH.Paper.Section14PlusStringLetters

/-!
# The selected word of a wrap by a band

The right front is numbered from the outside in. Reading it from the inside
out produces the selected word of the key in the forward case and the reverse
dual of the selected word in the inverse case.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}
  {H : Type} [Group H] (T : LiftedLetters R n H) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The selected word of a band reads the right front in reverse order. -/
theorem bandSel_eq_selWord (t : TSel readers) (ρ : H) :
    bandSel T readers hreaders t ρ =
      T.selWord readers hreaders t.reverse (leftLift T.σ (TSel.letters t.reverse) ρ) := by
  induction t generalizing ρ with
  | nil => rfl
  | cons s t ih =>
    rw [bandSel, ih, List.reverse_cons, show TSel.letters (t.reverse ++ [s]) =
      TSel.letters t.reverse ++ [s.1] by simp [TSel.letters], leftLift_append]
    rw [T.selWord_append readers hreaders _ _ _ (leftLift T.σ [s.1] ρ)
      (wordPerm_mul_leftLift _ _ _).symm]
    rfl

/-- Only the in-range positions need to be compared. -/
theorem eq_bandSel_of_pos (t : TSel readers) (ρ : H) (sw : SelWord R)
    (hL : sw.map Sigma.fst = T.word (TSel.letters t.reverse) (leftLift T.σ (TSel.letters t.reverse) ρ))
    (hP : ∀ k < t.length, R.posOf sw k = t.pos (t.length - 1 - k)) :
    sw = bandSel T readers hreaders t ρ := by
  rw [bandSel_eq_selWord]
  refine TSel.eq_of_letters_pos (readers := R.readerCount)
    (hL.trans (T.letters_selWord readers hreaders t.reverse _ rfl).symm) ?_
  intro k hk
  have hl : sw.length = t.length := by
    simpa only [List.length_map, T.length_word, TSel.letters, List.length_reverse] using congrArg List.length hL
  have hkt : k < t.length := hl ▸ hk
  change R.posOf sw k = R.posOf (T.selWord readers hreaders t.reverse _) k
  rw [hP k hkt, T.posOf_selWord]
  simp only [TSel.pos, List.getElem?_reverse hkt]

variable {readers} in
/-- The number of an entry in an outside-in front. -/
theorem frontOfNums_pos_at (w : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a))
    (k : ℕ) (a : Fin n) (ha : w[k]? = some a) :
    (frontOfNums w f).pos k = (f k a).val := by
  induction w generalizing f k with
  | nil => simp at ha
  | cons b w ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst a
      rfl
    | succ k =>
      exact ih (fun j => f (j + 1)) k (by simpa only [List.getElem?_cons_succ] using ha)

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Sel

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {D : RibbonDiagram} {letterOf : ℕ → Fin n} {dualL : Fin n → Fin n}
  (hσd : ∀ a, T.σ (dualL a) = (T.σ a)⁻¹) (hlod : ∀ l a, T.lo (T.σ a * l) (dualL a) = R.dual (T.lo l a))
  {Z G Nm : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The numeric slot survives duality, at the reversed position. -/
theorem dualSel_pos_at (sw : SelWord R) (k : ℕ) (hk : k < sw.length) :
    R.posOf (dualSel hrc sw) k = R.posOf sw (sw.length - 1 - k) := by
  simp only [RecordDatum.posOf, dualSel, List.getElem?_map, List.getElem?_reverse hk, Option.map_map]
  rfl

include hσd hlod in
/-- When the key names the original word, the reverse dual of its selection
is the band's selection. Slot numbers are compared in the original order. -/
theorem dualSelOf_eq_bandSel (Y : ℕ) (a : G) (z : Z) (ρ : H) (t : TSel readers)
    (hw : t.letters = (plusNodeWord D letterOf dualL Y).map dualL)
    (hp : ∀ j < t.length, R.posOf (stringSelOf D lv nu letterOf slotOf hrc Y a z
      (nodePerm (T := T) D letterOf Y * ρ)) j = t.pos j) :
    dualSel hrc (stringSelOf D lv nu letterOf slotOf hrc Y a z
      (nodePerm (T := T) D letterOf Y * ρ)) = bandSel T readers hreaders t ρ ∧
    nodePerm (T := T) D letterOf Y * ρ = bandInLift T readers t ρ := by
  have hwr : TSel.letters t.reverse = (plusNodeWord D letterOf dualL Y).reverse.map dualL := by
    rw [TSel.letters, List.map_reverse]
    change t.letters.reverse = _
    rw [hw, List.map_reverse]
  have hn := nodePerm_eq_wordPerm D letterOf dualL hσd Y
  have hseg := selOf_letters (D := D) (letterOf := letterOf) (dualL := dualL) hσd hlod lv nu slotOf hrc
    Y a z (nodePerm (T := T) D letterOf Y * ρ)
  rw [show leftLift T.σ (plusNodeWord D letterOf dualL Y)
    (nodePerm (T := T) D letterOf Y * ρ) = ρ by rw [hn, leftLift, inv_mul_cancel_left]] at hseg
  have hlen : (stringSelOf D lv nu letterOf slotOf hrc Y a z
      (nodePerm (T := T) D letterOf Y * ρ)).length = t.length := by
    have f := congrArg List.length hseg
    have g := congrArg List.length hw
    simp only [TSel.letters, List.length_map, T.length_word] at f g
    exact f.trans g.symm
  have hl : nodePerm (T := T) D letterOf Y * ρ = leftLift T.σ (TSel.letters t.reverse) ρ := by
    rw [hwr, hn, leftLift, wordPerm_reverse_dual dualL hσd, inv_inv]
  refine ⟨eq_bandSel_of_pos T readers hreaders t ρ _ ?_ ?_, hl.trans (bandInLift_eq _ _).symm⟩
  · rw [← hl, hwr, hn, word_reverse_dual dualL hσd hlod, ← hseg]
    simp only [dualSel, List.map_map, List.map_reverse, hn]
    rfl
  · intro k hk
    rw [dualSel_pos_at hrc _ k (by omega), hlen, hp _ (by omega)]

include hσd hlod in
/-- When the key names the reversed dual word, its selection is the band's
selection. Slot numbers are compared in the order of the displayed right arm. -/
theorem selOf_eq_bandSel (Y : ℕ) (a : G) (z : Z) (ρ : H) (t : TSel readers)
    (hw : TSel.letters t.reverse = plusNodeWord D letterOf dualL Y)
    (hp : ∀ j < t.length, R.posOf (stringSelOf D lv nu letterOf slotOf hrc Y a z ρ) j =
      t.pos (t.length - 1 - j)) :
    stringSelOf D lv nu letterOf slotOf hrc Y a z ρ = bandSel T readers hreaders t ρ ∧
    (nodePerm (T := T) D letterOf Y)⁻¹ * ρ = bandInLift T readers t ρ := by
  refine ⟨eq_bandSel_of_pos T readers hreaders t ρ _ ?_ hp, ?_⟩
  · rw [hw]
    exact selOf_letters hσd hlod lv nu slotOf hrc Y a z ρ
  · rw [bandInLift_eq, hw, nodePerm_eq_wordPerm D letterOf dualL hσd, leftLift]

end Sel

attribute [local instance] Classical.propDecidable

section Vis

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {K : LoopCaps R laws T S mat A} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  {M : MoritaLines R laws} {hA : TwistLaws R A act} {hT : TwistsLetters A T laws} {dual : Fin n → Fin n}
  {hL : T.TotalLines M dual} {D : RibbonDiagram} {Z G Nm : Type*} [Group G] [SMul G Nm]
  {c₀ : Fin M.blocks} {lv : Z → ℕ → G} {nu : ℕ → Z → Nm} {letterOf : ℕ → Fin n}
  {hx : ∀ Y l, M.isLine (T.lo l (letterOf Y))} {slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y)))}

/-- Forward counterpart of `visMatch_symm_band`, for keys of the other orientation. -/
theorem visMatch_fwd_band (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (hDL : M.DualLines)
    (hld : ∀ x, M.isLine x → M.isLine (R.dual x))
    (Sm : (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).StringMatch)
    {n' : ℕ} (TU : LiftedLetters R n' H) (readersU : Fin n' → ℕ)
    (hreadersU : ∀ l a, R.readerCount (TU.lo l a) = readersU a) (t : TSel readersU)
    (Y : ℕ) (a : G) (z : Z) (ς ρ : H) (c : Fin M.blocks)
    (hsel : stringSelOf D lv nu letterOf slotOf hrc Y a z ρ = bandSel TU readersU hreadersU t ρ)
    (hlift : (nodePerm (T := T) D letterOf Y)⁻¹ * ρ = bandInLift TU readersU t ρ) :
    Sm.m Y a z ς (ρ, c) = (bandInLift TU readersU t ρ, bandInStation TU readersU hreadersU (M := M) t ρ c) := by
  rw [Sm.m_eq_matchOf (fun Y x _ => letterPerm M hL (letterOf Y) (hx Y) (slotOf Y x)) (fun _ _ _ _ => rfl)]
  obtain ⟨_, hb⟩ := leftOf_selOf K readers hreaders M hA hT D c₀ lv nu letterOf hx slotOf hrc hDL hld Y a z ς ρ c
  rw [hsel] at hb
  exact Prod.ext ((matchOf_fst K readers hreaders M hA hT (hL := hL) D c₀ lv nu letterOf hx slotOf Y a z ς
    (ρ, c)).trans hlift) (leftOf_bandSel TU readersU hreadersU t ρ c _ hb).symm

variable {dualL : Fin n → Fin n} (hσd : ∀ a, T.σ (dualL a) = (T.σ a)⁻¹)
  (hlod : ∀ l a, T.lo (T.σ a * l) (dualL a) = R.dual (T.lo l a))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x) (hDL : M.DualLines)
  (hld : ∀ x, M.isLine x → M.isLine (R.dual x))
  (Sm : (visReach K readers hreaders M hA hT hL D c₀ lv nu letterOf hx slotOf).StringMatch)

include hσd hlod hDL hld in
/-- For the inverse matching, compare the numbers with the outside-in front. -/
theorem visMatch_symm_band_of_pos (Y : ℕ) (a : G) (z : Z) (ς ρ : H) (c : Fin M.blocks) (t : TSel readers)
    (hw : t.letters = (plusNodeWord D letterOf dualL Y).map dualL)
    (hp : ∀ j < t.length, R.posOf (stringSelOf D lv nu letterOf slotOf hrc Y a z
      (nodePerm (T := T) D letterOf Y * ρ)) j = t.pos j) :
    (Sm.m Y a z ς).symm (ρ, c) = (bandInLift T readers t ρ, bandInStation T readers hreaders (M := M) t ρ c) := by
  obtain ⟨hs, hl⟩ := dualSelOf_eq_bandSel hσd hlod lv nu slotOf hrc hreaders Y a z ρ t hw hp
  exact visMatch_symm_band hrc hDL hld Sm T readers hreaders t Y a z ς ρ c hs hl

include hσd hlod hDL hld in
/-- For the forward matching, compare the numbers with the inside-out front. -/
theorem visMatch_fwd_band_of_pos (Y : ℕ) (a : G) (z : Z) (ς ρ : H) (c : Fin M.blocks) (t : TSel readers)
    (hw : TSel.letters t.reverse = plusNodeWord D letterOf dualL Y)
    (hp : ∀ j < t.length, R.posOf (stringSelOf D lv nu letterOf slotOf hrc Y a z ρ) j =
      t.pos (t.length - 1 - j)) :
    Sm.m Y a z ς (ρ, c) = (bandInLift T readers t ρ, bandInStation T readers hreaders (M := M) t ρ c) := by
  obtain ⟨hs, hl⟩ := selOf_eq_bandSel hσd hlod lv nu slotOf hrc hreaders Y a z ρ t hw hp
  exact visMatch_fwd_band hrc hDL hld Sm T readers hreaders t Y a z ς ρ c hs hl


end Vis
end SymPlGH.Paper.Section14Record
