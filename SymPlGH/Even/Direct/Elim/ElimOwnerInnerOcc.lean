module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerCuts

/-!
# The ends of an owner read by their start readers

Lemmas 14.34 and 14.37 (every strand has a chosen start, at an end or at a cut of a circle, with a variable x_tau; the
decorated letters of a word, one segment per letter), at the typed datum (Lemma 14.37: the start reader of a label
reads its start letter at its lift).

A segment of one letter of a word typed by segments reads the letter of the word at its place
(`decoWordAt_seg_one`). An end of a coupon of an owner of the route read by a variable, at which its strand leaves its
letter, is typed by the unit when the variable reads the letter of the end at the lift of the end in its coupon
expression (`endTyped_readerStart`): the carried position of its reader is a start of the owner, so a mark of the node,
and the segment of its letter is a letter node. The output letters of an occurrence off the rails are read so
(`readerLift_occOut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- **A segment of one letter reads the letter of the word of its segments at its place.** -/
theorem decoWordAt_seg_one (P : DecoProgram) : ∀ (l : List (ℕ × Bool × Bool × ℕ)), (∀ σ ∈ l, P.len σ.1 = 1) →
    ∀ i, i < l.length →
      decoWordAt P (l.getD i (0, false, false, 0)).1 (l.getD i (0, false, false, 0)).2.1 =
        [(segDecoWord P l).getD i ((0, false), (0, 0), [])]
  | [], _, i, hi => absurd hi (by simp)
  | σ :: l, hone, i, hi => by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
        ((length_decoWordAt P σ.1 σ.2.1).trans (hone σ List.mem_cons_self))
      have hcons : segDecoWord P (σ :: l) = x :: segDecoWord P l := by
        simp [segDecoWord, hx]
      cases i with
      | zero => simp [hcons, hx]
      | succ i =>
          rw [hcons]
          simpa using decoWordAt_seg_one P l (fun τ hτ => hone τ (List.mem_cons_of_mem _ hτ)) i
            (by simpa using hi)

/-- The letter of a decorated letter of a word is the letter of its word of letters at its place. -/
theorem getD_decoLetter_fst (l : List DecoLetter) (i : ℕ) :
    (l.getD i ((0, false), (0, 0), [])).1 = (l.map Prod.fst).getD i (0, false) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- **A word typed by segments of one letter has one letter per segment.** -/
theorem length_word_of_segs {ws : WordProgram} {P : DecoProgram} (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    {l : List (ℕ × Bool × Bool × ℕ)} {A : ℕ} (hone : ∀ σ ∈ l, segWidth ws σ = 1) (h : segDecoWord P l = P.word A) :
    (ws.word A).length = l.length := by
  rw [← sum_segWidth_of_word ws P hws h, sum_segWidth_eq_length hone]

section Starts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {cw cv : ℕ → List AccTerm}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin R₀.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail : Letter → Bool}
  {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
  {ws0 : WordProgram} {listOne : ℕ → Bool} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
  {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg}

/-- **An end of a coupon of an owner of the route read by a variable, at which its strand leaves its letter, is typed
by the unit** Lemmas 14.34 and 14.37: the variable of its reader reads the letter of the end at
the lift of the end in its coupon expression, the starts of the owner are marks of the node, and the segments of the
letters of the owner are letter nodes. -/
theorem endTyped_readerStart
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    (hnode : ∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), ∃ p, P.node σ.1 = .letter p) (ρ : H) {mk : StartMarks}
    {cn : CExpr R₀.signature}
    (hcn : ∀ j < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length,
      (varLifts T X ws cn ρ)[j]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[j]?)
    (hreads : ReadsAt T X ws st mk cn ρ)
    (hmk : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true → (carriedLabel P e, e.2.2) ∈ mk.1)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) {y : ℕ × ℕ} {b : Bool}
    (hy : ReaderEnd NT rail ws0 transportLabel c y b) (hout : Expr.endOut lab (y, b) = false)
    (hlift : (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2))
        (atomLift T X ws NT ra cutsAt r ρ c.2.2))[readerVar NT ws ra c 0 y b]? =
      some (some (X.letterOf ((ws.word (ra y.1)).getD y.2 (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) (atomLift T X ws NT ra cutsAt r ρ y.1) (y, b))) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 (y, b) := by
  have hy1 : y.1 = c.2.1 ∨ y.1 = c.2.2 := by
    rcases hy with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
    · exact Or.inr h1
    · exact Or.inr h1
    · exact Or.inl h1
  have hya : y.1 ∈ r.addresses := by
    rcases hy1 with h | h <;> rw [h]
    · exact (recipeTriples_addresses r c hc).1
    · exact (recipeTriples_addresses r c hc).2
  have hy2 : y.2 < (ws0.word y.1).length := by
    rcases hy with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, h3, -⟩ | ⟨-, h1, h2, -⟩
    · rw [h1]; exact h2
    · rw [h1, h2]; exact h3
    · rw [h1]; omega
  have hyS : y.2 < (segs (ra y.1)).length := by
    rw [F.readers.len y.1 hya]
    exact hy2
  obtain ⟨e, he, hv, h1, h2⟩ := readerEnd_entry_atomVar NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
    tabSteps tabV rail TableOK ws0 transportLabel coreOf chartL hws F.fresh F.inFlags r 0 0 [] F.nodup F.occEmpty
    F.words F.atoms (by simp [F.src]) F.readers c hc y b hy
  -- the reader is a start: the strand leaves the letter at the end
  have hstart : recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true := by
    rw [h1, F.dir y.1 hya y.2 hy2]
    have hne : (Expr.labOf lab y).2.2 ≠ b := by simpa [Expr.endOut] using hout
    simpa using hne
  -- the segment of the letter is a letter node of one letter
  have hseg : (segs (ra y.1)).getD y.2 (0, false, false, 0) ∈ segs (ra y.1) := by
    rw [List.getD_eq_getElem _ _ hyS]
    exact List.getElem_mem hyS
  obtain ⟨p, hp⟩ := hnode y.1 hya _ hseg
  have hW := wordsOK_of_mem_triples r F.words c hc
  have hsegw : segDecoWord P (segs (ra y.1)) = P.word (ra y.1) := by
    rcases hy1 with h | h <;> rw [h]
    · exact hW.1
    · exact hW.2.1
  have hdeco := decoWordAt_seg_one P (segs (ra y.1))
    (fun σ h => len_of_segWidth ws P hws (F.readers.one y.1 hya σ h)) y.2 hyS
  rw [hsegw] at hdeco
  have hd1 : ((P.word (ra y.1)).getD y.2 ((0, false), (0, 0), [])).1 = (ws.word (ra y.1)).getD y.2 (0, false) := by
    rw [getD_decoLetter_fst, hws]
  have hlt : readerVar NT ws ra c 0 y b < nVars (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) := by
    have h := (List.getElem?_eq_some_iff.mp hlift).1
    rwa [length_varLifts_eq_nVars] at h
  refine endTyped_readerEnd hdual F.nodup hc hy1 ρ hcn hreads (hmk e he hstart) h2 (by rw [hv, Nat.zero_add]) hlt hp
    hdeco ?_
  rw [hd1]
  exact hlift

/-- **The output letters of an occurrence of an owner of the route off the rails are read at their places** by their
readers (Lemmas 14.34 and 14.37): the variable `1 + i` reads the letter `i` at the lift of its place, also at a
decoder, whose leg is on the rails. -/
theorem readerLift_occOut (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hL : NT.listOne c.1 = false) {i : ℕ}
    (hi : i < (ws0.word c.2.2).length) (hoff : rail (Expr.letterOf ws0 (c.2.2, i)) = false) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[readerVar NT ws ra c 0 (c.2.2, i) false]? =
      some (some (X.letterOf ((ws.word (ra c.2.2)).getD i (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.2, i), false)) := by
  obtain ⟨-, ht, hocc, -⟩ := wordsOK_of_mem_triples r F.words c hc
  obtain ⟨k, hk, hin, hout, -, -⟩ := hocc hL
  have hin0 : R₀.signature.input k = [] := by rw [hin, F.occEmpty c hc hL, List.map_nil]
  have hct := (recipeTriples_addresses r c hc).2
  have hlenW : (ws.word (ra c.2.2)).length = (ws0.word c.2.2).length := by
    rw [length_word_of_segs hws (F.readers.one c.2.2 hct) ht, F.readers.len c.2.2 hct]
  have hiw : i < (ws.word (ra c.2.2)).length := by omega
  have hrv : readerVar NT ws ra c 0 (c.2.2, i) false = 1 + i := by
    simp only [readerVar, hL, Bool.false_eq_true, ↓reduceIte]
  rw [hrv]
  cases hd : decoderLeg NT ws c.1 (ra c.2.2) k with
  | none =>
      rw [readerLift_occ hL hk hd hin0 hout hiw ρ, List.getD_eq_getElem _ _ hiw]
  | some r' =>
      obtain ⟨hdec, c', y', hsplit, hr', -⟩ := decoderLeg_spec hd
      have hleg : R₀.signature.output k =
          (R₀.signature.output k).dropLast ++ (portWordAt ws (r', false)).map X.letterOf := by
        rw [hout, hsplit]
        simp [portWordAt, hr']
      have hrail := F.readers.dec c hc hL hdec
      have hne : i ≠ (ws0.word c.2.2).length - 1 := by
        rintro rfl
        rw [hrail] at hoff
        exact absurd hoff (by decide)
      have hi' : i < (R₀.signature.output k).dropLast.length := by
        rw [List.length_dropLast, hout, List.length_map]
        omega
      exact readerLift_dec hL hk hd hin0 hout hleg hi' ρ

end Starts

end SymPlGH.Record.Direct
