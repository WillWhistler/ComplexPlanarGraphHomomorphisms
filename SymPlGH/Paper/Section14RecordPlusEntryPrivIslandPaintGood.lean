module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandPaintAny

/-!
# Colourings of the legs and of a local tensor with good colours (Section 14.10, Lemma 14.47; proof of Lemma
14.23)

The colourings of `paintOK_readsAt` and `paintOK_wrapOcc` with every colour good at its letter (`PaintOK` with a
property `Good`), for legs of one letter each: the legs give their two letters the colour of their target
(`paintOK_readsAt_good`), and a local tensor gives its source the colours passed down its input legs and its target the
colours pulled back up its output legs (`paintOK_wrapOcc_good`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A leg of one letter**: a reader, a single selection, or the identity of a port of one letter. -/
def PaintLegOne (ws : WordProgram) {n : ℕ} {S : CouponSignature n} (e : CExpr S) : Prop :=
  (∃ b, e = .read b) ∨ (∃ b, e = .select [b]) ∨ (∃ w, e = .identity w ∧ (portWordAt ws w).length = 1)

section Good

variable {Q : PlusData} (Cat : PlusCatalogue Q) (ws₀ : WordProgram) {RT : RecordDatum Q.L} {H : Type} [Group H]
  {T : LiftedLetters RT Q.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr Q.R.signature → H} {X : CompressedExpansion Q.R.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {y : List (Fin d)} {Good : ℕ × ℕ → SiteColour → Prop}

set_option hygiene false in
local notation "𝐏𝐆" => PaintOK T code act inProgram outP X ws passes y Good

theorem paintLegOne_inLen {e : CExpr Q.R.signature} (he : PaintLegOne ws e) : inLen ws e = 1 := by
  rcases he with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, hw⟩
  · rfl
  · rfl
  · simp [inLen, hw]

theorem paintLegOne_runTgt {e : CExpr Q.R.signature} (he : PaintLegOne ws e) (o : ℕ) : (runTgt ws e o).length = 1 := by
  rcases he with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, hw⟩
  · rfl
  · simp [runTgt]
  · simp [runTgt, lettersAt, hw]

/-- **A leg of one letter passes its colour**, good at its letters. -/
theorem paintOK_paintLegOne {ρ : H} {e : CExpr Q.R.signature} {vb o : ℕ} {S Tg : ℕ → SiteColour} (he : PaintLegOne ws e)
    (hST : Tg 0 = S 0) (hG0 : Good (o, 0) (Tg 0)) (hG1 : ((∃ b, e = .read b) ∨ ∃ b, e = .select [b]) → Good (o, 1) (Tg 0))
    (hbot : ∀ x, Good x SiteColour.bot) : 𝐏𝐆 ρ e vb o S Tg := by
  rcases he with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨w, rfl, hw⟩
  · exact paintOK_read hST (by rw [← hST]; exact hG0) (hG1 (Or.inl ⟨b, rfl⟩)) hbot
  · refine paintOK_select (fun _ => hST) (fun j hj => ?_) (fun j hj => ?_) hbot
    · obtain rfl : j = 0 := by simp at hj; omega
      rw [← hST]; exact hG0
    · obtain rfl : j = 0 := by simp at hj; omega
      exact hG1 (Or.inr ⟨b, rfl⟩)
  · refine paintOK_identity (fun j hj => ?_) (fun j hj => ?_) hbot
    · obtain rfl : j = 0 := by omega
      exact hST
    · obtain rfl : j = 0 := by omega
      rw [← hST]; exact hG0

/-- **Legs of one letter pass the colours with the moves of the letters**, good at their letters. -/
theorem paintOK_readsAt_good (lg : ℕ → Letter → CExpr Q.R.signature)
    (hemp : (portWordAt ws (Cat.emptyAddr ws₀, false)).length = 0) (hbot : ∀ x, Good x SiteColour.bot) :
    ∀ (u : Word) (off : ℕ), (∀ o a, a ∈ u → PaintLegOne ws (lg o a)) →
      ∀ (ρ : H) (vb o : ℕ) (S Tg : ℕ → SiteColour),
      (∀ j, Tg j = SiteColour.push (movesPerm (srcMoves T code act inProgram outP X ws ρ (Cat.readsAt ws₀ lg off u) vb y j))
        (S j)) →
      (∀ (j : ℕ) (a : Letter), u[j]? = some a → Good (o + j, 0) (Tg j) ∧
        (((∃ b, lg (off + j) a = .read b) ∨ ∃ b, lg (off + j) a = .select [b]) → Good (o + j, 1) (Tg j))) →
      𝐏𝐆 ρ (Cat.readsAt ws₀ lg off u) vb o S Tg
  | [], off, _, ρ, vb, o, S, Tg, h, _ => by
      simp only [PlusCatalogue.readsAt]
      exact paintOK_identity (fun j hj => by rw [hemp] at hj; omega) (fun j hj => by rw [hemp] at hj; omega) hbot
  | a :: rest, off, hleg, ρ, vb, o, S, Tg, h, hG => by
      simp only [PlusCatalogue.readsAt] at h ⊢
      have hone := hleg off a List.mem_cons_self
      have hl := paintLegOne_inLen hone
      have hlt := paintLegOne_runTgt hone o
      have hm : srcMoves T code act inProgram outP X ws (permLift (outP (Cat.readsAt ws₀ lg (off + 1) rest)) ρ) (lg off a)
          vb y 0 = [] := by
        rcases hone with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨w, hb, -⟩ <;> rw [hb] <;> rfl
      refine paintOK_tensor (Sf := fun j => SiteColour.push (armMove T code act inProgram outP X ws (lg off a)
          (Cat.readsAt ws₀ lg (off + 1) rest) ρ y vb j) (S j)) (Tf := Tg)
        (Sg := fun j => S (inLen ws (lg off a) + j)) (Tg' := fun j => Tg ((runTgt ws (lg off a) o).length + j))
        (paintOK_paintLegOne hone ?_ (hG 0 a rfl).1 (hG 0 a rfl).2 hbot)
        (paintOK_readsAt_good lg hemp hbot rest (off + 1) (fun o' a' ha' => hleg o' a' (List.mem_cons_of_mem _ ha'))
          ρ _ _ _ _ (fun j => ?_) (fun j a' hj => ?_))
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      · rw [h 0, movesPerm_srcMoves_tensor T code act inProgram outP X ws ρ _ _ vb y 0 (by omega), hm, movesPerm, one_mul]
      · rw [h, hlt]
        simp only [srcMoves, hl, show ¬ (1 + j < 1) by omega, ↓reduceIte, show 1 + j - 1 = j by omega]
      · have := hG (j + 1) a' (by simpa using hj)
        have hlc : o + (j + 1) = o + leafCount (lg off a) + j := by
          rcases hone with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨w, hb, -⟩ <;> rw [hb] <;> simp [leafCount] <;> omega
        rw [hlc, show off + (j + 1) = off + 1 + j by omega, show j + 1 = 1 + j by omega] at this
        rw [hlt]
        exact this

end Good

end SymPlGH.Paper.Section14Record
