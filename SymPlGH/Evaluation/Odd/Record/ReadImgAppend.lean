module

public import SymPlGH.Evaluation.Odd.Record.RefinedExtended
public import SymPlGH.Evaluation.Frames.MergedFrameReadImages

/-!
# Read images along a concatenation of words of sorts

See Lemmas 13.19 and 15.17.

For actions read on the lines of a merged frame at the sorts of two words of sorts (`MergedFrame.ReadImg` at each
position), the read images along the concatenation of the words (`MergedFrame.ReadImg.append`) read the images along
the concatenation (`ReaderSystem.appendImg`): at a position of the first word by the first family, at a position of the
second word by the second family. The line carrying a coordinate at a position of the first or of the second word is
the line carrying it there (`ReadImg.append_line_left`, `ReadImg.append_line_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (MF : MergedFrame σ slots k)

/-- The place of a slot read at an equal sort. -/
theorem place_cast {s s' : σ} (e : s = s') (i : Fin (slots s)) :
    MF.place s i = MF.place s' (Fin.cast (congrArg slots e) i) := by
  subst e
  rfl

variable {MF} {l1 l2 : List σ} {A : Fin l1.length → Type} {B : Fin l2.length → Type}
  {imgA : ∀ t, Fin (slots (l1.get t)) → A t → Fin k → ℂ} {imgB : ∀ t, Fin (slots (l2.get t)) → B t → Fin k → ℂ}

/-- **The read images along a concatenation of words of sorts**: at a position of the first word those of the first
family, at a position of the second word those of the second. -/
def ReadImg.append (rA : ∀ t, MF.ReadImg (l1.get t) (imgA t)) (rB : ∀ t, MF.ReadImg (l2.get t) (imgB t))
    (t : Fin (l1 ++ l2).length) :
    MF.ReadImg ((l1 ++ l2).get t) (ReaderSystem.appendImg (slots := slots) imgA imgB t) :=
  if h : t.1 < l1.length then
    { line := fun x =>
        (rA ⟨t.1, h⟩).line (cast (show ReaderSystem.appendTy A B t = A ⟨t.1, h⟩ from dite_eq_left h) x)
      line_sort := fun x => ((rA ⟨t.1, h⟩).line_sort _).trans (ReaderSystem.get_append_lt t h).symm
      join := fun i x => by
        rw [MF.place_cast (ReaderSystem.get_append_lt t h) i, (rA ⟨t.1, h⟩).join]
        unfold ReaderSystem.appendImg
        rw [dite_eq_left h] }
  else
    { line := fun x => (rB ⟨t.1 - l1.length, ReaderSystem.lt_of_not_lt_append t h⟩).line
        (cast (show ReaderSystem.appendTy A B t = B ⟨t.1 - l1.length, ReaderSystem.lt_of_not_lt_append t h⟩ from
          dite_eq_right h) x)
      line_sort := fun x => ((rB _).line_sort _).trans (ReaderSystem.get_append_ge t h).symm
      join := fun i x => by
        rw [MF.place_cast (ReaderSystem.get_append_ge t h) i, (rB _).join]
        unfold ReaderSystem.appendImg
        rw [dite_eq_right h] }

/-- **The line of a coordinate at a position of the first word** is its line there. -/
theorem ReadImg.append_line_left (rA : ∀ t, MF.ReadImg (l1.get t) (imgA t))
    (rB : ∀ t, MF.ReadImg (l2.get t) (imgB t)) (t : Fin l1.length)
    (x : ReaderSystem.appendTy A B (ReaderSystem.leftIdx t)) :
    (ReadImg.append rA rB (ReaderSystem.leftIdx t)).line x =
      (rA t).line (cast (ReaderSystem.appendTy_left t) x) := by
  unfold ReadImg.append
  rw [dite_eq_left (show (ReaderSystem.leftIdx (l2 := l2) t).1 < l1.length from t.2)]
  rfl

/-- **The line of a coordinate at a position of the second word** is its line there. -/
theorem ReadImg.append_line_right (rA : ∀ t, MF.ReadImg (l1.get t) (imgA t))
    (rB : ∀ t, MF.ReadImg (l2.get t) (imgB t)) (t : Fin l2.length)
    (x : ReaderSystem.appendTy A B (ReaderSystem.rightIdx t)) :
    (ReadImg.append rA rB (ReaderSystem.rightIdx t)).line x =
      (rB t).line (cast (ReaderSystem.appendTy_right t) x) := by
  have hge : ¬ (ReaderSystem.rightIdx (l1 := l1) t).1 < l1.length := by simp [ReaderSystem.rightIdx]
  have key : ∀ (u : Fin l2.length) (_ : u = t) (c : ReaderSystem.appendTy A B (ReaderSystem.rightIdx t) = B u),
      (rB u).line (cast c x) = (rB t).line (cast (ReaderSystem.appendTy_right t) x) := by
    intro u hu c
    subst hu
    rfl
  unfold ReadImg.append
  rw [dite_eq_right hge]
  exact key _ (ReaderSystem.rightIdx_sub t) _

end SymPlGH.Evaluation.Frames.MergedFrame
