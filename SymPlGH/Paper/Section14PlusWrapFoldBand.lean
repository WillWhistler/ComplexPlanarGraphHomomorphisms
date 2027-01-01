module

public import SymPlGH.Paper.Section14PlusWrapFold
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-!
# The maps of the letters of a band as a recursion threaded through its letters (Lemma 14.51)

Along a band the maps `Ω` of the letters (`bandMapsOf`) are read, from the outside in, at a state passed from the
outside in: the right lift and the station at the letter, moved by the letter to the lift past its number and the
station reached through the matching of its dual letter (`bandLetterNext`). The datum of a letter is its discrete data
(the letter of the gate, the labels of the gate and the top label of the regrouped inner disc), the numbers of its two
ends and the front word of the inner disc at the letter (`bandLetterData`). So the maps of the letters are the maps of
a threaded recursion (`bandMapsOf_eq_threadMaps`), and the state at the inside is the right lift and the station of the
wrapped disc (`threadNext_bandLetterData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Record (threadMaps threadRun threadNext)

section Band

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The datum of a letter of a band**: its discrete data (the letter of the gate, the labels of the gate, the top
label of the regrouped inner disc), the numbers of its two ends, and the front word of the inner disc at the letter. -/
abbrev BandLetterD := (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms) ×
  (Σ a : Fin n, Fin (readers a)) × (Σ a : Fin n, Fin (readers a)) × List (Fin n)

/-- **The state moved by a letter**: the right lift past the number of its dual end, the station reached through the
matching of its dual letter. -/
def bandLetterNext (a : BandLetterD (R := R) readers rc) (st : H × Fin M.blocks) : H × Fin M.blocks :=
  (leftLift T.σ [a.2.2.1.1] st.1, bandNextStation T readers hreaders st.1 a.2.2.1 st.2)

/-- **The map of a letter at its state**: `bandStageMap` at the datum of the letter, the right lift and the station
of the state. -/
def bandLetterMap (a : BandLetterD (R := R) readers rc) (st : H × Fin M.blocks) : M.PRow →ₗ[L.K] M.PRow :=
  bandStageMap ML T mat A readers hreaders rc a.1.1 a.2.1 a.2.2.1 st.1 a.2.2.2 a.1.2.1 a.1.2.2 st.2
    (bandNextStation T readers hreaders st.1 a.2.2.1 st.2)

variable {readers rc}

/-- **The data of the letters of a band**, from the outside in: at each letter its discrete data, the numbers of its
two ends and the front word of the inner disc at the letter (`w` at the last letter). -/
def bandLetterData (w : List (Fin n)) : (Xs : List ι) → TSel readers → TSel readers →
    List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms) → List (BandLetterD (R := R) readers rc)
  | [_], s :: _, t :: _, p :: _ => [(p, s, t, w)]
  | _ :: x' :: X, s :: tL, t :: tRr, p :: ps =>
      (p, s, t, bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X))) :: bandLetterData w (x' :: X) tL tRr ps
  | _, _, _, _ => []

/-- **The maps of the letters of a band are the maps of the threaded recursion** of the data of its letters, from the
right lift and the station of the band. -/
theorem bandMapsOf_eq_threadMaps {w : List (Fin n)} : ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers)
    (c : Fin M.blocks) (ps : List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms)),
    bandMapsOf ML T mat A readers hreaders rc (w := w) Xs ρ tL tRr c ps =
      threadMaps (bandLetterNext T readers hreaders rc) (bandLetterMap ML T mat A readers hreaders rc)
        (bandLetterData w Xs tL tRr ps) (ρ, c)
  | [], _, _, _, _, _ => by simp [bandMapsOf, bandLetterData, threadMaps]
  | [_], _, [], _, _, _ => by simp [bandMapsOf, bandLetterData, threadMaps]
  | [_], _, _ :: _, [], _, _ => by simp [bandMapsOf, bandLetterData, threadMaps]
  | [_], _, _ :: _, _ :: _, _, [] => by simp [bandMapsOf, bandLetterData, threadMaps]
  | [_], ρ, s :: _, t :: _, c, p :: _ => by
      simp only [bandMapsOf, bandLetterData, threadMaps, bandLetterMap]
  | _ :: _ :: _, _, [], _, _, _ => by simp [bandMapsOf, bandLetterData, threadMaps]
  | _ :: _ :: _, _, _ :: _, [], _, _ => by simp [bandMapsOf, bandLetterData, threadMaps]
  | _ :: _ :: _, _, _ :: _, _ :: _, _, [] => by simp [bandMapsOf, bandLetterData, threadMaps]
  | _ :: x' :: X, ρ, s :: tL, t :: tRr, c, p :: ps => by
      rw [bandMapsOf, bandLetterData, threadMaps,
        bandMapsOf_eq_threadMaps (x' :: X) (leftLift T.σ [t.1] ρ) tL tRr (bandNextStation T readers hreaders ρ t c) ps]
      rfl

/-- **The state at the inside of a band is the right lift and the station of the wrapped disc**, when the numbers of
the ends and the discrete data are one for each letter. -/
theorem threadNext_bandLetterData {w : List (Fin n)} : ∀ (Xs : List ι) (ρ : H) (tL tRr : TSel readers)
    (c : Fin M.blocks) (ps : List (Σ x : ι, Expr.Labels R.Perms readers (bandG (rc x)) × R.Perms)),
    Xs ≠ [] → tL.length = Xs.length → tRr.length = Xs.length → ps.length = Xs.length →
    threadNext (bandLetterNext T readers hreaders rc) (bandLetterData w Xs tL tRr ps) (ρ, c) =
      (bandInLift T readers tRr ρ, bandInStation T readers hreaders tRr ρ c)
  | [], _, _, _, _, _, h, _, _, _ => absurd rfl h
  | [_], ρ, [s], [t], c, [p], _, _, _, _ => by
      simp only [bandLetterData, threadNext, bandLetterNext, bandInLift, bandInStation]
  | [_], _, [], _, _, _, _, h, _, _ => by simp at h
  | [_], _, _ :: _ :: _, _, _, _, _, h, _, _ => by simp at h
  | [_], _, [_], [], _, _, _, _, h, _ => by simp at h
  | [_], _, [_], _ :: _ :: _, _, _, _, _, h, _ => by simp at h
  | [_], _, [_], [_], _, [], _, _, _, h => by simp at h
  | [_], _, [_], [_], _, _ :: _ :: _, _, _, _, h => by simp at h
  | _ :: _ :: _, _, [], _, _, _, _, h, _, _ => by simp at h
  | _ :: _ :: _, _, _ :: _, [], _, _, _, _, h, _ => by simp at h
  | _ :: _ :: _, _, _ :: _, _ :: _, _, [], _, _, _, h => by simp at h
  | _ :: x' :: X, ρ, s :: tL, t :: tRr, c, p :: ps, _, hL, hR, hP => by
      rw [bandLetterData, threadNext]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL hR hP
      rw [show bandLetterNext T readers hreaders rc (p, s, t, bandLeftW fa (x' :: X) ++ (w ++ bandRightW fb (x' :: X)))
          (ρ, c) = (leftLift T.σ [t.1] ρ, bandNextStation T readers hreaders ρ t c) from rfl,
        threadNext_bandLetterData (x' :: X) _ tL tRr _ ps (List.cons_ne_nil _ _) hL hR hP]
      rfl

/-- `bandComp` is the composite `linComp`. -/
theorem bandComp_eq_linComp (Ωs : List (M.PRow →ₗ[L.K] M.PRow)) :
    bandComp Ωs = SymPlGH.Paper.Section14Record.linComp Ωs := rfl

end Band

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

section Map

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {α β S : Type*}

/-- **The maps of the letters read through a decoding of the data** are the maps at the decoded data. -/
theorem threadMaps_map (dec : α → β) (next : β → S → S) (Ωl : β → S → V →ₗ[K] V) :
    ∀ (l : List α) (s : S),
      threadMaps (fun a => next (dec a)) (fun a => Ωl (dec a)) l s = threadMaps next Ωl (l.map dec) s
  | [], _ => rfl
  | a :: l, s => by
      simp only [threadMaps, List.map_cons]
      rw [threadMaps_map dec next Ωl l (next (dec a) s)]

/-- **The state at the inside read through a decoding of the data** is the state at the decoded data. -/
theorem threadNext_map (dec : α → β) (next : β → S → S) :
    ∀ (l : List α) (s : S), threadNext (fun a => next (dec a)) l s = threadNext next (l.map dec) s
  | [], _ => rfl
  | a :: l, s => by
      simp only [threadNext, List.map_cons]
      rw [threadNext_map dec next l (next (dec a) s)]

end Map

end SymPlGH.Paper.Section14Record
