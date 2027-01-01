module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamLift

/-!
# Positions in a disc with seams read off the tags of the tokens (Lemma 14.36)

A disc is written in prefix order as a list of tags (`Disc.lpTags`), one tag per construction, construction (C1) and
composite, the number of parts of each construction being fixed by its tag (`lpArity`). One part is skipped by one
pass with a count of the parts still expected (`lpSkip`). The position `liftPos Δ Δ' q` in a disc `Δ'` with seams
over wraps of the disc at the position `q` of `Δ` is computed by a walk on the two lists of tags (`lpStep`): a walk
down both discs at once, past every seam before a wrap of `Δ` with the four steps into its two local tensors.
Every step of the walk reads at least one tag of `Δ'`, so as many steps as tags of `Δ'` suffice (`lpLift_tags`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type}

/-! ## The tags of a disc -/

/-- **The tags of a composite** in prefix order. -/
def Term.lpTags : Term W A → List ℕ
  | .atom _ => [9]
  | .ident _ => [10]
  | .comp f g => 11 :: (Term.lpTags f ++ Term.lpTags g)
  | .tensor f g => 12 :: (Term.lpTags f ++ Term.lpTags g)

mutual
/-- **The tags of a disc** in prefix order: the tag of the disc (that of its token), then those of its parts. -/
def Disc.lpTags : Disc W A → List ℕ
  | .local _ none b => 0 :: Body.lpTags b
  | .local _ (some l) b => 1 :: (Term.lpTags l ++ Body.lpTags b)
  | .wrap _ _ chi d => 2 :: (Term.lpTags chi ++ Disc.lpTags d)
  | .bend _ => [3]
  | .pairing d _ _ _ _ => 4 :: Disc.lpTags d
  | .bendFront _ d _ => 5 :: Disc.lpTags d

/-- The tags of a construction (C1) in prefix order. -/
def Body.lpTags : Body W A → List ℕ
  | .nil => [6]
  | .disc d r => 7 :: (Disc.lpTags d ++ Body.lpTags r)
  | .leg _ r => 8 :: Body.lpTags r
end

theorem Disc.lpTags_ne_nil (d : Disc W A) : d.lpTags ≠ [] := by
  rcases d with ⟨_, _ | _, _⟩ | _ | _ | _ | _ <;> simp [Disc.lpTags]

theorem Body.lpTags_ne_nil (b : Body W A) : b.lpTags ≠ [] := by
  rcases b with _ | _ | _ <;> simp [Body.lpTags]

/-! ## Skipping one part -/

/-- The number of parts of a construction with the tag `t`. -/
def lpArity (t : ℕ) : ℕ :=
  if t = 1 ∨ t = 2 ∨ t = 7 ∨ t = 11 ∨ t = 12 then 2 else if t = 0 ∨ t = 4 ∨ t = 5 ∨ t = 8 then 1 else 0

/-- One tag read: the parts still expected and the tags read. -/
def lpSkipStep (s : ℕ × ℕ) (t : ℕ) : ℕ × ℕ := if s.1 = 0 then s else (s.1 - 1 + lpArity t, s.2 + 1)

/-- **The tags past the first part.** -/
def lpSkip (l : List ℕ) : List ℕ := l.drop (l.foldl lpSkipStep (1, 0)).2

theorem lpSkipStep_succ (k n t : ℕ) : lpSkipStep (k + 1, n) t = (k + lpArity t, n + 1) := by
  simp [lpSkipStep]

theorem foldl_lpSkipStep_zero : ∀ (l : List ℕ) (n : ℕ), l.foldl lpSkipStep (0, n) = (0, n)
  | [], _ => rfl
  | t :: l, n => by
      rw [List.foldl_cons, show lpSkipStep (0, n) t = (0, n) by simp [lpSkipStep]]
      exact foldl_lpSkipStep_zero l n

theorem Term.foldl_lpTags : ∀ (t : Term W A) (k n : ℕ) (rest : List ℕ),
    (t.lpTags ++ rest).foldl lpSkipStep (k + 1, n) = rest.foldl lpSkipStep (k, n + t.lpTags.length)
  | .atom _, k, n, rest => by simp [Term.lpTags, lpSkipStep_succ, lpArity]
  | .ident _, k, n, rest => by simp [Term.lpTags, lpSkipStep_succ, lpArity]
  | .comp f g, k, n, rest => by
      simp only [Term.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ, List.append_assoc,
        show lpArity 11 = 2 by simp [lpArity]]
      rw [show k + 2 = (k + 1) + 1 by omega, Term.foldl_lpTags f, Term.foldl_lpTags g]
      simp only [List.length_cons, List.length_append]
      congr 2; omega
  | .tensor f g, k, n, rest => by
      simp only [Term.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ, List.append_assoc,
        show lpArity 12 = 2 by simp [lpArity]]
      rw [show k + 2 = (k + 1) + 1 by omega, Term.foldl_lpTags f, Term.foldl_lpTags g]
      simp only [List.length_cons, List.length_append]
      congr 2; omega

mutual
theorem Disc.foldl_lpTags : ∀ (d : Disc W A) (k n : ℕ) (rest : List ℕ),
    (d.lpTags ++ rest).foldl lpSkipStep (k + 1, n) = rest.foldl lpSkipStep (k, n + d.lpTags.length)
  | .local _ none b, k, n, rest => by
      simp only [Disc.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ,
        show lpArity 0 = 1 by simp [lpArity]]
      rw [Body.foldl_lpTags b]
      simp only [List.length_cons]
      congr 2; omega
  | .local _ (some l) b, k, n, rest => by
      simp only [Disc.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ, List.append_assoc,
        show lpArity 1 = 2 by simp [lpArity]]
      rw [show k + 2 = (k + 1) + 1 by omega, Term.foldl_lpTags l, Body.foldl_lpTags b]
      simp only [List.length_cons, List.length_append]
      congr 2; omega
  | .wrap _ _ chi d, k, n, rest => by
      simp only [Disc.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ, List.append_assoc,
        show lpArity 2 = 2 by simp [lpArity]]
      rw [show k + 2 = (k + 1) + 1 by omega, Term.foldl_lpTags chi, Disc.foldl_lpTags d]
      simp only [List.length_cons, List.length_append]
      congr 2; omega
  | .bend _, k, n, rest => by simp [Disc.lpTags, lpSkipStep_succ, lpArity]
  | .pairing d _ _ _ _, k, n, rest => by
      simp only [Disc.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ,
        show lpArity 4 = 1 by simp [lpArity]]
      rw [Disc.foldl_lpTags d]
      simp only [List.length_cons]
      congr 2; omega
  | .bendFront _ d _, k, n, rest => by
      simp only [Disc.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ,
        show lpArity 5 = 1 by simp [lpArity]]
      rw [Disc.foldl_lpTags d]
      simp only [List.length_cons]
      congr 2; omega

theorem Body.foldl_lpTags : ∀ (b : Body W A) (k n : ℕ) (rest : List ℕ),
    (b.lpTags ++ rest).foldl lpSkipStep (k + 1, n) = rest.foldl lpSkipStep (k, n + b.lpTags.length)
  | .nil, k, n, rest => by simp [Body.lpTags, lpSkipStep_succ, lpArity]
  | .disc d r, k, n, rest => by
      simp only [Body.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ, List.append_assoc,
        show lpArity 7 = 2 by simp [lpArity]]
      rw [show k + 2 = (k + 1) + 1 by omega, Disc.foldl_lpTags d, Body.foldl_lpTags r]
      simp only [List.length_cons, List.length_append]
      congr 2; omega
  | .leg _ r, k, n, rest => by
      simp only [Body.lpTags, List.cons_append, List.foldl_cons, lpSkipStep_succ,
        show lpArity 8 = 1 by simp [lpArity]]
      rw [Body.foldl_lpTags r]
      simp only [List.length_cons]
      congr 2; omega
end

theorem lpSkip_of_foldl {τ rest : List ℕ}
    (h : ∀ k n, (τ ++ rest).foldl lpSkipStep (k + 1, n) = rest.foldl lpSkipStep (k, n + τ.length)) :
    lpSkip (τ ++ rest) = rest := by
  unfold lpSkip
  rw [h 0 0, foldl_lpSkipStep_zero, zero_add, List.drop_left]

theorem Term.lpSkip_lpTags (t : Term W A) (rest : List ℕ) : lpSkip (t.lpTags ++ rest) = rest :=
  lpSkip_of_foldl (Term.foldl_lpTags t · · rest)

theorem Disc.lpSkip_lpTags (d : Disc W A) (rest : List ℕ) : lpSkip (d.lpTags ++ rest) = rest :=
  lpSkip_of_foldl (Disc.foldl_lpTags d · · rest)

theorem Body.lpSkip_lpTags (b : Body W A) (rest : List ℕ) : lpSkip (b.lpTags ++ rest) = rest :=
  lpSkip_of_foldl (Body.foldl_lpTags b · · rest)

/-! ## The seams -/

/-- The first tag, or `99`. -/
def lpHd (l : List ℕ) : ℕ := l.getD 0 99

/-- The tags past the local tensor of the outer layer of a seam. -/
def lpSeamB1 (a : List ℕ) : List ℕ := lpSkip a.tail

/-- The tags past the local tensor of the inner layer of a seam. -/
def lpSeamB3 (a : List ℕ) : List ℕ := lpSkip (lpSeamB1 a).tail.tail

/-- **The tags of the disc inside a seam.** -/
def lpSeamIn (a : List ℕ) : List ℕ := (lpSeamB3 a).tail

/-- The tags past the disc inside a seam. -/
def lpSeamB4 (a : List ℕ) : List ℕ := lpSkip (lpSeamIn a)

/-- **The tags start with a seam**: a local tensor in its port round a construction (C1) of one disc, itself a local
tensor in its port round a construction (C1) of one disc. -/
def lpSeamOK (a : List ℕ) : Bool :=
  decide (lpHd a = 1) && decide (lpHd (lpSeamB1 a) = 7) && decide (lpHd (lpSeamB1 a).tail = 1) &&
    decide (lpHd (lpSeamB3 a) = 7) && decide (lpHd (lpSeamB4 a) = 6) && decide (lpHd (lpSeamB4 a).tail = 6)

/-- **The disc inside a seam**, where the disc is a seam (the pattern of the first case of `liftPos`). -/
def lpSeamView : Disc W A → Option (Disc W A)
  | .local _ (some _) (.disc (.local _ (some _) (.disc d .nil)) .nil) => some d
  | _ => none

/-- The four steps into the two local tensors of a seam. -/
def lpSeamSteps : List Step := [Step.compR, Step.tens_l, Step.compR, Step.tens_l]

/-- The four steps into the disc of a wrap. -/
def lpWrapSteps : List Step := [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

set_option maxHeartbeats 800000 in
theorem lpSeamOK_lpTags (d : Disc W A) (ra : List ℕ) :
    lpSeamOK (d.lpTags ++ ra) = (lpSeamView d).isSome ∧
      ∀ d'', lpSeamView d = some d'' → lpSeamIn (d.lpTags ++ ra) = d''.lpTags ++ 6 :: 6 :: ra ∧
        d''.lpTags.length + 6 ≤ d.lpTags.length := by
  cases d with
  | «local» p lam b =>
    cases lam with
    | none => simp [lpSeamOK, Disc.lpTags, lpHd, lpSeamView]
    | some l =>
      cases b with
      | nil => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView, List.append_assoc,
          Term.lpSkip_lpTags]
      | leg w r => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView, List.append_assoc,
          Term.lpSkip_lpTags]
      | disc d1 r1 =>
        cases d1 with
        | «local» p1 lam1 b2 =>
          cases lam1 with
          | none => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView, List.append_assoc,
              Term.lpSkip_lpTags]
          | some l2 =>
            cases b2 with
            | nil => simp [lpSeamOK, lpSeamB1, lpSeamB3, Disc.lpTags, Body.lpTags, lpHd, lpSeamView,
                List.append_assoc, Term.lpSkip_lpTags]
            | leg w r2 => simp [lpSeamOK, lpSeamB1, lpSeamB3, Disc.lpTags, Body.lpTags, lpHd, lpSeamView,
                List.append_assoc, Term.lpSkip_lpTags]
            | disc d'' r2 =>
              cases r2 <;> cases r1 <;>
                simp [lpSeamOK, lpSeamB1, lpSeamB3, lpSeamIn, lpSeamB4, Disc.lpTags, Body.lpTags, lpHd,
                  lpSeamView, List.append_assoc, Term.lpSkip_lpTags, Disc.lpSkip_lpTags]
              omega
        | wrap _ _ _ _ => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView,
            List.append_assoc, Term.lpSkip_lpTags]
        | bend _ => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView, List.append_assoc,
            Term.lpSkip_lpTags]
        | pairing _ _ _ _ _ => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView,
            List.append_assoc, Term.lpSkip_lpTags]
        | bendFront _ _ _ => simp [lpSeamOK, lpSeamB1, Disc.lpTags, Body.lpTags, lpHd, lpSeamView,
            List.append_assoc, Term.lpSkip_lpTags]
  | wrap _ _ _ _ => simp [lpSeamOK, Disc.lpTags, lpHd, lpSeamView]
  | bend _ => simp [lpSeamOK, Disc.lpTags, lpHd, lpSeamView]
  | pairing _ _ _ _ _ => simp [lpSeamOK, Disc.lpTags, lpHd, lpSeamView]
  | bendFront _ _ _ => simp [lpSeamOK, Disc.lpTags, lpHd, lpSeamView]

set_option maxHeartbeats 800000 in
/-- **`liftPos` at a wrap of `Δ`**: past a seam of `Δ'`, the four steps into its local tensors; at a wrap of `Δ'`,
the four steps into the disc of the wrap; otherwise the position unchanged. -/
theorem liftPos_wrap_lp (p Y : List W) (chi : Term W A) (d d' : Disc W A) (q : List Step) :
    (∀ d'', lpSeamView d' = some d'' →
      liftPos (.wrap p Y chi d) d' q = lpSeamSteps ++ liftPos (.wrap p Y chi d) d'' q) ∧
    (lpSeamView d' = none → (∀ p' Y' chi' d₀, d' ≠ .wrap p' Y' chi' d₀) →
      liftPos (.wrap p Y chi d) d' q = q) := by
  cases d' with
  | «local» p' lam b =>
    cases lam with
    | none => simp [liftPos, lpSeamView]
    | some l =>
      cases b with
      | nil => simp [liftPos, lpSeamView]
      | leg w r => simp [liftPos, lpSeamView]
      | disc d1 r1 =>
        cases d1 with
        | «local» p1 lam1 b2 =>
          cases lam1 with
          | none => simp [liftPos, lpSeamView]
          | some l2 =>
            cases b2 with
            | nil => simp [liftPos, lpSeamView]
            | leg w r2 => simp [liftPos, lpSeamView]
            | disc d'' r2 => cases r2 <;> cases r1 <;> simp [liftPos, lpSeamView, lpSeamSteps]
        | wrap _ _ _ _ => simp [liftPos, lpSeamView]
        | bend _ => simp [liftPos, lpSeamView]
        | pairing _ _ _ _ _ => simp [liftPos, lpSeamView]
        | bendFront _ _ _ => simp [liftPos, lpSeamView]
  | wrap _ _ _ _ => simp [lpSeamView]
  | bend _ => simp [liftPos, lpSeamView]
  | pairing _ _ _ _ _ => simp [liftPos, lpSeamView]
  | bendFront _ _ _ => simp [liftPos, lpSeamView]

/-! ## Prefixes of positions -/

/-- **The steps `l` start the position `q`.** -/
def lpPre : List Step → List Step → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: l, t :: q => decide (s = t) && lpPre l q

theorem lpPre_iff : ∀ (l q : List Step), lpPre l q = true ↔ ∃ r, q = l ++ r
  | [], q => by simp [lpPre]
  | s :: l, [] => by simp [lpPre]
  | s :: l, t :: q => by
      simp only [lpPre, Bool.and_eq_true, decide_eq_true_eq, lpPre_iff l q, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, r, rfl⟩; exact ⟨r, rfl, rfl⟩
      · rintro ⟨r, rfl, rfl⟩; exact ⟨rfl, r, rfl⟩

theorem liftPos_wrap_wrap_lp (p Y : List W) (chi : Term W A) (d : Disc W A) (p' Y' : List W) (chi' : Term W A)
    (d' : Disc W A) (q : List Step) :
    liftPos (.wrap p Y chi d) (.wrap p' Y' chi' d') q =
      if lpPre lpWrapSteps q then lpWrapSteps ++ liftPos d d' (q.drop 4) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, q⟩⟩⟩⟩ <;>
    simp [liftPos, lpPre, lpWrapSteps]

theorem liftPos_localSome_lp (p : List W) (l : Term W A) (b : Body W A) (p' : List W) (l' : Term W A)
    (b' : Body W A) (q : List Step) :
    liftPos (.local p (some l) b) (.local p' (some l') b') q =
      if lpPre [Step.compR] q then [Step.compR] ++ liftPosB b b' (q.drop 1) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPos, lpPre]

theorem liftPos_pairing_lp (d : Disc W A) (L Y R : List W) (a : A) (d' : Disc W A) (L' Y' R' : List W) (a' : A)
    (q : List Step) :
    liftPos (.pairing d L Y R a) (.pairing d' L' Y' R' a') q =
      if lpPre [Step.compL] q then [Step.compL] ++ liftPos d d' (q.drop 1) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPos, lpPre]

theorem liftPos_bendFront_lp (p : List W) (d : Disc W A) (X p' : List W) (d' : Disc W A) (X' : List W)
    (q : List Step) :
    liftPos (.bendFront p d X) (.bendFront p' d' X') q =
      if lpPre [Step.compR, Step.tens_l] q then [Step.compR, Step.tens_l] ++ liftPos d d' (q.drop 2) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, q⟩⟩ <;> simp [liftPos, lpPre]

theorem liftPosB_disc_lp (d : Disc W A) (r : Body W A) (d' : Disc W A) (r' : Body W A) (q : List Step) :
    liftPosB (.disc d r) (.disc d' r') q =
      if lpPre [Step.tens_l] q then [Step.tens_l] ++ liftPos d d' (q.drop 1)
      else if lpPre [Step.tens_r] q then [Step.tens_r] ++ liftPosB r r' (q.drop 1) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPosB, lpPre]

theorem liftPosB_leg_lp (w : List W) (r : Body W A) (w' : List W) (r' : Body W A) (q : List Step) :
    liftPosB (.leg w r) (.leg w' r') q =
      if lpPre [Step.tens_r] q then [Step.tens_r] ++ liftPosB r r' (q.drop 1) else q := by
  rcases q with _ | ⟨_ | _ | _ | _, q⟩ <;> simp [liftPosB, lpPre]

/-! ## The walk -/

/-- **A state of the walk**: the mode (`1` at discs, `2` at constructions (C1), `0` when stopped), the tags of `Δ`
and of `Δ'` from the current parts on, the rest of the position, the position read so far. -/
abbrev LpState : Type := ℕ × List ℕ × List ℕ × List Step × List Step

/-- **One step of the walk**, as the cases of `liftPos` and `liftPosB`. -/
def lpStep (s : LpState) : LpState :=
  if decide (s.1 = 1) then
    if decide (lpHd s.2.1 = 2) && lpSeamOK s.2.2.1 then
      (1, s.2.1, lpSeamIn s.2.2.1, s.2.2.2.1, s.2.2.2.2 ++ lpSeamSteps)
    else if decide (lpHd s.2.1 = 0) && decide (lpHd s.2.2.1 = 0) then
      (2, s.2.1.tail, s.2.2.1.tail, s.2.2.2.1, s.2.2.2.2)
    else if decide (lpHd s.2.1 = 1) && decide (lpHd s.2.2.1 = 1) && lpPre [Step.compR] s.2.2.2.1 then
      (2, lpSkip s.2.1.tail, lpSkip s.2.2.1.tail, s.2.2.2.1.drop 1, s.2.2.2.2 ++ [Step.compR])
    else if decide (lpHd s.2.1 = 2) && decide (lpHd s.2.2.1 = 2) && lpPre lpWrapSteps s.2.2.2.1 then
      (1, lpSkip s.2.1.tail, lpSkip s.2.2.1.tail, s.2.2.2.1.drop 4, s.2.2.2.2 ++ lpWrapSteps)
    else if decide (lpHd s.2.1 = 4) && decide (lpHd s.2.2.1 = 4) && lpPre [Step.compL] s.2.2.2.1 then
      (1, s.2.1.tail, s.2.2.1.tail, s.2.2.2.1.drop 1, s.2.2.2.2 ++ [Step.compL])
    else if decide (lpHd s.2.1 = 5) && decide (lpHd s.2.2.1 = 5) && lpPre [Step.compR, Step.tens_l] s.2.2.2.1 then
      (1, s.2.1.tail, s.2.2.1.tail, s.2.2.2.1.drop 2, s.2.2.2.2 ++ [Step.compR, Step.tens_l])
    else (0, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
  else if decide (s.1 = 2) then
    if decide (lpHd s.2.1 = 7) && decide (lpHd s.2.2.1 = 7) && lpPre [Step.tens_l] s.2.2.2.1 then
      (1, s.2.1.tail, s.2.2.1.tail, s.2.2.2.1.drop 1, s.2.2.2.2 ++ [Step.tens_l])
    else if decide (lpHd s.2.1 = 7) && decide (lpHd s.2.2.1 = 7) && lpPre [Step.tens_r] s.2.2.2.1 then
      (2, lpSkip s.2.1.tail, lpSkip s.2.2.1.tail, s.2.2.2.1.drop 1, s.2.2.2.2 ++ [Step.tens_r])
    else if decide (lpHd s.2.1 = 8) && decide (lpHd s.2.2.1 = 8) && lpPre [Step.tens_r] s.2.2.2.1 then
      (2, s.2.1.tail, s.2.2.1.tail, s.2.2.2.1.drop 1, s.2.2.2.2 ++ [Step.tens_r])
    else (0, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
  else s

/-- The outcome of the walk: the position read so far, then the rest. -/
def lpRes (s : LpState) : List Step := s.2.2.2.2 ++ s.2.2.2.1

/-- **The position in `Δ'` of the disc at the position `q` of `Δ`**, from the tags `ta` of `Δ` and `ta'` of `Δ'`:
as many steps of the walk as tags of `Δ'`. -/
def lpLift (ta ta' : List ℕ) (q : List Step) : List Step := lpRes (lpStep^[ta'.length] (1, ta, ta', q, []))

theorem lpStep_stop (a a' : List ℕ) (q out : List Step) : lpStep (0, a, a', q, out) = (0, a, a', q, out) := by
  simp [lpStep]

theorem lpRes_stop (n : ℕ) (a a' : List ℕ) (q out : List Step) :
    lpRes (lpStep^[n] (0, a, a', q, out)) = out ++ q := by
  rw [Function.iterate_fixed (lpStep_stop a a' q out)]; rfl

theorem lpRes_congr {s s' : LpState} (n : ℕ) (h : lpStep s = s') :
    lpRes (lpStep^[n] (lpStep s)) = lpRes (lpStep^[n] s') := by rw [h]

theorem lpPre_drop {l q : List Step} (h : lpPre l q = true) : l ++ q.drop l.length = q := by
  obtain ⟨r, rfl⟩ := (lpPre_iff l q).mp h
  simp

set_option maxHeartbeats 1600000 in
/-- **The walk computes `liftPos`**: from the tags of two discs (or two constructions (C1)) followed by any tags, with
at least as many steps as tags of the second. -/
theorem lpStep_iterate : ∀ n : ℕ,
    (∀ (d d' : Disc W A) (ra ra' : List ℕ) (q out : List Step), d'.lpTags.length ≤ n →
      lpRes (lpStep^[n] (1, d.lpTags ++ ra, d'.lpTags ++ ra', q, out)) = out ++ liftPos d d' q) ∧
    (∀ (b b' : Body W A) (ra ra' : List ℕ) (q out : List Step), b'.lpTags.length ≤ n →
      lpRes (lpStep^[n] (2, b.lpTags ++ ra, b'.lpTags ++ ra', q, out)) = out ++ liftPosB b b' q)
  | 0 => by
      refine ⟨fun d d' _ _ _ _ h => ?_, fun b b' _ _ _ _ h => ?_⟩
      · exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)) (Disc.lpTags_ne_nil d')
      · exact absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)) (Body.lpTags_ne_nil b')
  | n + 1 => by
      have ih := lpStep_iterate n
      refine ⟨fun d d' ra ra' q out hn => ?_, fun b b' ra ra' q out hn => ?_⟩
      · rw [Function.iterate_succ_apply]
        have hso := lpSeamOK_lpTags d' ra'
        rcases d with ⟨p, _ | l, b⟩ | ⟨p, Y, chi, d0⟩ | X | ⟨d0, L, Y, R, pp⟩ | ⟨p, d0, X⟩
        · rcases d' with ⟨p', _ | l', b'⟩ | _ | _ | _ | _
          · refine (lpRes_congr n (s' := (2, b.lpTags ++ ra, b'.lpTags ++ ra', q, out))
              (by simp [lpStep, Disc.lpTags, lpHd])).trans ?_
            rw [ih.2 b b' ra ra' q out (by simp [Disc.lpTags] at hn; omega)]
            simp [liftPos]
          all_goals simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
        · rcases d' with ⟨p', _ | l', b'⟩ | _ | _ | _ | _
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · rw [liftPos_localSome_lp]
            by_cases hq : lpPre [Step.compR] q = true
            · refine (lpRes_congr n (s' := (2, b.lpTags ++ ra, b'.lpTags ++ ra', q.drop 1, out ++ [Step.compR]))
                (by simp [lpStep, Disc.lpTags, lpHd, hq, List.append_assoc, Term.lpSkip_lpTags])).trans ?_
              rw [ih.2 b b' ra ra' _ _ (by simp [Disc.lpTags] at hn; omega), ite_eq_left hq]
              simp
            · simp [lpStep, Disc.lpTags, lpHd, hq, lpRes_stop]
          all_goals simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
        · have hw := liftPos_wrap_lp p Y chi d0 d' q
          cases hv : lpSeamView d' with
          | some d'' =>
            obtain ⟨hin, hlen⟩ := hso.2 d'' hv
            refine (lpRes_congr n (s' := ((1, (Disc.wrap p Y chi d0).lpTags ++ ra, d''.lpTags ++ 6 :: 6 :: ra', q,
              out ++ lpSeamSteps) : LpState)) ?_).trans ?_
            · simp only [lpStep, hso.1, hv, hin]
              simp [Disc.lpTags, lpHd]
            rw [ih.1 _ d'' ra _ q _ (by omega), hw.1 d'' hv]
            simp
          | none =>
            have hfalse : lpSeamOK (d'.lpTags ++ ra') = false := by rw [hso.1, hv]; rfl
            rcases d' with ⟨p', _ | l', b'⟩ | ⟨p', Y', chi', d0'⟩ | _ | _ | _
            · simp only [lpStep, hfalse]
              simp [Disc.lpTags, lpHd, lpRes_stop, liftPos]
            · simp only [lpStep, hfalse]
              simp [Disc.lpTags, lpHd, lpRes_stop, hw.2 hv (by intro _ _ _ _ h; cases h)]
            · rw [liftPos_wrap_wrap_lp]
              by_cases hq : lpPre lpWrapSteps q = true
              · refine (lpRes_congr n (s' := (1, d0.lpTags ++ ra, d0'.lpTags ++ ra', q.drop 4, out ++ lpWrapSteps))
                  ?_).trans ?_
                · simp only [lpStep, hfalse]
                  simp [Disc.lpTags, lpHd, hq, List.append_assoc, Term.lpSkip_lpTags]
                rw [ih.1 d0 d0' ra ra' _ _ (by simp [Disc.lpTags] at hn; omega), ite_eq_left hq]
                simp
              · simp only [lpStep, hfalse]
                simp [Disc.lpTags, lpHd, hq, lpRes_stop]
            all_goals simp only [lpStep, hfalse]
            all_goals simp [Disc.lpTags, lpHd, lpRes_stop, hw.2 hv (by intro _ _ _ _ h; cases h)]
        · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos_bend]
        · rcases d' with ⟨p', _ | l', b'⟩ | _ | _ | ⟨d0', L', Y', R', pp'⟩ | _
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · rw [liftPos_pairing_lp]
            by_cases hq : lpPre [Step.compL] q = true
            · refine (lpRes_congr n (s' := (1, d0.lpTags ++ ra, d0'.lpTags ++ ra', q.drop 1, out ++ [Step.compL]))
                (by simp [lpStep, Disc.lpTags, lpHd, hq])).trans ?_
              rw [ih.1 d0 d0' ra ra' _ _ (by simp [Disc.lpTags] at hn; omega), ite_eq_left hq]
              simp
            · simp [lpStep, Disc.lpTags, lpHd, hq, lpRes_stop]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
        · rcases d' with ⟨p', _ | l', b'⟩ | _ | _ | _ | ⟨p', d0', X'⟩
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · simp [lpStep, Disc.lpTags, lpHd, lpRes_stop, liftPos]
          · rw [liftPos_bendFront_lp]
            by_cases hq : lpPre [Step.compR, Step.tens_l] q = true
            · refine (lpRes_congr n (s' := (1, d0.lpTags ++ ra, d0'.lpTags ++ ra', q.drop 2,
                out ++ [Step.compR, Step.tens_l])) (by simp [lpStep, Disc.lpTags, lpHd, hq])).trans ?_
              rw [ih.1 d0 d0' ra ra' _ _ (by simp [Disc.lpTags] at hn; omega), ite_eq_left hq]
              simp
            · simp [lpStep, Disc.lpTags, lpHd, hq, lpRes_stop]
      · rw [Function.iterate_succ_apply]
        rcases b with _ | ⟨d0, r⟩ | ⟨w, r⟩ <;> rcases b' with _ | ⟨d0', r'⟩ | ⟨w', r'⟩
        all_goals try (simp [lpStep, Body.lpTags, lpHd, lpRes_stop, liftPosB]; done)
        · rw [liftPosB_disc_lp]
          by_cases hq : lpPre [Step.tens_l] q = true
          · refine (lpRes_congr n (s' := (1, d0.lpTags ++ (r.lpTags ++ ra), d0'.lpTags ++ (r'.lpTags ++ ra'), q.drop 1,
              out ++ [Step.tens_l])) (by simp [lpStep, Body.lpTags, lpHd, hq])).trans ?_
            rw [ih.1 d0 d0' _ _ _ _ (by simp [Body.lpTags] at hn; omega), ite_eq_left hq]
            simp
          · by_cases hr : lpPre [Step.tens_r] q = true
            · refine (lpRes_congr n (s' := (2, r.lpTags ++ ra, r'.lpTags ++ ra', q.drop 1, out ++ [Step.tens_r]))
                (by simp [lpStep, Body.lpTags, lpHd, hq, hr, List.append_assoc, Disc.lpSkip_lpTags])).trans ?_
              rw [ih.2 r r' _ _ _ _ (by simp [Body.lpTags] at hn; omega), ite_eq_right hq, ite_eq_left hr]
              simp
            · simp [lpStep, Body.lpTags, lpHd, hq, hr, lpRes_stop]
        · rw [liftPosB_leg_lp]
          by_cases hr : lpPre [Step.tens_r] q = true
          · refine (lpRes_congr n (s' := (2, r.lpTags ++ ra, r'.lpTags ++ ra', q.drop 1, out ++ [Step.tens_r]))
              (by simp [lpStep, Body.lpTags, lpHd, hr])).trans ?_
            rw [ih.2 r r' _ _ _ _ (by simp [Body.lpTags] at hn; omega), ite_eq_left hr]
            simp
          · simp [lpStep, Body.lpTags, lpHd, hr, lpRes_stop]

/-- **The walk on the tags of two discs is `liftPos`.** -/
theorem lpLift_tags (d d' : Disc W A) (q : List Step) : lpLift d.lpTags d'.lpTags q = liftPos d d' q := by
  have h := (lpStep_iterate d'.lpTags.length).1 d d' [] [] q [] le_rfl
  simpa [lpLift] using h

/-- A fold reading no entries is an iteration of the step. -/
theorem foldl_lpStep {α : Type} : ∀ (l : List α) (s : LpState),
    l.foldl (fun s _ => lpStep s) s = lpStep^[l.length] s
  | [], _ => rfl
  | _ :: l, s => by
      rw [List.foldl_cons, foldl_lpStep l, List.length_cons, Function.iterate_succ_apply]

end SymPlGH.Paper.Section14Composite
