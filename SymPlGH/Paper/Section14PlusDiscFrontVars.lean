module

public import SymPlGH.Paper.Section14PlusDiscList
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1

/-!
# The coordinates of the fronts of the discs (proof of Lemma 14.36)

In the proof of Lemma 14.36 the numbers at which a disc of the pruned family is read are the labels of the expanded
text at coordinates of its readers: every letter of the front of a disc carries the label at one reader coordinate.
The coordinates are fixed from the outermost disc inwards, by the construction that makes each disc: the front of the
outermost disc is empty; a construction (C1) gives each disc of its body the part of its front at the place of the disc
in the body; a construction (C2) gives the wrapped disc the middle of its front; a pairing (C3) gives the paired disc its
front with the coordinates of the readers of the pairing inserted at the place of `Y Y^∨`; a wire bent into the front
(C3) gives the inner disc the front without the bent letters.

* `dFrontLen`, `bFrontLen`: the length of the front of a disc and of a construction (C1), from the lengths of strings;
  with the lengths of the strings, the length of the front (`dFrontLen_length`);
* `frontVarsOf`, `bodyFrontVarsOf`: **the discs of the pruned family at their positions, with the coordinates of their
  fronts**; their positions are those of the pruned family (`map_fst_frontVarsOf`), and every coordinate list has the
  length of the front (`frontVarsOf_length`);
* `TSelReadAt`, `tselTake_readAt`, `tselDrop_readAt`, `readAt_append`: a numbered word read off labels at a list of
  coordinates; the parts of the front split by a construction are read at the parts of the coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

/-! ## The lengths of the fronts -/

section Lengths

variable {W A : Type} (wl : List W → ℕ)

mutual
/-- **The length of the front of a disc**, from the lengths `wl` of its strings. -/
def dFrontLen : Disc W A → ℕ
  | .local _ _ b => bFrontLen b
  | .wrap _ X _ d => wl X + (dFrontLen d + wl X)
  | .bend X => wl X + wl X
  | .pairing _ L _ R _ => wl L + wl R
  | .bendFront _ d X => dFrontLen d + wl X

/-- The length of the front of a construction (C1), from the lengths of its strings. -/
def bFrontLen : Body W A → ℕ
  | .nil => 0
  | .disc d r => dFrontLen d + bFrontLen r
  | .leg w r => wl w + bFrontLen r
end

variable (K : Kinds W A)

mutual
/-- **With the lengths of the strings, the length of the front.** -/
theorem dFrontLen_length : ∀ d : Disc W A, dFrontLen List.length d = (Disc.front K d).length
  | .local _ _ b => by rw [dFrontLen, Disc.front, bFrontLen_length b]
  | .wrap _ X _ d => by
      simp only [dFrontLen, Disc.front, List.length_append, dualStr, List.length_reverse, List.length_map,
        dFrontLen_length d]
  | .bend X => by simp [dFrontLen, Disc.front, dualStr]
  | .pairing _ L _ R _ => by simp [dFrontLen, Disc.front]
  | .bendFront _ d X => by
      simp only [dFrontLen, Disc.front, List.length_append, dualStr, List.length_reverse, List.length_map,
        dFrontLen_length d]

theorem bFrontLen_length : ∀ b : Body W A, bFrontLen List.length b = (Body.front K b).length
  | .nil => rfl
  | .disc d r => by rw [bFrontLen, Body.front, List.length_append, dFrontLen_length d, bFrontLen_length r]
  | .leg w r => by rw [bFrontLen, Body.front, List.length_append, bFrontLen_length r]
end

end Lengths

/-! ## The coordinates of the fronts -/

section FrontVars

variable {W A : Type} (wl : List W → ℕ) (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)

/-- The positions of a disc inside a construction (C2), from the wrapping disc. -/
def wrapSteps : List Step := [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

/-- The position of a disc inside a wire bent into the front, from the bending disc. -/
def bendFrontSteps : List Step := [Step.compR, Step.tens_l]

/-- The coordinates of the front of the paired disc of a pairing: the coordinates `fr` of the front `L R` of the
pairing, with the coordinates `cs` of the readers of the pairing inserted after the `k` letters of `L`. -/
def pairFront (k : ℕ) (fr cs : List ℕ) : List ℕ := fr.take k ++ (cs ++ fr.drop k)

mutual
/-- **The discs of the pruned family at their positions, with the coordinates of their fronts**: at the position `p`
a disc whose coordinates are the first coordinates of `fr`, as many as its front has letters, and the discs of the
pruned family inside it, each with the coordinates given to it by the construction: the parts of the coordinates at
the places of the discs of a construction (C1), the middle part in a construction (C2), the coordinates `capV p Δ` of the
readers of a pairing inserted at `Y Y^∨` (C3), the coordinates without the bent letters (C3). -/
def frontVarsOf (p : List Step) (fr : List ℕ) : Disc W A → List (List Step × List ℕ)
  | .local _ none b => (p, fr.take (bFrontLen wl b)) :: bodyFrontVarsOf p (fr.take (bFrontLen wl b)) b
  | .local _ (some _) b => (p, fr.take (bFrontLen wl b)) ::
      bodyFrontVarsOf (p ++ [Step.compR]) (fr.take (bFrontLen wl b)) b
  | .wrap q X chi d => (p, fr.take (dFrontLen wl (.wrap q X chi d))) ::
      frontVarsOf (p ++ wrapSteps) ((fr.take (dFrontLen wl (.wrap q X chi d))).drop (wl X)) d
  | .bend X => [(p, fr.take (dFrontLen wl (Disc.bend (A := A) X)))]
  | .pairing d L Y R a => (p, fr.take (dFrontLen wl (.pairing d L Y R a))) ::
      (if leaf (.pairing d L Y R a) then
        (frontVarsOf (p ++ [Step.compL]) (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a)))
          d).tail
      else frontVarsOf (p ++ [Step.compL]) (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a)))
          d)
  | .bendFront q d X => (p, fr.take (dFrontLen wl (.bendFront q d X))) ::
      frontVarsOf (p ++ bendFrontSteps) (fr.take (dFrontLen wl (.bendFront q d X))) d

/-- The discs of the pruned families of the discs of a construction (C1) with the coordinates of their fronts: the
disc of the body at the first coordinates, the rest of the body at the remaining ones. -/
def bodyFrontVarsOf (p : List Step) (fr : List ℕ) : Body W A → List (List Step × List ℕ)
  | .nil => []
  | .disc d r => frontVarsOf (p ++ [Step.tens_l]) fr d ++
      bodyFrontVarsOf (p ++ [Step.tens_r]) (fr.drop (dFrontLen wl d)) r
  | .leg w r => bodyFrontVarsOf (p ++ [Step.tens_r]) (fr.drop (wl w)) r
end

/-- The first entry: the disc itself at the first coordinates. -/
theorem frontVarsOf_head (p : List Step) (fr : List ℕ) (Δ : Disc W A) :
    ∃ rest, frontVarsOf wl leaf capV p fr Δ = (p, fr.take (dFrontLen wl Δ)) :: rest := by
  cases Δ with
  | «local» q l b => cases l <;> exact ⟨_, rfl⟩
  | wrap => exact ⟨_, rfl⟩
  | bend => exact ⟨_, rfl⟩
  | pairing => exact ⟨_, rfl⟩
  | bendFront => exact ⟨_, rfl⟩

theorem frontVarsOf_ne_nil (p : List Step) (fr : List ℕ) (Δ : Disc W A) : frontVarsOf wl leaf capV p fr Δ ≠ [] := by
  obtain ⟨rest, h⟩ := frontVarsOf_head wl leaf capV p fr Δ
  rw [h]; exact List.cons_ne_nil _ _

theorem map_tail {α β : Type} (f : α → β) (l : List α) : (l.map f).tail = l.tail.map f := by
  cases l <;> rfl

mutual
/-- **The positions are those of the pruned family**, after the position `p`. -/
theorem map_fst_frontVarsOf : ∀ (p : List Step) (fr : List ℕ) (Δ : Disc W A),
    (frontVarsOf wl leaf capV p fr Δ).map Prod.fst = (discPrunedFamily leaf Δ).map fun e => p ++ e.2
  | p, fr, .local q none b => by
      simp only [frontVarsOf, discPrunedFamily, List.map_cons, List.append_nil, map_fst_bodyFrontVarsOf]
  | p, fr, .local q (some l) b => by
      simp only [frontVarsOf, discPrunedFamily, List.map_cons, List.append_nil, map_fst_bodyFrontVarsOf, List.map_map]
      congr 1; refine List.map_congr_left fun e _ => ?_; simp
  | p, fr, .wrap q X chi d => by
      simp only [frontVarsOf, discPrunedFamily, List.map_cons, List.append_nil, map_fst_frontVarsOf, List.map_map]
      congr 1; refine List.map_congr_left fun e _ => ?_; simp [wrapSteps]
  | p, fr, .bend X => by simp [frontVarsOf, discPrunedFamily]
  | p, fr, .pairing d L Y R a => by
      simp only [frontVarsOf, discPrunedFamily, List.map_cons, List.append_nil]
      congr 1
      split_ifs
      · rw [← map_tail Prod.fst, map_fst_frontVarsOf, map_tail, List.map_map]
        refine List.map_congr_left fun e _ => ?_; simp
      · rw [map_fst_frontVarsOf, List.map_map]
        refine List.map_congr_left fun e _ => ?_; simp
  | p, fr, .bendFront q d X => by
      simp only [frontVarsOf, discPrunedFamily, List.map_cons, List.append_nil, map_fst_frontVarsOf, List.map_map]
      congr 1; refine List.map_congr_left fun e _ => ?_; simp [bendFrontSteps]

theorem map_fst_bodyFrontVarsOf : ∀ (p : List Step) (fr : List ℕ) (b : Body W A),
    (bodyFrontVarsOf wl leaf capV p fr b).map Prod.fst = (bodyPrunedFamily leaf b).map fun e => p ++ e.2
  | p, fr, .nil => rfl
  | p, fr, .disc d r => by
      simp only [bodyFrontVarsOf, bodyPrunedFamily, List.map_append, map_fst_frontVarsOf, map_fst_bodyFrontVarsOf,
        List.map_map]
      congr 1 <;> refine List.map_congr_left fun e _ => ?_ <;> simp
  | p, fr, .leg w r => by
      simp only [bodyFrontVarsOf, bodyPrunedFamily, map_fst_bodyFrontVarsOf, List.map_map]
      refine List.map_congr_left fun e _ => ?_; simp
end

/-- **The positions of the pruned family of the outermost disc**, with the coordinates of the fronts. -/
theorem map_fst_frontVarsOf_nil (fr : List ℕ) (Δ : Disc W A) :
    (frontVarsOf wl leaf capV [] fr Δ).map Prod.fst = (discPrunedFamily leaf Δ).map Prod.snd := by
  rw [map_fst_frontVarsOf]; rfl

theorem length_frontVarsOf (p : List Step) (fr : List ℕ) (Δ : Disc W A) :
    (frontVarsOf wl leaf capV p fr Δ).length = (discPrunedFamily leaf Δ).length := by
  rw [← List.length_map (f := Prod.fst), map_fst_frontVarsOf, List.length_map]

mutual
/-- **The coordinates of the readers of the pairings fit**: at every pairing of the family, at its position, the
coordinates of the readers and the letters of `L R` are at least as many as the letters of the front of the paired
disc. -/
def CapFits : List Step → Disc W A → Prop
  | p, .local _ none b => BodyCapFits p b
  | p, .local _ (some _) b => BodyCapFits (p ++ [Step.compR]) b
  | p, .wrap _ _ _ d => CapFits (p ++ wrapSteps) d
  | _, .bend _ => True
  | p, .pairing d L Y R a => dFrontLen wl d ≤ wl L + ((capV p (.pairing d L Y R a)).length + wl R) ∧
      CapFits (p ++ [Step.compL]) d
  | p, .bendFront _ d _ => CapFits (p ++ bendFrontSteps) d

/-- The coordinates of the readers of the pairings of the discs of a construction (C1) fit. -/
def BodyCapFits : List Step → Body W A → Prop
  | _, .nil => True
  | p, .disc d r => CapFits (p ++ [Step.tens_l]) d ∧ BodyCapFits (p ++ [Step.tens_r]) r
  | p, .leg _ r => BodyCapFits (p ++ [Step.tens_r]) r
end

theorem forall₂_tail {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') :
    List.Forall₂ R l.tail l'.tail := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons _ h => exact h

theorem forall₂_map_right {α β γ : Type} {R : α → γ → Prop} (f : β → γ) {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => R a (f b)) l l') : List.Forall₂ R l (l'.map f) :=
  List.forall₂_map_right_iff.mpr h

mutual
/-- **Every coordinate list has the length of the front of its disc**, when the given coordinates are at least as
many as the letters of the front and the coordinates of the readers of the pairings fit. -/
theorem frontVarsOf_length : ∀ (p : List Step) (fr : List ℕ) (Δ : Disc W A), CapFits wl capV p Δ →
    dFrontLen wl Δ ≤ fr.length →
    List.Forall₂ (fun e d => e.2.length = dFrontLen wl d.1) (frontVarsOf wl leaf capV p fr Δ)
      (discPrunedFamily leaf Δ)
  | p, fr, .local q none b, hc, hl => by
      refine List.Forall₂.cons (by simp [dFrontLen] at hl ⊢; omega) ?_
      exact bodyFrontVarsOf_length p _ b hc (by simp [dFrontLen] at hl ⊢; omega)
  | p, fr, .local q (some l) b, hc, hl => by
      refine List.Forall₂.cons (by simp [dFrontLen] at hl ⊢; omega) ?_
      rw [List.forall₂_map_right_iff]; exact (bodyFrontVarsOf_length _ _ b hc (by simp [dFrontLen] at hl ⊢; omega))
  | p, fr, .wrap q X chi d, hc, hl => by
      refine List.Forall₂.cons (by simp; omega) ?_
      rw [List.forall₂_map_right_iff]; refine (frontVarsOf_length _ _ d hc ?_)
      simp only [dFrontLen] at hl ⊢
      simp only [List.length_drop, List.length_take]; omega
  | p, fr, .bend X, hc, hl => List.Forall₂.cons (by simp; omega) List.Forall₂.nil
  | p, fr, .pairing d L Y R a, hc, hl => by
      refine List.Forall₂.cons (by simp; omega) ?_
      have hd : dFrontLen wl d ≤ (pairFront (wl L) (fr.take (dFrontLen wl (.pairing d L Y R a))) (capV p (.pairing d L Y R a))).length := by
        simp only [dFrontLen] at hl ⊢
        simp only [pairFront, List.length_append, List.length_take, List.length_drop]
        have := hc.1; omega
      have ih := frontVarsOf_length _ _ d hc.2 hd
      split_ifs
      · rw [List.forall₂_map_right_iff]; exact forall₂_tail ih
      · rw [List.forall₂_map_right_iff]; exact ih
  | p, fr, .bendFront q d X, hc, hl => by
      refine List.Forall₂.cons (by simp; omega) ?_
      rw [List.forall₂_map_right_iff]; refine (frontVarsOf_length _ _ d hc ?_)
      simp only [dFrontLen] at hl ⊢
      simp only [List.length_take]; omega

theorem bodyFrontVarsOf_length : ∀ (p : List Step) (fr : List ℕ) (b : Body W A), BodyCapFits wl capV p b →
    bFrontLen wl b ≤ fr.length →
    List.Forall₂ (fun e d => e.2.length = dFrontLen wl d.1) (bodyFrontVarsOf wl leaf capV p fr b)
      (bodyPrunedFamily leaf b)
  | p, fr, .nil, _, _ => List.Forall₂.nil
  | p, fr, .disc d r, hc, hl => by
      simp only [bFrontLen] at hl
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_right_iff]; exact frontVarsOf_length _ fr d hc.1 (by omega)
      · rw [List.forall₂_map_right_iff]
        exact bodyFrontVarsOf_length _ (fr.drop (dFrontLen wl d)) r hc.2 (by rw [List.length_drop]; omega)
  | p, fr, .leg w r, hc, hl => by
      simp only [bFrontLen] at hl
      simp only [bodyFrontVarsOf, bodyPrunedFamily]
      rw [List.forall₂_map_right_iff]; exact (bodyFrontVarsOf_length _ (fr.drop (wl w)) r hc (by rw [List.length_drop]; omega))
end

end FrontVars

/-! ## Numbered words read at coordinates -/

section ReadAt

variable {n : ℕ} {readers : Fin n → ℕ}

/-- **A numbered word read at a list of coordinates** by the values `vals` of the labels: the numbers of its letters
are the values at the coordinates, in order. -/
def TSelReadAt (vals : ℕ → ℕ) (tw : TSel readers) (fv : List ℕ) : Prop :=
  tw.map (fun s => s.2.val) = fv.map vals

theorem TSelReadAt.length_eq {vals : ℕ → ℕ} {tw : TSel readers} {fv : List ℕ} (h : TSelReadAt vals tw fv) :
    tw.length = fv.length := by
  have := congrArg List.length h
  simpa using this

/-- The first letters of a numbered word are read at the first coordinates. -/
theorem tselTake_readAt {vals : ℕ → ℕ} {tw : TSel readers} {fv : List ℕ} (h : TSelReadAt vals tw fv)
    {v v' : List (Fin n)} (hv : tw.letters = v ++ v') :
    TSelReadAt vals (tselTake tw hv).1 (fv.take v.length) := by
  unfold TSelReadAt at h ⊢
  change (tw.take v.length).map _ = _
  rw [List.map_take, h, List.map_take]

/-- The last letters of a numbered word are read at the last coordinates. -/
theorem tselDrop_readAt {vals : ℕ → ℕ} {tw : TSel readers} {fv : List ℕ} (h : TSelReadAt vals tw fv)
    {v v' : List (Fin n)} (hv : tw.letters = v ++ v') :
    TSelReadAt vals (tselDrop tw hv).1 (fv.drop v.length) := by
  unfold TSelReadAt at h ⊢
  change (tw.drop v.length).map _ = _
  rw [List.map_drop, h, List.map_drop]

/-- A numbered word read at a list of coordinates is read, after any number of letters, at the rest. -/
theorem readAt_drop {vals : ℕ → ℕ} {tw : TSel readers} {fv : List ℕ} (h : TSelReadAt vals tw fv) (k : ℕ) :
    TSelReadAt vals (tw.drop k) (fv.drop k) := by
  unfold TSelReadAt at h ⊢
  rw [List.map_drop, h, List.map_drop]

theorem readAt_take {vals : ℕ → ℕ} {tw : TSel readers} {fv : List ℕ} (h : TSelReadAt vals tw fv) (k : ℕ) :
    TSelReadAt vals (tw.take k) (fv.take k) := by
  unfold TSelReadAt at h ⊢
  rw [List.map_take, h, List.map_take]

/-- Numbered words read at two lists of coordinates are read, joined, at the joined list. -/
theorem readAt_append {vals : ℕ → ℕ} {tw tw' : TSel readers} {fv fv' : List ℕ} (h : TSelReadAt vals tw fv)
    (h' : TSelReadAt vals tw' fv') : TSelReadAt vals (tw ++ tw') (fv ++ fv') := by
  unfold TSelReadAt at h h' ⊢
  rw [List.map_append, h, h', List.map_append]

/-- **The front of a paired disc is read at the coordinates of `pairFront`**: the numbers `tw₁ ++ (twg ++ tw₃)` of
the front of the paired disc, with `tw₁ ++ tw₃` read at `fr` and `twg` read at `cs`, are read at
`pairFront tw₁.length fr cs`. -/
theorem pairFront_readAt {vals : ℕ → ℕ} {tw₁ twg tw₃ : TSel readers} {fr cs : List ℕ}
    (h : TSelReadAt vals (tw₁ ++ tw₃) fr) (hg : TSelReadAt vals twg cs) :
    TSelReadAt vals (tw₁ ++ (twg ++ tw₃)) (pairFront tw₁.length fr cs) := by
  have h1 := readAt_take h tw₁.length
  have h3 := readAt_drop h tw₁.length
  rw [List.take_left] at h1
  rw [List.drop_left] at h3
  exact readAt_append h1 (readAt_append hg h3)

end ReadAt

end SymPlGH.Paper.Section14Record
