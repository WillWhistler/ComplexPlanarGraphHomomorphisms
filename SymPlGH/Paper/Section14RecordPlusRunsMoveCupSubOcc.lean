module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSub
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlots
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFreshClose

/-!
# The occurrences and the starts of a subdivision by cups and a crossing (Lemma 14.8, Lemma 14.39(d))

For a subdivision by cups and a crossing (`Record.CupSub`) the occurrences of an old node in the new diagram lie on
the runs of old occurrences, through the images `cupBack` (`Record.CupSub.leafOcc`): away from the face `fa` of the
cups an occurrence is an old one; in the content of `fa` it is chained to an old occurrence of the content, or to an
occurrence at the target of the content in one of its ports (`FreshRep`); at the far and the near side of the crossing
`K₀` it stands at the moved letters. The ports of the target of the new content are the old ports before the place
`A` (`W₁`), the ports of the first halves of the cups (`Wc`) and of their second halves (`Wd`), and the old ports after
`A` (`W₂`); an occurrence in one of them stands, through `Record.PortCover`, at an old occurrence on the run of the old
letter there: of the old target of `fa`, or of the target of `fW` at the moved letters (`Record.CupOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The occurrences in the ports `W` of the program `ws'` stand on the runs of old occurrences at the letters `T`**:
every letter `p` of an occurrence of the node `q` in a port of `W` has an occurrence letter of `p` of the old diagram
on the run of the letter of `T` at its place. -/
def Record.PortCover (r : Record) (ws' : WordProgram) (q : ℕ) (W : List (ℕ × Bool)) (T : List WPos) : Prop :=
  ∀ L w R, W = L ++ w :: R → ∀ kd ∈ portOccs (Cat.plusProgram ws') (Cat.flatAddr ws' q) w,
    ∀ p < Record.itemLen Cat r q, ∃ y t, Record.WOcc Cat K r q p y ∧
      T[Cat.pLen ws' L + Cat.occPos ws' (Cat.flatAddr ws' q) kd p]? = some t ∧ Record.WLinked Cat K r y t

/-- The old letters of the target of `fW` at the moved letters. -/
def Record.movedT (r : Record) (fW u L : ℕ) : List WPos :=
  (((Record.tgtF Cat K r fW).drop u).take L).map (WPos.content fW)

/-- **The occurrence data of a subdivision by cups and a crossing** (see the head of the file), for the nodes
`q < r.program.length`, the covers of the ports of the cups and of `Y` for the old nodes `q + delay q <
r.program.length`. -/
structure Record.CupOcc (r r' : Record) (fa fW u L K₀ Y A : ℕ) (tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ))
    (W₁ Wc Wd W₂ : List (ℕ × Bool)) (delay : ℕ → ℕ := fun _ => 0) : Prop where
  lenLe : r.program.length ≤ r'.program.length
  itemLen : ∀ q < r.program.length, Record.itemLen Cat r' q = Record.itemLen Cat r q
  letterEq : ∀ q < r.program.length, ∀ B p,
    blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B p =
      blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p
  occO : ∀ f < r.faces.length, f ≠ fa → ∀ q < r.program.length, ∀ B,
    OccAt (Cat.plusProgram r'.program) (Record.tagF Cat K r' f) (Cat.flatAddr r'.program q) B →
      OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r f) (Cat.flatAddr r.program q) B
  fresh : ∀ q < r.program.length, 0 < Record.itemLen Cat r q → FreshRep (Cat := Cat) (ws := r'.program) (Record.tagF Cat K r' fa)
    (fun B => OccAt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) (Cat.flatAddr r.program q) B ∧
      ∀ p, tr (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p) =
        .inl (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p))
    (W₁ ++ Wc ++ Wd ++ W₂) (Cat.flatAddr r'.program q)
  lenW₁ : Cat.pLen r'.program W₁ = A
  lenWc : Cat.pLen r'.program Wc = L
  lenWd : Cat.pLen r'.program Wd = L
  coverA : ∀ q < r.program.length,
    Record.PortCover Cat K r r'.program q (W₁ ++ W₂) ((Record.tgtF Cat K r fa).map (WPos.content fa))
  coverC : ∀ q, q + delay q < r.program.length →
    Record.PortCover Cat K r r'.program q Wc (Record.movedT Cat K r fW u L)
  coverD : ∀ q, q + delay q < r.program.length →
    Record.PortCover Cat K r r'.program q Wd (Record.movedT Cat K r fW u L).reverse
  coverF : (K₀, Y) ∈ Record.crossingItems r' → ∀ q, q + delay q < r.program.length → Record.PortCover Cat K r r'.program q
    [(Cat.flatAddr r'.program Y, Record.sideDual r' K₀ 1)] (Record.movedT Cat K r fW u L)
  coverN : (K₀, Y) ∈ Record.crossingItems r' → ∀ q, q + delay q < r.program.length → Record.PortCover Cat K r r'.program q
    [(Cat.flatAddr r'.program Y, Record.sideDual r' K₀ 0)] (Record.movedT Cat K r fW u L).reverse
  sideO : ∀ q < r.program.length, ∀ κ c kd, κ ≠ K₀ → Record.SideOcc Cat r' q κ c kd → Record.SideOcc Cat r q κ c kd

/-- A port of `W₁ ++ Wc ++ Wd ++ W₂` lies in one of the four. -/
theorem four_split {α : Type} {W₁ Wc Wd W₂ L R : List α} {w : α} (h : W₁ ++ Wc ++ Wd ++ W₂ = L ++ w :: R) :
    (∃ a, W₁ = L ++ w :: a) ∨ (∃ L' a, L = W₁ ++ L' ∧ Wc = L' ++ w :: a) ∨
    (∃ L' a, L = W₁ ++ Wc ++ L' ∧ Wd = L' ++ w :: a) ∨ (∃ L', L = W₁ ++ Wc ++ Wd ++ L' ∧ W₂ = L' ++ w :: R) := by
  have h' : W₁ ++ (Wc ++ Wd) ++ W₂ = L ++ w :: R := by simpa [List.append_assoc] using h
  rcases three_split h' with ⟨a, ha⟩ | ⟨L', R', hL, hM⟩ | ⟨L'', hL, hB⟩
  · exact .inl ⟨a, ha⟩
  · have hM' : Wc ++ Wd ++ [] = L' ++ w :: R' := by simpa using hM
    rcases three_split hM' with ⟨a, ha⟩ | ⟨L₂, R₂, hL₂, hM₂⟩ | ⟨L₃, -, hB₃⟩
    · exact .inr (.inl ⟨L', a, hL, ha⟩)
    · exact .inr (.inr (.inl ⟨L₂, R₂, by rw [hL, hL₂, List.append_assoc], hM₂⟩))
    · simp at hB₃
  · exact .inr (.inr (.inr ⟨L'', by rw [hL]; simp [List.append_assoc], hB⟩))

section Occ

variable {Cat K} {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  {W₁ Wc Wd W₂ : List (ℕ × Bool)}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
include H

/-- The trace of a letter of the new target of `fa`. -/
theorem Record.CupSub.tr_tgt {j : ℕ} {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some z) :
    (insL A (CF.map Sum.inr ++ CF.reverse.map Sum.inr)
      ((runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0).map fun vb => Sum.inl vb.1))[j]? =
      some (tr z) := by
  rw [← H.tgtA, List.getElem?_map]
  simp only [tgtL, List.getElem?_map, Option.map_eq_some_iff] at hz
  obtain ⟨vb, h1, h2⟩ := hz
  rw [h1, ← h2]; rfl

theorem Record.CupSub.movedT_getElem? {m : ℕ} (hm : m < L) :
    (Record.movedT Cat K r fW u L)[m]? = some (.content fW ((Record.tgtF Cat K r fW).getD (u + m) (0, 0))) := by
  have hl := H.uL
  have hj : u + m < (Record.tgtF Cat K r fW).length := by rw [H.lenTgtF H.hfW]; omega
  unfold Record.movedT
  rw [List.getElem?_map, List.getElem?_take_of_lt hm, List.getElem?_drop, List.getElem?_eq_getElem hj,
    List.getD_eq_getElem _ _ hj]
  rfl

theorem Record.CupSub.length_movedT : (Record.movedT Cat K r fW u L).length = L := by
  have hl := H.uL
  have := H.lenTgtF H.hfW
  unfold Record.movedT; simp; omega

/-- **The image of a letter of the new target of `fa` before the cups** is the old letter of the target there. -/
theorem Record.CupSub.back_tgt_A {j : ℕ} {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some z) (hj : j < A) :
    ((Record.tgtF Cat K r fa).map (WPos.content fa))[j]? =
      some (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
  have htr := H.tr_tgt hz
  obtain ⟨hl₀, -, -⟩ := H.lens
  rw [insL_getElem? (by rw [hl₀]; exact H.hA), if_pos hj, List.getElem?_map] at htr
  rw [H.back_fa]
  unfold Record.tgtF
  rw [List.getElem?_map, List.getElem?_map]
  cases h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j]? with
  | none => rw [h] at htr; cases htr
  | some vb =>
    rw [h] at htr
    simp only [Option.map_some, Option.some.injEq] at htr
    rw [← htr]; rfl

/-- **The image of a letter of the new target of `fa` after the cups** is the old letter of the target there. -/
theorem Record.CupSub.back_tgt_B {j : ℕ} {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some z) (hj : A + (L + L) ≤ j) :
    ((Record.tgtF Cat K r fa).map (WPos.content fa))[j - (L + L)]? =
      some (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
  have htr := H.tr_tgt hz
  obtain ⟨hl₀, -, -⟩ := H.lens
  have hcf := H.cfLen
  rw [insL_getElem? (by rw [hl₀]; exact H.hA), if_neg (by omega)] at htr
  simp only [List.length_append, List.length_map, List.length_reverse, hcf] at htr
  rw [if_neg (by omega), List.getElem?_map] at htr
  rw [H.back_fa]
  unfold Record.tgtF
  rw [List.getElem?_map, List.getElem?_map]
  cases h : (runTgt (Cat.plusProgram r.program) (Record.tagF Cat K r fa) 0)[j - (L + L)]? with
  | none => rw [h] at htr; cases htr
  | some vb =>
    rw [h] at htr
    simp only [Option.map_some, Option.some.injEq] at htr
    rw [← htr]; rfl

/-- **The image of a letter of the new target of `fa` at the first halves of the cups** is the old letter of the
target of `fW` at the moved letter there. -/
theorem Record.CupSub.back_tgt_C {j : ℕ} {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some z) (hj₁ : A ≤ j)
    (hj₂ : j < A + L) :
    (Record.movedT Cat K r fW u L)[j - A]? =
      some (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
  have htr := H.tr_tgt hz
  obtain ⟨hl₀, -, -⟩ := H.lens
  have hcf := H.cfLen
  rw [insL_getElem? (by rw [hl₀]; exact H.hA), if_neg (by omega)] at htr
  simp only [List.length_append, List.length_map, List.length_reverse, hcf] at htr
  rw [if_pos (by omega), List.getElem?_append_left (by simp [hcf]; omega), List.getElem?_map,
    List.getElem?_eq_getElem (by rw [hcf]; omega)] at htr
  simp only [Option.map_some, Option.some.injEq] at htr
  rw [H.back_fa, ← htr]
  simp only [cupBackT, List.getElem_mem, if_true, H.cfNodup.idxOf_getElem]
  rw [H.movedT_getElem? (by omega)]

/-- **The image of a letter of the new target of `fa` at the second halves of the cups** is the old letter of the
target of `fW` at the moved letter there, read backwards. -/
theorem Record.CupSub.back_tgt_D {j : ℕ} {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[j]? = some z) (hj₁ : A + L ≤ j)
    (hj₂ : j < A + (L + L)) :
    (Record.movedT Cat K r fW u L).reverse[j - A - L]? =
      some (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
  have htr := H.tr_tgt hz
  obtain ⟨hl₀, -, -⟩ := H.lens
  have hcf := H.cfLen
  rw [insL_getElem? (by rw [hl₀]; exact H.hA), if_neg (by omega)] at htr
  simp only [List.length_append, List.length_map, List.length_reverse, hcf] at htr
  rw [if_pos (by omega), List.getElem?_append_right (by simp [hcf]; omega), List.getElem?_map, List.length_map,
    hcf, List.getElem?_reverse (by rw [hcf]; omega), List.getElem?_eq_getElem (by rw [hcf]; omega)] at htr
  simp only [Option.map_some, Option.some.injEq] at htr
  rw [H.back_fa, ← htr]
  simp only [cupBackT, List.getElem_mem, if_true, H.cfNodup.idxOf_getElem]
  rw [List.getElem?_reverse (by rw [H.length_movedT]; omega), H.length_movedT, hcf,
    H.movedT_getElem? (by omega)]

end Occ

section Occ2

variable {Cat K} {r r' : Record} {fa fW u L K₀ Y A : ℕ} {tr : ℕ × ℕ → (ℕ × ℕ) ⊕ (ℕ × ℕ)} {CF : List (ℕ × ℕ)}
  {W₁ Wc Wd W₂ : List (ℕ × Bool)} {delay : ℕ → ℕ}
  (H : Record.CupSub Cat K r r' fa fW u L K₀ Y A tr CF)
  (O : Record.CupOcc Cat K r r' fa fW u L K₀ Y A tr W₁ Wc Wd W₂ delay)
include H O

omit H in
theorem Record.CupOcc.qLen_eq {q : ℕ} (hq : q < r.program.length) :
    Cat.qLen r'.program (Cat.flatAddr r'.program q) = Record.itemLen Cat r q := by
  rw [← O.itemLen q hq, itemLen_eq_qLen (by have := O.lenLe; omega)]

theorem Record.CupOcc.wordLen_eq {q : ℕ} (hq : q < r.program.length) :
    ((Cat.plusProgram r'.program).word (Cat.flatAddr r'.program q)).length =
      ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length := by
  have h1 := O.qLen_eq hq
  have h2 := itemLen_eq_qLen (Cat := Cat) (r := r) hq
  simp only [PlusCatalogue.qLen] at h1 h2
  omega

/-- **An occurrence letter of the new content of `fa` at its target** has an old occurrence letter on the run of
the image of the letter of the target. -/
theorem Record.CupOcc.tgt_occ {q : ℕ} (hq : q < r.program.length) (hO : q + delay q < r.program.length) {p : ℕ} (hp : p < Record.itemLen Cat r q)
    {L' : List (ℕ × Bool)} {w : ℕ × Bool} {R' : List (ℕ × Bool)} (hW : W₁ ++ Wc ++ Wd ++ W₂ = L' ++ w :: R')
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) w) {z : ℕ × ℕ}
    (hz : (tgtL (Cat.plusProgram r'.program) (Record.tagF Cat K r' fa) 0)[Cat.pLen r'.program L' +
      Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p]? = some z) :
    ∃ y, Record.WOcc Cat K r q p y ∧
      Record.WLinked Cat K r y (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
  have hA := O.lenW₁
  have hc := O.lenWc
  have hd := O.lenWd
  set ws := r'.program
  set Q := Cat.flatAddr ws q
  have hpQ : p < Cat.qLen ws Q := by rw [O.qLen_eq hq]; exact hp
  have hpos := runOccPos_lt Cat ws Q hk hpQ
  have fin : ∀ {T : List WPos} {i : ℕ}, T[i]? = some (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW)
      (.content fa z)) → (∃ y t, Record.WOcc Cat K r q p y ∧ T[i]? = some t ∧ Record.WLinked Cat K r y t) →
      ∃ y, Record.WOcc Cat K r q p y ∧
        Record.WLinked Cat K r y (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) (.content fa z)) := by
    intro T i hT ⟨y, t, hy, ht, hl⟩
    rw [hT] at ht; cases ht
    exact ⟨y, hy, hl⟩
  rcases four_split hW with ⟨a, ha⟩ | ⟨L₂, a, hL, ha⟩ | ⟨L₂, a, hL, ha⟩ | ⟨L₂, hL, ha⟩
  · have hlt : Cat.pLen ws L' + Cat.occPos ws Q kd p < A := by
      rw [← hA, ha, pLen_append, pLen_cons]; omega
    exact fin (H.back_tgt_A hz hlt) (O.coverA q hq L' w (a ++ W₂) (by rw [ha]; simp) kd hk p hp)
  · have e : Cat.pLen ws L' + Cat.occPos ws Q kd p = A + (Cat.pLen ws L₂ + Cat.occPos ws Q kd p) := by
      rw [hL, pLen_append, hA]; omega
    have hlt : Cat.pLen ws L₂ + Cat.occPos ws Q kd p < L := by rw [← hc, ha, pLen_append, pLen_cons]; omega
    rw [e] at hz
    have h1 := H.back_tgt_C hz (by omega) (by omega)
    rw [show A + (Cat.pLen ws L₂ + Cat.occPos ws Q kd p) - A = Cat.pLen ws L₂ + Cat.occPos ws Q kd p by omega] at h1
    exact fin h1 (O.coverC q hO L₂ w a ha kd hk p hp)
  · have e : Cat.pLen ws L' + Cat.occPos ws Q kd p = A + L + (Cat.pLen ws L₂ + Cat.occPos ws Q kd p) := by
      rw [hL, pLen_append, pLen_append, hA, hc]; omega
    have hlt : Cat.pLen ws L₂ + Cat.occPos ws Q kd p < L := by rw [← hd, ha, pLen_append, pLen_cons]; omega
    rw [e] at hz
    have h1 := H.back_tgt_D hz (by omega) (by omega)
    rw [show A + L + (Cat.pLen ws L₂ + Cat.occPos ws Q kd p) - A - L = Cat.pLen ws L₂ + Cat.occPos ws Q kd p by
      omega] at h1
    exact fin h1 (O.coverD q hO L₂ w a ha kd hk p hp)
  · have e : Cat.pLen ws L' + Cat.occPos ws Q kd p = Cat.pLen ws (W₁ ++ L₂) + Cat.occPos ws Q kd p + (L + L) := by
      rw [hL, pLen_append, pLen_append, pLen_append, pLen_append, hc, hd]; omega
    have hge : A + (L + L) ≤ Cat.pLen ws L' + Cat.occPos ws Q kd p := by rw [e, pLen_append, hA]; omega
    have h1 := H.back_tgt_B hz hge
    rw [e, Nat.add_sub_cancel] at h1
    exact fin h1 (O.coverA q hq (W₁ ++ L₂) w R' (by rw [ha]; simp) kd hk p hp)

/-- **Every occurrence letter of an old node in the new diagram has an old occurrence letter on the run of its
image.** -/
theorem Record.CupOcc.leafOcc (q : ℕ) (hq : q < r.program.length) (hO : q + delay q < r.program.length) (p : ℕ)
    (x : WPos)
    (hx : Record.WOcc Cat K r' q p x) :
    ∃ y, Record.WOcc Cat K r q p y ∧ Record.WLinked Cat K r y (cupBack fa fW u L K₀ tr CF (Record.tgtF Cat K r fW) x) := by
  have hlen := O.itemLen q hq
  cases x with
  | side κ c k =>
    obtain ⟨hp, kd, hs, rfl⟩ := (wOcc_side_iff Cat K r' q p κ c k).mp hx
    rw [hlen] at hp
    by_cases hκ : κ = K₀
    · subst hκ
      obtain ⟨h1, p', h2, hkd⟩ := hs
      have hnr : ∀ p'' d, (κ, p'', d) ∉ Record.readoutItems r' := fun p'' d h => H.freshR p'' d ((H.reads _ _ _).mp h)
      have hc2 : c < 2 := by
        rcases h1 with ⟨-, -, hc⟩ | ⟨p'', d, hd, -⟩
        · exact hc
        · exact absurd hd (hnr p'' d)
      rcases h2 with h2 | ⟨d, hd⟩
      swap
      · exact absurd hd (hnr p' d)
      rcases (H.cross κ p').mp h2 with h0 | ⟨-, rfl, hL0⟩
      · exact absurd h0 (H.freshC p')
      have hk : occPos (Record.itemLen Cat r' q) kd p = Cat.occPos r'.program (Cat.flatAddr r'.program q) kd p := by
        unfold occPos PlusCatalogue.occPos; rw [itemLen_eq_qLen (by have := O.lenLe; omega)]
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · obtain ⟨y, t, hy, ht, hl⟩ := O.coverN hL0 q hO [] _ [] rfl kd hkd p hp
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at ht
        rw [← hk] at ht
        have hkL : occPos (Record.itemLen Cat r' q) kd p < L := by
          have := (List.getElem?_eq_some_iff.mp ht).1; rw [List.length_reverse, H.length_movedT] at this; exact this
        rw [List.getElem?_reverse (by rw [H.length_movedT]; exact hkL), H.length_movedT,
          H.movedT_getElem? (by omega)] at ht
        cases ht
        refine ⟨y, hy, ?_⟩
        rw [H.back_near hkL]; exact hl
      · obtain ⟨y, t, hy, ht, hl⟩ := O.coverF hL0 q hO [] _ [] rfl kd hkd p hp
        simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add] at ht
        rw [← hk] at ht
        have hkL : occPos (Record.itemLen Cat r' q) kd p < L := by
          have := (List.getElem?_eq_some_iff.mp ht).1; rw [H.length_movedT] at this; exact this
        rw [H.movedT_getElem? hkL] at ht
        cases ht
        refine ⟨y, hy, ?_⟩
        rw [H.back_far hkL]; exact hl
    · refine ⟨.side κ c (occPos (Record.itemLen Cat r' q) kd p),
        (wOcc_side_iff Cat K r q p κ c _).mpr ⟨hp, kd, O.sideO q hq κ c kd hκ hs, by rw [hlen]⟩, ?_⟩
      rw [H.back_old_side hκ]; exact Relation.EqvGen.refl _
  | content f z =>
    obtain ⟨hf, hz⟩ := hx
    have hf' : f < r.faces.length := by rw [← H.len]; exact hf
    obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp hz
    have hp' : p < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length := by
      rw [← O.wordLen_eq H hq]; exact hp
    have hpi : p < Record.itemLen Cat r q := by rw [itemLen_eq_qLen hq]; exact hp'
    by_cases hfa : f = fa
    · subst hfa
      have hlift : ∀ {B' : OccBlock}, ChainO Cat r'.program (Record.tagF Cat K r' f) 0 (Cat.flatAddr r'.program q) B B' →
          Record.WLinked Cat K r' (.content f (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B p))
            (.content f (blockLetter (Cat.plusProgram r'.program) (Cat.flatAddr r'.program q) B' p)) :=
        fun hch => H.lift H.hfa' (runLinked_of_chain _ (ChainO.chainLinked hch) hp)
      rcases O.fresh q hq (by omega) B hB with ⟨B', ⟨hB', htr⟩, hch⟩ | ⟨L', w, R', kd, TB, ⟨hW, hk, -, hlet⟩, hch⟩
      · refine ⟨.content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B' p),
          ⟨hf', (occLetter_iff _ _ _ _ _).mpr ⟨hp', B', hB', rfl⟩⟩, ?_⟩
        have hl := (H.linked _ _).mp (hlift hch)
        rw [O.letterEq q hq B' p, H.back_fa (blockLetter _ _ B' p), htr p] at hl
        exact Relation.EqvGen.symm _ _ hl
      · have hpQ : p < Cat.qLen r'.program (Cat.flatAddr r'.program q) := hp
        obtain ⟨y, hy, hly⟩ := O.tgt_occ H hq hO hpi hW hk (hlet p hpQ)
        refine ⟨y, hy, ?_⟩
        exact Relation.EqvGen.trans _ _ _ hly (Relation.EqvGen.symm _ _ ((H.linked _ _).mp (hlift hch)))
    · refine ⟨.content f (blockLetter (Cat.plusProgram r.program) (Cat.flatAddr r.program q) B p),
        ⟨hf', (occLetter_iff _ _ _ _ _).mpr ⟨hp', B, O.occO f hf' hfa q hq B hB, rfl⟩⟩, ?_⟩
      rw [H.back_other hfa, O.letterEq q hq B p]
      exact Relation.EqvGen.refl _

end Occ2

end SymPlGH.Paper.Section14Record
