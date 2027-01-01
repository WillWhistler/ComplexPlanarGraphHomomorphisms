module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands

/-!
# The runs of a piece of an expression, with its sources, as a tangle (Lemma 14.40, Lemma 14.22)

A piece of the expansion `D⁺` (a box of a closed tree, a map of a tree, a crossing of a colour letter) is described
by its runs: its **boundary points** are its ends (the markers of the legs of its local tensors), the positions of
its source and the positions of its target (`TPt`). `Tangle ws c o π`: the boundary points of `c` are paired by the
involution `π` without fixed points, each lying on one run with its partner; every letter lies on the run of a
boundary point; and a labelling of the letters that the joins keep gives every boundary point the pair of it and its
partner (`Tangle.lab`). So two boundary points lie on one run exactly when they are partners (`Tangle.exact`): every
run of the piece has exactly two boundary points.

The leaves of an expression that carry runs through (identities, cups, caps, and the crossings of a colour letter)
are tangles (`tangle_identity`, `tangle_cup`, `tangle_cap`, `tangle_table`), and so is a juxtaposition of two tangles
(`Tangle.tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Tangle

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- **A boundary point of a piece**: an end (a marker), a position of its source, or a position of its target. -/
inductive TPt
  | e (x : ℕ × ℕ)
  | s (k : ℕ)
  | t (k : ℕ)
  deriving DecidableEq

/-- A boundary point of the expression `c` whose leaves are numbered from `o`. -/
def TPt.Valid (c : CExpr S) (o : ℕ) : TPt → Prop
  | .e x => x ∈ endsAt c o
  | .s k => k < (runSrc ws c o).length
  | .t k => k < (runTgt ws c o).length

/-- The letter of a boundary point. -/
def TPt.letter (c : CExpr S) (o : ℕ) : TPt → ℕ × ℕ
  | .e x => x
  | .s k => (srcLs ws c o).getD k (0, 0)
  | .t k => (tgtL ws c o).getD k (0, 0)

/-- A boundary point and its partner. -/
def tanglePair (π : TPt → TPt) (b : TPt) : TPt → Prop := fun b' => b' = b ∨ b' = π b

/-- **The runs of a piece as a tangle** (see the head of the file). -/
structure Tangle (c : CExpr S) (o : ℕ) (π : TPt → TPt) : Prop where
  valid : ∀ b : TPt, b.Valid ws c o → (π b).Valid ws c o
  invol : ∀ b : TPt, b.Valid ws c o → π (π b) = b
  ne : ∀ b : TPt, b.Valid ws c o → π b ≠ b
  link : ∀ b : TPt, b.Valid ws c o → LinkedAt ws c o (b.letter ws c o) ((π b).letter ws c o)
  cover : ∀ x, LetterAt ws c o x → ∃ b : TPt, b.Valid ws c o ∧ LinkedAt ws c o x (b.letter ws c o)
  lab : ∃ L : ℕ × ℕ → TPt → Prop, (∀ x y, JoinsAt ws c o x y → L x = L y) ∧
    ∀ b : TPt, b.Valid ws c o → L (b.letter ws c o) = tanglePair π b

variable {ws}

theorem eqvGen_const {α β : Type} {R : α → α → Prop} {L : α → β} (h : ∀ a b, R a b → L a = L b) {a b : α}
    (hab : Relation.EqvGen R a b) : L a = L b := by
  induction hab with
  | rel a b h' => exact h a b h'
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Two boundary points of a tangle lie on one run exactly when they are partners.** -/
theorem Tangle.exact {c : CExpr S} {o : ℕ} {π : TPt → TPt} (h : Tangle ws c o π) {b b' : TPt}
    (hb : b.Valid ws c o) (hb' : b'.Valid ws c o)
    (hl : LinkedAt ws c o (b.letter ws c o) (b'.letter ws c o)) : b' = b ∨ b' = π b := by
  obtain ⟨L, hL, hLb⟩ := h.lab
  have e := eqvGen_const hL hl
  rw [hLb b hb, hLb b' hb'] at e
  have : tanglePair π b' b' := Or.inl rfl
  rw [← e] at this
  exact this

theorem Tangle.linked_iff {c : CExpr S} {o : ℕ} {π : TPt → TPt} (h : Tangle ws c o π) {b b' : TPt}
    (hb : b.Valid ws c o) (hb' : b'.Valid ws c o) :
    LinkedAt ws c o (b.letter ws c o) (b'.letter ws c o) ↔ b' = b ∨ b' = π b := by
  refine ⟨h.exact hb hb', ?_⟩
  rintro (rfl | rfl)
  · exact Relation.EqvGen.refl _
  · exact h.link b hb

/-- **Every letter of a tangle lies on the run of exactly one pair of boundary points.** -/
theorem Tangle.cover_unique {c : CExpr S} {o : ℕ} {π : TPt → TPt} (h : Tangle ws c o π) {x : ℕ × ℕ}
    {b b' : TPt} (hb : b.Valid ws c o) (hb' : b'.Valid ws c o) (hx : LinkedAt ws c o x (b.letter ws c o))
    (hx' : LinkedAt ws c o x (b'.letter ws c o)) : b' = b ∨ b' = π b :=
  h.exact hb hb' (hx.symm'.trans' hx')

/-! ## Letters of boundary points lie in the range of the leaves -/

theorem letter_range {c : CExpr S} {o : ℕ} {b : TPt} (hb : b.Valid ws c o) :
    o ≤ (b.letter ws c o).1 ∧ (b.letter ws c o).1 < o + leafCount c := by
  cases b with
  | e x => exact endsAt_range hb
  | s k =>
    have hk : k < (runSrc ws c o).length := hb
    have hm := runSrc_letter c o _ (List.getElem_mem hk)
    have e : TPt.letter ws c o (.s k) = (runSrc ws c o)[k].1 := by
      simp [TPt.letter, srcLs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [e]; exact letterAt_range hm
  | t k =>
    have hk : k < (runTgt ws c o).length := hb
    have hm := runTgt_letter c o _ (List.getElem_mem hk)
    have e : TPt.letter ws c o (.t k) = (runTgt ws c o)[k].1 := by
      simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [e]; exact letterAt_range hm

theorem letter_letterAt {c : CExpr S} {o : ℕ} {b : TPt} (hb : b.Valid ws c o) (hne : ∀ x, b ≠ .e x) :
    LetterAt ws c o (b.letter ws c o) := by
  cases b with
  | e x => exact absurd rfl (hne x)
  | s k =>
    have hk : k < (runSrc ws c o).length := hb
    have e : TPt.letter ws c o (.s k) = (runSrc ws c o)[k].1 := by
      simp [TPt.letter, srcLs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [e]; exact runSrc_letter c o _ (List.getElem_mem hk)
  | t k =>
    have hk : k < (runTgt ws c o).length := hb
    have e : TPt.letter ws c o (.t k) = (runTgt ws c o)[k].1 := by
      simp [TPt.letter, tgtL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [e]; exact runTgt_letter c o _ (List.getElem_mem hk)

/-! ## Juxtaposition -/

section Tensor

/-- The boundary point of the right part of a juxtaposition, moved on past the source and the target of the left
part. -/
def TPt.shift (Sf Tf : ℕ) : TPt → TPt
  | .e x => .e x
  | .s k => .s (k + Sf)
  | .t k => .t (k + Tf)

theorem TPt.shift_inj {Sf Tf : ℕ} {b b' : TPt} (h : b.shift Sf Tf = b'.shift Sf Tf) : b = b' := by
  cases b <;> cases b' <;> simp_all [TPt.shift]

/-- **The pairing of a juxtaposition**: that of the left part on its boundary, that of the right part, moved on, on
the rest. -/
def tensorTPi (Sf Tf o' : ℕ) (πf πg : TPt → TPt) : TPt → TPt
  | .e x => if x.1 < o' then πf (.e x) else (πg (.e x)).shift Sf Tf
  | .s k => if k < Sf then πf (.s k) else (πg (.s (k - Sf))).shift Sf Tf
  | .t k => if k < Tf then πf (.t k) else (πg (.t (k - Tf))).shift Sf Tf

variable {f g : CExpr S} {o : ℕ}

theorem tsrcLs_tensor (f g : CExpr S) (o : ℕ) :
    srcLs ws (.tensor f g) o = srcLs ws f o ++ srcLs ws g (o + leafCount f) := by
  simp [srcLs, runSrc]

theorem tvalid_left {b : TPt} (hb : b.Valid ws f o) : b.Valid ws (.tensor f g) o := by
  cases b with
  | e x => simp only [TPt.Valid, endsAt_tensor, List.mem_append]; exact Or.inl hb
  | s k => simp only [TPt.Valid, runSrc, List.length_append] at hb ⊢; omega
  | t k => simp only [TPt.Valid, runTgt, List.length_append] at hb ⊢; omega

theorem tvalid_right {b : TPt} (hb : b.Valid ws g (o + leafCount f)) :
    (b.shift (runSrc ws f o).length (runTgt ws f o).length).Valid ws (.tensor f g) o := by
  cases b with
  | e x => simp only [TPt.shift, TPt.Valid, endsAt_tensor, List.mem_append]; exact Or.inr hb
  | s k => simp only [TPt.shift, TPt.Valid, runSrc, List.length_append] at hb ⊢; omega
  | t k => simp only [TPt.shift, TPt.Valid, runTgt, List.length_append] at hb ⊢; omega

theorem tletter_left {b : TPt} (hb : b.Valid ws f o) : b.letter ws (.tensor f g) o = b.letter ws f o := by
  cases b with
  | e x => rfl
  | s k =>
    have hk : k < (srcLs ws f o).length := by rw [length_srcLs]; exact hb
    simp only [TPt.letter, tsrcLs_tensor, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  | t k =>
    have hk : k < (tgtL ws f o).length := by rw [length_tgtL]; exact hb
    simp only [TPt.letter, tgtL_tensor, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem tletter_right (b : TPt) :
    (b.shift (runSrc ws f o).length (runTgt ws f o).length).letter ws (.tensor f g) o =
      b.letter ws g (o + leafCount f) := by
  cases b with
  | e x => rfl
  | s k =>
    simp only [TPt.shift, TPt.letter, tsrcLs_tensor, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [length_srcLs]; omega), length_srcLs, Nat.add_sub_cancel]
  | t k =>
    simp only [TPt.shift, TPt.letter, tgtL_tensor, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [length_tgtL]; omega), length_tgtL, Nat.add_sub_cancel]

theorem tvalid_split {b : TPt} (hb : b.Valid ws (.tensor f g) o) :
    b.Valid ws f o ∨ ∃ b' : TPt, b'.Valid ws g (o + leafCount f) ∧
      b = b'.shift (runSrc ws f o).length (runTgt ws f o).length := by
  cases b with
  | e x =>
    simp only [TPt.Valid, endsAt_tensor, List.mem_append] at hb
    rcases hb with hb | hb
    · exact Or.inl hb
    · exact Or.inr ⟨.e x, hb, rfl⟩
  | s k =>
    simp only [TPt.Valid, runSrc, List.length_append] at hb
    by_cases h : k < (runSrc ws f o).length
    · exact Or.inl h
    · exact Or.inr ⟨.s (k - (runSrc ws f o).length), by simp only [TPt.Valid]; omega,
        by simp only [TPt.shift]; congr 1; omega⟩
  | t k =>
    simp only [TPt.Valid, runTgt, List.length_append] at hb
    by_cases h : k < (runTgt ws f o).length
    · exact Or.inl h
    · exact Or.inr ⟨.t (k - (runTgt ws f o).length), by simp only [TPt.Valid]; omega,
        by simp only [TPt.shift]; congr 1; omega⟩

/-- **A juxtaposition of two tangles is a tangle.** -/
theorem Tangle.tensor {πf πg : TPt → TPt} (hf : Tangle ws f o πf) (hg : Tangle ws g (o + leafCount f) πg) :
    Tangle ws (.tensor f g) o
      (tensorTPi (runSrc ws f o).length (runTgt ws f o).length (o + leafCount f) πf πg) := by
  set Sf := (runSrc ws f o).length
  set Tf := (runTgt ws f o).length
  set o' := o + leafCount f
  set πT := tensorTPi Sf Tf o' πf πg
  have hL : ∀ b : TPt, b.Valid ws f o → πT b = πf b := by
    intro b hb
    cases b with
    | e x =>
      have h : x.1 < o' := (endsAt_range hb).2
      simp [πT, tensorTPi, h]
    | s k =>
      have h : k < Sf := hb
      simp [πT, tensorTPi, h]
    | t k =>
      have h : k < Tf := hb
      simp [πT, tensorTPi, h]
  have hR : ∀ b : TPt, b.Valid ws g o' → πT (b.shift Sf Tf) = (πg b).shift Sf Tf := by
    intro b hb
    cases b with
    | e x =>
      have h : ¬ x.1 < o' := by have := endsAt_range hb; omega
      simp [TPt.shift, πT, tensorTPi, h]
    | s k =>
      have h : ¬ k + Sf < Sf := by omega
      simp [TPt.shift, πT, tensorTPi, h]
    | t k =>
      have h : ¬ k + Tf < Tf := by omega
      simp [TPt.shift, πT, tensorTPi, h]
  refine ⟨fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun x hx => ?_, ?_⟩
  · rcases tvalid_split hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb]; exact tvalid_left (hf.valid b hb)
    · rw [hR b' hb']; exact tvalid_right (hg.valid b' hb')
  · rcases tvalid_split hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb, hL _ (hf.valid b hb), hf.invol b hb]
    · rw [hR b' hb', hR _ (hg.valid b' hb'), hg.invol b' hb']
  · rcases tvalid_split hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb]; exact hf.ne b hb
    · rw [hR b' hb']; exact fun h => hg.ne b' hb' (TPt.shift_inj h)
  · rcases tvalid_split hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb, tletter_left hb, tletter_left (hf.valid b hb)]; exact (hf.link b hb).tensor_left
    · rw [hR b' hb', tletter_right, tletter_right]
      exact (hg.link b' hb').tensor_right
  · rcases letterAt_tensor.mp hx with hx | hx
    · obtain ⟨b, hb, hl⟩ := hf.cover x hx
      exact ⟨b, tvalid_left hb, by rw [tletter_left hb]; exact hl.tensor_left⟩
    · obtain ⟨b, hb, hl⟩ := hg.cover x hx
      exact ⟨b.shift Sf Tf, tvalid_right hb, by rw [tletter_right]; exact hl.tensor_right⟩
  · obtain ⟨Lf, hLf, hLfb⟩ := hf.lab
    obtain ⟨Lg, hLg, hLgb⟩ := hg.lab
    refine ⟨fun x => if x.1 < o' then Lf x else fun B => ∃ b, Lg x b ∧ B = b.shift Sf Tf, ?_, ?_⟩
    · intro x y hxy
      obtain ⟨φ, hj⟩ := hxy
      rcases hj with hj | hj
      · have hr := joinsAt_range f o ⟨φ, hj⟩
        simp only [show x.1 < o' by omega, show y.1 < o' by omega, if_true]
        exact hLf x y ⟨φ, hj⟩
      · have hr := joinsAt_range g o' ⟨φ, hj⟩
        simp only [show ¬ x.1 < o' by omega, show ¬ y.1 < o' by omega, if_false]
        rw [hLg x y ⟨φ, hj⟩]
    · intro b hb
      rcases tvalid_split hb with hb | ⟨b', hb', rfl⟩
      · have hr := letter_range hb
        rw [tletter_left hb]
        simp only [show (b.letter ws f o).1 < o' by omega, if_true]
        rw [hLfb b hb]
        funext B
        simp only [tanglePair, hL b hb]
      · have hr : o' ≤ (b'.letter ws g o').1 := (letter_range hb').1
        rw [tletter_right]
        show (if (b'.letter ws g o').1 < o' then _ else _) = _
        rw [if_neg (by omega), hLgb b' hb']
        change _ = tanglePair πT (b'.shift Sf Tf)
        unfold tanglePair
        rw [hR b' hb']
        funext B
        simp only [tanglePair, eq_iff_iff]
        constructor
        · rintro ⟨c, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨b', Or.inl rfl, rfl⟩
          · exact ⟨πg b', Or.inr rfl, rfl⟩

end Tensor

end Tangle

end SymPlGH.Paper.Section14Record
