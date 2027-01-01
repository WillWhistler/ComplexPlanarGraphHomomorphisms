module

public import SymPlGH.Decision.Even.Open.OldRead
public import SymPlGH.Decision.Even.Open.OldCollect
public import SymPlGH.Decision.Even.GenPlane

/-!
# Generated states and costates as plane maps, letters of dimension zero allowed

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the inputs at that
boundary by planar composition) with Lemma 43.1. The readings of generated states are plane maps
(`genPlaneMaps`) when every letter is read with its dimension. At a certificate the dimensions of the letters off the
table are zero, while their objects are not: a word with such a letter has no assignment, so every statement on it is
empty, and a sum over such a word vanishes. With the readings of the letters of positive dimension only
(`LetterSizes`) and the coordinate cups of the letters, the readings of generated states are still plane maps
(`genStatePlane`), and so are their complex conjugates, the readings of generated maps from a word to the unit
(`costatePlane`): the region maps of the end terms.

* `genState_apply`: a generated map applied to a block of a generated state, on words of positive dimension.
* `genState_cupPos`, `genState_capPos`, `genState_rotPos`: the cups, caps and rotations on words of positive dimension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

section Plane

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d}
  {ℓ : Letter → Λ ⊕ κ} {dim : ℕ → ℕ}
  {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
    Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}

/-- The letters of a word have positive dimension. -/
def PosWord (dim : ℕ → ℕ) (w : Word) : Prop := ∀ a ∈ w, dim a.1 ≠ 0

/-- A word with a letter of dimension zero has no valid index. -/
theorem not_valid_of_not_pos {w : Word} (h : ¬ PosWord dim w) (l : List ℕ) : ¬ Valid dim w l := fun hl =>
  h (pos_of_valid hl)

/-- Every function is a generated state on a word with a letter of dimension zero. -/
theorem genState_of_not_pos {w : Word} (h : ¬ PosWord dim w) (t : List ℕ → ℂ) :
    GenState R D r ℓ dim G w t :=
  (GenState.zero (R := R) (D := D) (r := r) (ℓ := ℓ) (dim := dim) (G := G) w).ext' fun l hl =>
    absurd hl (not_valid_of_not_pos h l)

/-- An appended word has all letter dimensions positive exactly when both parts do. -/
theorem posWord_append {u v : Word} : PosWord dim (u ++ v) ↔ PosWord dim u ∧ PosWord dim v := by
  simp only [PosWord, List.mem_append]
  exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩,
    fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-- The dual word has all letter dimensions positive exactly when the word does. -/
theorem posWord_dualWord {w : Word} : PosWord dim (WordNode.dualWord w) ↔ PosWord dim w := by
  simp only [PosWord, WordNode.dualWord, List.mem_reverse, List.mem_map]
  constructor
  · intro h a ha
    exact h (a.1, !a.2) ⟨a, ha, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩
    exact h a ha

variable (ht : Cert.TrivFlat r) (hsz : LetterSizes r R D ℓ dim)
include ht hsz

/-- **Applying a generated map to a block of a generated state**, on a word of letters of positive dimension. -/
theorem genState_apply {u Y Y' v : Word} {t : List ℕ → ℂ}
    (hgs : GenState R D r ℓ dim G (u ++ (Y ++ v)) t) (hpos : PosWord dim (u ++ (Y ++ v)))
    (f : wobj R D ℓ Y ⟶ wobj R D ℓ Y') (hf : Spaces.Words.Generated d G f) (t' : List ℕ → ℂ)
    (ht' : ∀ l₁ y' l₃, Valid dim u l₁ → Valid dim Y' y' → Valid dim v l₃ →
      t' (l₁ ++ (y' ++ l₃)) = sumOver dim Y fun y => rv r dim f y' y * t (l₁ ++ (y ++ l₃))) :
    GenState R D r ℓ dim G (u ++ (Y' ++ v)) t' := by
  obtain ⟨g, hg, hv⟩ := hgs
  refine ⟨g ≫ tensorW (d := d) R D ℓ (𝟙 (wobj R D ℓ u)) (tensorW (d := d) R D ℓ f (𝟙 (wobj R D ℓ v))),
    Spaces.Words.Generated.comp hg (tensorW_generated (Spaces.Words.Generated.id _)
      (tensorW_generated hf (Spaces.Words.Generated.id _))), fun L hL => ?_⟩
  obtain ⟨l₁, y', l₃, rfl, h1, h2, h3⟩ := valid_split_right hL
  rw [ht' l₁ y' l₃ h1 h2 h3, rvT_comp ht hsz _ _ hL List.Forall₂.nil hpos, sumOver_append_words]
  rw [← MagicBlocks.sumOver_delta dim u l₁ h1 (fun m₁ => sumOver dim Y fun y =>
    rv r dim f y' y * t (m₁ ++ (y ++ l₃)))]
  refine sumOver_congr dim u fun m₁ vm₁ => ?_
  rw [sumOver_append_words, ← sumOver_mul_left]
  refine sumOver_congr dim Y fun y vy => ?_
  rw [← MagicBlocks.sumOver_delta dim v l₃ h3 (fun m₃ => (if l₁ = m₁ then (1 : ℂ) else 0) *
    (rv r dim f y' y * t (m₁ ++ (y ++ m₃))))]
  refine sumOver_congr dim v fun m₃ vm₃ => ?_
  rw [rvT_tensorW ht hsz _ _ h1 (List.rel_append h2 h3) vm₁ (List.rel_append vy vm₃),
    rvT_tensorW ht hsz _ _ h2 h3 vy vm₃, rvT_id ht hsz h1 vm₁, rvT_id ht hsz h3 vm₃,
    ← hv _ (List.rel_append vm₁ (List.rel_append vy vm₃))]
  by_cases e1 : l₁ = m₁ <;> by_cases e3 : l₃ = m₃ <;> simp [e1, e3]

/-- The constant one is a generated state on the empty word. -/
theorem genState_unit' : GenState R D r ℓ dim G [] fun _ => 1 :=
  ⟨𝟙 _, Spaces.Words.Generated.id .empty, fun l hl => by
    rw [valid_nil hl, rvT_id ht hsz List.Forall₂.nil List.Forall₂.nil]; simp⟩

/-- The product of generated states on two words is a generated state on their append. -/
theorem genState_juxt' {u v : Word} {t s : List ℕ → ℂ}
    (htu : GenState R D r ℓ dim G u t) (hsv : GenState R D r ℓ dim G v s) :
    GenState R D r ℓ dim G (u ++ v) fun l => t (l.take u.length) * s (l.drop u.length) := by
  obtain ⟨g, hg, hv⟩ := htu
  obtain ⟨g', hg', hv'⟩ := hsv
  refine ⟨tensorW (d := d) R D ℓ g g', tensorW_generated hg hg', fun l hl => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := valid_split2 hl
  have la : a.length = u.length := ha.length_eq.symm
  dsimp only
  rw [List.take_left' la, List.drop_left' la, hv a ha, hv' b hb]
  exact (rvT_tensorW ht hsz g g' ha hb List.Forall₂.nil List.Forall₂.nil).symm

/-- **The coordinate cup of a word of positive dimension** is a generated state. -/
theorem genState_cupPos (hc : LetterCups R D ℓ dim G r) :
    ∀ Y : Word, PosWord dim Y → GenState R D r ℓ dim G (Y ++ WordNode.dualWord Y) (cupVal Y)
  | [], _ => (genState_unit' ht hsz).ext' fun l hl => by rw [valid_nil hl]; simp [cupVal]
  | a :: Y, hY => by
    obtain ⟨g, hg, hv⟩ := hc a
    obtain ⟨gY, hgY, hvY⟩ := genState_cupPos hc Y fun b hb => hY b (List.mem_cons_of_mem a hb)
    have ha : dim a.1 ≠ 0 := hY a List.mem_cons_self
    have base : GenState R D r ℓ dim G ([a] ++ ([] ++ [(a.1, !a.2)])) fun l => rv r dim g l [] :=
      ⟨g, hg, fun _ _ => rfl⟩
    have hpos : PosWord dim ([a] ++ ([] ++ [(a.1, !a.2)])) := by
      intro b hb
      simp only [List.nil_append, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> exact ha
    have step := genState_apply ht hsz base hpos gY hgY (cupVal (a :: Y)) fun l₁ y' l₃ h1 h2 h3 => by
      obtain ⟨x, rfl⟩ := valid_one_letter h1
      obtain ⟨x', rfl⟩ := valid_one_letter h3
      obtain ⟨z, w, rfl, hz, hw⟩ := valid_split2 h2
      have lz : z.length = Y.length := hz.length_eq.symm
      have lw : w.length = Y.length := by
        rw [← hw.length_eq]; simp [WordNode.dualWord]
      simp only [sumOver, List.nil_append]
      rw [← hvY _ h2, show ([x] ++ [x'] : List ℕ) = [x, x'] from rfl,
        hv x x' (List.Forall₂.cons (List.forall₂_cons.mp h1).1
          (List.Forall₂.cons (List.forall₂_cons.mp h3).1 List.Forall₂.nil)),
        cupVal_append lz]
      have e : [x] ++ (z ++ w ++ [x']) = (x :: z) ++ (w ++ [x']) := by simp
      rw [e, cupVal_append (by simp [lz])]
      simp only [List.reverse_cons]
      by_cases hw' : w = z.reverse <;> by_cases hx : x' = x
      · subst hw' hx; simp
      · have : ¬(w ++ [x'] = z.reverse ++ [x]) := fun h' => hx (by simpa using (List.append_inj' h' rfl).2)
        simp [hx, this]
      · have : ¬(w ++ [x'] = z.reverse ++ [x]) := fun h' => hw' (List.append_inj' h' rfl).1
        simp [hw', this]
      · have : ¬(w ++ [x'] = z.reverse ++ [x]) := fun h' => hw' (List.append_inj' h' rfl).1
        simp [hw', this]
    refine step.cast' ?_
    rw [dualWord_cons]; simp

/-- **The coordinate cup of every word** is a generated state (empty statement off the positive words). -/
theorem genState_cup' (hc : LetterCups R D ℓ dim G r) (Y : Word) :
    GenState R D r ℓ dim G (Y ++ WordNode.dualWord Y) (cupVal Y) := by
  by_cases hY : PosWord dim Y
  · exact genState_cupPos ht hsz hc Y hY
  · exact genState_of_not_pos (fun h => hY (posWord_append.1 h).1) _

/-- **The cap of a word with its dual**, on words of positive dimension. -/
theorem genState_capPos (hc : LetterCups R D ℓ dim G r) {u Y v : Word} {t : List ℕ → ℂ}
    (hpu : PosWord dim u) (hpY : PosWord dim Y) (hpv : PosWord dim v)
    (hgs : GenState R D r ℓ dim G (u ++ Y ++ WordNode.dualWord Y ++ v) t) :
    GenState R D r ℓ dim G (u ++ v) fun l =>
      sumOver dim Y fun a => t (l.take u.length ++ a ++ a.reverse ++ l.drop u.length) := by
  obtain ⟨gc, hgc, hvc⟩ := genState_cupPos ht hsz hc Y hpY
  have hgs' := hgs.cast' (show u ++ Y ++ WordNode.dualWord Y ++ v = u ++ ((Y ++ WordNode.dualWord Y) ++ v) by simp)
  have hpos : PosWord dim (u ++ ((Y ++ WordNode.dualWord Y) ++ v)) :=
    posWord_append.2 ⟨hpu, posWord_append.2 ⟨posWord_append.2 ⟨hpY, posWord_dualWord.2 hpY⟩, hpv⟩⟩
  refine (genState_apply (Y' := []) ht hsz hgs' hpos (d.adjoint gc) (Spaces.Words.Generated.adjoint hgc) _
    fun l₁ y' l₃ h1 h2 h3 => ?_).cast' (by simp)
  rw [valid_nil h2]
  have l1 : l₁.length = u.length := h1.length_eq.symm
  simp only [List.nil_append]
  rw [List.take_left' l1, List.drop_left' l1, sumOver_append_words]
  refine sumOver_congr dim Y fun a va => ?_
  have la : a.length = Y.length := va.length_eq.symm
  rw [show l₁ ++ a ++ a.reverse ++ l₃ = l₁ ++ ((a ++ a.reverse) ++ l₃) by simp]
  rw [← MagicBlocks.sumOver_delta dim (WordNode.dualWord Y) a.reverse (valid_dualWord_reverse va)
    (fun b => t (l₁ ++ ((a ++ b) ++ l₃)))]
  refine sumOver_congr dim _ fun b vb => ?_
  rw [rvT_adjoint gc (num_lt_osz ht hsz (List.rel_append va vb)) (num_lt_osz ht hsz List.Forall₂.nil),
    ← hvc _ (List.rel_append va vb), cupVal_append la, star_ite_one_zero]
  by_cases e : b = a.reverse
  · subst e; simp [List.append_assoc]
  · have e' : ¬a.reverse = b := fun h' => e h'.symm
    simp [e, e']

/-- **The cap of a word with its dual** applied to a generated state. -/
theorem genState_cap' (hc : LetterCups R D ℓ dim G r) {u Y v : Word} {t : List ℕ → ℂ}
    (hgs : GenState R D r ℓ dim G (u ++ Y ++ WordNode.dualWord Y ++ v) t) :
    GenState R D r ℓ dim G (u ++ v) fun l =>
      sumOver dim Y fun a => t (l.take u.length ++ a ++ a.reverse ++ l.drop u.length) := by
  by_cases huv : PosWord dim (u ++ v)
  · by_cases hY : PosWord dim Y
    · exact genState_capPos ht hsz hc (posWord_append.1 huv).1 hY (posWord_append.1 huv).2 hgs
    · exact (GenState.zero (u ++ v)).ext' fun l _ =>
        (nfSumOver_eq_zero (not_valid_of_not_pos hY) _).symm
  · exact genState_of_not_pos huv _

/-- **Rotation of a generated state** by a block, on words of positive dimension. -/
theorem genState_rotPos (hc : LetterCups R D ℓ dim G r) {u v : Word} {t : List ℕ → ℂ}
    (hpu : PosWord dim u) (hpv : PosWord dim v) (hgs : GenState R D r ℓ dim G (u ++ v) t) :
    GenState R D r ℓ dim G (v ++ u) fun l => t (l.drop v.length ++ l.take v.length) := by
  obtain ⟨gt, hgt, hvt⟩ := hgs
  have hdu : (WordNode.dualWord u).length = u.length := length_dualWord' u
  have hpdu : PosWord dim (WordNode.dualWord u) := posWord_dualWord.2 hpu
  have c1 := (genState_cupPos ht hsz hc (WordNode.dualWord u) hpdu).cast'
    (show WordNode.dualWord u ++ WordNode.dualWord (WordNode.dualWord u) = WordNode.dualWord u ++ ([] ++ u) by
      rw [dualWord_twice]; rfl)
  let T1 : List ℕ → ℂ := fun L => t ((L.drop (WordNode.dualWord u).length).take (u.length + v.length)) *
    cupVal (WordNode.dualWord u) (L.take (WordNode.dualWord u).length ++
      L.drop ((WordNode.dualWord u).length + (u.length + v.length)))
  have T1val : ∀ a m x : List ℕ, a.length = (WordNode.dualWord u).length → m.length = u.length + v.length →
      T1 (a ++ (m ++ x)) = t m * cupVal (WordNode.dualWord u) (a ++ x) := by
    intro a m x ha hm
    simp only [T1]
    rw [List.drop_left' ha, List.take_left' hm, List.take_left' ha,
      show (WordNode.dualWord u).length + (u.length + v.length) = (a ++ m).length by simp [ha, hm],
      ← List.append_assoc, List.drop_left' rfl]
  have hpos1 : PosWord dim (WordNode.dualWord u ++ ([] ++ u)) :=
    posWord_append.2 ⟨hpdu, by simpa using hpu⟩
  have step := genState_apply (Y' := u ++ v) ht hsz c1 hpos1 gt hgt T1 fun l₁ y' l₃ h1 h2 h3 => by
    rw [T1val _ _ _ h1.length_eq.symm (by rw [← h2.length_eq]; simp)]
    simp only [sumOver, List.nil_append]
    rw [← hvt y' h2]
  have step2 := genState_capPos (u := []) (Y := WordNode.dualWord u) (v := v ++ u) ht hsz hc
    (fun _ h => absurd h List.not_mem_nil) hpdu (posWord_append.2 ⟨hpv, hpu⟩)
    (step.cast' (by rw [dualWord_twice]; simp))
  refine (step2.cast' (by simp)).ext' fun l hl => ?_
  obtain ⟨y, x, rfl, hy, hx⟩ := valid_split2 hl
  have ly : y.length = v.length := hy.length_eq.symm
  have lx : x.length = u.length := hx.length_eq.symm
  simp only [List.length_nil, List.take_zero, List.drop_zero, List.nil_append]
  rw [List.drop_left' ly, List.take_left' ly]
  refine Eq.trans ?_ ((MagicBlocks.sumOver_delta dim (WordNode.dualWord u) x.reverse (valid_dualWord_reverse hx)
      (fun a => t (a.reverse ++ y))).trans (by simp))
  · refine sumOver_congr dim _ fun a va => ?_
    have la : a.length = (WordNode.dualWord u).length := va.length_eq.symm
    rw [show a ++ a.reverse ++ (y ++ x) = a ++ ((a.reverse ++ y) ++ x) by simp,
      T1val _ _ _ la (by simp [la, hdu, ly]), cupVal_append la]
    by_cases e : x = a.reverse
    · subst e; simp
    · have e' : ¬x.reverse = a := fun h' => e (by rw [← h', List.reverse_reverse])
      simp [e, e']

/-- **Rotation of a generated state** by a block. -/
theorem genState_rot' (hc : LetterCups R D ℓ dim G r) {u v : Word} {t : List ℕ → ℂ}
    (hgs : GenState R D r ℓ dim G (u ++ v) t) :
    GenState R D r ℓ dim G (v ++ u) fun l => t (l.drop v.length ++ l.take v.length) := by
  by_cases huv : PosWord dim (u ++ v)
  · exact genState_rotPos ht hsz hc (posWord_append.1 huv).1 (posWord_append.1 huv).2 hgs
  · exact genState_of_not_pos (fun h => huv (posWord_append.2 ⟨(posWord_append.1 h).2, (posWord_append.1 h).1⟩)) _

/-- **A conjugate generated state bent by the cups**: if the conjugate of `X` is the reading of a generated state on
a word, then `X` read against the contour on the dual word is the reading of a generated state (the adjoint of the
state applied to the cup of the word). -/
theorem genState_bend (hc : LetterCups R D ℓ dim G r) {w : Word} {X : List ℕ → ℂ}
    (hX : GenState R D r ℓ dim G w fun l => star (X l)) :
    GenState R D r ℓ dim G (WordNode.dualWord w) fun l => X l.reverse := by
  by_cases hw : PosWord dim w
  · obtain ⟨s₀, hs₀, hv₀⟩ := hX
    have c1 := genState_cupPos ht hsz hc w hw
    have hpos : PosWord dim ([] ++ (w ++ WordNode.dualWord w)) :=
      posWord_append.2 ⟨fun _ h => absurd h List.not_mem_nil, posWord_append.2 ⟨hw, posWord_dualWord.2 hw⟩⟩
    refine genState_apply (u := []) (Y := w) (v := WordNode.dualWord w) (Y' := []) ht hsz c1 hpos
      (d.adjoint s₀) (Spaces.Words.Generated.adjoint hs₀) _ fun l₁ y' l₃ h1 h2 h3 => ?_
    rw [valid_nil h1, valid_nil h2]
    simp only [List.nil_append]
    have hvr : Valid dim w l₃.reverse := by
      have := valid_dualWord_reverse h3
      rwa [dualWord_twice] at this
    rw [← MagicBlocks.sumOver_delta dim w l₃.reverse hvr X]
    refine sumOver_congr dim w fun y hy => ?_
    have ly : y.length = w.length := hy.length_eq.symm
    rw [rvT_adjoint s₀ (num_lt_osz ht hsz hy) (num_lt_osz ht hsz List.Forall₂.nil), ← hv₀ y hy, star_star,
      cupVal_append ly]
    by_cases e : l₃ = y.reverse
    · subst e
      simp
    · have e' : ¬ l₃.reverse = y := fun h' => e (by rw [← h', List.reverse_reverse])
      simp [e, e']
  · exact genState_of_not_pos (fun h => hw (posWord_dualWord.1 h)) _

variable (G) in
/-- **The readings of generated states are plane maps**, the letters read with their dimensions when these are
positive. -/
def genStatePlane (hc : LetterCups R D ℓ dim G r) : PlaneMaps dim ℂ where
  mem := GenState R D r ℓ dim G
  ext hm e := hm.ext' e
  zero := GenState.zero
  unit := genState_unit' ht hsz
  juxt hm hs := genState_juxt' ht hsz hm hs
  rot hm := genState_rot' ht hsz hc hm
  cup Y := genState_cup' ht hsz hc Y
  cap hm := genState_cap' ht hsz hc hm

omit ht hsz in
/-- The conjugate of a sum over assignments is the sum of the conjugates. -/
theorem star_sumOver (Y : Word) (f : List ℕ → ℂ) : star (sumOver dim Y f) = sumOver dim Y fun a => star (f a) :=
  SymPlGH.Record.Direct.star_sumOver dim Y f

end Plane

end SymPlGH.Decision.Even.Open
