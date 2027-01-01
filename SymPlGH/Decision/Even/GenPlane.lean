module

public import SymPlGH.Decision.Even.GenRead
public import SymPlGH.Util.SharedFacts

/-!
# Readings of generated states are plane maps

See Section 42. With the readings of the replay letters
(`LetterReading`) and a generated coordinate cup of every letter with its dual (`LetterCups`), the
readings of generated states on words of letters (`GenState`) form a family of plane maps
(`genPlaneMaps`).

* `GenState.apply`: applying a generated map to a block of a generated state.
* `GenState.cup`: the coordinate cup of every word, from the cups of its letters.
* `GenState.cap`, `GenState.rot`: the cap of a word with its dual, and rotation, from the cups and
  their adjoints.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.NativeOwner Finset

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ Λ : Type} {R : κ → C} {D : Λ → C} {d : MonoidalDagger C} {r : FlatCat d}
  {ℓ : Letter → Λ ⊕ κ} {dim : ℕ → ℕ}
  {G : ∀ X Y : Spaces.Word (Λ ⊕ κ),
    Set (Spaces.Words.real (Spaces.Words.gl R D) X ⟶ Spaces.Words.real (Spaces.Words.gl R D) Y)}

variable (R D r ℓ dim G) in
/-- **The readings of generated states** on a word of letters. -/
def GenState (w : Word) (t : List ℕ → ℂ) : Prop :=
  ∃ g : wobj R D ℓ [] ⟶ wobj R D ℓ w, Spaces.Words.Generated d G g ∧
    ∀ l, Valid dim w l → t l = rv r dim g l []

variable (R D ℓ dim G) in
/-- **The coordinate cups of the letters** are generated: the cup of a letter and its dual reads
as the Kronecker delta. -/
def LetterCups (r : FlatCat d) : Prop :=
  ∀ a : Letter, ∃ g : wobj R D ℓ [] ⟶ wobj R D ℓ [a, (a.1, !a.2)], Spaces.Words.Generated d G g ∧
    ∀ x y, Valid dim [a, (a.1, !a.2)] [x, y] → rv r dim g [x, y] [] = if y = x then 1 else 0

/-- A valid assignment of `u ++ (Y ++ v)` splits into valid assignments of `u`, `Y` and `v`. -/
theorem valid_split_right {u Y v : Word} {l : List ℕ} (h : Valid dim (u ++ (Y ++ v)) l) :
    ∃ l₁ y l₃, l = l₁ ++ (y ++ l₃) ∧ Valid dim u l₁ ∧ Valid dim Y y ∧ Valid dim v l₃ := by
  have e : l = l.take u.length ++ l.drop u.length := (List.take_append_drop _ _).symm
  have h1 : Valid dim u (l.take u.length) := h.take_append
  have h2 : Valid dim (Y ++ v) (l.drop u.length) := h.drop_append
  have e2 : l.drop u.length = (l.drop u.length).take Y.length ++ (l.drop u.length).drop Y.length :=
    (List.take_append_drop _ _).symm
  exact ⟨_, _, _, e.trans (congrArg _ e2), h1, h2.take_append, h2.drop_append⟩

/-- The only valid assignment of the empty word is the empty list. -/
theorem valid_nil {l : List ℕ} (h : Valid dim [] l) : l = [] := by cases h; rfl

/-- Generated states are invariant under rewriting the word by an equality. -/
theorem GenState.cast' {w w' : Word} {t : List ℕ → ℂ} (h : GenState R D r ℓ dim G w t) (e : w = w') :
    GenState R D r ℓ dim G w' t := e ▸ h

/-- Generated states are invariant under changing the state off valid assignments. -/
theorem GenState.ext' {w : Word} {t t' : List ℕ → ℂ} (h : GenState R D r ℓ dim G w t)
    (e : ∀ l, Valid dim w l → t l = t' l) : GenState R D r ℓ dim G w t' := by
  obtain ⟨g, hg, hv⟩ := h
  exact ⟨g, hg, fun l hl => (e l hl).symm.trans (hv l hl)⟩

/-- **Applying a generated map to a block of a generated state.** -/
theorem GenState.apply (h : LetterReading R D r ℓ dim) {u Y Y' v : Word} {t : List ℕ → ℂ}
    (ht : GenState R D r ℓ dim G (u ++ (Y ++ v)) t) (f : wobj R D ℓ Y ⟶ wobj R D ℓ Y')
    (hf : Spaces.Words.Generated d G f) (t' : List ℕ → ℂ)
    (ht' : ∀ l₁ y' l₃, Valid dim u l₁ → Valid dim Y' y' → Valid dim v l₃ →
      t' (l₁ ++ (y' ++ l₃)) = sumOver dim Y fun y => rv r dim f y' y * t (l₁ ++ (y ++ l₃))) :
    GenState R D r ℓ dim G (u ++ (Y' ++ v)) t' := by
  obtain ⟨g, hg, hv⟩ := ht
  refine ⟨g ≫ tensorW (d := d) R D ℓ (𝟙 (wobj R D ℓ u)) (tensorW (d := d) R D ℓ f (𝟙 (wobj R D ℓ v))),
    Spaces.Words.Generated.comp hg (tensorW_generated (Spaces.Words.Generated.id _)
      (tensorW_generated hf (Spaces.Words.Generated.id _))), fun L hL => ?_⟩
  obtain ⟨l₁, y', l₃, rfl, h1, h2, h3⟩ := valid_split_right hL
  rw [ht' l₁ y' l₃ h1 h2 h3, h.rv_comp _ _ hL List.Forall₂.nil, sumOver_append_words]
  rw [← MagicBlocks.sumOver_delta dim u l₁ h1 (fun m₁ => sumOver dim Y fun y =>
    rv r dim f y' y * t (m₁ ++ (y ++ l₃)))]
  refine sumOver_congr dim u fun m₁ vm₁ => ?_
  rw [sumOver_append_words, ← sumOver_mul_left]
  refine sumOver_congr dim Y fun y vy => ?_
  rw [← MagicBlocks.sumOver_delta dim v l₃ h3 (fun m₃ => (if l₁ = m₁ then (1 : ℂ) else 0) *
    (rv r dim f y' y * t (m₁ ++ (y ++ m₃))))]
  refine sumOver_congr dim v fun m₃ vm₃ => ?_
  rw [h.rv_tensorW _ _ h1 (List.rel_append h2 h3) vm₁ (List.rel_append vy vm₃),
    h.rv_tensorW _ _ h2 h3 vy vm₃, h.rv_id h1 vm₁, h.rv_id h3 vm₃,
    ← hv _ (List.rel_append vm₁ (List.rel_append vy vm₃))]
  by_cases e1 : l₁ = m₁ <;> by_cases e3 : l₃ = m₃ <;> simp [e1, e3]

/-- A valid assignment of `Y ++ Z` splits into valid assignments of `Y` and `Z`. -/
theorem valid_split2 {Y Z : Word} {l : List ℕ} (h : Valid dim (Y ++ Z) l) :
    ∃ a b, l = a ++ b ∧ Valid dim Y a ∧ Valid dim Z b :=
  ⟨_, _, (List.take_append_drop Y.length l).symm, h.take_append, h.drop_append⟩

/-- A valid assignment of a one-letter word has one entry. -/
theorem valid_one_letter {a : Letter} {l : List ℕ} (h : Valid dim [a] l) : ∃ x, l = [x] := by
  cases h with
  | cons _ h' => cases h'; exact ⟨_, rfl⟩

/-- The value of the coordinate cup of a word. -/
def cupVal (Y : Word) (l : List ℕ) : ℂ := if l.drop Y.length = (l.take Y.length).reverse then 1 else 0

/-- The cup value of `a ++ b`, with `a` of the length of `Y`, is `1` when `b` is the reverse of `a`
    and `0` otherwise. -/
theorem cupVal_append {Y : Word} {a b : List ℕ} (ha : a.length = Y.length) :
    cupVal Y (a ++ b) = if b = a.reverse then 1 else 0 := by
  unfold cupVal; rw [List.drop_left' ha, List.take_left' ha]

/-- The conjugate of a `0`–`1` indicator is the indicator. -/
alias star_ite_one_zero := SymPlGH.Shared.star_ite_one_zero

/-- The zero state is generated. -/
theorem GenState.zero (w : Word) : GenState R D r ℓ dim G w fun _ => 0 :=
  ⟨0, Spaces.Words.Generated.zero, fun l _ => by simp [rv]⟩

/-- Under a letter reading, the constant state `1` on the empty word is generated. -/
theorem GenState.unit (h : LetterReading R D r ℓ dim) : GenState R D r ℓ dim G [] fun _ => 1 :=
  ⟨𝟙 _, Spaces.Words.Generated.id .empty, fun l hl => by
    rw [valid_nil hl, h.rv_id List.Forall₂.nil List.Forall₂.nil]; simp⟩

/-- Under a letter reading, the juxtaposition of generated states is generated. -/
theorem GenState.juxt (h : LetterReading R D r ℓ dim) {u v : Word} {t s : List ℕ → ℂ}
    (ht : GenState R D r ℓ dim G u t) (hs : GenState R D r ℓ dim G v s) :
    GenState R D r ℓ dim G (u ++ v) fun l => t (l.take u.length) * s (l.drop u.length) := by
  obtain ⟨g, hg, hv⟩ := ht
  obtain ⟨g', hg', hv'⟩ := hs
  refine ⟨tensorW (d := d) R D ℓ g g', tensorW_generated hg hg', fun l hl => ?_⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := valid_split2 hl
  have la : a.length = u.length := ha.length_eq.symm
  dsimp only
  rw [List.take_left' la, List.drop_left' la, hv a ha, hv' b hb]
  exact (h.rv_tensorW g g' ha hb List.Forall₂.nil List.Forall₂.nil).symm

/-- **The coordinate cup of every word** is a generated state. -/
theorem GenState.cup (h : LetterReading R D r ℓ dim) (hc : LetterCups R D ℓ dim G r) (Y : Word) :
    GenState R D r ℓ dim G (Y ++ WordNode.dualWord Y) (cupVal Y) := by
  induction Y with
  | nil =>
    refine (GenState.unit h).ext' fun l hl => ?_
    rw [valid_nil hl]; simp [cupVal]
  | cons a Y ih =>
    obtain ⟨g, hg, hv⟩ := hc a
    obtain ⟨gY, hgY, hvY⟩ := ih
    have base : GenState R D r ℓ dim G ([a] ++ ([] ++ [(a.1, !a.2)])) fun l => rv r dim g l [] :=
      ⟨g, hg, fun _ _ => rfl⟩
    have step := GenState.apply h base gY hgY (cupVal (a :: Y)) fun l₁ y' l₃ h1 h2 h3 => by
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

/-- The dual word has the length of the word. -/
theorem length_dualWord' (w : Word) : (WordNode.dualWord w).length = w.length := by
  simp [WordNode.dualWord]

/-- **The cap of a word with its dual** applied to a generated state. -/
theorem GenState.cap (h : LetterReading R D r ℓ dim) (hc : LetterCups R D ℓ dim G r) {u Y v : Word}
    {t : List ℕ → ℂ} (ht : GenState R D r ℓ dim G (u ++ Y ++ WordNode.dualWord Y ++ v) t) :
    GenState R D r ℓ dim G (u ++ v) fun l =>
      sumOver dim Y fun a => t (l.take u.length ++ a ++ a.reverse ++ l.drop u.length) := by
  obtain ⟨gc, hgc, hvc⟩ := GenState.cup h hc Y
  have ht' := ht.cast' (show u ++ Y ++ WordNode.dualWord Y ++ v = u ++ ((Y ++ WordNode.dualWord Y) ++ v) by simp)
  refine (GenState.apply (Y' := []) h ht' (d.adjoint gc) (Spaces.Words.Generated.adjoint hgc) _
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
  rw [h.rv_adjoint gc (List.rel_append va vb) List.Forall₂.nil, ← hvc _ (List.rel_append va vb),
    cupVal_append la, star_ite_one_zero]
  by_cases e : b = a.reverse
  · subst e; simp [List.append_assoc]
  · have e' : ¬a.reverse = b := fun h' => e h'.symm
    simp [e, e']

/-- **Rotation of a generated state** by a block, from a cup and a cap. -/
theorem GenState.rot (h : LetterReading R D r ℓ dim) (hc : LetterCups R D ℓ dim G r) {u v : Word}
    {t : List ℕ → ℂ} (ht : GenState R D r ℓ dim G (u ++ v) t) :
    GenState R D r ℓ dim G (v ++ u) fun l => t (l.drop v.length ++ l.take v.length) := by
  obtain ⟨gt, hgt, hvt⟩ := ht
  have hdu : (WordNode.dualWord u).length = u.length := length_dualWord' u
  have c1 := (GenState.cup h hc (WordNode.dualWord u)).cast'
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
  have step := GenState.apply (Y' := u ++ v) h c1 gt hgt T1 fun l₁ y' l₃ h1 h2 h3 => by
    rw [T1val _ _ _ h1.length_eq.symm (by rw [← h2.length_eq]; simp)]
    simp only [sumOver, List.nil_append]
    rw [← hvt y' h2]
  have step2 := GenState.cap (u := []) (Y := WordNode.dualWord u) (v := v ++ u) h hc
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

end SymPlGH.Decision.Even
