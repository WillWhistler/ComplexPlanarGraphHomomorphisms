module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandInputs

@[expose] public section

attribute [local simp] Function.swap

/-!
# The selected parts kept off the summed letters at lifts: the rules

Section 14 (the physical letters of the island cores are summed, never
selected), Section 14 (the tensor rule on selected inputs), Lemma 14.34, read in the labelled frame of
Section 14 (the left word of a tensor product passes forward at the lift of its input and
back at the lift of the left arm).

The rules of the maps keeping the selected parts off the summed letters (`RowsSummed`) at lifts: moving a selected word
by a list keeps the agreement off the summed letters (`agreeS_pos_moveSel`); a map keeping the selected parts keeps them
off the summed letters (`selMapSL_of_selMapL`); the slot assignments of a typed word are the selected words of its
untyped word (`choiceSel`); the tensor rule (`selMapSL_tensor`, from `tensorConjAt_sel` with complementary
selections, the second branch carried past the left word at its two lifts); and the nodes: tensor products
(`keepsSelSL_tensor`), composites whose second node carries the positions (`keepsSelSL_comp`) or fixes them
(`keepsSelSL_comp_const`), the flow of the positions from the coupons (`flowRespSL_of_coupons`), and the reader layers
and summed identities fixing their output positions (`flowConstSL_of_isReads`, `flowConstSL_id_summed`,
`flowConstSL_tensor`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Positions of words of one length -/

section Positions

variable {L : ExactFieldPresentation}

/-- The positions of a concatenation depend on its first word through its length. -/
theorem appendPos_congr_length {R R' : RecordDatum L} {w : List (Fin R.letters)} {w' : List (Fin R'.letters)}
    (h : w.length = w'.length) (p p' : ℕ → ℕ) : R.appendPos w p p' = R'.appendPos w' p p' := by
  funext k
  unfold RecordDatum.appendPos
  rw [h]

/-- Positions agreeing at every letter of a word agree at every letter of a word of the same length. -/
theorem agree_congr_length {R R' : RecordDatum L} {w : List (Fin R.letters)} {w' : List (Fin R'.letters)}
    (h : w.length = w'.length) {p q : ℕ → ℕ} : R.Agree w p q ↔ R'.Agree w' p q := by
  unfold RecordDatum.Agree
  rw [h]

end Positions

namespace LiftedLetters

section Rules

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {sm : Fin R₀.letters → Bool}
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **Moving a selected word by a list keeps the agreement off the summed letters**: each letter is moved by the same
list on the sort of its typed letter. -/
theorem agreeS_pos_moveSel (h : RT.Perms) : ∀ (l : H) (tu tu' : TSel R₀.readerCount),
    tu.letters = tu'.letters → AgreeS sm tu.letters tu.pos tu'.pos →
      AgreeS sm tu.letters (T.moveSel R₀.readerCount hreaders h l tu).pos
        (T.moveSel R₀.readerCount hreaders h l tu').pos
  | _, [], _, _, _ => fun k hk => absurd hk (by simp)
  | _, _ :: _, [], hl, _ => absurd hl (by simp)
  | l, ⟨a, i⟩ :: rest, ⟨a', i'⟩ :: rest', hl, ha => by
      have haa : a = a' := (List.cons.inj hl).1
      subst haa
      have hrl : TSel.letters rest = TSel.letters rest' := (List.cons.inj hl).2
      intro k hk hs
      cases k with
      | zero =>
          have h0 : i.val = i'.val := by
            have := ha 0 hk hs
            simp only [TSel.pos, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at this
            exact this
          have hi : i = i' := Fin.ext h0
          subst hi
          rfl
      | succ k =>
          have hrest : AgreeS sm (TSel.letters rest) (TSel.pos rest) (TSel.pos rest') := by
            intro j hj hsj
            have := ha (j + 1) (by simpa [TSel.letters] using hj) (by simpa [TSel.letters] using hsj)
            simpa [TSel.pos] using this
          have ih := agreeS_pos_moveSel h (T.σ a * l) rest rest' hrl hrest k
            (by simpa [TSel.letters] using hk) (by simpa [TSel.letters] using hs)
          simpa [moveSel, TSel.pos] using ih


open Classical in
variable {T} in
/-- **Two selections of a word at one lift multiply to the first** when their positions agree at its letters, and to
zero otherwise. -/
theorem selAtL_mul_selAtL (laws : RT.Laws) (u : List (Fin R₀.letters)) (l : H) (p q : ℕ → ℕ) :
    T.selAtL laws u l p * T.selAtL laws u l q = if R₀.Agree u p q then T.selAtL laws u l p else 0 := by
  unfold selAtL
  have he : (Prod.map id ⇑(T.wordEquiv u l).symm :
      RT.Reg × WordIdx T.dim u → RT.Reg × WordIdx RT.letterDim (T.word u l)) =
      ⇑((Equiv.refl RT.Reg).prodCongr (T.wordEquiv u l).symm) := rfl
  rw [he, Matrix.submatrix_mul_equiv, RT.selAt_mul laws]
  have h := agree_congr_length (R := RT) (R' := R₀) (T.length_word u l) (p := p) (q := q)
  by_cases hpq : R₀.Agree u p q
  · have hpq' : RT.Agree (T.word u l) p q := h.mpr hpq
    simp only [hpq, hpq', ↓reduceIte]
  · have hpq' : ¬ RT.Agree (T.word u l) p q := fun h' => hpq (h.mp h')
    simp only [hpq, hpq', ↓reduceIte]
    rfl

variable {T} in
/-- **A map keeping the selected parts at lifts keeps them off the summed letters.** -/
theorem selMapSL_of_selMapL (laws : RT.Laws) {u v : List (Fin R₀.letters)}
    {X : Matrix (RT.Reg × WordIdx T.dim v) (RT.Reg × WordIdx T.dim u) L.K} {l l' : H} {p q : ℕ → ℕ}
    (h : T.SelMapL laws X l p l' q) : T.SelMapSL laws sm X l p l' q := by
  intro r hr
  have hn : ¬ R₀.Agree v r q := fun h' => hr (agreeS_of_agree h').symm
  unfold SelMapL at h
  rw [← h, ← Matrix.mul_assoc, T.selAtL_mul_selAtL laws v l' r q]
  simp only [hn, ↓reduceIte, Matrix.zero_mul]

/-- **The selected word of a slot assignment of a typed word**: the untyped letters with the slots of the assignment. -/
def choiceSel : ∀ (v : List (Fin R₀.letters)) (l : H), RT.SlotChoice (T.word v l) → TSel R₀.readerCount
  | [], _, _ => []
  | a :: v, l, c => ⟨a, Fin.cast (hreaders l a) (c ⟨0, by simp [LiftedLetters.word]⟩)⟩ ::
      choiceSel v (T.σ a * l) (fun k => c ⟨k.1 + 1, by simp [LiftedLetters.word]⟩)

/-- The selection of a slot choice has the letters of the word. -/
theorem letters_choiceSel : ∀ (v : List (Fin R₀.letters)) (l : H) (c : RT.SlotChoice (T.word v l)),
    (T.choiceSel hreaders v l c).letters = v
  | [], _, _ => rfl
  | a :: v, l, c => by
      exact congrArg (a :: ·) (letters_choiceSel v _ _)

/-- The positions of the selection of a slot choice are the positions of the choice. -/
theorem pos_choiceSel : ∀ (v : List (Fin R₀.letters)) (l : H) (c : RT.SlotChoice (T.word v l)),
    (T.choiceSel hreaders v l c).pos = c.pos
  | [], _, _ => by
      funext k
      simp [choiceSel, TSel.pos, RecordDatum.SlotChoice.pos, LiftedLetters.word]
  | a :: v, l, c => by
      funext k
      cases k with
      | zero =>
          simp only [choiceSel, TSel.pos, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
            RecordDatum.SlotChoice.pos, LiftedLetters.word, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte]
          rfl
      | succ k =>
          have ih := congrFun (pos_choiceSel v (T.σ a * l)
            (fun k => c ⟨k.1 + 1, by simp [LiftedLetters.word]⟩)) k
          simp only [TSel.pos, choiceSel, List.getElem?_cons_succ] at ih ⊢
          rw [ih]
          simp only [RecordDatum.SlotChoice.pos, LiftedLetters.word, List.length_cons]
          by_cases hk : k < (T.word v (T.σ a * l)).length
          · have hk' : k + 1 < (T.word v (T.σ a * l)).length + 1 := by omega
            simp only [hk, hk', ↓reduceDIte]
          · have hk' : ¬ k + 1 < (T.word v (T.σ a * l)).length + 1 := by omega
            simp only [hk, hk', ↓reduceDIte]

variable {T} in
/-- **A map is the sum of its selected parts over the slot assignments of its output word** at a lift. -/
theorem sum_selAtL_mul (laws : RT.Laws) (v : List (Fin R₀.letters)) (l : H) {Y : Type}
    (X : Matrix (RT.Reg × WordIdx T.dim v) Y L.K) :
    X = ∑ c : RT.SlotChoice (T.word v l), T.selAtL laws v l c.pos * X := by
  rw [← Matrix.sum_mul, T.sum_selAtL laws v l, Matrix.one_mul]

end Rules

section Tensor

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {sm : Fin R₀.letters → Bool} {laws : RT.Laws}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **The tensor rule keeps the selected parts off the summed letters at lifts** (Section 14): the input
positions of the first map are moved by the list of the second branch to the lift of the first arm, which the left
word
passes between its two lifts. A selection of the output differing at a letter of the first output word is killed by
the first map, one differing at a letter of the second output word by the second map (`tensorConjAt_sel` with the
complementary selections). -/
theorem selMapSL_tensor (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount hreaders) (ρ : H) {u v u' v' : List (Fin R₀.letters)}
    (f : Expr R₀.signature u v) (g : Expr R₀.signature u' v')
    (ℓ : Expr.Labels RT.Perms R₀.readerCount (Expr.tensor f g))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (Expr.tensor f g) ℓ)
    {p q p' q' : ℕ → ℕ}
    (hf : T.SelMapSL laws sm (T.unitL laws mat A R₀.readerCount hreaders (leftLift T.σ v' ρ) f ℓ.2.1)
      (leftLift T.σ u (leftLift T.σ v' ρ))
      (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p)
      (leftLift T.σ v (leftLift T.σ v' ρ)) q)
    (hg : T.SelMapSL laws sm (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2) (leftLift T.σ u' ρ) p'
      (leftLift T.σ v' ρ) q') :
    T.SelMapSL laws sm (T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.tensor f g) ℓ)
      (leftLift T.σ (u ++ u') ρ) (RT.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) p p')
      (leftLift T.σ (v ++ v') ρ) (RT.appendPos (T.word v (leftLift T.σ (v ++ v') ρ)) q q') := by
  intro r hr
  have hAu : RT.adj (A (nodeTwist T.σ u' v' ρ)) * A (nodeTwist T.σ u' v' ρ) = 1 := hA.adj_mul _
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hconj := T.selAtL_twist hA hT hR (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) u (leftLift T.σ (u ++ u') ρ)
    (leftLift T.σ u (leftLift T.σ v' ρ)) (arm_twist T.σ u v' u' ρ) p
  have hu : wordPerm T.σ u * leftLift T.σ (u ++ u') ρ = leftLift T.σ u' ρ := wordPerm_mul_leftLift_append T.σ u u' ρ
  have hv : wordPerm T.σ v * leftLift T.σ (v ++ v') ρ = leftLift T.σ v' ρ := wordPerm_mul_leftLift_append T.σ v v' ρ
  have hlv : (T.word v (leftLift T.σ (v ++ v') ρ)).length = v.length := T.length_word v _
  have hsplit : RT.appendPos (T.word v (leftLift T.σ (v ++ v') ρ)) r (fun k => r (k + v.length)) = r := by
    funext k
    unfold RecordDatum.appendPos
    rw [hlv]
    split_ifs with hk
    · rfl
    · show r (k - v.length + v.length) = r k
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hk)]
  have hsel := T.selAtL_append laws v v' (leftLift T.σ (v ++ v') ρ) r (fun k => r (k + v.length))
  rw [hsplit] at hsel
  have hcase : ¬ AgreeS sm v q r ∨ ¬ AgreeS sm v' q' (fun k => r (k + v.length)) := by
    by_cases hA' : AgreeS sm v q r
    · refine Or.inr fun hB => hr ?_
      have e := agreeS_appendPos hA' hB
      rw [appendPos_congr_length (R := R₀) (R' := RT) hlv.symm q q',
        appendPos_congr_length (R := R₀) (R' := RT) hlv.symm r (fun k => r (k + v.length)), hsplit] at e
      exact e
    · exact Or.inl hA'
  rw [hsel, T.unitL_tensor hA hT ρ f g ℓ hc, T.selAtL_append laws, hu, hv, leftLift_append T.σ v v' ρ,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  suffices hz : firstOn (T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) r) (WordIdx T.dim v') *
      passOn (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
        (T.selAtL laws v' (leftLift T.σ v' ρ) (fun k => r (k + v.length))) *
      (tensorConjAt (RT.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
          (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
          (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => RT.conjResolution (A t) g)
            R₀.readerCount (T.liftedReader R₀.readerCount hreaders) (leftLift T.σ v' ρ) f ℓ.2.1)
          (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => RT.conjResolution (A t) g)
            R₀.readerCount (T.liftedReader R₀.readerCount hreaders) ρ g ℓ.2.2) *
        (firstOn (T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p) (WordIdx T.dim u') *
          passOn (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
            (T.selAtL laws u' (leftLift T.σ u' ρ) p'))) = 0 by
    rw [hz]
    ext i j
    simp
  have hψ₁ : RT.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ) *
      (RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
      mul_inv_cancel, laws.slotAction_one]
  have hψ₂ : RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹ *
      (RT.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (RT.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
      laws.slotAction_one, Matrix.one_mul, hAu]
  rcases hcase with hA1 | hB1
  · -- a letter of the first output word: the first map kills the selection
    have hz₁ := hf r hA1
    have key := RT.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (RT.mulHom_mul (RT.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 1 - T.selAtL laws v (leftLift T.σ v (leftLift T.σ v' ρ)) r)
      (St := T.selAtL laws u' (leftLift T.σ u' ρ) p') (Sq := 1)
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by rw [Matrix.mul_one, Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₁]; rw [sub_zero])
      (by rw [Matrix.one_mul])
    rw [passOn_one, Matrix.mul_one, firstOn_sub', firstOn_one', Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [RT.firstOn_passOn_comm _ (T.selAtL_rightLin laws v _ r) (fun x => T.selAtL_leftLinear laws v' _ _ x),
      Matrix.mul_assoc, key, Matrix.mul_zero]
  · -- a letter of the second output word: the second map kills the selection
    have hz₂ := hg _ hB1
    have key := RT.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (RT.mulHom_mul (RT.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := RT.adj (A (nodeTwist T.σ u' v' ρ)) * RT.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (RT.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 1) (St := T.selAtL laws u' (leftLift T.σ u' ρ) p')
      (Sq := 1 - T.selAtL laws v' (leftLift T.σ v' ρ) (fun k => r (k + v.length)))
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := R₀.readerCount) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, T.selAtL_leftLinear laws v' _ _ x])
      (by rw [Matrix.one_mul])
      (by rw [Matrix.sub_mul, Matrix.one_mul]; erw [hz₂]; rw [sub_zero])
    rw [firstOn_one', Matrix.one_mul, passOn_sub', passOn_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at key
    rw [Matrix.mul_assoc, key, Matrix.mul_zero]

end Tensor

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {sm : Fin R₀.letters → Bool} {laws : RT.Laws}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **A node keeping the selected parts at lifts keeps them off the summed letters.** -/
theorem keepsSelSL_of_keepsSelL {u v : List (Fin R₀.letters)} {e : Expr R₀.signature u v}
    (h : T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act e) :
    T.KeepsSelSL laws sm hreaders couponOutL mat A act e :=
  fun ρ ℓ tu hu hc => selMapSL_of_selMapL laws (h ρ ℓ tu hu hc)

variable (couponLetters : ∀ ρ k g (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
  (couponOutL ρ k g tu).letters = R₀.signature.output k)

include couponLetters in
/-- **A tensor product of nodes keeping the selected parts off the summed letters keeps them at lifts**
(`selMapSL_tensor`). -/
theorem keepsSelSL_tensor (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount hreaders) {u v u' v' : List (Fin R₀.letters)}
    {f : Expr R₀.signature u v} {g : Expr R₀.signature u' v'}
    (hsf : T.KeepsSelSL laws sm hreaders couponOutL mat A act f)
    (hsg : T.KeepsSelSL laws sm hreaders couponOutL mat A act g) :
    T.KeepsSelSL laws sm hreaders couponOutL mat A act (Expr.tensor f g) := by
  intro ρ ℓ tu h hc
  have h₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
  have h₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
      (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) = u := by
    rw [T.letters_moveSel, h₀]
  have h₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
  have hf := hsf (leftLift T.σ v' ρ) ℓ.2.1 _ h₁ hc.1
  have hg := hsg ρ ℓ.2.2 _ h₂ hc.2.1
  rw [T.pos_moveSel R₀.readerCount hreaders _ _ _ h₀] at hf
  have key := T.selMapSL_tensor hA hT hR ρ f g ℓ hc hf hg
  rw [TSel.pos_split tu h _ (T.length_word u _),
    T.pos_outSelL_tensor couponLetters ρ f g ℓ tu h _ (T.length_word v _)]
  exact key

include couponLetters in
/-- **A composite keeps the selected parts off the summed letters at lifts** when both nodes do and the second node
carries the positions off the summed letters: the image of the first node splits over the slot assignments of its
output word, and the second node keeps each assignment agreeing with the output positions of the first. -/
theorem keepsSelSL_comp (hA : TwistLaws RT A act) {u v w : List (Fin R₀.letters)} {f : Expr R₀.signature u v}
    {g : Expr R₀.signature v w} (hsf : T.KeepsSelSL laws sm hreaders couponOutL mat A act f)
    (hsg : T.KeepsSelSL laws sm hreaders couponOutL mat A act g)
    (hfl : T.FlowRespSL laws sm hreaders couponOutL mat A act g) :
    T.KeepsSelSL laws sm hreaders couponOutL mat A act (Expr.comp f g) := by
  intro ρ ℓ tu h hc r hr
  have hv := T.letters_outSelL (hreaders := hreaders) couponLetters ρ f ℓ.2.1 tu h
  rw [T.unitL_comp hA ρ f g ℓ hc, Matrix.mul_assoc (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2),
    sum_selAtL_mul laws v (leftLift T.σ v ρ)
      (T.unitL laws mat A R₀.readerCount hreaders ρ f ℓ.2.1 * T.selAtL laws u (leftLift T.σ u ρ) tu.pos),
    Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hagr : AgreeS sm v (T.outSelL R₀.readerCount hreaders couponOutL ρ f ℓ.2.1 tu).pos c.pos
  · have hcs := hsg ρ ℓ.2.2 (T.choiceSel hreaders v (leftLift T.σ v ρ) c)
      (T.letters_choiceSel hreaders v _ c) hc.2.1
    rw [T.pos_choiceSel] at hcs
    have hflow := hfl ρ ℓ.2.2 hc.2.1 (T.outSelL R₀.readerCount hreaders couponOutL ρ f ℓ.2.1 tu)
      (T.choiceSel hreaders v (leftLift T.σ v ρ) c) hv (T.letters_choiceSel hreaders v _ c)
      (by rw [T.pos_choiceSel]; exact hagr)
    have hr' : ¬ AgreeS sm w
        (T.outSelL R₀.readerCount hreaders couponOutL ρ g ℓ.2.2 (T.choiceSel hreaders v (leftLift T.σ v ρ) c)).pos r :=
      fun h' => hr (hflow.trans h')
    rw [← Matrix.mul_assoc (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2),
      ← Matrix.mul_assoc (T.selAtL laws w (leftLift T.σ w ρ) r), hcs r hr', Matrix.zero_mul]
  · rw [hsf ρ ℓ.2.1 tu h hc.1 c.pos hagr, Matrix.mul_zero, Matrix.mul_zero]

include couponLetters in
/-- **A composite keeps the selected parts off the summed letters at lifts, whatever its first node,** when its
second node keeps them and fixes its output positions off the summed letters whatever its input. -/
theorem keepsSelSL_comp_const (hA : TwistLaws RT A act) {u v w : List (Fin R₀.letters)} (f : Expr R₀.signature u v)
    {g : Expr R₀.signature v w} (hsg : T.KeepsSelSL laws sm hreaders couponOutL mat A act g)
    (hconst : T.FlowConstSL laws sm hreaders couponOutL mat A act g) :
    T.KeepsSelSL laws sm hreaders couponOutL mat A act (Expr.comp f g) := by
  intro ρ ℓ tu h hc r hr
  have hv := T.letters_outSelL (hreaders := hreaders) couponLetters ρ f ℓ.2.1 tu h
  rw [T.unitL_comp hA ρ f g ℓ hc, Matrix.mul_assoc (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2),
    sum_selAtL_mul laws v (leftLift T.σ v ρ)
      (T.unitL laws mat A R₀.readerCount hreaders ρ f ℓ.2.1 * T.selAtL laws u (leftLift T.σ u ρ) tu.pos),
    Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  have hcs := hsg ρ ℓ.2.2 (T.choiceSel hreaders v (leftLift T.σ v ρ) c) (T.letters_choiceSel hreaders v _ c) hc.2.1
  rw [T.pos_choiceSel] at hcs
  have hflow := hconst ρ ℓ.2.2 hc.2.1 (T.outSelL R₀.readerCount hreaders couponOutL ρ f ℓ.2.1 tu)
    (T.choiceSel hreaders v (leftLift T.σ v ρ) c) hv (T.letters_choiceSel hreaders v _ c)
  have hr' : ¬ AgreeS sm w
      (T.outSelL R₀.readerCount hreaders couponOutL ρ g ℓ.2.2 (T.choiceSel hreaders v (leftLift T.σ v ρ) c)).pos r :=
    fun h' => hr (hflow.trans h')
  rw [← Matrix.mul_assoc (T.unitL laws mat A R₀.readerCount hreaders ρ g ℓ.2.2),
    ← Matrix.mul_assoc (T.selAtL laws w (leftLift T.σ w ρ) r), hcs r hr', Matrix.zero_mul]

include couponLetters in
/-- The positions of an output of a tensor product, as positions of the untyped words. -/
theorem pos_outSelL_tensor₀ (ρ : H) {u v u' v' : List (Fin R₀.letters)} (f : Expr R₀.signature u v)
    (g : Expr R₀.signature u' v') (ℓ : Expr.Labels RT.Perms R₀.readerCount (Expr.tensor f g))
    (tu : TSel R₀.readerCount) (h : tu.letters = u ++ u') :
    (T.outSelL R₀.readerCount hreaders couponOutL ρ (Expr.tensor f g) ℓ tu).pos =
      R₀.appendPos v (T.outSelL R₀.readerCount hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
          (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
            (tu.take u.length))).pos
        (T.outSelL R₀.readerCount hreaders couponOutL ρ g ℓ.2.2 (tu.drop u.length)).pos := by
  rw [T.pos_outSelL_tensor couponLetters ρ f g ℓ tu h (T.word v (leftLift T.σ v (leftLift T.σ v' ρ)))
    (T.length_word v _)]
  exact appendPos_congr_length (T.length_word v _) _ _

include couponLetters in
/-- **The positions off the summed letters are carried by every node at lifts** when every coupon carries them: an
identity keeps them, a reader fixes them, a composite composes, and a tensor product moves its first input by a list
letter by letter (`agreeS_pos_moveSel`). -/
theorem flowRespSL_of_coupons (hk : CouponFlowSL sm couponOutL) :
    ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), T.FlowRespSL laws sm hreaders couponOutL mat A act e
  | _, _, .coupon k => fun ρ g _ tu tu' h h' ha => hk ρ k g tu tu' h h' ha
  | _, _, .id _ => fun _ _ _ _ _ _ _ ha => ha
  | _, _, .read _ => fun _ _ _ _ _ _ _ _ => agreeS_refl _ _
  | _, _, .comp f g => fun ρ ℓ hc tu tu' h h' ha =>
      flowRespSL_of_coupons hk g ρ ℓ.2.2 hc.2.1 _ _ (T.letters_outSelL couponLetters ρ f ℓ.2.1 tu h)
        (T.letters_outSelL couponLetters ρ f ℓ.2.1 tu' h') (flowRespSL_of_coupons hk f ρ ℓ.2.1 hc.1 tu tu' h h' ha)
  | _, _, .tensor (u := u) (u' := u') (v' := v') f g => fun ρ ℓ hc tu tu' h h' ha => by
      have e₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
      have e₀' : TSel.letters (tu'.take u.length) = u := by rw [TSel.letters_take, h', List.take_left' rfl]
      have e₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) = u := by rw [T.letters_moveSel, e₀]
      have e₁' : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu'.take u.length)) = u := by rw [T.letters_moveSel, e₀']
      have e₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
      have e₂' : TSel.letters (tu'.drop u.length) = u' := by rw [TSel.letters_drop, h', List.drop_left' rfl]
      rw [TSel.pos_split tu h u rfl, TSel.pos_split tu' h' u rfl] at ha
      obtain ⟨ha₁, ha₂⟩ := AgreeS.of_appendPos ha
      rw [T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu h, T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu' h']
      refine agreeS_appendPos (flowRespSL_of_coupons hk f _ ℓ.2.1 hc.1 _ _ e₁ e₁' ?_)
        (flowRespSL_of_coupons hk g ρ ℓ.2.2 hc.2.1 _ _ e₂ e₂' ha₂)
      have hm := T.agreeS_pos_moveSel hreaders (sm := sm) (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
        (tu.take u.length) (tu'.take u.length) (e₀.trans e₀'.symm) (by rw [e₀]; exact ha₁)
      rwa [e₀] at hm

include couponLetters in
/-- **A reader layer fixes its output positions at lifts**: its outputs are the slots of its readers. -/
theorem flowConstSL_of_isReads :
    ∀ {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v), Expr.IsReads e →
      T.FlowConstSL laws sm hreaders couponOutL mat A act e
  | _, _, .coupon _, hr => hr.elim
  | _, _, .comp _ _, hr => hr.elim
  | _, _, .id w, hr => fun _ _ _ _ _ _ _ => by
      have hw : w = [] := hr
      subst hw
      intro k hk
      exact absurd hk (Nat.not_lt_zero _)
  | _, _, .read _, _ => fun _ _ _ _ _ _ _ => agreeS_refl _ _
  | _, _, .tensor (u := u) (u' := u') (v' := v') f g, hr => fun ρ ℓ hc tu tu' h h' => by
      have e₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
      have e₀' : TSel.letters (tu'.take u.length) = u := by rw [TSel.letters_take, h', List.take_left' rfl]
      have e₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) = u := by rw [T.letters_moveSel, e₀]
      have e₁' : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
          (leftLift T.σ u (leftLift T.σ v' ρ)) (tu'.take u.length)) = u := by rw [T.letters_moveSel, e₀']
      have e₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
      have e₂' : TSel.letters (tu'.drop u.length) = u' := by rw [TSel.letters_drop, h', List.drop_left' rfl]
      rw [T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu h, T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu' h']
      exact agreeS_appendPos (flowConstSL_of_isReads f hr.1 _ ℓ.2.1 hc.1 _ _ e₁ e₁')
        (flowConstSL_of_isReads g hr.2 ρ ℓ.2.2 hc.2.1 _ _ e₂ e₂')

/-- **The identity of a word of summed letters fixes its output positions off them at lifts.** -/
theorem flowConstSL_id_summed {w : List (Fin R₀.letters)} (hs : ∀ a ∈ w, sm a = true) :
    T.FlowConstSL laws sm hreaders couponOutL mat A act (Expr.id (S := R₀.signature) w) :=
  fun _ _ _ _ _ _ _ => agreeS_of_summed hs _ _

include couponLetters in
/-- **A tensor product of nodes fixing their output positions off the summed letters fixes them at lifts.** -/
theorem flowConstSL_tensor {u v u' v' : List (Fin R₀.letters)} {f : Expr R₀.signature u v}
    {g : Expr R₀.signature u' v'} (hf : T.FlowConstSL laws sm hreaders couponOutL mat A act f)
    (hg : T.FlowConstSL laws sm hreaders couponOutL mat A act g) :
    T.FlowConstSL laws sm hreaders couponOutL mat A act (Expr.tensor f g) := fun ρ ℓ hc tu tu' h h' => by
  have e₀ : TSel.letters (tu.take u.length) = u := by rw [TSel.letters_take, h, List.take_left' rfl]
  have e₀' : TSel.letters (tu'.take u.length) = u := by rw [TSel.letters_take, h', List.take_left' rfl]
  have e₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
      (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length)) = u := by rw [T.letters_moveSel, e₀]
  have e₁' : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top g ℓ.2.2)
      (leftLift T.σ u (leftLift T.σ v' ρ)) (tu'.take u.length)) = u := by rw [T.letters_moveSel, e₀']
  have e₂ : TSel.letters (tu.drop u.length) = u' := by rw [TSel.letters_drop, h, List.drop_left' rfl]
  have e₂' : TSel.letters (tu'.drop u.length) = u' := by rw [TSel.letters_drop, h', List.drop_left' rfl]
  rw [T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu h, T.pos_outSelL_tensor₀ couponLetters ρ f g ℓ tu' h']
  exact agreeS_appendPos (hf _ ℓ.2.1 hc.1 _ _ e₁ e₁') (hg ρ ℓ.2.2 hc.2.1 _ _ e₂ e₂')

end Nodes

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
