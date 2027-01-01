module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandFlow
public import SymPlGH.Evaluation.Odd.Record.StrandSumBlind

@[expose] public section

attribute [local simp] Function.swap

/-!
# A nonzero lifted record reads every strand at its carried position

Section 12 (two selections at one piece multiply by `Θ_iΘ_j = [i = j]Θ_i`; every circle returns to the position of its
cut), Section 14 with Lemma 13.23 (the diagonal law of the cups and caps), read in the labelled frame of Section 14:
the expression over the untyped datum is read at a right lift, every node at the right lift of the recursion, the
first arm of a tensor product at the left lift of the output of the second, its part of the input moved by the top
label of the second.

**Readers vanish off their slots at the lifts**: a reader at a slot other than the selected position vanishes on the
selection (`LiftedLetters.liftedReader_mul_selAtL`); a tensor product vanishes on a selection on which one of its arms
vanishes, the first arm on its part moved by the top label of the second (`LiftedLetters.unitL_tensor_selAtL_eq_zero`);
so a reader layer consistent at a lift vanishes on a selection off its slots
(`LiftedLetters.unitL_readsOn_selAtL_eq_zero`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsOn readsSlots wordCup wordCap
  readCup readCap wordCapAt railWord dualLetter portWordAt castSource)
open scoped BigOperators Kronecker

/-! ## The reader layers of the caps, and the positions of a tuple of slots -/

section Reads

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- The selected labels of the reader layer of a read cap, at any labels. -/
theorem agrees_readCapG {lo : Letter → Fin n} {letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] []}
    (w : Word) (ℓ : Expr.Labels G readers (readCap lo letterCap w)) (y : List (Fin d))
    (h : Agrees code hr (readCap lo letterCap w) ℓ ((readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1)) y) :
    Agrees code hr (readsOn (S := S) ((WordNode.dualWord w ++ w).map lo)) ℓ.2.1
      (readsSlots ((WordNode.dualWord w ++ w).map lo)) y := by
  have hy : List.Forall₂ (fun p t => (code ℓ.1 :: (Expr.encode code hr (readsOn (S := S) _) ℓ.2.1 ++
      Expr.encode code hr (wordCap lo letterCap w) ℓ.2.2))[p]? = some t)
      ((readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1) ++ ([] : List ℕ).map
        (· + (1 + Expr.arity (readsOn (S := S) ((WordNode.dualWord w ++ w).map lo))))) y := by
    unfold Agrees at h
    rw [List.map_nil, List.append_nil]
    exact h
  have hlen : (readsSlots ((WordNode.dualWord w ++ w).map lo)).length = y.length := by
    have := List.Forall₂.length_eq h
    simpa using this
  have := (agrees_arms code hr (SymPlGH.Record.Direct.readsSlots_spec (S := S) _).2 hy).1
  rwa [hlen, List.take_length] at this

/-- **The positions of the selected word of a reader layer are the slots of the tuple** at the letters of the layer. -/
theorem pos_of_readsSel : ∀ (ls : List (Fin n)) (y : List (Fin d)) (tw : TSel readers),
    readsSel ls y = some tw → ∀ k < ls.length, tw.pos k = LiftedLetters.slotPos y k
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | a :: w, t :: y, tw, h, k, hk => by
      simp only [readsSel] at h
      split_ifs at h with ht
      obtain ⟨tw', h', rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero => simp [TSel.pos, LiftedLetters.slotPos]
      | succ k =>
          have := pos_of_readsSel w y tw' h' k (by simp only [List.length_cons] at hk; omega)
          simpa [TSel.pos, LiftedLetters.slotPos] using this
  | _ :: _, [], _, h, _, _ => by simp [readsSel] at h

end Reads

/-- The diagonal clause depends on the positions only below twice its length. -/
theorem turnDiag_congr {m : ℕ} {p q : ℕ → ℕ} (h : ∀ k < m + m, p k = q k) (hD : TurnDiag m p) : TurnDiag m q :=
  fun k hk => by rw [← h k (by omega), ← h (m + m - 1 - k) (by omega)]; exact hD k hk

namespace LiftedLetters

/-! ## Readers vanish off their slots at the lifts -/

section Readers

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **A reader at a slot other than the selected position vanishes on the selection at its lift**
(`Θ_iΘ_j = [i = j]Θ_i`). -/
theorem liftedReader_mul_selAtL (laws : R.Laws) (l : H) (a : Fin n) (i : Fin (readers a)) (p : ℕ → ℕ)
    (hp : p 0 ≠ i.val) : T.liftedReader readers hreaders l a i * T.selAtL laws [a] l p = 0 := by
  have hsel : T.selAtL laws [a] l p = firstOn (T.readerAtL l a (p 0)) Unit := by
    rw [T.selAtL_cons, T.selAtL_nil, passOn_one, Matrix.mul_one]
  have hw : T.liftedReader readers hreaders l a i = firstOn (T.readerAtL l a i.val) Unit := by
    have hi : i.val < R.readerCount (T.lo l a) := by rw [hreaders]; exact i.isLt
    ext ⟨b, y, ⟨⟩⟩ ⟨c, z, ⟨⟩⟩
    simp only [liftedReader, firstOn, readerAtL, RecordDatum.readerAt, hi, ↓reduceDIte, Matrix.submatrix_apply,
      Matrix.of_apply, Prod.map, id_eq, RecordDatum.wordReader, ite_true, mul_one]
    congr 1
  have hne : ¬ i.val = p 0 := fun h => hp h.symm
  rw [hsel, hw, firstOn_mul, T.readerAtL_mul laws]
  simp only [hne, ↓reduceIte]
  ext x y
  simp [firstOn]

variable {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **A tensor product vanishes on a selection on which one of its arms vanishes** (Section 14): the first
arm on its part of the selection moved by the top label of the second arm to the lift of the first arm, the second arm
on the rest (`tensorConjAt_sel` with the selection `0` beside the vanishing arm). -/
theorem unitL_tensor_selAtL_eq_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (p p' : ℕ → ℕ)
    (h : T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *
          T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
            (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p) = 0 ∨
        T.unitL laws mat A readers hreaders ρ g ℓ.2.2 * T.selAtL laws u' (leftLift T.σ u' ρ) p' = 0) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ *
      T.selAtL laws (u ++ u') (leftLift T.σ (u ++ u') ρ) (R.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) p p') =
        0 := by
  have hAu : R.adj (A (nodeTwist T.σ u' v' ρ)) * A (nodeTwist T.σ u' v' ρ) = 1 := hA.adj_mul _
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hconj := T.selAtL_twist hA hT hR (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) u (leftLift T.σ (u ++ u') ρ)
    (leftLift T.σ u (leftLift T.σ v' ρ)) (arm_twist T.σ u v' u' ρ) p
  have hu : wordPerm T.σ u * leftLift T.σ (u ++ u') ρ = leftLift T.σ u' ρ := wordPerm_mul_leftLift_append T.σ u u' ρ
  rw [T.unitL_tensor hA hT ρ f g ℓ hc, T.selAtL_append laws, hu, Matrix.submatrix_mul_equiv]
  suffices hz : tensorConjAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓ.2.1)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) ρ g ℓ.2.2) *
      (firstOn (T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p) (WordIdx T.dim u') *
        passOn (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
          (T.selAtL laws u' (leftLift T.σ u' ρ) p')) = 0 by
    rw [hz]
    ext i j
    simp
  have hψ₁ : R.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ) *
      (R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top g ℓ.2.2)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A _), hA.mul_adj, Matrix.one_mul, ← laws.slotAction_mul,
      mul_inv_cancel, laws.slotAction_one]
  have hψ₂ : R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top g ℓ.2.2)⁻¹ *
      (R.slotAction (Expr.top g ℓ.2.2) * A (nodeTwist T.σ u' v' ρ)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.slotAction _), ← laws.slotAction_mul, inv_mul_cancel,
      laws.slotAction_one, Matrix.one_mul, hAu]
  have hfz : firstOn (0 : Matrix (R.Reg × WordIdx T.dim v) (R.Reg × WordIdx T.dim v) L.K) (WordIdx T.dim v') = 0 := by
    ext x y
    simp [firstOn]
  have hpz : passOn (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (0 : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim v') L.K) = 0 := by
    ext x y
    simp [passOn, onSecond, Matrix.mul_apply]
  rcases h with h₁ | h₂
  · -- the first arm vanishes on its moved part: the selection `0` beside it
    have key := R.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 0) (St := T.selAtL laws u' (leftLift T.σ u' ρ) p') (Sq := 1)
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by rw [Matrix.mul_one, Matrix.one_mul])
      (by rw [Matrix.zero_mul]; erw [h₁])
      (by rw [Matrix.one_mul])
    rw [hfz, Matrix.zero_mul, Matrix.zero_mul] at key
    exact key.symm
  · -- the second arm vanishes on the rest: the selection `0` beside it
    have key := R.tensorConjAt_sel laws (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
      (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
      (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
      (R.mulHom_mul (R.slotAction_mul_eq laws _) (hA.mul_hom _))
      (ψ := R.adj (A (nodeTwist T.σ u' v' ρ)) * R.slotAction (Expr.top g ℓ.2.2)⁻¹) hψ₁ hψ₂ hrel
      (Ts := T.selAtL laws u (leftLift T.σ (u ++ u') ρ) p)
      (Ths := T.selAtL laws u (leftLift T.σ u (leftLift T.σ v' ρ))
        (R.movePos (Expr.top g ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))) p))
      (Tq := 1) (St := T.selAtL laws u' (leftLift T.σ u' ρ) p') (Sq := 0)
      (T.selAtL_rightLin laws u _ p) (T.selAtL_rightLin laws u _ _) hconj
      (T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
        (leftLift T.σ v' ρ) f ℓ.2.1)
      (T.unitL_twistedBy (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ g ℓ.2.2)
      (fun x => by rw [Matrix.mul_zero, Matrix.zero_mul])
      (by rw [Matrix.one_mul])
      (by rw [Matrix.zero_mul]; erw [h₂])
    rw [hpz, Matrix.mul_zero, Matrix.zero_mul] at key
    exact key.symm

end Readers

/-! ## The reader layers at the lifts -/

section ReadsOn

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {laws : RT.Laws}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}

/-- **A reader layer consistent at a lift carries the list `1`**, when the lifts fix the list `1`. -/
theorem top_readsOn_of_consistent (hact1 : ∀ t, act t 1 = 1) : ∀ (ls : List (Fin R₀.letters)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount (readsOn (S := R₀.signature) ls)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readsOn ls) ℓ →
    Expr.top (readsOn (S := R₀.signature) ls) ℓ = 1
  | [], _, _, hc => hc
  | a :: w, ρ, ℓ, hc => by
      have hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
          (Expr.tensor (Expr.read a) (readsOn (S := R₀.signature) w)) ℓ := hc
      obtain ⟨h₁, h₂, h₃⟩ := hc'
      change ℓ.1 = 1
      rw [h₃, top_readsOn_of_consistent hact1 w ρ ℓ.2.2 h₂, hact1, mul_one]
      exact h₁

/-- **Two labellings of a reader layer consistent at a lift with one selected word are equal.** -/
theorem readsOn_labels_eq : ∀ (ls : List (Fin R₀.letters)) (ρ : H)
    (ℓ ℓ' : Expr.Labels RT.Perms R₀.readerCount (readsOn (S := R₀.signature) ls)),
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readsOn ls) ℓ →
    RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readsOn ls) ℓ' →
    readsTSel ls ℓ = readsTSel ls ℓ' → ℓ = ℓ'
  | [], _, ℓ, ℓ', hc, hc', _ => (show ℓ = (1 : RT.Perms) from hc).trans (show ℓ' = (1 : RT.Perms) from hc').symm
  | a :: w, ρ, ℓ, ℓ', hc, hc', h => by
      have hc₁ : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
          (Expr.tensor (Expr.read a) (readsOn (S := R₀.signature) w)) ℓ := hc
      have hc₂ : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
          (Expr.tensor (Expr.read a) (readsOn (S := R₀.signature) w)) ℓ' := hc'
      obtain ⟨h₁, h₂, h₃⟩ := hc₁
      obtain ⟨h₁', h₂', h₃'⟩ := hc₂
      simp only [readsTSel, List.cons.injEq] at h
      have e₂ := readsOn_labels_eq w ρ ℓ.2.2 ℓ'.2.2 h₂ h₂' h.2
      have es : ℓ.2.1.2 = ℓ'.2.1.2 := eq_of_heq (Sigma.mk.inj_iff.mp h.1).2
      have e₁ : ℓ.2.1 = ℓ'.2.1 := Prod.ext ((show ℓ.2.1.1 = 1 from h₁).trans (show ℓ'.2.1.1 = 1 from h₁').symm) es
      have e₀ : ℓ.1 = ℓ'.1 := by rw [h₃, h₃', e₁, e₂]
      exact Prod.ext e₀ (Prod.ext e₁ e₂)

/-- **A reader layer consistent at a lift vanishes on a selection off its slots** (Lemma 14.34:
`Θ_iΘ_j = [i = j]Θ_i` at every reader), when the lifts fix the list `1`. -/
theorem unitL_readsOn_selAtL_eq_zero (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount hreaders) (hact1 : ∀ t, act t 1 = 1) :
    ∀ (ls : List (Fin R₀.letters)) (ρ : H)
      (ℓ : Expr.Labels RT.Perms R₀.readerCount (readsOn (S := R₀.signature) ls)) (p : ℕ → ℕ),
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ (readsOn ls) ℓ →
      ¬ RecordDatum.Agree ls (readsTSel ls ℓ).pos p →
      T.unitL laws mat A R₀.readerCount hreaders ρ (readsOn ls) ℓ * T.selAtL laws ls (leftLift T.σ ls ρ) p = 0
  | [], _, _, _, _, hn => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) hn
  | a :: w, ρ, ℓ, p, hc, hn => by
      have hc' : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ
          (Expr.tensor (Expr.read a) (readsOn (S := R₀.signature) w)) ℓ := hc
      have hl : (T.word [a] (leftLift T.σ ([a] ++ w) ρ)).length = 1 := T.length_word [a] _
      have hsplit := appendPos_self (R := RT) (T.word [a] (leftLift T.σ ([a] ++ w) ρ)) p
      rw [hl] at hsplit
      have key := T.unitL_tensor_selAtL_eq_zero hreaders hA hT hR ρ (Expr.read a) (readsOn (S := R₀.signature) w)
        ℓ hc' p (fun k => p (k + 1)) ?_
      · rw [hsplit] at key
        exact key
      by_cases h0 : p 0 = (ℓ.2.1.2 : ℕ)
      · right
        refine unitL_readsOn_selAtL_eq_zero hA hT hR hact1 w ρ ℓ.2.2 _ hc'.2.1 fun hag => hn ?_
        intro k hk
        cases k with
        | zero => simpa [readsTSel, TSel.pos] using h0.symm
        | succ k =>
            have := hag k (by simp only [List.length_cons] at hk; omega)
            simpa [readsTSel, TSel.pos] using this
      · left
        rw [top_readsOn_of_consistent T hact1 w ρ ℓ.2.2 hc'.2.1, T.unitL_read hA _ a ℓ.2.1 hc'.1]
        refine T.liftedReader_mul_selAtL hreaders laws _ a ℓ.2.1.2 _ ?_
        have hm : RT.movePos 1 (T.word [a] (leftLift T.σ [a] (leftLift T.σ w ρ))) p 0 = p 0 := by
          simp [RecordDatum.movePos, RecordDatum.moveAt, LiftedLetters.word]
        rw [hm]
        exact h0

end ReadsOn

/-! ## The labels read every strand at its carried position at the lifts -/

section Compat

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The labels read every strand at its carried position at the lifts** (Section 12 in the labelled frame of Section
14), at a right lift, from the tuple `y` of the text and the tuple `t` of the turn slots, on the carried
positions `σ` of the input: a reader and a reader layer read their carried input positions, the reader layer of a read
cup is diagonal, a read cap whose expansion reads slots reads the carried positions of its input on the diagonal, a
table asks its clause `tabC`, and an occurrence read at its output, a decoder beside the identity of its leg included,
starts the strands of its outputs. A composite asks its arms at the right lift, the second on the carried positions of
the first (`flowCL`); a tensor product asks its first arm at the left lift of the output of the second, on its part of
the input moved by the top label of the second. -/
def StrandCompatibleCL : H → CExpr R₀.signature → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | _, .occ _, _, _, _ => True
  | _, .read _, y, _, σ =>
      match y.head? with
      | some t => σ.pos 0 = t.val
      | none => False
  | _, .select ls, y, _, σ =>
      match readsSel (readers := R₀.readerCount) ls y with
      | some tw => RecordDatum.Agree ls σ.pos tw.pos
      | none => False
  | _, .identity _, _, _, _ => True
  | ρ, .table l s t', _, τ, σ => tabC l s t' ρ τ σ
  | _, .cup q, _, t, _ =>
      match readsSel (readers := R₀.readerCount)
          ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf) t with
      | some tw => TurnDiag (portWordAt ws q).length tw.pos
      | none => False
  | _, .cap q, _, t, σ =>
      if turnCoords X letterCup ws (.cap q) = [] then True
      else
        match readsSel (readers := R₀.readerCount)
            ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) t with
        | some tw => RecordDatum.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
            σ.pos tw.pos ∧ TurnDiag (portWordAt ws q).length tw.pos
        | none => False
  | ρ, .comp f g, y, t, σ =>
      if occReadNode carries f g || occReadLeg carries f g then True
      else StrandCompatibleCL ρ f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ ∧
        StrandCompatibleCL ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f))
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f (y.take (nVars f))
            (t.take (nTurns X ws letterCup f)) σ)
  | ρ, .tensor f g, y, t, σ =>
      StrandCompatibleCL (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
        StrandCompatibleCL ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f))

end Compat

section CompatRules

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- Keeping the selections is unchanged by casting the source of an expression. -/
theorem keepsSelSL_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') (e : OExpr R₀.signature u v) :
    T.KeepsSelSL laws sm hreaders couponOutL mat A act (castSource h e) ↔
      T.KeepsSelSL laws sm hreaders couponOutL mat A act e := by
  subst h; rfl

/-- The constant flow condition is unchanged by casting the source of an expression. -/
theorem flowConstSL_castSource {u u' v : List (Fin R₀.letters)} (h : u = u') (e : OExpr R₀.signature u v) :
    T.FlowConstSL laws sm hreaders couponOutL mat A act (castSource h e) ↔
      T.FlowConstSL laws sm hreaders couponOutL mat A act e := by
  subst h; rfl

/-- **A reader layer keeps the selected parts at lifts** (`selAllL_reads`). -/
theorem keepsSelL_of_isReads
    (couponLetters : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    {u v : List (Fin R₀.letters)} (e : Expr R₀.signature u v) (he : Expr.IsReads e) :
    T.KeepsSelL R₀.readerCount hreaders couponOutL laws mat A act e :=
  fun ρ ℓ tu h hc => T.selAllL_reads couponLetters hA hT hR ρ e he ℓ hc tu h tu.pos

/-- **The compatibility of an expression blind to the summed letters does not depend on the positions at the summed
letters at the lifts** (Section 14): the readers, reader layers and read caps read no summed letter, the clauses of
the tables do not depend on them, and every coupon carries the positions off the summed letters, so the carried
positions agree off the summed letters at every node. -/
theorem strandCompatibleCL_congr
    (hcl : CouponLettersL couponOutL) (hcf : CouponFlowSL sm couponOutL)
    (htc : TableCongrL sm X ws carries isStrip tabC)
    (htf : T.TableFlowL laws hreaders couponOutL mat A act X ws code hr tabF)
    (htop : T.TopL laws mat A act X ws code hr inProgram outP)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1) :
    ∀ (c : CExpr R₀.signature), CExpr.SumBlindC X ws carries isStrip sm c →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d)),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
        ∀ σ σ' : TSel R₀.readerCount, σ.letters = E.1 → σ'.letters = E.1 → AgreeS sm E.1 σ.pos σ'.pos →
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ →
        T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ'
  | .occ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => h
  | .read a, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, σ, σ', _, _, ha, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hb' : sm a = false := hb
      simp only [StrandCompatibleCL] at h ⊢
      cases hyh : y.head? with
      | none => simp only [hyh] at h
      | some t0 =>
          simp only [hyh] at h ⊢
          exact (ha 0 (by simp) (by simpa using hb')).symm.trans h
  | .select ls, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, σ, σ', _, _, ha, h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hb' : ∀ a ∈ ls, sm a = false := hb
      have hA := agree_of_agreeS hb' ha
      simp only [StrandCompatibleCL] at h ⊢
      cases hrl : readsSel (readers := R₀.readerCount) ls y with
      | none => simp only [hrl] at h
      | some tw =>
          simp only [hrl] at h ⊢
          exact fun k hk => (hA k hk).symm.trans (h k hk)
  | .table l s t', hb, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, σ, σ', hσ, hσ', ha, h =>
      htc l s t' hE (fun hl => hb hl E ps hE) ρ t σ σ' hσ hσ' ha h
  | .cup q, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, σ, σ', _, _, _, h => h
  | .cap q, hb, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, σ, σ', _, _, ha, h => by
      by_cases hrw : railWord rail (portWordAt ws q) = true
      · have h0 : turnCoords X letterCup ws (.cap q) = [] := by
          rw [turnCoords_cap_of (letterCup := letterCup) (hcapX _),
            SymPlGH.Record.Direct.wordCapAt_of_railWord hrw, readSlots_wordCap_of hcapS]
        simp [StrandCompatibleCL, h0]
      have hcap := cap_eq_readCap_of hcapX (by simpa using hrw)
      have hq : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length := by
        show (turnCoords X letterCup ws (.cap q)).length = _
        rw [turnCoords_cap_of (letterCup := letterCup) hcap, readSlots_readCap_of hcapS]
        simp [SymPlGH.Record.Direct.length_readsSlots, SymPlGH.Record.Direct.length_dualWord]
      have hb' := unsummed_of_sumBlindC_cap_turns hq hb
      simp only [CExpr.expandVars, hcap, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hA := agree_of_agreeS hb' ha
      simp only [StrandCompatibleCL] at h ⊢
      split_ifs at h ⊢
      cases hrl : readsSel (readers := R₀.readerCount)
          ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) t with
      | none => simp only [hrl] at h
      | some tw =>
          simp only [hrl] at h ⊢
          exact ⟨fun k hk => (hA k hk).symm.trans (h.1 k hk), h.2⟩
  | .comp f g, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, σ, σ', hσ, hσ', ha, h => by
      by_cases hrd : (occReadNode carries f g || occReadLeg carries f g) = true
      · simp only [StrandCompatibleCL, hrd, ↓reduceIte]
      simp only [StrandCompatibleCL, hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs] at hE
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        rw [nf] at h ⊢
        have hfl := flowCL_spec hcl htop htf hcupX hinP houtP f hf ρ ℓ.2.1 _ _ hc.1 hyf hwf σ hσ
        have hfl' := flowCL_spec hcl htop htf hcupX hinP houtP f hf ρ ℓ.2.1 _ _ hc.1 hyf hwf σ'
          hσ'
        rw [hfl] at h
        rw [hfl']
        exact ⟨strandCompatibleCL_congr hcl hcf htc htf htop hcupX hcapX hcapS hinP houtP f hb.1 hf ρ ℓ.2.1 _ _ hc.1
          hyf hwf
            σ σ' hσ hσ' ha h.1,
          strandCompatibleCL_congr hcl hcf htc htf htop hcupX hcapX hcapS hinP houtP g hb.2.1 hg ρ ℓ.2.2 _ _ hc.2.1
            hyg hwg
            _ _ (T.letters_outSelL (hreaders := hreaders) hcl ρ e ℓ.2.1 σ hσ)
            (T.letters_outSelL (hreaders := hreaders) hcl ρ e ℓ.2.1 σ' hσ')
            (T.flowRespSL_of_coupons hcl hcf e ρ ℓ.2.1 hc.1 σ σ' hσ hσ' ha) h.2⟩
      · exact absurd hE (by simp)
  | .tensor f g, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, σ, σ', hσ, hσ', ha, h => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact htop g hg ρ ℓ.2.2 _ hc.2.1 hyg
        simp only [StrandCompatibleCL] at h ⊢
        rw [htopg, hlen, houtP g hg, hinP f hf, permLift_wordPerm, permLift_wordPerm, nf] at h ⊢
        have e₀ : TSel.letters (σ.take u.length) = u := by rw [TSel.letters_take, hσ, List.take_left' rfl]
        have e₀' : TSel.letters (σ'.take u.length) = u := by rw [TSel.letters_take, hσ', List.take_left' rfl]
        have e₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (σ.take u.length)) = u := by
          rw [T.letters_moveSel, e₀]
        have e₁' : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (σ'.take u.length)) = u := by
          rw [T.letters_moveSel, e₀']
        have e₂ : TSel.letters (σ.drop u.length) = u' := by rw [TSel.letters_drop, hσ, List.drop_left' rfl]
        have e₂' : TSel.letters (σ'.drop u.length) = u' := by rw [TSel.letters_drop, hσ', List.drop_left' rfl]
        rw [TSel.pos_split σ hσ u rfl, TSel.pos_split σ' hσ' u rfl] at ha
        obtain ⟨ha₁, ha₂⟩ := AgreeS.of_appendPos ha
        have hm : AgreeS sm u (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (σ.take u.length)).pos
            (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (σ'.take u.length)).pos := by
          have := T.agreeS_pos_moveSel (sm := sm) hreaders (Expr.top e' ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
            (σ.take u.length) (σ'.take u.length) (e₀.trans e₀'.symm) (by rw [e₀]; exact ha₁)
          rwa [e₀] at this
        exact ⟨strandCompatibleCL_congr hcl hcf htc htf htop hcupX hcapX hcapS hinP houtP f hb.1 hf (leftLift T.σ v'
          ρ) ℓ.2.1 _ _ hc.1
            hyf hwf _ _ e₁ e₁' hm h.1,
          strandCompatibleCL_congr hcl hcf htc htf htop hcupX hcapX hcapS hinP houtP g hb.2 hg ρ ℓ.2.2 _ _ hc.2.1 hyg
            hwg
            _ _ e₂ e₂' ha₂ h.2⟩
      · exact absurd hE (by simp)

/-- **The expansion of a compressed expression keeps the selected parts off the summed letters at the lifts**
(Section 14), its decoders read at their outputs beside the identities of their legs: a leg is a word of summed
letters, so the reader layer beside it fixes the output positions off the summed letters whatever the decoder writes.
-/
theorem keepsSelSL_expandS
    (hcl : CouponLettersL couponOutL) (hsel : T.CouponSelSL laws sm hreaders couponOutL mat A act carries)
    (hcf : CouponFlowSL sm couponOutL) (hwk : T.WordKeepsL laws sm hreaders couponOutL mat A act X ws)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders) :
    ∀ (c : CExpr R₀.signature), CExpr.OccReadS carries c → CExpr.SumBlindC X ws carries isStrip sm c →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → T.KeepsSelSL laws sm hreaders couponOutL mat A act E.2.2
  | .occ k, ho, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact fun ρ g tu h hc => hsel k ho ρ g tu h hc
  | .read a, _, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact T.keepsSelSL_of_keepsSelL (keepsSelL_of_isReads hcl hA hT hR _ trivial)
  | .select ls, _, _, E, ps, hE => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      exact T.keepsSelSL_of_keepsSelL (keepsSelL_of_isReads hcl hA hT hR _ (isReads_readsOn ls))
  | .table l s t, _, _, E, ps, hE => hwk (.table l s t) trivial hE
  | .identity w, _, _, E, ps, hE => hwk (.identity w) trivial hE
  | .cup w, _, _, E, ps, hE => hwk (.cup w) trivial hE
  | .cap w, _, _, E, ps, hE => hwk (.cap w) trivial hE
  | .comp f g, ho, hb, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        rcases ho with ho | ⟨hof, hog⟩
        · rcases Bool.or_eq_true_iff.mp ho with ho | ho
          · obtain ⟨k, ls, rfl, rfl, _⟩ := eq_of_occReadNode ho
            simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hg
            obtain ⟨hg1, _⟩ := hg
            cases hg1
            exact T.keepsSelSL_of_keepsSelL (T.keepsSelL_comp_reads hcl hA hT hR _ _
              ((isReads_castSource _ _).mpr (isReads_readsOn _)))
          · obtain ⟨k, ls, w₀, rfl, rfl, _⟩ := eq_of_occReadLeg ho
            have hs := hb.2.2 k ls w₀ rfl rfl
            simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hg
            obtain ⟨hg1, _⟩ := hg
            cases hg1
            exact T.keepsSelSL_comp_const hcl hA _
              ((keepsSelSL_castSource _ _).mpr (T.keepsSelSL_tensor hcl hA hT hR
                (T.keepsSelSL_of_keepsSelL (keepsSelL_of_isReads hcl hA hT hR _ (isReads_readsOn ls)))
                (T.keepsSelSL_of_keepsSelL (T.keepsSelL_id hA _))))
              ((flowConstSL_castSource _ _).mpr (T.flowConstSL_tensor hcl
                (T.flowConstSL_of_isReads hcl _ (isReads_readsOn ls)) (T.flowConstSL_id_summed hs)))
        · exact T.keepsSelSL_comp hcl hA (keepsSelSL_expandS hcl hsel hcf hwk hA hT hR f hof hb.1 hf)
            ((keepsSelSL_castSource _ _).mpr (keepsSelSL_expandS hcl hsel hcf hwk hA hT hR g hog hb.2.1 hg))
            (T.flowRespSL_of_coupons hcl hcf _)
      · exact absurd hE (by simp)
  | .tensor f g, ho, hb, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact T.keepsSelSL_tensor hcl hA hT hR (keepsSelSL_expandS hcl hsel hcf hwk hA hT hR f ho.1 hb.1 hf)
          (keepsSelSL_expandS hcl hsel hcf hwk hA hT hR g ho.2 hb.2 hg)
      · exact absurd hE (by simp)

/-- **Off the carried positions the expansion vanishes on the selected input at the lifts** (Sections 12 and 14 in the
labelled frame of Section 14): a reader at a wrong position meets the selection carried to it,
a read cup or cap off the diagonal vanishes, a table vanishes where its clause fails, and the zero passes through
composites (the first arm keeps the selected parts off the summed letters, the second vanishes on each selection of
its
input agreeing with the carried positions off them) and tensor products (the tensor rule at two lifts). The read cups
read their reader slots (`hcupT`) and the letter caps read none (`hcapS`). -/
theorem unitL_sel_eq_zero
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1) :
    ∀ (c : CExpr R₀.signature), CExpr.OccReadS carries c → CExpr.SumBlindC X ws carries isStrip sm c →
      ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms R₀.readerCount E.2.2) (y t : List (Fin d)),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ E.2.2 ℓ →
        Agrees code hr E.2.2 ℓ ps y → Agrees code hr E.2.2 ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t →
        ∀ su : TSel R₀.readerCount, su.letters = E.1 →
        ¬ T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t su →
        T.unitL laws mat A R₀.readerCount hreaders ρ E.2.2 ℓ * T.selAtL laws E.1 (leftLift T.σ E.1 ρ) su.pos = 0
  | .occ _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn => absurd trivial hn
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn => absurd trivial hn
  | .table l s t', _, hb, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      have hE' := hE
      simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE'
      obtain ⟨e, he, rfl, rfl⟩ := hE'
      simp only [wordCoords, turnCoords, he] at hw
      exact I.tableVanish l s t' hE (fun hl => hb hl _ _ hE) ρ ℓ t su hc hw hsu hn
  | .read a, _, _, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, su, _, hn => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      unfold Agrees at hy
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hrest
      rename_i t0
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
      have htv : t0.val = (ℓ.2 : ℕ) := by rw [← hp]; rfl
      simp only [StrandCompatibleCL, List.head?_cons] at hn
      change T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.read a) ℓ * _ = 0
      rw [T.unitL_read hA ρ a ℓ hc]
      exact T.liftedReader_mul_selAtL hreaders laws _ a ℓ.2 _ (by rw [← htv]; exact hn)
  | .select ls, _, _, E, ps, hE, ρ, ℓ, y, t, hc, hy, _, su, _, hn => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [StrandCompatibleCL, readsSel_of_agrees code hr ls ℓ y hy] at hn
      exact T.unitL_readsOn_selAtL_eq_zero hA hT hR hact1 ls ρ ℓ su.pos hc fun h => hn fun k hk => (h k hk).symm
  | .cup q, _, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      simp only [CExpr.expandVars, hcupX, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have r := readsSel_of_agrees code hr _ ℓ.2.2 _ (agrees_readCupG code hr _ ℓ _ hw)
      simp only [StrandCompatibleCL, r] at hn
      have hsu' : su = [] := List.map_eq_nil_iff.mp hsu
      subst hsu'
      have hlen : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [SymPlGH.Record.Direct.length_dualWord]
      have hD : ¬ TurnDiag (portWordAt ws q).length (slotPos t) := fun hD =>
        hn (turnDiag_congr (fun k hk => (pos_of_readsSel _ t _ r k (by rw [hlen]; exact hk)).symm) hD)
      have hw' : Agrees code hr (readCup X.letterOf letterCup (portWordAt ws q)) ℓ
          (readSlots (readCup X.letterOf letterCup (portWordAt ws q))) t := by
        rw [hcupT]
        exact hw
      rw [I.cupVanish (portWordAt ws q) ρ ℓ t hc hw' hD, Matrix.zero_mul]
  | .cap q, _, _, E, ps, hE, ρ, ℓ, y, t, hc, _, hw, su, hsu, hn => by
      by_cases hrw : railWord rail (portWordAt ws q) = true
      · have h0 : turnCoords X letterCup ws (.cap q) = [] := by
          rw [turnCoords_cap_of (letterCup := letterCup) (hcapX _),
            SymPlGH.Record.Direct.wordCapAt_of_railWord hrw, readSlots_wordCap_of hcapS]
        exact absurd (by simp [StrandCompatibleCL, h0]) hn
      have hcap := cap_eq_readCap_of hcapX (by simpa using hrw)
      simp only [CExpr.expandVars, hcap, Option.map_some] at hE
      obtain ⟨rfl, rfl⟩ := hE
      have hq : wordCoords ws X (turnCoords X letterCup ws) (.cap q) =
          (readsSlots ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)).map (· + 1) := by
        show turnCoords X letterCup ws (.cap q) = _
        rw [turnCoords_cap_of (letterCup := letterCup) hcap, readSlots_readCap_of hcapS]
      rw [hq] at hw
      have r := readsSel_of_agrees code hr _ ℓ.2.1 _ (agrees_readCapG code hr _ ℓ _ hw)
      simp only [StrandCompatibleCL, r] at hn
      split_ifs at hn
      · exact absurd trivial hn
      have hlen : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
          (portWordAt ws q).length + (portWordAt ws q).length := by
        simp [SymPlGH.Record.Direct.length_dualWord]
      by_cases hA' : RecordDatum.Agree ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
          su.pos (readsTSel _ ℓ.2.1).pos
      · -- the reader layer is read off the diagonal: the read cap vanishes
        have hD : ¬ TurnDiag (portWordAt ws q).length (slotPos t) := fun hD =>
          hn ⟨hA', turnDiag_congr (fun k hk => (pos_of_readsSel _ t _ r k (by rw [hlen]; exact hk)).symm) hD⟩
        have hw' : Agrees code hr (readCap X.letterOf letterCap (portWordAt ws q)) ℓ
            (readSlots (readCap X.letterOf letterCap (portWordAt ws q))) t := by
          rw [readSlots_readCap_of hcapS]
          exact hw
        rw [I.capVanish (portWordAt ws q) (by simpa using hrw) ρ ℓ t hc hw' hD, Matrix.zero_mul]
      · -- the reader layer meets a selection off its slots
        change T.unitL laws mat A R₀.readerCount hreaders ρ
          (Expr.comp (readsOn (S := R₀.signature) _) (wordCap X.letterOf letterCap (portWordAt ws q))) ℓ * _ = 0
        rw [T.unitL_comp hA ρ _ _ ℓ hc, Matrix.mul_assoc,
          T.unitL_readsOn_selAtL_eq_zero hA hT hR hact1 _ ρ ℓ.2.1 su.pos hc.1 fun h => hA' fun k hk => (h k hk).symm,
          Matrix.mul_zero]
  | .comp f g, ho, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, su, hsu, hn => by
      by_cases hrd : (occReadNode carries f g || occReadLeg carries f g) = true
      · exact absurd (by simp only [StrandCompatibleCL, hrd, ↓reduceIte]) hn
      have hofg : CExpr.OccReadS carries f ∧ CExpr.OccReadS carries g := by
        rcases ho with ho | ho
        · exact absurd ho hrd
        · exact ho
      simp only [StrandCompatibleCL, hrd, Bool.false_eq_true, ↓reduceIte] at hn
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v0 e pf v w e' pg hf hg
        split_ifs at hE with hv
        subst hv
        have hcs : castSource (rfl : v = v) e' = e' := rfl
        simp only [hcs] at hE
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        rw [nf] at hn
        change T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.comp e e') ℓ * _ = 0
        rw [T.unitL_comp hA ρ _ _ ℓ hc, Matrix.mul_assoc]
        by_cases hA' : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ f
          (y.take pf.length) (t.take (nTurns X ws letterCup f)) su
        · have hB := fun hB => hn ⟨hA', hB⟩
          have hfl := flowCL_spec I.couponLetters I.top I.tableFlow hcupX hinP houtP f hf ρ ℓ.2.1 _ _ hc.1 hyf hwf su
            hsu
          rw [hfl] at hB
          have hl1 := T.letters_outSelL (hreaders := hreaders) I.couponLetters ρ e ℓ.2.1 su hsu
          have ks := keepsSelSL_expandS I.couponLetters I.couponSel I.couponFlow I.wordKeeps hA hT hR f hofg.1 hb.1 hf
            ρ ℓ.2.1 su hsu hc.1
          rw [sum_selAtL_mul (T := T) laws v (leftLift T.σ v ρ)
            (T.unitL laws mat A R₀.readerCount hreaders ρ e ℓ.2.1 * T.selAtL laws u (leftLift T.σ u ρ) su.pos),
            Matrix.mul_sum]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hagr : AgreeS sm v (T.outSelL R₀.readerCount hreaders couponOutL ρ e ℓ.2.1 su).pos c.pos
          · -- the second arm vanishes on the selection of `c`, its compatibility being that at the output of the first
            have hBc : ¬ T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ g
                (y.drop pf.length) (t.drop (nTurns X ws letterCup f)) (T.choiceSel hreaders v (leftLift T.σ v ρ) c) :=
              fun hc' => hB (strandCompatibleCL_congr I.couponLetters I.couponFlow I.tableCongr I.tableFlow I.top
                hcupX hcapX hcapS hinP houtP g hb.2.1 hg ρ ℓ.2.2 _ _ hc.2.1
                hyg hwg (T.choiceSel hreaders v (leftLift T.σ v ρ) c) _ (T.letters_choiceSel hreaders v _ c) hl1
                (by rw [T.pos_choiceSel]; exact hagr.symm) hc')
            have IHg := unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP g hofg.2 hb.2.1 hg ρ
              ℓ.2.2 _ _ hc.2.1 hyg hwg (T.choiceSel hreaders v (leftLift T.σ v ρ) c)
              (T.letters_choiceSel hreaders v _ c) hBc
            rw [T.pos_choiceSel] at IHg
            rw [← Matrix.mul_assoc, IHg, Matrix.zero_mul]
          · rw [ks c.pos hagr, Matrix.mul_zero]
        · have IHf := unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP f hofg.1 hb.1 hf ρ ℓ.2.1
            _ _ hc.1 hyf hwf su hsu hA'
          rw [IHf, Matrix.mul_zero]
      · exact absurd hE (by simp)
  | .tensor f g, ho, hb, E, ps, hE, ρ, ℓ, y, t, hc, hy, hw, su, hsu, hn => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        obtain ⟨hyf, hyg⟩ := agrees_arms code hr (CExpr.expandVars_spec X ws f hf).2 hy
        have hwb := turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX
        have hw2 := hw
        simp only [wordCoords, arityC_eq ws hf] at hw2
        obtain ⟨hwf, hwg⟩ := agrees_arms code hr (wordCoords_lt ws hwb f hf) hw2
        have nf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
        have hlen : inLen ws f = u.length := (inLen_spec X ws f hf).symm
        have htopg : topCL code act inProgram outP g (y.drop (nVars f)) ρ = Expr.top e' ℓ.2.2 := by
          rw [nf]; exact I.top g hg ρ ℓ.2.2 _ hc.2.1 hyg
        simp only [StrandCompatibleCL] at hn
        rw [htopg, hlen, houtP g hg, hinP f hf, permLift_wordPerm, permLift_wordPerm, nf] at hn
        have e₀ : TSel.letters (su.take u.length) = u := by rw [TSel.letters_take, hsu, List.take_left' rfl]
        have e₂ : TSel.letters (su.drop u.length) = u' := by rw [TSel.letters_drop, hsu, List.drop_left' rfl]
        have hm₁ : TSel.letters (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2)
            (leftLift T.σ u (leftLift T.σ v' ρ)) (su.take u.length)) = u := by
          rw [T.letters_moveSel, e₀]
        have hpm : (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
            (su.take u.length)).pos = RT.movePos (Expr.top e' ℓ.2.2) (T.word u (leftLift T.σ u (leftLift T.σ v' ρ)))
              (TSel.pos (su.take u.length)) :=
          T.pos_moveSel R₀.readerCount hreaders _ _ _ e₀
        have hsp : su.pos = RT.appendPos (T.word u (leftLift T.σ (u ++ u') ρ)) (TSel.pos (su.take u.length))
            (TSel.pos (su.drop u.length)) :=
          TSel.pos_split su hsu _ (T.length_word u _)
        change T.unitL laws mat A R₀.readerCount hreaders ρ (Expr.tensor e e') ℓ *
          T.selAtL laws (u ++ u') (leftLift T.σ (u ++ u') ρ) su.pos = 0
        rw [hsp]
        refine T.unitL_tensor_selAtL_eq_zero hreaders hA hT hR ρ e e' ℓ hc _ _ ?_
        by_cases hA' : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF
            (leftLift T.σ v' ρ) f (y.take pf.length) (t.take (nTurns X ws letterCup f))
            (T.moveSel R₀.readerCount hreaders (Expr.top e' ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
              (su.take u.length))
        · right
          exact unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP g ho.2 hb.2 hg ρ ℓ.2.2 _ _
            hc.2.1 hyg hwg _ e₂ fun hB => hn ⟨hA', hB⟩
        · left
          have IHf := unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP f ho.1 hb.1 hf
            (leftLift T.σ v' ρ) ℓ.2.1 _ _ hc.1 hyf hwf _ hm₁ hA'
          rw [hpm] at IHf
          exact IHf
      · exact absurd hE (by simp)

/-- **A labelling of the closed expansion consistent at a right lift with a nonzero lifted record reads every strand at
its carried position** (Sections 12 and 14): the lifted term is the left extension of its
value at the unit, which vanishes off the compatible labellings. -/
theorem compatible_of_liftRecord
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hb : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e) (y t : List (Fin d))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ)
    (hy : Agrees code hr e ℓ ps y) (hw : Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t)
    (hne : Expr.readRoot RT.comul RT.root RT.reading
      (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
        (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0) :
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] := by
  by_contra hn
  have z := unitL_sel_eq_zero I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP c ho hb h ρ ℓ y t hc hy hw [] rfl hn
  rw [T.selAtL_nil, Matrix.mul_one] at z
  apply hne
  rw [T.liftTerm_eq_leftExtend R₀.readerCount hreaders ρ e ℓ, z, RT.leftExtend_zero laws, map_zero]

end CompatRules

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
