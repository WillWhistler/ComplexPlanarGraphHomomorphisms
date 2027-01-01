module

public import SymPlGH.Paper.Section14DiscValues
public import SymPlGH.Evaluation.Odd.Record.Core.CoreMaskFlip

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.LoopsBridge
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The closure of the first letter of a map of a string**, drawn round its left by the cup and the cap of the
letter, the rest of the string passing by: `(cup ⊗ 1_W) ; (1_{a^∨} ⊗ G) ; (cap ⊗ 1_W)`. -/
def closeHead (a : Fin n) {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) : Expr S W W :=
  Expr.comp
    (Expr.comp (Expr.tensor (K.cupE a) (Expr.id W) : Expr S W (K.dual a :: a :: W))
      (Expr.tensor (Expr.id [K.dual a]) G : Expr S (K.dual a :: a :: W) (K.dual a :: a :: W)))
    (Expr.tensor (K.capE a) (Expr.id W) : Expr S (K.dual a :: a :: W) W)

/-- The label of the cup of a letter at the list `1`. -/
abbrev cupLab (a : Fin n) : Expr.Labels R.Perms readers (K.cupE a) :=
  Expr.couponCastLabel (K.cup a) (K.cup_input a) (K.cup_output a) (1 : R.Perms)

/-- The label of the cap of a letter at the list `1`. -/
abbrev capLab (a : Fin n) : Expr.Labels R.Perms readers (K.capE a) :=
  Expr.couponCastLabel (K.cap a) (K.cap_input a) (K.cap_output a) (1 : R.Perms)

/-- The labels of the closure of the first letter: the list `1` at its own nodes. -/
def closeHeadL (a : Fin n) {W : List (Fin n)} {G : Expr S (a :: W) (a :: W)} (ℓ : Expr.Labels R.Perms readers G) :
    Expr.Labels R.Perms readers (closeHead K a G) :=
  ((1 : R.Perms), ((1 : R.Perms), ((1 : R.Perms), cupLab K a, (1 : R.Perms)), ((1 : R.Perms), (1 : R.Perms), ℓ)),
    ((1 : R.Perms), capLab K a, (1 : R.Perms)))

theorem unitL_cupSide (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (W : List (Fin n)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (K.cupE a) (Expr.id W) : Expr S W (K.dual a :: a :: W))
        ((1 : R.Perms), cupLab K a, (1 : R.Perms)) =
      Matrix.of fun p q => if p.2.2.2 = q.2 then
        conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ W ρ))
          (pairCup (L := L) T.dim (K.dual a) a) (p.1, (p.2.1, (p.2.2.1, ()))) (q.1, ()) else 0 := by
  rw [T.unitL_tensor_ite hA hT ρ _ _ 1 _ _]
  have htop : Expr.top (K.cupE a) (cupLab K a (readers := readers)) = 1 := Expr.top_couponCastLabel _ _ _ _
  rw [htop, LoopCaps.top_id, RecordDatum.act_one_right laws hA, mul_one, if_pos rfl, tensorConjAt_eq_val]
  have hcup := K.unitL_cupE (readers := readers) (hreaders := hreaders) hA (leftLift T.σ W ρ) a
  have hid := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ W
    (1 : R.Perms)
  rw [if_pos rfl] at hid
  change (tensorConjVal (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
    (T.unitL laws mat A readers hreaders (leftLift T.σ W ρ) (K.cupE a) (cupLab K a))
    (T.unitL laws mat A readers hreaders ρ (Expr.id W) 1)).submatrix _ _ = _
  rw [hid, show T.unitL laws mat A readers hreaders (leftLift T.σ W ρ) (K.cupE a) (cupLab K a) = _ from hcup,
    tensorConjVal_one_right]
  ext ⟨s, x, y, w⟩ ⟨r, w0⟩
  simp [appendEquiv]

theorem unitL_capSide (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    (W : List (Fin n)) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (K.capE a) (Expr.id W) : Expr S (K.dual a :: a :: W) W)
        ((1 : R.Perms), capLab K a, (1 : R.Perms)) =
      Matrix.of fun p q => if p.2 = q.2.2.2 then
        conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ W ρ)) (RefPassage.trivial R.Reg L.K)
          (pairCap (L := L) T.dim (K.dual a) a) (p.1, ()) (q.1, (q.2.1, (q.2.2.1, ()))) else 0 := by
  rw [T.unitL_tensor_ite hA hT ρ _ _ 1 _ _]
  have htop : Expr.top (K.capE a) (capLab K a (readers := readers)) = 1 := Expr.top_couponCastLabel _ _ _ _
  rw [htop, LoopCaps.top_id, RecordDatum.act_one_right laws hA, mul_one, if_pos rfl, tensorConjAt_eq_val]
  have hcap := K.unitL_capE (readers := readers) (hreaders := hreaders) hA (leftLift T.σ W ρ) a
  have hid := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA ρ W
    (1 : R.Perms)
  rw [if_pos rfl] at hid
  have hF : leftLift T.σ ([K.dual a, a] ++ W) ρ = leftLift T.σ W ρ := by
    rw [leftLift_append, K.leftLift_pair]
  have hB : leftLift T.σ [K.dual a, a] (leftLift T.σ W ρ) = leftLift T.σ W ρ := K.leftLift_pair a _
  change (tensorConjVal (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ ([K.dual a, a] ++ W) ρ))
    (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ [K.dual a, a] (leftLift T.σ W ρ)))
    (T.unitL laws mat A readers hreaders (leftLift T.σ W ρ) (K.capE a) (capLab K a))
    (T.unitL laws mat A readers hreaders ρ (Expr.id W) 1)).submatrix _ _ = _
  rw [hF, hB, hid, show T.unitL laws mat A readers hreaders (leftLift T.σ W ρ) (K.capE a) (capLab K a) = _ from hcap,
    tensorConjVal_one_right]
  ext ⟨s, w0⟩ ⟨r, x, y, w⟩
  simp [appendEquiv]

theorem unitL_midSide (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) (ℓ : Expr.Labels R.Perms readers G) :
    T.unitL laws mat A readers hreaders ρ
        (Expr.tensor (Expr.id [K.dual a]) G : Expr S (K.dual a :: a :: W) (K.dual a :: a :: W))
        ((1 : R.Perms), (1 : R.Perms), ℓ) =
      if Expr.top G ℓ = 1 then
        (R.loopMap (wordPassageAt T.σ (T.passage laws) [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ (a :: W) ρ)))
          (T.unitL laws mat A readers hreaders ρ G ℓ)).submatrix
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] (a :: W)))
          (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] (a :: W)))
      else 0 := by
  rw [T.unitL_tensor_ite hA hT ρ _ _ 1 _ _, LoopCaps.top_id, one_mul, nodeTwist_self, RecordDatum.one_act laws hA]
  by_cases htop : Expr.top G ℓ = 1
  swap
  · rw [if_neg htop, if_neg htop]
  rw [if_pos htop, if_pos htop, tensorConjAt_eq_val]
  have hid := T.unitL_id_ite (S := S) (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ (a :: W) ρ) [K.dual a] (1 : R.Perms)
  rw [if_pos rfl] at hid
  change (tensorConjVal (wordPassageAt T.σ (T.passage laws) [K.dual a] (leftLift T.σ ([K.dual a] ++ a :: W) ρ))
    (wordPassageAt T.σ (T.passage laws) [K.dual a] (leftLift T.σ [K.dual a] (leftLift T.σ (a :: W) ρ)))
    (T.unitL laws mat A readers hreaders (leftLift T.σ (a :: W) ρ) (Expr.id [K.dual a]) 1)
    (T.unitL laws mat A readers hreaders ρ G ℓ)).submatrix _ _ = _
  rw [leftLift_append, hid, RecordDatum.tensorConjVal_one_left]

omit [Group H] in
/-- **Frozen spectators**: a product `cap · (mid · cup)` whose outer factors are the identity on a spectator string
`W` is, at the spectator coordinates `w'`, `w`, the product of the one-letter factors with the block of `mid`. -/
theorem frozen_spectator {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq W]
    (cap1 : Matrix (R.Reg × Unit) (R.Reg × (X × (Y × Unit))) L.K)
    (cup1 : Matrix (R.Reg × (X × (Y × Unit))) (R.Reg × Unit) L.K)
    (mid : Matrix (R.Reg × (X × (Y × W))) (R.Reg × (X × (Y × W))) L.K) (s r : R.Reg) (w' w : W) :
    ((Matrix.of fun (p : R.Reg × W) (q : R.Reg × (X × (Y × W))) =>
        if p.2 = q.2.2.2 then cap1 (p.1, ()) (q.1, (q.2.1, (q.2.2.1, ()))) else 0) *
      (mid * Matrix.of fun (p : R.Reg × (X × (Y × W))) (q : R.Reg × W) =>
        if p.2.2.2 = q.2 then cup1 (p.1, (p.2.1, (p.2.2.1, ()))) (q.1, ()) else 0)) (s, w') (r, w) =
    (cap1 * ((Matrix.of fun (p q : R.Reg × (X × (Y × Unit))) =>
        mid (p.1, (p.2.1, (p.2.2.1, w'))) (q.1, (q.2.1, (q.2.2.1, w)))) * cup1)) (s, ()) (r, ()) := by
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem unitL_closeHead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (a : Fin n)
    {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) (ℓ : Expr.Labels R.Perms readers G) :
    T.unitL laws mat A readers hreaders ρ (closeHead K a G) (closeHeadL K a ℓ) =
      if Expr.top G ℓ = 1 then
        closeFirst (T.passage laws (leftLift T.σ (a :: W) ρ) a) (T.unitL laws mat A readers hreaders ρ G ℓ)
      else 0 := by
  unfold closeHead closeHeadL
  rw [T.unitL_comp_ite hA ρ _ _ 1 _ _, T.unitL_comp_ite hA ρ _ _ 1 _ _]
  simp only [LoopCaps.top_comp, LoopCaps.top_tensor, RecordDatum.act_one_right laws hA, mul_one, ite_true]
  rw [unitL_cupSide K hA hT, unitL_capSide K hA hT, unitL_midSide K hA hT]
  by_cases htop : Expr.top G ℓ = 1
  swap
  · rw [if_neg htop, if_neg htop, Matrix.zero_mul, Matrix.mul_zero]
  rw [if_pos htop, if_pos htop]
  set Ψ := T.unitL laws mat A readers hreaders ρ G ℓ
  have hl : leftLift T.σ [a] (leftLift T.σ W ρ) = leftLift T.σ (a :: W) ρ := (leftLift_append T.σ [a] W ρ).symm
  have hP : leftLift T.σ [K.dual a] (leftLift T.σ (a :: W) ρ) = leftLift T.σ W ρ := by
    rw [← leftLift_append, show [K.dual a] ++ a :: W = [K.dual a, a] ++ W from rfl, leftLift_append,
      K.leftLift_pair]
  rw [hP]
  ext ⟨s, w'⟩ ⟨r, w⟩
  refine (frozen_spectator
    (conjugate (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ W ρ)) (RefPassage.trivial R.Reg L.K)
      (pairCap (L := L) T.dim (K.dual a) a))
    (conjugate (RefPassage.trivial R.Reg L.K) (wordPassageAt T.σ (T.passage laws) [K.dual a, a] (leftLift T.σ W ρ))
      (pairCup (L := L) T.dim (K.dual a) a)) _ s r w' w).trans ?_
  rw [closeFirst_block]
  set Sm' : Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K :=
    Matrix.of fun p q => blkW Ψ w' w (p.1, p.2.1) (q.1, q.2.1) with hSm'
  have hmid : (Matrix.of fun (p q : R.Reg × (Fin (T.dim (K.dual a)) × (Fin (T.dim a) × Unit))) =>
      ((R.loopMap (wordPassageAt T.σ (T.passage laws) [K.dual a] (leftLift T.σ W ρ)) Ψ).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] (a :: W)))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] (a :: W))))
        (p.1, (p.2.1, (p.2.2.1, w'))) (q.1, (q.2.1, (q.2.2.1, w)))) =
      (R.loopMap (wordPassageAt T.σ (T.passage laws) [K.dual a] (leftLift T.σ W ρ)) Sm').submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] [a]))
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim [K.dual a] [a])) := by
    ext ⟨i, x, y, ⟨⟩⟩ ⟨j, x', y', ⟨⟩⟩
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id]
    rw [loopMap_apply, loopMap_apply]
    rfl
  rw [hmid, ← Matrix.mul_assoc, closure1_value K (leftLift T.σ W ρ) a Sm' s r, hl]
  change wordLoopP ((T.passage laws (leftLift T.σ (a :: W) ρ) a).cable (RefPassage.trivial R.Reg L.K)) Sm' s r = _
  rw [wordLoopP_cable, wordLoopP_trivial, closeFirst_block]
  rfl

/-- **The closure of a map of a string round its left** (Lemma 14.49, (14.closure)): its letters closed one at a time
from the head by their cups and caps, a closed expression. -/
def closeString : ∀ (u : List (Fin n)), Expr S u u → Expr S [] []
  | [], G => G
  | a :: W, G => closeString W (closeHead K a G)

/-- The labels of the closure of a map of a string: the list `1` at the new nodes. -/
def closeStringL : ∀ (u : List (Fin n)) {G : Expr S u u}, Expr.Labels R.Perms readers G →
    Expr.Labels R.Perms readers (closeString K u G)
  | [], _, ℓ => ℓ
  | a :: W, _, ℓ => closeStringL W (closeHeadL K a ℓ)

omit [Group H] in
theorem wordLoopP_zero {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) :
    wordLoopP P (0 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) = 0 := by
  ext s r
  simp [wordLoopP]

/-- **The value of the closure of a map of a string** with the top list `1`: the closure round the left by the cup
and the pairing of the string, `wordLoopP`, the partial trace over the string of `c Ψ c^{-1}`. -/
theorem unitL_closeString (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) :
    ∀ (u : List (Fin n)) (G : Expr S u u) (ℓ : Expr.Labels R.Perms readers G), Expr.top G ℓ = 1 →
      T.unitL laws mat A readers hreaders ρ (closeString K u G) (closeStringL K u ℓ) =
        Matrix.of fun p q => wordLoopP (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
          (T.unitL laws mat A readers hreaders ρ G ℓ) p.1 q.1
  | [], G, ℓ, _ => by
      ext ⟨s, ⟨⟩⟩ ⟨r, ⟨⟩⟩
      rw [Matrix.of_apply, leftLift_nil]
      exact (wordLoopP_trivial _ s r).symm
  | a :: W, G, ℓ, htop => by
      change T.unitL laws mat A readers hreaders ρ (closeString K W (closeHead K a G)) (closeStringL K W (closeHeadL K a ℓ))
        = _
      rw [unitL_closeString hA hT ρ W (closeHead K a G) (closeHeadL K a ℓ) rfl, unitL_closeHead K hA hT ρ a G ℓ,
        if_pos htop]
      have hσ : T.σ a * leftLift T.σ (a :: W) ρ = leftLift T.σ W ρ := by
        rw [show a :: W = [a] ++ W from rfl, leftLift_append]
        have h := wordPerm_mul_leftLift T.σ [a] (leftLift T.σ W ρ)
        simpa using h
      have hc : wordPassageAt T.σ (T.passage laws) (a :: W) (leftLift T.σ (a :: W) ρ) =
          (T.passage laws (leftLift T.σ (a :: W) ρ) a).cable
            (wordPassageAt T.σ (T.passage laws) W (T.σ a * leftLift T.σ (a :: W) ρ)) := rfl
      rw [hc]
      rw [wordLoopP_cable, hσ]

/-- The mask of the closure of the first letter: the mask `mG` on the map, none of the new nodes. -/
abbrev closeHeadMask (a : Fin n) {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) (mG : ℕ → Bool) : ℕ → Bool :=
  Expr.maskComp false
    (Expr.maskComp false (fun _ => false) (Expr.maskComp false (fun _ => false) mG (Expr.arity (Expr.id (S := S) [K.dual a])))
      (Expr.arity (Expr.tensor (K.cupE a) (Expr.id W) : Expr S W (K.dual a :: a :: W))))
    (fun _ => false)
    (Expr.arity (Expr.comp (Expr.tensor (K.cupE a) (Expr.id W) : Expr S W (K.dual a :: a :: W))
      (Expr.tensor (Expr.id [K.dual a]) G : Expr S (K.dual a :: a :: W) (K.dual a :: a :: W))))

/-- **The new nodes of the closure are not reversed**: the masked labels of the closure are the closure of the masked
labels of the map. -/
theorem twInvAt_closeHead (ρ : H) (a : Fin n) {W : List (Fin n)} (G : Expr S (a :: W) (a :: W)) (mG : ℕ → Bool)
    (ℓ : Expr.Labels R.Perms readers G) :
    Expr.twInvAt T.σ act ρ (closeHead K a G) (closeHeadMask K a G mG) (closeHeadL K a ℓ) =
      closeHeadL K a (Expr.twInvAt T.σ act ρ G mG ℓ) := by
  unfold closeHead closeHeadMask closeHeadL
  rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp, Expr.twInvAt_tensor_maskComp, Expr.twInvAt_unmasked,
    Expr.twInvAt_unmasked, Expr.twInvAt_unmasked]
  rfl

/-- The mask of the closure of a map of a string: the mask `mG` on the map. -/
def closeStringMask : ∀ (u : List (Fin n)), Expr S u u → (ℕ → Bool) → ℕ → Bool
  | [], _, mG => mG
  | a :: W, G, mG => closeStringMask W (closeHead K a G) (closeHeadMask K a G mG)

theorem twInvAt_closeString (ρ : H) : ∀ (u : List (Fin n)) (G : Expr S u u) (mG : ℕ → Bool)
    (ℓ : Expr.Labels R.Perms readers G),
    Expr.twInvAt T.σ act ρ (closeString K u G) (closeStringMask K u G mG) (closeStringL K u ℓ) =
      closeStringL K u (Expr.twInvAt T.σ act ρ G mG ℓ)
  | [], _, _, _ => rfl
  | a :: W, G, mG, ℓ => by
      change Expr.twInvAt T.σ act ρ (closeString K W (closeHead K a G))
        (closeStringMask K W (closeHead K a G) (closeHeadMask K a G mG)) (closeStringL K W (closeHeadL K a ℓ)) = _
      rw [twInvAt_closeString ρ W, twInvAt_closeHead]
      rfl

/-- The closure of a map with the top list `1` has the top list `1`. -/
theorem top_closeStringL : ∀ (u : List (Fin n)) {G : Expr S u u} (ℓ : Expr.Labels R.Perms readers G),
    Expr.top G ℓ = 1 → Expr.top (closeString K u G) (closeStringL K u ℓ) = 1
  | [], _, _, h => h
  | a :: W, G, ℓ, _ => top_closeStringL W (G := closeHead K a G) (closeHeadL K a ℓ) rfl

end SymPlGH.Paper.StepsDiscs
