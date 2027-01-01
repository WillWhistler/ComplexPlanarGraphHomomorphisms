module

public import SymPlGH.Even.Direct.Typed.TypedWordProgram
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.ReadCap
public import SymPlGH.Even.Direct.RailCap

/-!
# The typed word nodes

Lemma 13.25 (the typed image of an untwisted expression at a right lift);
Lemma 14.23 (the genuine cup and cap of a word, the read cups
and read caps), Lemmas 14.34 and 14.37.

A typed image has the arity, the reader slots and the code of the labels of its expression (`arity_typedImage`,
`readSlots_typedImage`, `encode_typedLabel`): the variables and the turn slots of a word node are read at the same
coordinates in its typed image.

Expressions are compared with their words (`sigma_comp`, `sigma_tensor`, …). The typed image of the genuine cup of a
letter is the genuine cup of its typed letter when the typed coupon of the cup is that cup (`typedImage_letterCup`), and
likewise for caps (`typedImage_letterCap`); by induction on the word, the typed image of the genuine cup (cap) of a word
is the genuine cup (cap) of its typed word (`typedImage_wordCup`, `typedImage_wordCap`), and so for the read cups and
read caps (`typedImage_readCup`, `typedImage_readCap`). A cup is typed from the right lift where it ends, a cap from the
left lift of its word (under the mate law the cup and cap words do not move the lifts: `leftLift_cupWord`,
`leftLift_capWord`). A typed word is a rail word exactly when its word is, for a rail test on the typed letters that
reads the letter of each typed letter (`railWord_typedWordAt`), so the typed image of the cap of a word with unread rail
caps is the cap of its typed word (`typedImage_wordCapAt`).

The typed node of an identity, a read cup or a cap (`typedTurnNode`) is the node at the typed port of its word; over
the typed word program and the expansion of the typed datum it expands to the typed image of the expansion of the
node, with unread rail caps (`expandVars_typedTurnNodeAt`) or read caps (`expandVars_typedTurnNode`). For the route,
the typed coupons of the cups and caps of the letters are the cups and caps of the typed letters
(`routeTypedCoupon_cup_lo`, `routeTypedCoupon_cap_lo`), which gives `routeExpandVars_typedTurnNode`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Expressions equal across equalities of their words -/

section Heq

variable {n : ℕ} {S : CouponSignature n}

/-- Casting the bend gives a heterogeneously equal expression. -/
theorem heq_bendCastExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    HEq (Bend.castExpr hu hv e) e := by
  subst hu hv
  rfl

/-- Casting the target gives a heterogeneously equal expression. -/
theorem heq_castTarget {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v) : HEq (castTarget hv e) e := by
  subst hv
  rfl

/-- A composite of expressions equal across equalities of their words. -/
theorem heq_comp_of_heq {u v w u' v' w' : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w} {f' : OExpr S u' v'}
    {g' : OExpr S v' w'} (hu : u = u') (hv : v = v') (hw : w = w') (hf : HEq f f') (hg : HEq g g') :
    HEq (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) (SymPlGH.Evaluation.Odd.Record.Expr.comp f' g') := by
  subst hu hv hw
  cases hf
  cases hg
  rfl

/-- A tensor product of expressions equal across equalities of their words. -/
theorem heq_tensor_of_heq {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : List (Fin n)} {f : OExpr S u₁ v₁} {f' : OExpr S u₁' v₁'}
    {g : OExpr S u₂ v₂} {g' : OExpr S u₂' v₂'} (h1 : u₁ = u₁') (h2 : v₁ = v₁') (h3 : u₂ = u₂') (h4 : v₂ = v₂')
    (hf : HEq f f') (hg : HEq g g') :
    HEq (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) (SymPlGH.Evaluation.Odd.Record.Expr.tensor f' g') := by
  subst h1 h2 h3 h4
  cases hf
  cases hg
  rfl

/-- The code of the labels of an expression rewritten along equalities of its words. -/
theorem encode_castExpr {G : Type} {d : ℕ} (code : G ↪ Fin d) {readers : Fin n → ℕ} (hr : ∀ a, readers a ≤ d)
    {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers (Bend.castExpr hu hv e)) :
    SymPlGH.Evaluation.Odd.Record.Expr.encode code hr (Bend.castExpr hu hv e) ℓ =
      SymPlGH.Evaluation.Odd.Record.Expr.encode code hr e (castExprLabels (G := G) readers hu hv e ℓ) := by
  subst hu hv
  rfl

end Heq

/-! ## The coordinates of a typed image -/

section Coordinates

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- **A typed image has the arity of its expression.** -/
theorem arity_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I ρ e h) =
      SymPlGH.Evaluation.Odd.Record.Expr.arity e
  | ρ, _, _, .coupon k, _ => by
      show SymPlGH.Evaluation.Odd.Record.Expr.arity (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) = 1
      rw [Bend.arity_castExpr]
      rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | ρ, _, _, .comp f g, h => by
      show 1 + SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I ρ f h.1) +
        SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I ρ g h.2) = _
      rw [arity_typedImage ρ f h.1, arity_typedImage ρ g h.2]
      rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h => by
      show SymPlGH.Evaluation.Odd.Record.Expr.arity (Bend.castExpr
        (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
            (LiftedLetters.typedImage I ρ g h.2))) = _
      rw [Bend.arity_castExpr]
      show 1 + SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) +
        SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I ρ g h.2) = _
      rw [arity_typedImage _ f h.1, arity_typedImage ρ g h.2]
      rfl

/-- **A typed image has the reader slots of its expression.** -/
theorem readSlots_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    readSlots (LiftedLetters.typedImage I ρ e h) = readSlots e
  | ρ, _, _, .coupon k, _ => by
      show readSlots (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) = []
      rw [readSlots_castExpr]
      rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | ρ, _, _, .comp f g, h => by
      show (readSlots (LiftedLetters.typedImage I ρ f h.1)).map (· + 1) ++
          (readSlots (LiftedLetters.typedImage I ρ g h.2)).map
            (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity (LiftedLetters.typedImage I ρ f h.1))) = _
      rw [readSlots_typedImage ρ f h.1, readSlots_typedImage ρ g h.2, arity_typedImage I ρ f h.1]
      rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h => by
      show readSlots (Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
        (T.word_tensor_out v v' ρ) (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))) = _
      rw [readSlots_castExpr]
      show (readSlots (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)).map (· + 1) ++
          (readSlots (LiftedLetters.typedImage I ρ g h.2)).map (· + (1 + SymPlGH.Evaluation.Odd.Record.Expr.arity
            (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1))) = _
      rw [readSlots_typedImage _ f h.1, readSlots_typedImage ρ g h.2, arity_typedImage I _ f h.1]
      rfl

/-- **The typed labels have the code of the labels** (Lemma 13.27: the same slot permutations, the
slot of a reader of an
untyped letter read as the slot of a reader of its typed letter). -/
theorem encode_typedLabel {G : Type} {d : ℕ} (code : G ↪ Fin d) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hr : ∀ a, readers a ≤ d)
    (hr' : ∀ a, R.readerCount a ≤ d) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels G readers e),
      SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (LiftedLetters.typedImage I ρ e h)
          (LiftedLetters.typedLabel I readers hreaders ρ e h ℓ) =
        SymPlGH.Evaluation.Odd.Record.Expr.encode code hr e ℓ
  | ρ, _, _, .coupon k, _, ℓ => by
      show SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (Bend.castExpr (I.input ρ k) (I.output ρ k)
          (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))
          ((castExprLabels (G := G) R.readerCount (I.input ρ k) (I.output ρ k)
            (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))).symm ℓ) = [code ℓ]
      rw [encode_castExpr, Equiv.apply_symm_apply]
      rfl
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | ρ, _, _, .comp f g, h, ℓ => by
      show code ℓ.1 :: (SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (LiftedLetters.typedImage I ρ f h.1)
          (LiftedLetters.typedLabel I readers hreaders ρ f h.1 ℓ.2.1) ++
        SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (LiftedLetters.typedImage I ρ g h.2)
          (LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [encode_typedLabel code readers hreaders hr hr' ρ f h.1,
        encode_typedLabel code readers hreaders hr hr' ρ g h.2]
      rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      show SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (Bend.castExpr
          (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
            (LiftedLetters.typedImage I ρ g h.2)))
          ((castExprLabels (G := G) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
            (T.word_tensor_out v v' ρ) (SymPlGH.Evaluation.Odd.Record.Expr.tensor
              (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))).symm
            (ℓ.1, LiftedLetters.typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
              LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [encode_castExpr, Equiv.apply_symm_apply]
      show code ℓ.1 :: (SymPlGH.Evaluation.Odd.Record.Expr.encode code hr'
          (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
          (LiftedLetters.typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1) ++
        SymPlGH.Evaluation.Odd.Record.Expr.encode code hr' (LiftedLetters.typedImage I ρ g h.2)
          (LiftedLetters.typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) = _
      rw [encode_typedLabel code readers hreaders hr hr' _ f h.1,
        encode_typedLabel code readers hreaders hr hr' ρ g h.2]
      rfl

end Coordinates

/-! ## The typed identities -/

section Identity

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- **The identity of a typed port is the identity of the typed word of the port** (Lemma 13.25): over the typed word
program, read through datum letters of the typed letters that are the typed letters of the datum letters. -/
theorem expandVars_identity_typedPort (X' : CompressedExpansion R.signature)
    (hlo : ∀ x l, X'.letterOf (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram) (q : ℕ × Bool)
    (μ : H) :
    CExpr.expandVars X' (typedProgram T lo tl ws) (CExpr.identity (typedPort T lo ws q μ)) =
      some (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.id (T.word ((portWordAt ws q).map lo) μ)⟩, []) := by
  show (some (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.id
    ((portWordAt (typedProgram T lo tl ws) (typedPort T lo ws q μ)).map X'.letterOf)⟩, []) :
      Option ((Σ u v, OExpr R.signature u v) × List ℕ)) = _
  rw [portWordAt_typedPort hmate hdual, map_typedWordAt T lo tl X'.letterOf hlo]

end Identity

/-! ## Expressions with their words -/

section Sigma

variable {n : ℕ} {S : CouponSignature n}

/-- Casting the target gives the same dependent pair. -/
theorem sigma_castTarget {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    (⟨u, v', castTarget h e⟩ : Σ u v, OExpr S u v) = ⟨u, v, e⟩ := by
  subst h
  rfl

/-- Casting the source gives the same dependent pair. -/
theorem sigma_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    (⟨u', v, castSource h e⟩ : Σ u v, OExpr S u v) = ⟨u, v, e⟩ := by
  subst h
  rfl

/-- Casting the bend gives the same dependent pair. -/
theorem sigma_bendCastExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    (⟨u', v', Bend.castExpr hu hv e⟩ : Σ u v, OExpr S u v) = ⟨u, v, e⟩ := by
  subst hu hv
  rfl

/-- A composite of expressions equal with their words. -/
theorem sigma_comp {u v w u' v' w' : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w} {f' : OExpr S u' v'}
    {g' : OExpr S v' w'} (hf : (⟨u, v, f⟩ : Σ u v, OExpr S u v) = ⟨u', v', f'⟩)
    (hg : (⟨v, w, g⟩ : Σ u v, OExpr S u v) = ⟨v', w', g'⟩) :
    (⟨u, w, SymPlGH.Evaluation.Odd.Record.Expr.comp f g⟩ : Σ u v, OExpr S u v) =
      ⟨u', w', SymPlGH.Evaluation.Odd.Record.Expr.comp f' g'⟩ := by
  cases hf
  cases hg
  rfl

/-- A tensor product of expressions equal with their words. -/
theorem sigma_tensor {u₁ v₁ u₂ v₂ u₁' v₁' u₂' v₂' : List (Fin n)} {f : OExpr S u₁ v₁} {g : OExpr S u₂ v₂}
    {f' : OExpr S u₁' v₁'} {g' : OExpr S u₂' v₂'} (hf : (⟨u₁, v₁, f⟩ : Σ u v, OExpr S u v) = ⟨u₁', v₁', f'⟩)
    (hg : (⟨u₂, v₂, g⟩ : Σ u v, OExpr S u v) = ⟨u₂', v₂', g'⟩) :
    (⟨u₁ ++ u₂, v₁ ++ v₂, SymPlGH.Evaluation.Odd.Record.Expr.tensor f g⟩ : Σ u v, OExpr S u v) =
      ⟨u₁' ++ u₂', v₁' ++ v₂', SymPlGH.Evaluation.Odd.Record.Expr.tensor f' g'⟩ := by
  cases hf
  cases hg
  rfl

/-- Identities at equal words give the same dependent pair. -/
theorem sigma_id {w w' : List (Fin n)} (h : w = w') :
    (⟨w, w, SymPlGH.Evaluation.Odd.Record.Expr.id w⟩ : Σ u v, OExpr S u v) =
      ⟨w', w', SymPlGH.Evaluation.Odd.Record.Expr.id w'⟩ := by
  subst h
  rfl

/-- Reads at equal words give the same dependent pair. -/
theorem sigma_readsOn {w w' : List (Fin n)} (h : w = w') :
    (⟨w, w, readsOn w⟩ : Σ u v, OExpr S u v) = ⟨w', w', readsOn w'⟩ := by
  subst h
  rfl

end Sigma

section TypedSigma

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The typed image of an expression is that of any expression equal to it. -/
theorem typedImage_eq_of_eq (ρ : H) {u v : List (Fin n)} {e e' : OExpr S u v} (he : e = e')
    (h : Expr.Untwisted T.σ e) :
    LiftedLetters.typedImage I ρ e h = LiftedLetters.typedImage I ρ e' (he ▸ h) := by
  subst he
  rfl

/-- The typed image of a coupon is its typed coupon, with its words. -/
theorem sigma_typedImage_coupon (ρ : H) (k : Fin S.coupons)
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S) k)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) h⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)⟩ :=
  sigma_bendCastExpr (I.input ρ k) (I.output ρ k) _

/-- The typed image of a tensor product is the tensor product of the typed images, the first arm at the right lift
after the second, with its words. -/
theorem sigma_typedImage_tensor (ρ : H) {u v u' v' : List (Fin n)} (f : OExpr S u v) (g : OExpr S u' v')
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) h⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
        (LiftedLetters.typedImage I ρ g h.2)⟩ :=
  sigma_bendCastExpr _ _ _

end TypedSigma

/-! ## The typed read cups and read caps -/

section Turns

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R₀.letters H}
  {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters} {tl : Letter → H → Letter}

/-- The output word of a genuine cup starts at the right lift, under the mate law. -/
theorem leftLift_cupWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (w : Word) (ρ : H) :
    leftLift T.σ ((w ++ WordNode.dualWord w).map lo) ρ = ρ := by
  rw [leftLift, List.map_append, wordPerm_append, wordPerm_dualWord hmate, inv_mul_cancel, inv_one, one_mul]

/-- The input word of a genuine cap starts at the right lift, under the mate law. -/
theorem leftLift_capWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (w : Word) (ρ : H) :
    leftLift T.σ ((WordNode.dualWord w ++ w).map lo) ρ = ρ := by
  rw [leftLift, List.map_append, wordPerm_append, wordPerm_dualWord hmate, mul_inv_cancel, inv_one, one_mul]

/-- The genuine dual of a word read from the left lift of the word at a right lift ends at that right lift. -/
theorem leftLift_dualWord_leftLift (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (w : Word) (ρ : H) :
    leftLift T.σ ((WordNode.dualWord w).map lo) (leftLift T.σ (w.map lo) ρ) = ρ := by
  simp [leftLift, wordPerm_dualWord hmate]

variable (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

include hlo hmate hdual in
/-- **The typed output word of a genuine cup** is the typed word followed by its genuine dual. -/
theorem word_cupOut (w : Word) (ρ : H) :
    T.word ((w ++ WordNode.dualWord w).map lo) ρ =
      (typedWordAt T lo tl w ρ ++ WordNode.dualWord (typedWordAt T lo tl w ρ)).map lo' := by
  rw [← map_typedWordAt T lo tl lo' hlo, typedWordAt_append, dualWord_typedWordAt hmate hdual]

include hlo hmate hdual in
/-- **The typed input word of a genuine cap** is the genuine dual of the typed word followed by the typed word, read
from the left lift of the word. -/
theorem word_capIn (w : Word) (ρ : H) :
    T.word ((WordNode.dualWord w ++ w).map lo) ρ =
      (WordNode.dualWord (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ)) ++
        typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ)).map lo' := by
  rw [← map_typedWordAt T lo tl lo' hlo, typedWordAt_append, dualWord_typedWordAt hmate hdual,
    wordPerm_mul_leftLift, wordPerm_dualWord hmate]
  rfl

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a))
  (hd : ∀ a, lo' (dualLetter a) = R.dual (lo' a))

/-- **The typed image of the genuine cup of a letter is the genuine cup of its typed letter**, when the typed coupon of
the cup of a letter at a right lift is the cup of its typed letter there. -/
theorem typedImage_letterCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ)))
    (a : Letter) (ρ : H) (h : Expr.Untwisted T.σ (letterCupOf lo hd₀ a)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (letterCupOf lo hd₀ a) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, letterCupOf lo' hd (tl a ρ)⟩ := by
  rw [letterCupOf.eq_1 lo' hd, typedImage_eq_of_eq I ρ (letterCupOf.eq_1 lo hd₀ a) h, typedImage_castTarget,
    typedImage_castSource, sigma_castTarget, sigma_castTarget, sigma_castSource, sigma_castSource,
    sigma_typedImage_coupon, hcup ρ a]

/-- **The typed image of the genuine cap of a letter is the genuine cap of its typed letter**, when the typed coupon of
the cap of a letter at a right lift is the cap of its typed letter at the lift before the letter. -/
theorem typedImage_letterCap
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    (a : Letter) (ρ : H) (h : Expr.Untwisted T.σ (letterCapOf lo hd₀ a)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (letterCapOf lo hd₀ a) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, letterCapOf lo' hd (tl a ((T.σ (lo a))⁻¹ * ρ))⟩ := by
  rw [letterCapOf.eq_1 lo' hd, typedImage_eq_of_eq I ρ (letterCapOf.eq_1 lo hd₀ a) h, typedImage_castTarget,
    typedImage_castSource, sigma_castTarget, sigma_castTarget, sigma_castSource, sigma_castSource,
    sigma_typedImage_coupon, hcap ρ a]

include hlo hmate hdual in
/-- **The typed image of the genuine cup of a word is the genuine cup of its typed word** (Lemmas 13.25 and 14.23),
at the right lift where the cup ends. -/
theorem typedImage_wordCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ))) :
    ∀ (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (wordCup lo (letterCupOf lo hd₀) w)),
      (⟨_, _, LiftedLetters.typedImage I ρ (wordCup lo (letterCupOf lo hd₀) w) h⟩ :
          Σ u v, OExpr R.signature u v) =
        ⟨_, _, wordCup lo' (letterCupOf lo' hd) (typedWordAt T lo tl w ρ)⟩
  | [], _, _ => rfl
  | a :: w, ρ, h => by
      have hρ₁ : leftLift T.σ [lo (dualLetter a)] ρ = T.σ (lo a) * ρ := by
        rw [leftLift, wordPerm_cons, wordPerm_nil, one_mul, hmate, inv_inv]
      rw [typedImage_eq_of_eq I ρ (wordCup.eq_2 lo (letterCupOf lo hd₀) a w) h, typedImage_castTarget,
        sigma_castTarget, typedWordAt_cons, wordCup.eq_2 lo' (letterCupOf lo' hd), sigma_castTarget]
      refine sigma_comp (typedImage_letterCup I hd₀ hd hcup a ρ _) ?_
      refine (sigma_typedImage_tensor I ρ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo a]) (wordCup lo (letterCupOf lo hd₀) w))
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter a)]) _).trans ?_
      refine sigma_tensor (u₁' := [lo' (tl a ρ)] ++ []) (u₂' := [lo' (dualLetter (tl a ρ))]) ?_ ?_
      · rw [sigma_typedImage_tensor]
        refine sigma_tensor ?_ ?_
        · refine sigma_id ?_
          rw [leftLift_cupWord hmate, hρ₁, leftLift, wordPerm_cons, wordPerm_nil, one_mul, inv_mul_cancel_left]
          exact congrArg (fun x => [x]) (hlo a ρ).symm
        · rw [typedImage_wordCup hcup w _ _, hρ₁]
      · refine sigma_id ?_
        rw [hρ₁, ← hdual, hlo]
        rfl

include hlo hmate hdual in
/-- **The typed image of the genuine cap of a word is the genuine cap of its typed word** (Lemmas 13.25 and 14.23),
the word typed from its left lift. -/
theorem typedImage_wordCap
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ)))) :
    ∀ (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (wordCap lo (letterCapOf lo hd₀) w)),
      (⟨_, _, LiftedLetters.typedImage I ρ (wordCap lo (letterCapOf lo hd₀) w) h⟩ :
          Σ u v, OExpr R.signature u v) =
        ⟨_, _, wordCap lo' (letterCapOf lo' hd) (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ))⟩
  | [], _, _ => rfl
  | a :: w, ρ, h => by
      have hμ : T.σ (lo a) * leftLift T.σ ((a :: w).map lo) ρ = leftLift T.σ (w.map lo) ρ := by
        simp [leftLift, mul_assoc]
      have hx : (T.σ (lo a))⁻¹ * leftLift T.σ (w.map lo) ρ = leftLift T.σ ((a :: w).map lo) ρ := by
        rw [← hμ, inv_mul_cancel_left]
      rw [typedImage_eq_of_eq I ρ (wordCap.eq_2 lo (letterCapOf lo hd₀) a w) h, typedImage_castSource,
        sigma_castSource, typedWordAt_cons, hμ, wordCap.eq_2 lo' (letterCapOf lo' hd), sigma_castSource]
      refine sigma_comp ?_ ?_
      · rw [sigma_typedImage_tensor]
        refine sigma_tensor ?_ ?_
        · rw [sigma_typedImage_tensor]
          refine sigma_tensor ?_ ?_
          · refine sigma_id ?_
            rw [leftLift_nil, leftLift_dualWord_leftLift hmate, dualWord_typedWordAt hmate hdual,
              map_typedWordAt T lo tl lo' hlo, wordPerm_mul_leftLift]
          · rw [typedImage_letterCap I hd₀ hd hcap a _ _, hx]
        · refine sigma_id ?_
          exact (map_typedWordAt T lo tl lo' hlo w _).symm
      · rw [typedImage_castSource, sigma_castSource, sigma_castSource]
        exact typedImage_wordCap hcap w ρ _

include hlo hmate hdual in
/-- **The typed image of the read cup of a word is the read cup of its typed word** (Section 14), at the right lift
where the cup ends. -/
theorem typedImage_readCup (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ)))
    (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (readCup lo (letterCupOf lo hd₀) w)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (readCup lo (letterCupOf lo hd₀) w) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, readCup lo' (letterCupOf lo' hd) (typedWordAt T lo tl w ρ)⟩ := by
  rw [typedImage_eq_of_eq I ρ (readCup.eq_1 lo (letterCupOf lo hd₀) w) h, readCup.eq_1 lo' (letterCupOf lo' hd)]
  refine sigma_comp (typedImage_wordCup hlo hmate hdual I hd₀ hd hcup w ρ _) ?_
  rw [typedImage_readsOn]
  exact sigma_readsOn (by rw [leftLift_cupWord hmate, word_cupOut hlo hmate hdual])

include hlo hmate hdual in
/-- **The typed image of the read cap of a word is the read cap of its typed word** (Section 14), the word typed from
its left lift. -/
theorem typedImage_readCap
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (readCap lo (letterCapOf lo hd₀) w)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (readCap lo (letterCapOf lo hd₀) w) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, readCap lo' (letterCapOf lo' hd) (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ))⟩ := by
  rw [typedImage_eq_of_eq I ρ (readCap.eq_1 lo (letterCapOf lo hd₀) w) h, readCap.eq_1 lo' (letterCapOf lo' hd)]
  refine sigma_comp ?_ (typedImage_wordCap hlo hmate hdual I hd₀ hd hcap w ρ _)
  rw [typedImage_readsOn]
  exact sigma_readsOn (by rw [leftLift_capWord hmate, word_capIn hlo hmate hdual])

/-- The letters of a typed word are all rail letters exactly when those of the word are, for a rail test on the typed
letters that reads the letter of each typed letter. -/
theorem all_typedWordAt {rail rail' : Letter → Bool} (hrail : ∀ x l, rail' (tl x l) = rail x) :
    ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).all rail' = w.all rail
  | [], _ => rfl
  | x :: w, l => by rw [typedWordAt_cons, List.all_cons, List.all_cons, hrail, all_typedWordAt hrail w]

/-- **A typed word is a rail word exactly when its word is**, for a rail test on the typed letters that reads the
letter of each typed letter. -/
theorem railWord_typedWordAt {rail rail' : Letter → Bool} (hrail : ∀ x l, rail' (tl x l) = rail x) (w : Word)
    (l : H) : railWord rail' (typedWordAt T lo tl w l) = railWord rail w := by
  unfold railWord
  rw [all_typedWordAt hrail]
  cases w <;> rfl

include hlo hmate hdual in
/-- **The typed image of the cap of a word with unread rail caps is the cap of its typed word**
(Lemmas 14.23 and 14.37), the word typed from its left lift, for a rail test on the typed letters
that reads the letter of each
typed letter: the genuine cap at a rail word, the read cap elsewhere. -/
theorem typedImage_wordCapAt
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    {rail rail' : Letter → Bool} (hrail : ∀ x l, rail' (tl x l) = rail x)
    (w : Word) (ρ : H) (h : Expr.Untwisted T.σ (wordCapAt lo (letterCapOf lo hd₀) rail w)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (wordCapAt lo (letterCapOf lo hd₀) rail w) h⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, wordCapAt lo' (letterCapOf lo' hd) rail' (typedWordAt T lo tl w (leftLift T.σ (w.map lo) ρ))⟩ := by
  cases hw : railWord rail w
  · rw [typedImage_eq_of_eq I ρ (wordCapAt_of_not_railWord hw) h,
      wordCapAt_of_not_railWord ((railWord_typedWordAt hrail w (leftLift T.σ (w.map lo) ρ)).trans hw)]
    exact typedImage_readCap hlo hmate hdual I hd₀ hd hcap w ρ _
  · rw [typedImage_eq_of_eq I ρ (wordCapAt_of_railWord hw) h,
      wordCapAt_of_railWord ((railWord_typedWordAt hrail w (leftLift T.σ (w.map lo) ρ)).trans hw)]
    exact typedImage_wordCap hlo hmate hdual I hd₀ hd hcap w ρ _

end Turns

/-! ## The typed turn nodes -/

/-- The identities, read cups and read caps of a compressed expression. -/
def IsTurnNode {n : ℕ} {S : CouponSignature n} : CExpr S → Prop
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | _ => False

section Nodes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {lo' : Letter → Fin R.letters}
  {tl : Letter → H → Letter}

variable (T lo) in
/-- **The typed node of an identity, a read cup or a read cap** at a right lift (Lemma 13.25): its port typed from
the left lift of its word (the right lift itself for a cup). -/
def typedTurnNode (ws : WordProgram) (ρ : H) : CExpr R₀.signature → CExpr R.signature
  | .identity q => .identity (typedPort T lo ws q (leftLift T.σ ((portWordAt ws q).map lo) ρ))
  | .cup q => .cup (typedPort T lo ws q ρ)
  | .cap q => .cap (typedPort T lo ws q (leftLift T.σ ((portWordAt ws q).map lo) ρ))
  | _ => .identity (0, false)

/-- **The expansion of the typed node of an identity, a read cup or a cap is the typed image of its expansion**
(Lemmas 13.25, 14.23 and 14.37): over the typed word program and the expansions with unread rail
caps of the two datums, at every right lift, for a rail test on the typed letters that reads the letter of each typed
letter. -/
theorem expandVars_typedTurnNodeAt (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
    (I : T.CouponImage mat) (hd₀ : ∀ a, lo (dualLetter a) = R₀.dual (lo a))
    (hd : ∀ a, lo' (dualLetter a) = R.dual (lo' a))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup R₀ (lo a)) = datumCup R (lo' (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap R₀ (lo a)) = datumCap R (lo' (tl a ((T.σ (lo a))⁻¹ * ρ))))
    {rail rail' : Letter → Bool} (hrail : ∀ x l, rail' (tl x l) = rail x)
    (table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo)))
    (table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo') (v.map lo'))) (ws : WordProgram) (ρ : H) :
    ∀ c : CExpr R₀.signature, IsTurnNode c → ∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars (datumExpansionAt lo hd₀ rail table) ws c = some (E, ps) → ∀ hU : Expr.Untwisted T.σ E.2.2,
        CExpr.expandVars (datumExpansionAt lo' hd rail' table') (typedProgram T lo tl ws) (typedTurnNode T lo ws ρ c) =
          some (⟨_, _, LiftedLetters.typedImage I ρ E.2.2 hU⟩, ps)
  | .identity q, _, E, ps, hE, hU => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rw [typedTurnNode, expandVars_identity_typedPort (datumExpansionAt lo' hd rail' table') hlo hmate hdual]
      rfl
  | .cup q, _, E, ps, hE, hU => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [typedTurnNode, CExpr.expandVars, datumExpansionAt, Option.map_some]
      rw [portWordAt_typedPort hmate hdual, typedImage_readCup hlo hmate hdual I hd₀ hd hcup]
  | .cap q, _, E, ps, hE, hU => by
      simp only [CExpr.expandVars, datumExpansionAt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      simp only [typedTurnNode, CExpr.expandVars, datumExpansionAt, Option.map_some]
      rw [portWordAt_typedPort hmate hdual, typedImage_wordCapAt hlo hmate hdual I hd₀ hd hcap hrail]

end Nodes

/-! ## The typed turn nodes of the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {s : Letter → Equiv.Perm V} {C₀ : EvenDatumCore K' e names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- A letter followed by its dual starts at the right lift after both, under the mate law. -/
theorem leftLift_pair_dual (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (b : Fin (2 * names.length))
    (ρ : Equiv.Perm V) : leftLift (routeLifted TD f conj s).σ [b, dualAt b] ρ = ρ := by
  have h := routeLifted_σ_mul_dual (TD := TD) (f := f) (conj := conj) mate b
  rw [leftLift, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul, eq_inv_of_mul_eq_one_right h,
    inv_mul_cancel, inv_one, one_mul]

/-- **The typed coupon of the cup of a letter of the route is the cup of its typed letter.** -/
theorem routeTypedCoupon_cup_lo (hTC : TypedCouponsOf TD s C₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (ρ : Equiv.Perm V) (a : Letter) :
    routeTypedCoupon (f := f) (conj := conj) hTC ρ (datumCup (C₀.datum f conj) (C₀.lo a)) =
      datumCup (TD.datum f conj) (TD.lo (routeTypedLetter names s a ρ)) := by
  rw [routeTypedCoupon_cup, routeCupAt, lo_routeTypedLetter TD f conj s C₀]
  congr 2
  exact leftLift_pair_dual mate _ ρ

/-- **The typed coupon of the cap of a letter of the route is the cap of its typed letter** at the lift before the
letter. -/
theorem routeTypedCoupon_cap_lo (hTC : TypedCouponsOf TD s C₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (ρ : Equiv.Perm V) (a : Letter) :
    routeTypedCoupon (f := f) (conj := conj) hTC ρ (datumCap (C₀.datum f conj) (C₀.lo a)) =
      datumCap (TD.datum f conj)
        (TD.lo (routeTypedLetter names s a (((routeLifted TD f conj s).σ (C₀.lo a))⁻¹ * ρ))) := by
  have h := routeLifted_σ_mul_dual (TD := TD) (f := f) (conj := conj) mate (C₀.lo a)
  have hd : (routeLifted TD f conj s).σ (dualAt (C₀.lo a)) = ((routeLifted TD f conj s).σ (C₀.lo a))⁻¹ :=
    eq_inv_of_mul_eq_one_right h
  have hl : leftLift (routeLifted TD f conj s).σ [dualAt (C₀.lo a), C₀.lo a] ρ = ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul, h, inv_one, one_mul]
  rw [routeTypedCoupon_cap, routeCapAt, lo_routeTypedLetter TD f conj s C₀, hl, hd]

end Route

end SymPlGH.Record.Direct
