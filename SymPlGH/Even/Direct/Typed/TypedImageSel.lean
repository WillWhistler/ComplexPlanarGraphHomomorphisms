module

public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Evaluation.Odd.Record.RowsExpr

/-!
# The output selected words of the typed images

Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 13.25). The typed
image of an untwisted expression at a right lift reads every coupon as its typed coupon there (`typedImage`). When the
typed coupons output the typed selected words of the outputs at the lifts of the coupons (`couponOutL`), the typed
image outputs, on the typed selected word of a selected word at the lifts read from the left lift of its input word,
the typed selected word of the output at the lifts read from the left lift of its output word (`outSel_typedImage`):
a composite passes the typed output of its first arm to its second, and a tensor product reads its first arm at the
right lift after the second, its input moved by the label of the second (`take_selWord`, `drop_selWord`,
`selWord_moveSel`). Untyped, the output selected word of the typed image is the output at the lifts
(`untypeSel_selWord`, `untypeSel_outSel_typedImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-- The output selected word of an expression rewritten along equalities of its words is its output selected word. -/
theorem outSel_castExpr {L : ExactFieldPresentation} {R : RecordDatum L}
    (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) {u v u' v' : List (Fin R.letters)}
    (hu : u = u') (hv : v = v') (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.castExpr hu hv e)) (s : SelWord R) :
    outSel couponOut (Bend.castExpr hu hv e) ℓ s =
      outSel couponOut e (castExprLabels (G := R.Perms) R.readerCount hu hv e ℓ) s := by
  subst hu hv
  rfl

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- A prefix of a typed selected word is the typed selected word of the prefix. -/
theorem take_selWord : ∀ (tw : TSel readers) (l : H) (k : ℕ),
    (T.selWord readers hreaders tw l).take k = T.selWord readers hreaders (tw.take k) l
  | [], _, _ => by simp [selWord]
  | _ :: _, _, 0 => by simp [selWord]
  | ⟨a, i⟩ :: rest, l, k + 1 => by
      change ⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: (T.selWord readers hreaders rest (T.σ a * l)).take k =
        ⟨T.lo l a, finCongr (hreaders l a).symm i⟩ :: T.selWord readers hreaders (rest.take k) (T.σ a * l)
      rw [take_selWord rest (T.σ a * l) k]

/-- A suffix of a typed selected word is the typed selected word of the suffix, read at the lift after the prefix. -/
theorem drop_selWord : ∀ (tw : TSel readers) (l : H) (k : ℕ),
    (T.selWord readers hreaders tw l).drop k =
      T.selWord readers hreaders (tw.drop k) (wordPerm T.σ (TSel.letters (tw.take k)) * l)
  | [], _, _ => by simp [selWord]
  | _ :: _, _, 0 => by simp
  | ⟨a, i⟩ :: rest, l, k + 1 => by
      change (T.selWord readers hreaders rest (T.σ a * l)).drop k =
        T.selWord readers hreaders (rest.drop k) (wordPerm T.σ (a :: TSel.letters (rest.take k)) * l)
      rw [drop_selWord rest (T.σ a * l) k, wordPerm_cons, mul_assoc]

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (couponOutL : H → Fin S.coupons → R.Perms → TSel readers → TSel readers)

/-- **The output selected word of the typed image** (Lemmas 13.25 and 14.34): when every typed coupon outputs,
on the typed selected word of a selected word at the lifts read from the left lift of its input word, the typed
selected
word of its output at the lifts read from the left lift of its output word, so does the typed image of every untwisted
expression at its typed labels. -/
theorem outSel_typedImage
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (S.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      TSel.letters (couponOutL ρ k g tu) = S.output k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e)
      (tu : TSel readers), TSel.letters tu = u →
      outSel couponOut (typedImage I ρ e h) (typedLabel I readers hreaders ρ e h ℓ)
          (T.selWord readers hreaders tu (leftLift T.σ u ρ)) =
        T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ e ℓ tu) (leftLift T.σ v ρ)
  | ρ, _, _, .coupon k, _, ℓ, tu, htu => by
      show outSel couponOut (Bend.castExpr (I.input ρ k) (I.output ρ k) (.coupon (I.coupon ρ k)))
          ((castExprLabels (G := R.Perms) R.readerCount (I.input ρ k) (I.output ρ k)
            (.coupon (I.coupon ρ k))).symm ℓ) _ = _
      rw [outSel_castExpr, Equiv.apply_symm_apply]
      exact hco ρ k ℓ tu htu
  | _, _, _, .id _, _, _, _, _ => rfl
  | _, _, _, .read _, _, _, _, _ => rfl
  | ρ, _, _, .comp f g, h, ℓ, tu, htu => by
      change outSel couponOut (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2)
          (outSel couponOut (typedImage I ρ f h.1) (typedLabel I readers hreaders ρ f h.1 ℓ.2.1)
            (T.selWord readers hreaders tu (leftLift T.σ _ ρ))) = _
      rw [outSel_typedImage hco couponLettersL ρ f h.1 ℓ.2.1 tu htu,
        outSel_typedImage hco couponLettersL ρ g h.2 ℓ.2.2 _
          (T.letters_outSelL couponLettersL ρ f ℓ.2.1 tu htu)]
      rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ, tu, htu => by
      show outSel couponOut (Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
          (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1) (typedImage I ρ g h.2)))
          ((castExprLabels (G := R.Perms) R.readerCount (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
            (T.word_tensor_out v v' ρ) (.tensor (typedImage I (leftLift T.σ v' ρ) f h.1)
              (typedImage I ρ g h.2))).symm
            (ℓ.1, typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1,
              typedLabel I readers hreaders ρ g h.2 ℓ.2.2)) _ = _
      rw [outSel_castExpr, Equiv.apply_symm_apply]
      have htu' : tu.map Sigma.fst = u ++ u' := htu
      have hlu : TSel.letters (tu.take u.length) = u := by
        show (tu.take u.length).map Sigma.fst = u
        rw [List.map_take, htu', List.take_left' rfl]
      have hlu' : TSel.letters (tu.drop u.length) = u' := by
        show (tu.drop u.length).map Sigma.fst = u'
        rw [List.map_drop, htu', List.drop_left' rfl]
      have hL : leftLift T.σ (u ++ u') ρ = leftLift T.σ u (leftLift T.σ v' ρ) := by
        rw [leftLift_append]
        unfold leftLift
        rw [wordPerm_eq_of_untwisted g h.2]
      have hD : wordPerm T.σ (TSel.letters (tu.take u.length)) * leftLift T.σ (u ++ u') ρ = leftLift T.σ u' ρ := by
        rw [hlu, wordPerm_mul_leftLift_append]
      have hlen : (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))).length = u.length := T.length_word u _
      have hA := T.letters_outSelL (hreaders := hreaders) couponLettersL (leftLift T.σ v' ρ) f ℓ.2.1
        (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ)) (tu.take u.length))
        ((T.letters_moveSel readers hreaders _ _ _).trans hlu)
      have hR : T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ (.tensor f g) ℓ tu)
            (leftLift T.σ (v ++ v') ρ) =
          T.selWord readers hreaders (T.outSelL readers hreaders couponOutL (leftLift T.σ v' ρ) f ℓ.2.1
              (T.moveSel readers hreaders (Expr.top g ℓ.2.2) (leftLift T.σ u (leftLift T.σ v' ρ))
                (tu.take u.length))) (leftLift T.σ v (leftLift T.σ v' ρ)) ++
            T.selWord readers hreaders (T.outSelL readers hreaders couponOutL ρ g ℓ.2.2 (tu.drop u.length))
              (leftLift T.σ v' ρ) := by
        rw [← leftLift_append (σ := T.σ) v v' ρ]
        exact T.selWord_append readers hreaders _ _ (leftLift T.σ (v ++ v') ρ) (leftLift T.σ v' ρ)
          (by rw [hA, wordPerm_mul_leftLift_append])
      rw [hR]
      change outSel couponOut (typedImage I (leftLift T.σ v' ρ) f h.1)
          (typedLabel I readers hreaders (leftLift T.σ v' ρ) f h.1 ℓ.2.1)
          (SelWord.move (R.topLabel (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2))
            ((T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ)).take
              (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))).length)) ++
          outSel couponOut (typedImage I ρ g h.2) (typedLabel I readers hreaders ρ g h.2 ℓ.2.2)
            ((T.selWord readers hreaders tu (leftLift T.σ (u ++ u') ρ)).drop
              (T.word u (leftLift T.σ u (leftLift T.σ v' ρ))).length) = _
      rw [hlen, take_selWord, drop_selWord, hD, R.topLabel_eq_top, top_typedImage, hL,
        ← T.selWord_moveSel readers hreaders,
        outSel_typedImage hco couponLettersL (leftLift T.σ v' ρ) f h.1 ℓ.2.1 _
          ((T.letters_moveSel readers hreaders _ _ _).trans hlu),
        outSel_typedImage hco couponLettersL ρ g h.2 ℓ.2.2 _ hlu']

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))

/-- **Untyped, a typed selected word is the selected word it types.** -/
theorem untypeSel_selWord (hunlo : ∀ l a, un (T.lo l a) = a) : ∀ (tw : TSel readers) (l : H),
    untypeSel readers un hun (T.selWord readers hreaders tw l) = tw
  | [], _ => rfl
  | ⟨a, i⟩ :: rest, l => by
      change ⟨un (T.lo l a), finCongr (hun (T.lo l a)) (finCongr (hreaders l a).symm i)⟩ ::
          untypeSel readers un hun (T.selWord readers hreaders rest (T.σ a * l)) = ⟨a, i⟩ :: rest
      rw [untypeSel_selWord hunlo rest (T.σ a * l)]
      congr 1
      exact Sigma.ext (hunlo l a) ((Fin.heq_ext_iff (congrArg readers (hunlo l a))).mpr rfl)

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin S.coupons → RT.Perms → TSel readers → TSel readers)

/-- **Untyped, the output selected word of the typed image is the output at the lifts** (Lemma 13.25). -/
theorem untypeSel_outSel_typedImage (hunlo : ∀ l a, un (T.lo l a) = a)
    (hco : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)) =
        T.selWord readers hreaders (couponOutL ρ k g tu) (leftLift T.σ (S.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel readers), TSel.letters tu = S.input k →
      TSel.letters (couponOutL ρ k g tu) = S.output k)
    (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e) (ℓ : Expr.Labels RT.Perms readers e)
    (tu : TSel readers) (htu : TSel.letters tu = u) :
    untypeSel readers un hun (outSel couponOut (LiftedLetters.typedImage I ρ e h)
        (LiftedLetters.typedLabel I readers hreaders ρ e h ℓ) (T.selWord readers hreaders tu (leftLift T.σ u ρ))) =
      T.outSelL readers hreaders couponOutL ρ e ℓ tu := by
  rw [T.outSel_typedImage readers hreaders I couponOut couponOutL hco couponLettersL ρ e h ℓ tu htu]
  exact untypeSel_selWord T readers hreaders un hun hunlo _ _

/-- **The coupon outputs at the lifts of the coupon outputs of the typed datum**: at a right lift, the untyped output of
the typed coupon on the typed selected word read from the left lift of the input word. -/
def couponOutLOf (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT) :
    H → Fin S.coupons → RT.Perms → TSel readers → TSel readers :=
  fun ρ k g tu => untypeSel readers un hun
    (couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)))

/-- **A typed selected word of the typed word of its untyped letters is the typed selected word of its untyping.** -/
theorem selWord_untypeSel (hunlo : ∀ l a, un (T.lo l a) = a) :
    ∀ (s : SelWord RT) (w : List (Fin n)) (l : H), s.letters = T.word w l →
      T.selWord readers hreaders (untypeSel readers un hun s) l = s
  | [], _, _, _ => rfl
  | _ :: _, [], _, hs => by simp [SelWord.letters, LiftedLetters.word] at hs
  | ⟨x, i⟩ :: s, a :: w, l, hs => by
      simp only [SelWord.letters, List.map_cons, LiftedLetters.word, List.cons.injEq] at hs
      obtain ⟨hx, hs'⟩ := hs
      subst hx
      change ⟨T.lo l (un (T.lo l a)), finCongr (hreaders l (un (T.lo l a))).symm (finCongr (hun (T.lo l a)) i)⟩ ::
          T.selWord readers hreaders (untypeSel readers un hun s) (T.σ (un (T.lo l a)) * l) = ⟨T.lo l a, i⟩ :: s
      have hhead : (⟨T.lo l (un (T.lo l a)), finCongr (hreaders l (un (T.lo l a))).symm (finCongr (hun (T.lo l a)) i)⟩ :
          Σ b : Fin RT.letters, Fin (RT.readerCount b)) = ⟨T.lo l a, i⟩ :=
        Sigma.ext (congrArg (T.lo l) (hunlo l a))
          ((Fin.heq_ext_iff (congrArg RT.readerCount (congrArg (T.lo l) (hunlo l a)))).mpr rfl)
      have htail : T.selWord readers hreaders (untypeSel readers un hun s) (T.σ (un (T.lo l a)) * l) = s := by
        rw [hunlo l a]
        exact selWord_untypeSel hunlo s w (T.σ a * l) hs'
      exact congrArg₂ List.cons hhead htail

/-- **The coupon outputs at the lifts fit the coupon outputs of the typed datum**: on the typed selected word of an
input, the typed coupon outputs the typed selected word of its output at the lifts, when the typed coupons output their
output letters. -/
theorem couponOutLOf_spec (hunlo : ∀ l a, un (T.lo l a) = a)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (ρ : H) (k : Fin S.coupons) (g : RT.Perms) (tu : TSel readers) (htu : TSel.letters tu = S.input k) :
    couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)) =
      T.selWord readers hreaders (couponOutLOf T readers hreaders un hun I couponOut ρ k g tu)
        (leftLift T.σ (S.output k) ρ) :=
  (selWord_untypeSel T readers hreaders un hun hunlo _ (S.output k) _ ((couponLetters _ g _
    ((T.letters_selWord readers hreaders tu _ htu).trans (I.input ρ k).symm)).trans (I.output ρ k))).symm

/-- The coupon outputs at the lifts output the output letters of the coupons. -/
theorem letters_couponOutLOf (hunlo : ∀ l a, un (T.lo l a) = a)
    (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
      (couponOut k g su).letters = RT.signature.output k)
    (ρ : H) (k : Fin S.coupons) (g : RT.Perms) (tu : TSel readers) (htu : TSel.letters tu = S.input k) :
    TSel.letters (couponOutLOf T readers hreaders un hun I couponOut ρ k g tu) = S.output k := by
  show TSel.letters (untypeSel readers un hun
    (couponOut (I.coupon ρ k) g (T.selWord readers hreaders tu (leftLift T.σ (S.input k) ρ)))) = _
  rw [letters_untypeSel, couponLetters _ g _ ((T.letters_selWord readers hreaders tu _ htu).trans
    (I.input ρ k).symm), I.output ρ k]
  exact map_un_word T un hunlo _ _

end SymPlGH.Record.Direct
