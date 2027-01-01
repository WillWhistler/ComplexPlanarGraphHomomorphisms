module

public import SymPlGH.Even.Direct.Route.RouteTypedSide
public import SymPlGH.Even.Direct.RouteCore.RouteCoreTyped
public import SymPlGH.Even.Direct.CupDiagUnit

/-!
# The links of the typed entries of the island cores

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand), Lemma 14.37; Lemma 14.24 (the typed images at a right lift).

At every right lift the typed entries of the strips and of the leaves of the island cores have the links of their
entries over the typed datum, with the output selected words and the carrying coupons of the typed datum
(`typedCouponOut`, `typedCarries`).

The typed image of an expression retyped along its words is the typed image retyped (`typedImage_castSource`,
`typedImage_castTarget`, `typedImage_castCoupon`), the typed image of the readers of a word is the readers of the
typed word (`typedImage_readsOn`), and a typed image has the reader slots of its expression
(`length_readSlots_typedImage`). So the facts of the pieces of a leaf and of a read gate hold at their typed images:
the typed read cup of a coupon that does not carry positions reads one slot at its legs where its cup does
(`readCupFacts_typedReadCup`), a typed passage passes its letter where its typed coupon does
(`passLaw_typedCastCoupon`), a typed read cap reads its input on its diagonal (`readCapFacts_typedReadCap`), and the
typed read gate of a word on gates forced at every lift has the links of a read gate (`entryLinks_typedReadFold`).

* The typed strips of the island cores have the links `slOrig`, `slSteps` of their read gates (`entryLinks_typedSl`).
* In the typed leaf the rail passing a letter changes its typed letter. The typed read cup of a letter that is not a
  rail letter is an occurrence (`typedCarries_routeCupAt`) reading one slot at its two legs (`readCup_diag`,
  `readCupFacts_typedCupLR`), the typed rail coupon keeps the position of the letter it passes
  (`typedCouponOut_railPass`, `passLaw_typedRotC`), and the typed read cap reads its input on its diagonal
  (`readCapFacts_typedCapLR`). So every typed passage carries the strand of its letter (`passFacts_typedLeftPass`,
  through `passFacts_shape`), and passage by passage the typed leaf (`leafFacts_typedLeaf`, through `leafFacts_step`)
  has the origins `dlOrig` and the links `dlSteps` (`entryLinks_typedDl`). The letters of a leaf are old letters, and
  an old letter is not a rail letter (`canonLetter_not_rail_of_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Retyped expressions and reader layers -/

section Casts

variable {n : ℕ} {S : CouponSignature n}

/-- An expression retyped along equalities of its words is the expression retyped at its source, then at its target. -/
theorem castExpr_eq_cast {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : OExpr S u v) :
    Bend.castExpr hu hv e = castTarget hv (castSource hu e) := by
  subst hu hv
  rfl

/-- The reader of a letter beside the readers of a word, retyped along an equality of the words, is the readers of the
retyped word. -/
theorem castExpr_tensor_readsOn {x : Fin n} {w U : List (Fin n)} (hu : [x] ++ w = U) (hv : [x] ++ w = U) :
    Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.read (S := S) x) (readsOn w)) = readsOn U := by
  subst hu
  rfl

end Casts

/-- A word between two letters has two letters more. -/
theorem length_singleton_append_singleton {α : Type} (a : α) (w : List α) (b : α) :
    ([a] ++ (w ++ [b])).length = w.length + 2 := by
  simp only [List.length_append, List.length_singleton]
  omega

section ReaderSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The letter cup has no read slots. -/
theorem readSlots_letterCupOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) : readSlots (letterCupOf lo hdual a) = [] := by
  rw [letterCupOf, readSlots_castTarget, readSlots_castSource]
  rfl

/-- The letter cap has no read slots. -/
theorem readSlots_letterCapOf (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a))
    (a : Letter) : readSlots (letterCapOf lo hdual a) = [] := by
  rw [letterCapOf, readSlots_castTarget, readSlots_castSource]
  rfl

/-- **A coupon retyped along its words passes the letter it passes.** -/
theorem passLaw_castCoupon {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
    (k : Fin R.signature.coupons) {u v : List (Fin R.letters)} (hin : R.signature.input k = u)
    (hout : R.signature.output k = v)
    (hk : ∀ g (su : SelWord R), su.letters = R.signature.input k →
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k) g →
      R.posOf (couponOut k g su) 1 = R.posOf su 0) :
    PassLaw laws couponOut
      (Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) k)) := by
  subst hin hout
  exact fun g su hsu hc => hk g su hsu hc

end ReaderSlots

/-! ## Typed images of retyped expressions and of reader layers -/

section TypedImages

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]

variable {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)

/-- The typed image of an expression retyped at its source is its typed image retyped at its source. -/
theorem typedImage_castSource (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) :
    LiftedLetters.typedImage I ρ (castSource hu e) h =
      castSource (congrArg (fun w => T.word w (leftLift T.σ w ρ)) hu)
        (LiftedLetters.typedImage I ρ e ((untwisted_castSource hu e).mp h)) := by
  subst hu
  rfl

/-- The typed image of an expression retyped at its target is its typed image retyped at its target. -/
theorem typedImage_castTarget (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e)) :
    LiftedLetters.typedImage I ρ (castTarget hv e) h =
      castTarget (congrArg (fun w => T.word w (leftLift T.σ w ρ)) hv)
        (LiftedLetters.typedImage I ρ e ((untwisted_castTarget hv e).mp h)) := by
  subst hv
  rfl

/-- **The typed image of a coupon retyped along its words** is its typed coupon retyped along the typed words. -/
theorem typedImage_castCoupon (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (h₂ : S.input k = u)
    (h₁ : S.output k = v) {e : OExpr S u v}
    (he : e = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    (h : Expr.Untwisted T.σ e) (c : Fin R.signature.coupons) (hc : I.coupon ρ k = c) :
    ∃ (hin : R.signature.input c = T.word u (leftLift T.σ u ρ))
      (hout : R.signature.output c = T.word v (leftLift T.σ v ρ)),
      LiftedLetters.typedImage I ρ e h = Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon c) := by
  subst he
  subst h₁ h₂ hc
  exact ⟨I.input ρ k, I.output ρ k, rfl⟩

/-- **The typed image of the readers of a word is the readers of the typed word.** -/
theorem typedImage_readsOn (ρ : H) : ∀ (w : List (Fin n)) (h : Expr.Untwisted T.σ (readsOn (S := S) w)),
    LiftedLetters.typedImage I ρ (readsOn w) h = readsOn (T.word w (leftLift T.σ w ρ))
  | [], _ => rfl
  | a :: w, h => by
      have h' : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.read (S := S) a) (readsOn w)) := h
      change Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.read _)
        (LiftedLetters.typedImage I ρ (readsOn w) h'.2)) = _
      rw [typedImage_readsOn ρ w h'.2]
      exact castExpr_tensor_readsOn _ _

/-- **A typed image has the reader slots of its expression.** -/
theorem length_readSlots_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    (readSlots (LiftedLetters.typedImage I ρ e h)).length = (readSlots e).length
  | ρ, _, _, .coupon k, _ => by
      show (readSlots (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)))).length = 0
      rw [readSlots_castExpr]
      rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | ρ, _, _, .comp f g, h => by
      show (readSlots (SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ f h.1)
        (LiftedLetters.typedImage I ρ g h.2))).length = _
      simp only [readSlots, List.length_append, List.length_map, length_readSlots_typedImage ρ f h.1,
        length_readSlots_typedImage ρ g h.2]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h => by
      show (readSlots (Bend.castExpr (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ)
        (T.word_tensor_out v v' ρ) (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2)))).length = _
      rw [readSlots_castExpr]
      simp only [readSlots, List.length_append, List.length_map, length_readSlots_typedImage _ f h.1,
        length_readSlots_typedImage ρ g h.2]

variable {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

/-- The links of the typed image of an expression retyped at its source are those of the typed image. -/
theorem entryLinks_typedCastSource (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) {orig : List PosSrc} {steps : List (PosSrc × PosSrc)}
    (hE : EntryLinks laws couponOut carries
      (LiftedLetters.typedImage I ρ e ((untwisted_castSource hu e).mp h)) orig steps) :
    EntryLinks laws couponOut carries (LiftedLetters.typedImage I ρ (castSource hu e) h) orig steps := by
  rw [typedImage_castSource, entryLinks_castSource]
  exact hE

/-- The links of the typed image of an expression retyped at its target are those of the typed image. -/
theorem entryLinks_typedCastTarget (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e)) {orig : List PosSrc} {steps : List (PosSrc × PosSrc)}
    (hE : EntryLinks laws couponOut carries
      (LiftedLetters.typedImage I ρ e ((untwisted_castTarget hv e).mp h)) orig steps) :
    EntryLinks laws couponOut carries (LiftedLetters.typedImage I ρ (castTarget hv e) h) orig steps := by
  rw [typedImage_castTarget, entryLinks_castTarget]
  exact hE

/-- **A typed passage passes its letter** where its typed coupon does (Lemma 14.34). -/
theorem passLaw_typedCastCoupon (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (h₂ : S.input k = u)
    (h₁ : S.output k = v) {e : OExpr S u v}
    (he : e = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    (h : Expr.Untwisted T.σ e) (c : Fin R.signature.coupons) (hc : I.coupon ρ k = c)
    (hk : ∀ g (su : SelWord R), su.letters = R.signature.input c →
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) c) g →
      R.posOf (couponOut c g su) 1 = R.posOf su 0) :
    PassLaw laws couponOut (LiftedLetters.typedImage I ρ e h) := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ he h c hc
  rw [hE]
  exact passLaw_castCoupon c hin hout hk

/-- **A typed read cap reads its input on its diagonal** (Section 14): the readers of a typed word of two letters, then
a typed cap coupon. -/
theorem readCapFacts_typedReadCap (ρ : H) {u : List (Fin n)} (capC : OExpr S u []) (k : Fin S.coupons)
    (h₂ : S.input k = u) (h₁ : S.output k = [])
    (hcap : capC = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) (hu : u.length = 2)
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn u) capC)) :
    ReadCapFacts laws couponOut carries
      (LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn u) capC) h) := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ hcap h.2 _ rfl
  change ReadCapFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
    (LiftedLetters.typedImage I ρ (readsOn u) h.1) (LiftedLetters.typedImage I ρ capC h.2))
  rw [hE, typedImage_readsOn]
  exact readCapFacts_of_cap (occHead_readsOn _ _) (isReads_readsOn _) ((isCoupon_castExpr _ _ _).mpr trivial)
    ((readSlots_castExpr _ _ _).trans rfl) ((T.length_word u _).trans hu)

/-- **A typed read cup of a coupon that carries no position** (Section 14): its typed cup is an occurrence, its readers
output their slots, and it reads one slot at its two legs where the read cup of its typed coupon does. -/
theorem readCupFacts_typedReadCup
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    (ρ : H) {v : List (Fin n)} (cupC : OExpr S [] v) (k : Fin S.coupons) (h₂ : S.input k = [])
    (h₁ : S.output k = v) (hcup : cupC = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.comp cupC (readsOn v)))
    (c : Fin R.signature.coupons) (hc : I.coupon ρ k = c) (hk : carries c = false)
    (hD : ∀ (hin : R.signature.input c = []) (hout : R.signature.output c = T.word v (leftLift T.σ v ρ))
      (ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))))),
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ)))) ℓ →
      R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ)))) ℓ * R.selAt laws [] (R.posOf []) ≠ 0 →
      (readVals (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))) ℓ.2.2).getD 0 0 =
        (readVals (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))) ℓ.2.2).getD 1 0) :
    ReadCupFacts laws couponOut carries
      (LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.comp cupC (readsOn v)) h) := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ hcup h.1 c hc
  change ReadCupFacts laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
    (LiftedLetters.typedImage I ρ cupC h.1) (LiftedLetters.typedImage I ρ (readsOn v) h.2))
  rw [hE, typedImage_readsOn, castExpr_eq_cast]
  have hO : Expr.occHead carries (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) c) = true := by
    show (!carries c) = true
    rw [hk]
    rfl
  exact readCupFacts_of_occ couponLetters
    ((occHead_castTarget' _ _ _).trans ((occHead_castSource' _ _ _).trans hO))
    ((readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)) (readLayerFacts_readsOn _ _) (hD hin hout)

/-- **The links of a typed leaf**: a typed image with the strands of a leaf and four reader slots for every letter of
its output has the origins `dlOrig` and the links `dlSteps` of its output word. -/
theorem entryLinks_typedOfLeafFacts (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e)
    (hL : LeafFacts laws couponOut carries (LiftedLetters.typedImage I ρ e h))
    (hR : (readSlots e).length = 4 * v.length) (hu : u.length = v.length + 2) (m : ℕ) (hm : v.length = m) :
    EntryLinks laws couponOut carries (LiftedLetters.typedImage I ρ e h) (dlOrig m) (dlSteps m) := by
  have hE := entryLinks_leaf hL (by rw [length_readSlots_typedImage, hR, LiftedLetters.length_word])
    (by rw [LiftedLetters.length_word, LiftedLetters.length_word, hu])
  rwa [LiftedLetters.length_word, hm] at hE

end TypedImages

/-! ## Typed read gates -/

section TypedReadGate

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R'.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R'.signature.output k)) (WordIdx T.dim (R'.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws)

/-- **The typed read gate of a word on gates forced at every lift has the links of a read gate**
(Lemmas 14.34 and 14.37):
its far letters at their own turn slots, its inner port at outputs of occurrences, its dual letters at the turn slots
after the far ones, and the bend of every far letter to its dual letter. -/
theorem entryLinks_typedReadFold
    {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {carries : Fin R.signature.coupons → Bool}
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {B : H → Matrix R.Reg R.Reg L.K} (hB1 : B 1 = 1) {far dualL : Fin R'.letters → Fin R'.letters}
    {nextPort : Fin R'.letters → List (Fin R'.letters) → List (Fin R'.letters)}
    {gate : ∀ (a : Fin R'.letters) (Q : List (Fin R'.letters)),
      OExpr R'.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (hgate : ∀ a Q, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (gate a Q))
    (W Q : List (Fin R'.letters)) (ρ : H) (h : Expr.Untwisted T.σ (readFold far dualL nextPort gate W Q)) (m k : ℕ)
    (hm : W.length = m) (hk : (innerPort nextPort W Q).length = k) :
    EntryLinks laws couponOut carries (LiftedLetters.typedImage I ρ (readFold far dualL nextPort gate W Q) h)
      (readFoldOrig m k) (readFoldSteps m) := by
  have hE : EntryLinks laws couponOut carries (LiftedLetters.typedImage I ρ (readFold far dualL nextPort gate W Q) h)
      _ _ := entryLinks_readGate couponLetters _ _ _ _ ?hFR ?hFocc ?hRf ?hRd ?hm
  · rwa [LiftedLetters.length_word, LiftedLetters.length_word, List.length_map, hm, hk] at hE
  case hFR =>
    exact readSlots_forced _ (LiftedLetters.forced_typedImage I laws B hB1 ρ _ _
      ((forcedBy_castTarget _ _).mpr (forcedBy_gateFold far dualL nextPort gate hgate W Q)))
  case hFocc =>
    rw [typedImage_castTarget, occHead_castTarget']
    cases W <;> rfl
  case hRf =>
    rw [typedImage_readsOn]
    exact readLayerFacts_readsOn _ _
  case hRd =>
    rw [typedImage_readsOn]
    exact readLayerFacts_readsOn _ _
  case hm =>
    rw [LiftedLetters.length_word, LiftedLetters.length_word, List.length_map, List.length_reverse, List.length_map]

end TypedReadGate

/-! ## The typed strips and leaves of the island cores -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hsA : ∀ sh, s (T.L.strand sh, true) = 1)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))

/-- The rotation coupon has no read slots. -/
theorem readSlots_rotC {sh : Bool} {rotIdx : Letter → Fin C.coupons}
    {rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
    {rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]} (z : Letter) :
    readSlots (rotC C f conj T sh rotIdx rotIn rotOut z) = [] := by
  rw [rotC, readSlots_castTarget, readSlots_castSource]
  rfl

/-- **A typed read cap reads its input on its diagonal** (Section 14): the readers of its two typed letters, then a
typed cap coupon. -/
theorem readCapFacts_typedCapLR (b : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (capLR C f conj b)) :
    ReadCapFacts laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
      (LiftedLetters.typedImage I ρ (capLR C f conj b) h) :=
  readCapFacts_typedReadCap I ρ (capL C f conj b) (datumCap (C.datum f conj) (loD C f conj b)) _ _ rfl rfl h

include hI hfT hc in
/-- **A typed read cup of a letter that is not a rail letter** (Lemmas 14.23 and 14.37): its typed cup is an occurrence,
its readers output their slots, and it reads one slot at its two legs where it does not vanish. -/
theorem readCupFacts_typedCupLR (b : Letter) (hb : canonLetter κ.names b ∉ κ.railLetters) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (cupLR C f conj b)) :
    ReadCupFacts laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
      (LiftedLetters.typedImage I ρ (cupLR C f conj b) h) := by
  have hZ : ∀ y ∈ [b], canonLetter κ.names y ∉ κ.railLetters := fun y hy => by
    rw [List.mem_singleton.mp hy]
    exact hb
  exact readCupFacts_typedReadCup I (typedCouponOut_letters TD f conj hpos) ρ
    (letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
    (datumCup (C.datum f conj) (loD C f conj b)) _ _ rfl h (routeCupAt TD f conj s ρ (C.lo b))
    (by rw [hI]; exact routeTypedCoupon_cup hTC ρ (C.lo b))
    (typedCarries_routeCupAt TD f conj H hTC hZ b (List.mem_singleton_self b) ρ)
    (fun hin hout ℓ hcn hne => TD.readCup_diag hfT hc laws _ _ _ hin hout ℓ hcn hne)

include hI hreaders hA hsA in
/-- **A typed rail coupon passes the position of the letter it passes** (Lemmas 14.34 and 14.37): it outputs `swapSel`
of the typed output rail. -/
theorem passLaw_typedRotC (sh : Bool) (z : Letter) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z)) :
    PassLaw laws (typedCouponOut TD f conj hpos)
      (LiftedLetters.typedImage I ρ (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh) z) h) :=
  passLaw_typedCastCoupon I ρ (C.tableCoupon f conj (rotIdx sh z)) _ _ rfl h
    (TD.tableCoupon f conj (hTC.num (.inl (rotIdx sh z, ρ))))
    (by rw [hI]; exact routeTypedCoupon_table hTC ρ (rotIdx sh z))
    (typedCouponOut_railPass TD f conj hpos hTC rotIn rotOut hA hsA readers hreaders sh z ρ)

include hI hfT hc hreaders hA hsA hB1 hcapN natural in
/-- **The strand of a letter through a typed passage of the left rail** (Lemmas 14.34 and 14.37): at every right lift
the four slots of the passage and the position of the letter at its output are the position of the letter at its
input, when the letter is not a rail letter. -/
theorem passFacts_typedLeftPass (sh : Bool) (y : Letter) (hy : canonLetter κ.names y ∉ κ.railLetters)
    (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    PassFacts laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
      (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) := by
  refine passFacts_shape (typedCouponOut_letters TD f conj hpos) _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact fun h => h) ?_ ?_ ?_
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_letterReadCup (lo := loD C f conj)
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) y)
  · exact forced_typedImage_of_liftForced I hB1 _ _ _ (liftForced_rotC (fun z => natural sh z) _)
  · exact forcedR_typedImage_of_liftForcedR I hB1 _ _ _ (forcedRBy_capLR hcapN y)
  · exact readCupFacts_typedCupLR H hI hpos hfT hc y hy _ _
  · exact passLaw_typedRotC hI hpos readers hreaders rotIn rotOut hA hsA sh _ _ _
  · exact readCapFacts_typedCapLR H hpos y _ _

include hI hfT hc hreaders hA hsA hB1 hcupN hcapN natural in
/-- **The strands of the letters through a typed leaf** (Lemmas 14.34 and 14.37): at every right
lift, the letters of the
leaf not rail letters, the four slots of the letter `j` and its position at the output are the position of the letter
`j + 1` of the input. -/
theorem leafFacts_typedLeaf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, canonLetter κ.names y ∉ κ.railLetters) →
      LeafFacts laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
        (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
          (capL C f conj (T.L.strand sh, false)) Z) h)
  | [], _, _, _ => leafFacts_nil laws _ _ _
  | y :: Z, ρ, h, hZ => by
      refine leafFacts_step (typedCouponOut_letters TD f conj hpos) _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rfl
      · rfl
      · rfl
      · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_leftPass (lo := loD C f conj)
          (A := T.L.strand sh) (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
          (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
          (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
          (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) y)
      · exact forcedR_typedImage_of_liftForcedR I hB1 _ _ _
          (forcedRBy_leafFold (forcedBy_rotC (fun z => natural sh z)) (forcedRBy_cupLR hcupN) (forcedRBy_capLR hcapN) _
            (forcedRBy_of_forcedBy _ (forcedBy_capL hcapN _)) Z)
      · exact passFacts_typedLeftPass H hI hpos hfT hc readers hreaders rotIn rotOut hA hsA hB1 hcapN natural sh y
          (hZ y List.mem_cons_self) _ _
      · exact leafFacts_typedLeaf sh Z ρ _ fun b hb => hZ b (List.mem_cons_of_mem y hb)

include hI hfT hc hreaders hA hB1 hcupN hcapN natural in
/-- **The typed leaves of the island cores have the links of the leaf** (Lemmas 14.34 and 14.37): at every right lift,
on a word of letters that are not rail letters, the typed entry of a leaf has every letter of its output at the slot
of its read cup as origin and the strand of every letter through its slots to its letter at the input as links. -/
theorem entryLinks_typedDl (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hrail : ∀ x ∈ κ.railLetters, s x = 1) (hAσ : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1)
    {lab : IslandShape → ℕ}
    {clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))}
    {ρ : Equiv.Perm V} {sh : Bool} {us vs : Word}
    {e' : OExpr (TD.datum f conj).signature
      ((routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
      ((routeLifted TD f conj s).word (vs.map C.lo) (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))}
    (he : routeCoreTyped H nodup rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hAσ clU ρ (.dl sh) us vs = some e')
    (hZ : ∀ y ∈ vs, canonLetter κ.names y ∉ κ.railLetters) :
    EntryLinks laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC) e' (dlOrig vs.length)
      (dlSteps vs.length) := by
  have hsA : ∀ sh, s (T.L.strand sh, true) = 1 := fun sh => (routeLifted_σ_lo (hA sh)).symm.trans (hAσ sh)
  obtain ⟨e, he₀, hu, rfl, rfl⟩ := routeCoreTyped_dl H nodup he
  have hU := (untwisted_castSource hu _).mp (coreAt_untwisted H nodup mate hrail hAσ clU (.dl sh) us vs _ he₀)
  refine entryLinks_typedCastSource I ρ hu _ _ ?_
  have hR : (readSlots (leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
      (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false)) vs)).length =
      4 * (vs.map (loD C f conj)).length := by
    rw [List.length_map]
    exact length_readSlots_leafFold (lo := loD C f conj) (A := T.L.strand sh)
      (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) _
      (readSlots_letterCapOf _ _ _) vs
  exact entryLinks_typedOfLeafFacts I ρ _ hU
    (leafFacts_typedLeaf H hI hpos hfT hc readers hreaders rotIn rotOut hA hsA hB1 hcupN hcapN natural sh vs ρ hU hZ)
    hR (length_singleton_append_singleton _ _ _) vs.length (List.length_map _)

/-- **A strip entry of the island cores is the read gate of its far word on the leg port of its
shore** (Lemma 14.37). -/
theorem coreAt_sl_readFold {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool}
    {ℓ₀ : Fin (C.datum f conj).letters}
    {dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
      (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo))}
    {clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
    {sh : Bool} {us vs : Word} {e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀) dlAt clAt (.sl sh) us vs =
      some e) :
    us = enlargedLegWord (T.L.strand sh) ∧
      ∃ hv : ((RouteCoupons.farWordOf vs).map (loD C f conj)).map (farOf line ℓ₀) ++
          (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
            ((RouteCoupons.farWordOf vs).map (loD C f conj)) (us.map (loD C f conj)) ++
          (((RouteCoupons.farWordOf vs).map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀)).reverse) =
          vs.map (loD C f conj),
        e = castTarget hv (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
          (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
          (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) ((RouteCoupons.farWordOf vs).map (loD C f conj))
          (us.map (loD C f conj))) := by
  simp only [RouteCoupons.coreAt] at he
  by_cases h : us = enlargedLegWord (T.L.strand sh) ∧ vs = RouteCoupons.farWordOf vs ++
      (enlargedLegWord (T.L.strand sh) ++ WordNode.dualWord (RouteCoupons.farWordOf vs))
  · rw [dite_eq_left h] at he
    obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨hv, rfl⟩ := slAtOf_readFold he'
    obtain ⟨hu, -⟩ := h
    subst hu
    exact ⟨rfl, _, castSource_castTarget_castTarget _ _ _ _⟩
  · rw [dite_eq_right h] at he
    cases he

/-- **The typed entry of a strip** (Lemma 14.37): at a strip of the island cores the typed entry is the typed image of
the read gate of its far word on the leg port of its shore, retyped along its output word. -/
theorem routeCoreTyped_sl {nodup : κ.names.Nodup} {line : Fin (C.datum f conj).letters → Bool}
    {ℓ₀ : Fin (C.datum f conj).letters} {mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹}
    {hrail : ∀ x ∈ κ.railLetters, s x = 1} {hAσ : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1}
    {lab : IslandShape → ℕ}
    {clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))}
    {ρ : Equiv.Perm V} {sh : Bool} {us vs : Word}
    {e' : OExpr (TD.datum f conj).signature
      ((routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
      ((routeLifted TD f conj s).word (vs.map C.lo) (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))}
    (h : routeCoreTyped H nodup rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hAσ clU ρ (.sl sh) us vs = some e') :
    ∃ (e : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
      (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
        (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) (.sl sh) us vs = some e),
      us = enlargedLegWord (T.L.strand sh) ∧
      ∃ hv : ((RouteCoupons.farWordOf vs).map (loD C f conj)).map (farOf line ℓ₀) ++
          (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
            ((RouteCoupons.farWordOf vs).map (loD C f conj)) (us.map (loD C f conj)) ++
          (((RouteCoupons.farWordOf vs).map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀)).reverse) =
          vs.map (loD C f conj),
        e = castTarget hv (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
          (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
          (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) ((RouteCoupons.farWordOf vs).map (loD C f conj))
          (us.map (loD C f conj))) ∧
        e' = LiftedLetters.typedImage I ρ e (coreAt_untwisted H nodup mate hrail hAσ clU (.sl sh) us vs e he) := by
  unfold routeCoreTyped at h
  split at h
  · cases h
  · rename_i e h₁
    cases h
    obtain ⟨hus, hv, he⟩ := coreAt_sl_readFold H rotIn rotOut h₁
    exact ⟨e, h₁, hus, hv, he, rfl⟩

include hB1 hcupN hcapN natural in
/-- **The typed strips of the island cores have the links of their read gates** (Lemmas 14.34 and 14.37): at
every right lift, with the origins `slOrig` of its ports and the bends `slSteps`. -/
theorem entryLinks_typedSl (nodup : κ.names.Nodup) (line : Fin (C.datum f conj).letters → Bool)
    (ℓ₀ : Fin (C.datum f conj).letters) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hrail : ∀ x ∈ κ.railLetters, s x = 1) (hAσ : ∀ sh, (routeLifted TD f conj s).σ (C.lo (T.L.strand sh, true)) = 1)
    {lab : IslandShape → ℕ}
    {clU : ∀ sh ch u v (h : CouponKey.occ (lab (.cl (T.L.strand sh) 0 ch)) u v ∈ κ.keys (T := T)),
      RouteUntwisted TD C f conj s (C.tableCoupon f conj (H.idx _ h))}
    {ρ : Equiv.Perm V} {sh : Bool} {us vs : Word}
    {e' : OExpr (TD.datum f conj).signature
      ((routeLifted TD f conj s).word (us.map C.lo) (leftLift (routeLifted TD f conj s).σ (us.map C.lo) ρ))
      ((routeLifted TD f conj s).word (vs.map C.lo) (leftLift (routeLifted TD f conj s).σ (vs.map C.lo) ρ))}
    (he : routeCoreTyped H nodup rotIdx rotIn rotOut line ℓ₀ lab I mate hrail hAσ clU ρ (.sl sh) us vs = some e') :
    EntryLinks laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC) e' (slOrig us vs) (slSteps vs) := by
  obtain ⟨e, he₀, hus, hv, rfl, rfl⟩ := routeCoreTyped_sl H rotIn rotOut he
  have hmem : us.map (loD C f conj) ∈ legPorts C f conj T := by
    rw [hus]
    exact legW_mem_legPorts C f conj T sh
  have hk : (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
      ((RouteCoupons.farWordOf vs).map (loD C f conj)) (us.map (loD C f conj))).length = us.length := by
    rw [innerPort_fixed _ (portNext_leg (C.datum f conj) line ℓ₀ _ hmem), List.length_map]
  refine entryLinks_typedCastTarget I ρ hv _ _ ?_
  exact entryLinks_typedReadFold (R' := C.datum f conj) I laws (typedCouponOut_letters TD f conj hpos) hB1
    (fun a Q => liftForced_stripGate hcupN hcapN natural a Q) _ _ ρ _ _ _ (List.length_map _) hk

end Typed

end SymPlGH.Record.Direct
