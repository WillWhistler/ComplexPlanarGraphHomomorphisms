module

public import SymPlGH.Even.Direct.Typed.TypedSelections
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadTurnDiag
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafShapes
public import SymPlGH.Even.Direct.StateTransportTyped
public import SymPlGH.Evaluation.Odd.Record.RowsSummed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Evaluation.Odd.Record.StateTransportFold
public import SymPlGH.Even.Direct.ExprSigmaFacts

/-!
# The word nodes of the typed datum keep the selected parts off the summed letters

Lemma 14.34 (the tables of list `1`, the strands carried along the
pieces), Lemma 14.37 (the read gates), Lemma 14.37 (the island cores;
the physical rails are summed, never selected), Lemma 14.24 (the reader squares; the bounded
ends of a transport); Lemmas 13.25, 14.24 and 14.37 (the typed images of the entries at their right lifts, the
typed transport reads).

Every word node of an expansion whose cups are read cups and whose caps are read or rail caps keeps the selected parts
off the summed letters when its table entries do (`keepsSelS_wordNodes`): an identity keeps every selection, a read
cup ends with readers, and a cap has no output letter. At the typed datum the table is that of the typed images of the
kept entries (`typedWordNodes_keepsSelS`), and a typed image keeps the selected parts off the summed letters

* when the output letters of its entry are rail letters (`keepsSelS_typedImage_summed`): the COPY entries, the unit and
  the split of the enlarged COPY and the closures;
* when its entry is a read gate on a port of rail letters (`keepsSelS_typedImage_readFold`): its readers absorb the
  selections of their outputs and the inner port is summed; these are the strips;
* when its entry is a leaf (`keepsSelS_typedImage_leafFold`): every node of the typed leaf carries positions or reads
  them, so the selections are kept at every node (`selNodes_typedImage`, `selNodes_leafFold`);
* when its entry is a transport read at a current of the class (`keepsSelS_typedImage_trRead`): every typed letter
  transport keeps the slot of its travelling letter and keeps the selected parts away from its new current, its
  bounded port, and the bounded read at the new current reads its position afresh.

So every typed entry of the table of the route with the island cores keeps them
(`keepsSelS_typedImage_routeCoreTable`). The clause of the selection law at the typed passages of the dual rails
(`typedSelRot`) is the reader square of the letter from its code form, the swap passing the reference.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The word nodes of an expansion -/

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {sm : Fin R.letters → Bool}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Keeping the selected parts off the summed letters passes along a heterogeneous equality across equal words. -/
theorem keepsSelS_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (h : HEq e e') (hk : KeepsSelS laws sm couponOut e') :
    KeepsSelS laws sm couponOut e := by
  subst hu hv
  cases h
  exact hk

variable (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
  (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **A read gate with its casts keeps the selected parts off the summed letters, whatever its gates** (Lemma 14.37):
the readers of the far word and of the dual word absorb the selections of their outputs, and the inner
port is summed. -/
theorem keepsSelS_comp_castGateReads {Q uf ud I U₂ U₂' G₁ G₂ : List (Fin R.letters)} (F : OExpr R.signature Q G₁)
    {Rf : OExpr R.signature uf uf} {Rd : OExpr R.signature ud ud} (c : I ++ ud = U₂) (d : I ++ ud = U₂')
    (a : uf ++ U₂ = G₁) (b : uf ++ U₂' = G₂) (hRf : Expr.IsReads Rf) (hRd : Expr.IsReads Rd)
    (hI : ∀ x ∈ I, sm x = true) :
    KeepsSelS laws sm couponOut (SymPlGH.Evaluation.Odd.Record.Expr.comp F (Bend.castExpr a b
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rf (Bend.castExpr c d
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id I) Rd))))) := by
  subst c d a b
  exact keepsSelS_comp_gateReads couponLetters F hRf hRd hI

end Generic

/-! ## The lifted words -/

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- A letter of a lifted word is a lifted letter of a letter of the word. -/
theorem mem_liftedWord : ∀ {w : List (Fin n)} {l : H} {b : Fin R.letters}, b ∈ T.word w l →
    ∃ a ∈ w, ∃ l' : H, b = T.lo l' a
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: w, l, b, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self, l, rfl⟩
      · obtain ⟨a', ha', l', rfl⟩ := mem_liftedWord h
        exact ⟨a', List.mem_cons_of_mem _ ha', l', rfl⟩

end Lifted

/-! ## The typed table -/

section Typed

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))

variable {couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms →
  SelWord (TD.datum f conj) → SelWord (TD.datum f conj)}

/-- **A typed image whose entry outputs rail letters keeps the selected parts off the summed letters** (Lemma 14.37):
its output letters are typed rail letters, summed. -/
theorem keepsSelS_typedImage_summed {us vs : List (Fin (C.datum f conj).letters)}
    (e₀ : OExpr (C.datum f conj).signature us vs) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ e₀) (hs : ∀ a ∈ vs, RouteCoupons.routeSm κ a = true) :
    KeepsSelS laws (typedSm κ V) couponOut (LiftedLetters.typedImage I ρ e₀ h) :=
  keepsSelS_of_summed (fun b hb => by
    obtain ⟨a, ha, l', rfl⟩ := mem_liftedWord _ hb
    exact (typedSm_routeLifted TD f conj a l').trans (hs a ha)) _

variable (couponLetters : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
  (couponOut k g su).letters = (TD.datum f conj).signature.output k)

include couponLetters in
/-- **The typed image of a read gate on a port of rail letters keeps the selected parts off the summed letters,
whatever its gates** (Lemma 14.37): its readers are the readers of the typed far and dual words, and its
inner port is the typed port, of typed rail letters. -/
theorem keepsSelS_typedImage_readFold {far dualL : Fin (C.datum f conj).letters → Fin (C.datum f conj).letters}
    {nextPort : Fin (C.datum f conj).letters → List (Fin (C.datum f conj).letters) →
      List (Fin (C.datum f conj).letters)}
    {gate : ∀ (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)),
      OExpr (C.datum f conj).signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (W Q : List (Fin (C.datum f conj).letters)) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (readFold far dualL nextPort gate W Q))
    (hs : ∀ a ∈ innerPort nextPort W Q, RouteCoupons.routeSm κ a = true) :
    KeepsSelS laws (typedSm κ V) couponOut (LiftedLetters.typedImage I ρ (readFold far dualL nextPort gate W Q) h) := by
  refine keepsSelS_comp_castGateReads couponLetters _ _ _ _ _ ?_ ?_ ?_
  · exact (congrArg Expr.IsReads (typedImage_readsOn I _ _ _)).mpr (isReads_readsOn _)
  · exact (congrArg Expr.IsReads (typedImage_readsOn I _ _ _)).mpr (isReads_readsOn _)
  · intro b hb
    obtain ⟨a, ha, l', rfl⟩ := mem_liftedWord _ hb
    exact (typedSm_routeLifted TD f conj a l').trans (hs a ha)

end Typed

/-! ## The carrying coupons through the typed image -/

section Transfer

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)

/-- Casting the bend keeps the selected nodes. -/
theorem selNodes_castExpr (carries : Fin R.signature.coupons → Bool) {u v u' v' : List (Fin R.letters)}
    (hu : u = u') (hv : v = v') (e : OExpr R.signature u v) :
    Expr.SelNodes carries (Bend.castExpr hu hv e) ↔ Expr.SelNodes carries e := by
  subst hu hv
  rfl

/-- **The typed image of a reader layer is a reader layer.** -/
theorem isReads_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
    Expr.IsReads e → Expr.IsReads (LiftedLetters.typedImage I ρ e h)
  | _, _, _, .coupon _, _, hr => hr.elim
  | _, _, _, .comp _ _, _, hr => hr.elim
  | _, _, _, .id w, _, hr => by
      have hw : w = [] := hr
      subst hw
      show T.word [] _ = []
      rfl
  | _, _, _, .read _, _, _ => trivial
  | ρ, _, _, .tensor (v' := v') f g, h, hr =>
      (isReads_castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))).mpr
        ⟨isReads_typedImage _ f h.1 hr.1, isReads_typedImage ρ g h.2 hr.2⟩

variable {carries : Fin R.signature.coupons → Bool} {carries₀ : Fin S.coupons → Bool}

/-- **The typed image of a coupon is an occurrence at the head exactly when the coupon is**, for carrying coupons
pulled back along the typed coupons. -/
theorem occHead_typedImage (hc : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
      Expr.occHead carries (LiftedLetters.typedImage I ρ e h) = Expr.occHead carries₀ e
  | ρ, _, _, .coupon k, _ =>
      (occHead_castExpr carries (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))).trans
        (congrArg (fun b => !b) (hc ρ k))
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, _ => rfl
  | _, _, _, .comp _ _, _ => rfl
  | ρ, _, _, .tensor (v' := v') f g, h =>
      occHead_castExpr carries _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))

/-- **The typed image keeps the selected parts at every node** when its expression does at the carrying coupons
pulled back along the typed coupons (Lemma 13.25): a coupon goes to its typed coupon, a reader layer to a reader layer,
an occurrence at the head to an occurrence at the head. -/
theorem selNodes_typedImage (hc : ∀ ρ k, carries (I.coupon ρ k) = carries₀ k) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e),
      Expr.SelNodes carries₀ e → Expr.SelNodes carries (LiftedLetters.typedImage I ρ e h)
  | ρ, _, _, .coupon k, _, hs =>
      (selNodes_castExpr carries (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))).mpr ((hc ρ k).trans hs)
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | ρ, _, _, .comp f g, h, hs => by
      rcases hs with ⟨ho, hr⟩ | ⟨hf, hg⟩
      · exact Or.inl ⟨(occHead_typedImage I hc ρ f h.1).trans ho, isReads_typedImage I ρ g h.2 hr⟩
      · exact Or.inr ⟨selNodes_typedImage hc ρ f h.1 hf, selNodes_typedImage hc ρ g h.2 hg⟩
  | ρ, _, _, .tensor (v' := v') f g, h, hs =>
      (selNodes_castExpr carries _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))).mpr
        ⟨selNodes_typedImage hc _ f h.1 hs.1, selNodes_typedImage hc ρ g h.2 hs.2⟩

end Transfer

/-! ## The leaves keep the selected parts at every node -/

section Leaves

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A read cup keeps the selected parts at every node**, whether its cup carries positions or is an occurrence read
at its output. -/
theorem selNodes_letterCupRead_any (carries : Fin R.signature.coupons → Bool) (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (a : Letter) :
    Expr.SelNodes carries (letterCupRead lo hdual a) := by
  cases hc : carries (datumCup R (lo a)) with
  | false =>
      refine selNodes_comp_reads carries _ ?_
      unfold letterCupOf
      rw [occHead_castTarget', occHead_castSource']
      simp [Expr.occHead, hc]
  | true =>
      refine Or.inr ⟨?_, selNodes_of_isReads carries _ (isReads_readsOn _)⟩
      unfold letterCupOf
      rw [selNodes_castTarget', selNodes_castSource]
      exact hc

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b, OExpr S [] [lo b, lo (dualLetter b)]) (cap : ∀ b, OExpr S [lo (dualLetter b), lo b] [])
  (railCap : OExpr S [lo (A, true), lo (A, false)] [])

/-- **A leaf keeps the selected parts at every node** (Lemma 14.37) when its rail passages, read cups, read caps and
rail
cap do. -/
theorem selNodes_leafFold (hrot : ∀ z, Expr.SelNodes carries (rot z)) (hcup : ∀ b, Expr.SelNodes carries (cup b))
    (hcap : ∀ b, Expr.SelNodes carries (cap b)) (hrc : Expr.SelNodes carries railCap) :
    ∀ Z : Word, Expr.SelNodes carries (leafFold lo A rot cup cap railCap Z)
  | [] => hrc
  | y :: Z => Or.inr ⟨⟨Or.inr ⟨⟨hcup y, trivial⟩, Or.inr ⟨⟨trivial, hrot _, trivial⟩, ⟨trivial, hcap y⟩⟩⟩, trivial⟩,
      ⟨trivial, selNodes_leafFold hrot hcup hcap hrc Z⟩⟩

end Leaves

/-! ## The typed images of the entries of the route -/

section Route

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)

/-- **The carrying coupons of the route pulled back from the typed datum**: those whose typed coupon at the right lift
`1` carries positions. -/
def pullCarries (k : Fin (C.datum f conj).signature.coupons) : Bool :=
  typedCarries TD f conj H hTC (routeTypedCoupon (f := f) (conj := conj) hTC 1 k)

/-- **The typed coupons of a coupon of the route carry positions alike at every right lift.** -/
theorem typedCarries_routeTypedCoupon (ρ : Equiv.Perm V) (k : Fin (C.datum f conj).signature.coupons) :
    typedCarries TD f conj H hTC (routeTypedCoupon (f := f) (conj := conj) hTC ρ k) =
      pullCarries TD f conj H hTC k := by
  unfold pullCarries
  rcases routeCoupon_cases (f := f) (conj := conj) k with ⟨k', rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [routeTypedCoupon_table, routeTypedCoupon_table, typedCarries_table, typedCarries_table]
  · rw [routeTypedCoupon_cup, routeTypedCoupon_cup, routeCupAt, routeCupAt, typedCarries_cup, typedCarries_cup,
      typedSm_routeLifted, typedSm_routeLifted]
  · rw [routeTypedCoupon_cap, routeTypedCoupon_cap, routeCapAt, routeCapAt, typedCarries_cap, typedCarries_cap]

/-- The pulled back carrying coupons contain the genuine caps. -/
theorem pullCarries_cap (b : Fin (2 * κ.names.length)) :
    pullCarries TD f conj H hTC (datumCap (C.datum f conj) b) = true := by
  unfold pullCarries
  rw [routeTypedCoupon_cap, routeCapAt, typedCarries_cap]

/-- The pulled back carrying coupons contain the passages of the dual rails. -/
theorem pullCarries_rot {k₀ : Fin C.coupons} {sh : Bool} {z : Letter} (hkey : H.idxKey k₀ = CouponKey.rot sh z) :
    pullCarries TD f conj H hTC (C.tableCoupon f conj k₀) = true := by
  unfold pullCarries
  rw [routeTypedCoupon_table, typedCarries_table, hkey]
  rfl

end Route

/-! ## Retyped expressions -/

section Casts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  {laws : R.Laws} {sm : Fin R.letters → Bool}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The typed image of a cast at the source keeps the selected parts. -/
theorem keepsSelS_typedImage_castSource (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) :
    KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ (castSource hu e) h) ↔
      KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ e ((untwisted_castSource hu e).mp h)) := by
  subst hu
  rfl

/-- The typed image of a cast at the target keeps the selected parts. -/
theorem keepsSelS_typedImage_castTarget (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e)) :
    KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ (castTarget hv e) h) ↔
      KeepsSelS laws sm couponOut (LiftedLetters.typedImage I ρ e ((untwisted_castTarget hv e).mp h)) := by
  subst hv
  rfl

end Casts

/-! ## The typed leaves and transports -/

section Keeps

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}

include hI in
/-- The carrying coupons of the typed datum at the typed coupons are the pulled back ones, at every right lift. -/
theorem typedCarries_coupon (ρ : Equiv.Perm V) (k : Fin (C.datum f conj).signature.coupons) :
    typedCarries TD f conj H hTC (I.coupon ρ k) = pullCarries TD f conj H hTC k := by
  rw [hI]
  exact typedCarries_routeTypedCoupon TD f conj H hTC ρ k

include hI in
/-- **The typed leaves keep the selected parts off the summed letters** (Lemma 14.37): the typed image of a leaf keeps
them at every node, its typed rail passages carrying positions and its typed read cups and caps read at their legs. -/
theorem keepsSelS_typedImage_leafFold
    (couponSel : CouponSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC))
    (hk : CouponFlowS (typedSm κ V) (typedCouponOut TD f conj hpos)) (sh : Bool) (rotIdx : Letter → Fin C.coupons)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (hrotKey : ∀ z, H.idxKey (rotIdx z) = CouponKey.rot sh (canonLetter κ.names z)) (Z : Word) (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh rotIdx rotIn rotOut) (cupLR C f conj) (capLR C f conj) (capL C f conj (T.L.strand sh, false))
      Z)) :
    KeepsSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (LiftedLetters.typedImage I ρ
      (leafFold (loD C f conj) (T.L.strand sh) (rotC C f conj T sh rotIdx rotIn rotOut) (cupLR C f conj)
        (capLR C f conj) (capL C f conj (T.L.strand sh, false)) Z) h) := by
  refine keepsSelS_of_selNodes (typedCouponOut_letters TD f conj hpos) couponSel hk _
    (selNodes_typedImage I (typedCarries_coupon TD f conj H hTC hI) ρ _ h ?_)
  have hcap : ∀ b, pullCarries TD f conj H hTC (datumCap (C.datum f conj) b) = true :=
    pullCarries_cap TD f conj H hTC
  refine selNodes_leafFold _ _ _ _ _ _ _ (fun z => ?_) (fun b => ?_) (fun b => ?_) ?_ Z
  · exact (selNodes_castTarget' _ _ _).mpr ((selNodes_castSource _ _ _).mpr
      (pullCarries_rot TD f conj H hTC (hrotKey z)))
  · exact selNodes_letterCupRead_any _ _ _ b
  · exact Or.inr ⟨selNodes_of_isReads _ _ (isReads_readsOn _),
      selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) hcap b⟩
  · exact selNodes_letterCapOf (loD C f conj) (loD_dualLetter C f conj) hcap _

/-- **The bounded output ports of the letter transports at the states**: their new current. -/
noncomputable def stateBounded (cur : ℕ → Prop) (m₀ : ℕ) (k : Fin (TD.datum f conj).signature.coupons) :
    Option ℕ :=
  open Classical in if ∃ x M, k = stateTp TD H s hTC f conj cur m₀ x M then some 0 else none

variable {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)

include hct hm₀ in
/-- The current of the transition of a state is the typed transported current at the lift before the letter. -/
theorem stateCl_stateTr (x : Letter) (M : ℕ) :
    stateCl TD s cur m₀ (stateTr κ s cur m₀ x M) =
      TD.lo (typedLetter s (canonLetter κ.names (routeTr κ x (stateCur cur m₀ M), false))
        ((s (canonLetter κ.names x))⁻¹ * stateLift V M)) := by
  unfold stateCl stateTr
  rw [stateCur_typedName (hct x _ (cur_stateCur hm₀ M)), stateLift_typedName]

include hI hcs hct hm₀ in
/-- **The typed transport reads at the bank currents keep the selected parts off the summed
letters** (Lemmas 14.24 and 14.37): every typed letter transport keeps the slot of its travelling letter and keeps the
selected parts away from its new current, its bounded port; the transport keeps them away from the running current,
and the bounded read at the new current reads its position afresh. -/
theorem keepsSelS_typedImage_trRead
    (counts : CurrentCounts (R := TD.datum f conj) (stateCl TD s cur m₀) (stateTr κ s cur m₀))
    (routeTD_transport_skip : ∀ (x : Letter) (M : ℕ) (ρ : Equiv.Perm V), CouponSwapSkipAt laws
      (TD.tableCoupon f conj (hTC.num (.inl (H.transIdx x M, ρ))))
      (TD.lo (typedLetter s (canonLetter κ.names (routeTr κ x M, false)) ((s (canonLetter κ.names x))⁻¹ * ρ))) 0)
    (X : Word) (N : ℕ) (hN : cur N) (ρ : Equiv.Perm V)
    (hU : Expr.Untwisted (routeLifted TD f conj s).σ (H.trRead f conj X N)) :
    KeepsSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos)
      (LiftedLetters.typedImage I ρ (H.trRead f conj X N) hU) := by
  have keeps : TransportKeepsS (typedCouponOut TD f conj hpos) (stateLo TD s) (stateCl TD s cur m₀)
      (stateTp TD H s hTC f conj cur m₀) := by
    intro x M g s₀ s₁ _ h₁
    have e := kindOutSel_of_pass (TD.datum f conj) hpos (stateTp_input TD H s hTC f conj hcs hm₀ x M)
      (stateTp_output TD H s hTC f conj hcs hct hm₀ x M) (counts x M) [s₀, s₁]
    have h : s₁.2.val < (TD.datum f conj).readerCount (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M)) :=
      lt_of_lt_of_eq s₁.2.isLt ((congrArg (TD.datum f conj).readerCount h₁).trans (counts x M).symm)
    exact ⟨⟨_, ⟨s₁.2.val, h⟩⟩, e.trans (by simp [swapSel, h])⟩
  have skip : CouponSelSkip laws (typedCouponOut TD f conj hpos) (stateBounded TD f conj H hTC cur m₀) := by
    intro k j hb g su hsu hcn
    unfold stateBounded at hb
    split_ifs at hb with hex
    obtain ⟨x, M, rfl⟩ := hex
    cases hb
    have e : typedCouponOut TD f conj hpos (stateTp TD H s hTC f conj cur m₀ x M) g su =
        swapSel (stateCl TD s cur m₀ (stateTr κ s cur m₀ x M)) su :=
      kindOutSel_of_pass (TD.datum f conj) hpos (stateTp_input TD H s hTC f conj hcs hm₀ x M)
        (stateTp_output TD H s hTC f conj hcs hct hm₀ x M) (counts x M) su
    rw [e, stateCl_stateTr TD hct hm₀ x M]
    exact routeTD_transport_skip x (stateCur cur m₀ M) (stateLift V M) g su hsu hcn
  have hbound : ∀ x M, stateBounded TD f conj H hTC cur m₀ (stateTp TD H s hTC f conj cur m₀ x M) = some 0 :=
    fun x M => ite_eq_left ⟨x, M, rfl⟩
  exact keepsSelS_of_heq (word_routeFoldIn TD s f conj hcs hct (m₀ := m₀) X N hN ρ)
    (word_routeFoldOut TD s f conj hcs hct (m₀ := m₀) X N hN ρ)
    (typedImage_routeRead TD H s hTC f conj hcs hct hm₀ I hI X N hN ρ hU)
    (keepsSelS_of_keepsSel (keepsSel_transportReadS (typedCouponOut_letters TD f conj hpos) keeps skip hbound X
      (typedName V N ρ)))

end Keeps

/-! ## The clause at the typed passages of the dual rails -/

section Rot

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a)

/-- The entries of a coupon of the route are those of its key. -/
theorem RouteCoupons.idxKey_table (k₀ : Fin C.coupons) : C.couponTable k₀ = κ.table (T := T) (H.idxKey k₀) := by
  have e := H.table (Fin.cast H.coupons.symm k₀)
  rw [Fin.cast_cast, Fin.cast_eq_self] at e
  exact e

/-- **The typed passages of the dual rails keep the selected parts off the summed letters** (Lemmas 14.24 and 14.37):
at every right lift, from the gate data of the passage at every code and the letter code of the passed letter
through the rail, the reader square of the letter, with the typed rails summed. This is the clause `selRot` of
`typedCouponSelS`. -/
theorem typedSelRot (laws : (TD.datum f conj).Laws) (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (readers : Fin (2 * κ.names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    (rotIdx : Bool → Letter → Fin C.coupons)
    (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
    (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
    (hrotKey : ∀ sh z, H.idxKey (rotIdx sh z) = CouponKey.rot sh (canonLetter κ.names z))
    (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hsA : ∀ sh, s (T.L.strand sh, true) = 1)
    (hrailA : ∀ sh, (T.L.strand sh, true) ∈ κ.railLetters)
    (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
      (C.couponTable (rotIdx sh z)))
    (routeTD_rail_letterCode : ∀ sh z ρ, TD.LetterCode
      (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
      (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
      (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
      ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding)) :
    ∀ (k₀ : Fin C.coupons) (sh : Bool) (z : Letter) (ρ : Equiv.Perm V), H.idxKey k₀ = CouponKey.rot sh z →
      CouponSelSAt laws (typedSm κ V) (typedCouponOut TD f conj hpos)
        (TD.tableCoupon f conj (hTC.num (.inl (k₀, ρ)))) := by
  intro k₀ sh z ρ hkey
  have hz : z.1 ∈ κ.names := RouteKeyData.rot_mem_keys (hkey ▸ H.idxKey_mem k₀)
  have hcz : canonLetter κ.names z = z := Prod.ext (canonName_of_mem hz) rfl
  have hwords : C.couponWords k₀ = C.couponWords (rotIdx sh z) := by
    rw [H.idxKey_words, H.idxKey_words, hkey, hrotKey, hcz]
  have htable : C.couponTable k₀ = C.couponTable (rotIdx sh z) := by
    rw [H.idxKey_table, H.idxKey_table, hkey, hrotKey, hcz]
  obtain ⟨r, hr, rIn, rOut⟩ : ∃ r : Bool → Letter → Fin C.coupons, r sh z = k₀ ∧
      (∀ sh' z', (C.couponWords (r sh' z')).1.map C.lo = [C.lo z', C.lo (T.L.strand sh', true)]) ∧
      (∀ sh' z', (C.couponWords (r sh' z')).2.map C.lo = [C.lo (T.L.strand sh', true), C.lo z']) := by
    classical
    refine ⟨fun sh' z' => if sh' = sh ∧ z' = z then k₀ else rotIdx sh' z', ite_eq_left ⟨rfl, rfl⟩,
      fun sh' z' => ?_, fun sh' z' => ?_⟩
    · beta_reduce
      by_cases hsz : sh' = sh ∧ z' = z
      · rw [ite_eq_left hsz, hwords, hsz.1, hsz.2]
        exact rotIn sh z
      · rw [ite_eq_right hsz]
        exact rotIn sh' z'
    · beta_reduce
      by_cases hsz : sh' = sh ∧ z' = z
      · rw [ite_eq_left hsz, hwords, hsz.1, hsz.2]
        exact rotOut sh z
      · rw [ite_eq_right hsz]
        exact rotOut sh' z'
  have hrt : C.couponTable (r sh z) = C.couponTable (rotIdx sh z) := by rw [hr, htable]
  have hM : railSwapMatrix TD C s (r sh) (T.L.strand sh, true) z ρ =
      railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ := by
    unfold railSwapMatrix
    rw [hrt]
  rw [← hr]
  intro g su hsu hcn
  have hsm : typedSm κ V (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))) = true := by
    rw [typedSm_lo TD (hA sh)]
    exact decide_eq_true (hrailA sh)
  have hcode := routeTD_rail_letterCode sh z ρ
  rw [← hM] at hcode
  have data' : ∀ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
      (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
      (C.couponTable (r sh z)) := fun t => by
    rw [hrt]
    exact data sh z ρ t
  exact selMapS_coupon_swap laws (typedSm κ V) _
    (railSwap_input hTC (hA sh) (hsA sh) (rIn sh) (rOut sh) z ρ)
    (railSwap_output hTC (hA sh) (hsA sh) (rIn sh) (rOut sh) z ρ)
    _ (heq_signatureMat_railSwap hTC (hA sh) (hsA sh) (rIn sh) (rOut sh) hfT z ρ)
    (passesReference_railSwap hTC (hA sh) (hsA sh) (rIn sh) (rOut sh) hfT z ρ
      (codeNatural_routeRail hTC (hA sh) (hsA sh) (rIn sh) (rOut sh) z ρ data'))
    (TD.letterSquare_datum hfT hc laws _ _ _ _ hcode) hsm g hcn _ _
    (typedCouponOut_railPass TD f conj hpos hTC rIn rOut hA hsA readers hreaders sh z ρ g su hsu hcn)

end Rot

/-! ## The typed entries of the table of the route -/

section Assembly

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (f : ℂ → L.K) (conj : L.K →+* L.K)
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) (hTC : TypedCouponsOf TD s C)
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (couponSel : CouponSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC))
  (hk : CouponFlowS (typedSm κ V) (typedCouponOut TD f conj hpos))
  (nodup : κ.names.Nodup) {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hrotKey : ∀ sh z, H.idxKey (rotIdx sh z) = CouponKey.rot sh (canonLetter κ.names z))
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters) (lab : IslandShape → ℕ)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrails : ∀ sh o, (T.L.strand sh, o) ∈ κ.railLetters)

include hA hrails in
/-- The datum letters of the strands are summed. -/
theorem routeSm_strand (sh o : Bool) : RouteCoupons.routeSm κ (C.lo (T.L.strand sh, o)) = true := by
  rw [routeSm_lo_eq]
  have hc : canonLetter κ.names (T.L.strand sh, o) = (T.L.strand sh, o) := Prod.ext (canonName_of_mem (hA sh)) rfl
  rw [hc]
  exact decide_eq_true (hrails sh o)

include hI couponSel hk hrotKey hA hrails in
/-- **The typed entries of the island cores keep the selected parts off the summed letters** (Lemma 14.37):
the unit and the split of the enlarged COPY and the closures output rail letters, the strips are read gates on the leg
ports of the shores, and the leaves keep the selected parts at every node. -/
theorem keepsSelS_typedImage_coreAt (k : CoreKind) (us vs : Word)
    (e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) k us vs = some e₀)
    (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ e₀) :
    KeepsSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (LiftedLetters.typedImage I ρ e₀ h) := by
  have hsm := routeSm_strand (C := C) hA hrails
  cases k with
  | cu sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h₁ h₂
      · refine keepsSelS_typedImage_summed I e₀ ρ h fun a ha => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        rw [h₁.2] at hy
        simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> exact hsm _ _
  | dp sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h₁ h₂
      · refine keepsSelS_typedImage_summed I e₀ ρ h fun a ha => ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        rw [h₁.2] at hy
        simp only [enlargedLegWord, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hsm _ _
  | cl sh ch =>
      have hv := H.clAtOf_target (f := f) (conj := conj) he
      refine keepsSelS_typedImage_summed I e₀ ρ h fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      rw [hv] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> exact hsm _ _
  | sl sh =>
      obtain ⟨hus, hv, rfl⟩ := coreAt_sl_readFold H rotIn rotOut he
      refine (keepsSelS_typedImage_castTarget I ρ hv _ h).mpr ?_
      have hmem : us.map (loD C f conj) ∈ legPorts C f conj T := by
        rw [hus]
        exact legW_mem_legPorts C f conj T sh
      refine keepsSelS_typedImage_readFold I (typedCouponOut_letters TD f conj hpos) _ _ ρ _ fun a ha => ?_
      have ha' : a ∈ us.map (loD C f conj) :=
        innerPort_fixed _ (portNext_leg (C.datum f conj) line ℓ₀ _ hmem)
          ((RouteCoupons.farWordOf vs).map (loD C f conj)) ▸ ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha'
      rw [hus] at hy
      simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact hsm _ _
  | dl sh =>
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h₁
      · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
        unfold dlAtOf at he'
        split_ifs at he' with h₂
        cases he'
        refine (keepsSelS_typedImage_castSource I ρ _ _ h).mpr ?_
        unfold dlEntry
        refine (keepsSelS_typedImage_castSource I ρ _ _ _).mpr ?_
        exact keepsSelS_typedImage_leafFold TD f conj H hTC hI hpos couponSel hk sh (rotIdx sh) (rotIn sh)
          (rotOut sh) (hrotKey sh) vs ρ _

variable {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀)
  (counts : CurrentCounts (R := TD.datum f conj) (stateCl TD s cur m₀) (stateTr κ s cur m₀))
  (routeTD_transport_skip : ∀ (x : Letter) (M : ℕ) (ρ : Equiv.Perm V), CouponSwapSkipAt laws
    (TD.tableCoupon f conj (hTC.num (.inl (H.transIdx x M, ρ))))
    (TD.lo (typedLetter s (canonLetter κ.names (routeTr κ x M, false)) ((s (canonLetter κ.names x))⁻¹ * ρ))) 0)

include hI couponSel hk hrotKey hA hrails hcs hct hm₀ counts routeTD_transport_skip in
/-- **The typed entries of the table of the route keep the selected parts off the summed letters**
(Lemmas 13.25, 14.34 and 14.37), at every right lift: the entries of the island cores, COPY on rail words, and the
transport reads at the bank currents, when the table has no chart and no plain strip entry and its transport entries
are transport reads at the bank currents (the guard of the transports at the currents, Lemma 14.13). -/
theorem keepsSelS_typedImage_routeCoreTable
    (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (hchart : ∀ l u v, chartAt l u v = none)
    (stripAt : Bool → (u v : Word) →
      Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
    (hstrip : ∀ sh u v, stripAt sh u v = none) (rail : Letter → Bool) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind)
    (htrans : ∀ (u v : Word) (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)),
      H.routeTable f conj nodup rail transportLabel stripAt transportLabel u v = some e →
      ∃ (Y : Word) (N : ℕ), u = Y ++ [(N, false)] ∧ v = (trW (routeTr κ) Y N, false) :: Y ∧ cur N ∧
        HEq e (H.trRead f conj Y N))
    (l : ℕ) (us vs : Word) (e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo))
    (he : H.routeCoreTable f conj nodup chartAt (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj lab) rail transportLabel stripAt coreOf l us vs =
        some e₀)
    (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ e₀) :
    KeepsSelS laws (typedSm κ V) (typedCouponOut TD f conj hpos) (LiftedLetters.typedImage I ρ e₀ h) := by
  cases hco : coreOf l with
  | some k =>
      rw [RouteCoupons.routeCoreTable_of_some H f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hco]
        at he
      exact keepsSelS_typedImage_coreAt TD f conj H hTC hI hpos couponSel hk nodup rotIn rotOut hrotKey line ℓ₀ lab
        hA hrails k us vs e₀ he ρ h
  | none =>
      rw [RouteCoupons.routeCoreTable_of_none H f conj nodup chartAt _ _ _ rail transportLabel stripAt coreOf hco]
        at he
      by_cases hch : l ∈ T.charts false ∨ l ∈ T.charts true
      · rw [RouteCoupons.routeChartTable, ite_eq_left hch, hchart] at he
        cases he
      rw [RouteCoupons.routeChartTable_of_not H f conj nodup rail transportLabel stripAt chartAt hch] at he
      by_cases hl : l = transportLabel
      · subst hl
        obtain ⟨Y, N, hu, hv, hN, heq⟩ := htrans us vs e₀ he
        have hu' : us.map C.lo = Y.map C.lo ++ [C.lo (N, false)] := (congrArg (List.map C.lo) hu).trans List.map_append
        have hv' : vs.map C.lo = C.lo (trW (routeTr κ) Y N, false) :: Y.map C.lo := congrArg (List.map C.lo) hv
        have hσ := sigma_of_heq hu' hv' heq
        have hU' := untwisted_of_sigma hσ h
        exact keepsSelS_of_sigma (sigma_typedImage_congr I ρ hσ h hU')
          (keepsSelS_typedImage_trRead TD f conj H hTC hI hpos hcs hct hm₀ counts routeTD_transport_skip Y N hN ρ hU')
      by_cases hc : l = T.L.copy
      · subst hc
        simp only [RouteCoupons.routeTable, hl, ↓reduceIte, RouteCoupons.copyAt] at he
        split_ifs at he with hcp
        · refine keepsSelS_typedImage_summed I e₀ ρ h fun a ha => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          unfold RouteCoupons.routeSm
          exact decide_eq_true (hcp.2.2 b hb).1
      · simp only [RouteCoupons.routeTable, hl, hc, ↓reduceIte, hstrip] at he
        split_ifs at he

end Assembly

end SymPlGH.Record.Direct
