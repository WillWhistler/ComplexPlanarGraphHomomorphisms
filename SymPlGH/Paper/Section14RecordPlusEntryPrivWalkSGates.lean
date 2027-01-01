module

public import SymPlGH.Paper.Section14RecordPlusEvalTable
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter
public import SymPlGH.Evaluation.Odd.Record.MirrorReadFold

/-!
# The gates of the strips in the datum of `D⁺` (Section 14.10; Lemma 14.37)

An expression over the datum of the route is an expression over the datum of `D⁺` (`oldExpr`): its coupons are the
same coupons, and the genuine cups and caps of a letter are those of the same letter (`oldSig_tableCoupon`,
`oldSig_datumCup`, `oldSig_datumCap`). So the gate family of the enlarged strips over the datum of the route, read over
the datum of `D⁺`, is the gate family over the datum of `D⁺` at the same rail coupons (`oldExpr_stripGate`), and the
read gate of a word over the route read over `D⁺` is the read gate of the gates over `D⁺` (`oldExpr_readFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Casts and maps of coupon types -/

section Casts

variable {n : ℕ} {S S' : CouponSignature n}

theorem castSource_heq' {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) : HEq (castSource h e) e := by
  subst h
  rfl

theorem castTarget_heq' {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) : HEq (castTarget h e) e := by
  subst h
  rfl

theorem mapSig_coupon_heq (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) (k : Fin S.coupons) :
    HEq (Expr.mapSig f hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))
      (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := S') (f k)) := by
  show HEq (hout k ▸ hin k ▸ SymPlGH.Evaluation.Odd.Record.Expr.coupon (f k)) _
  generalize hin k = h₁
  generalize hout k = h₂
  revert h₁ h₂
  generalize S.input k = u
  generalize S.output k = v
  intro h₁ h₂
  subst h₁ h₂
  rfl

/-- **A cast coupon maps to the cast coupon of its image.** -/
theorem mapSig_castCoupon (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {k : Fin S.coupons} {k' : Fin S'.coupons} (hk : f k = k')
    {u v : List (Fin n)} (h₁ : S.input k = u) (h₂ : S.output k = v) (h₁' : S'.input k' = u)
    (h₂' : S'.output k' = v) :
    Expr.mapSig f hin hout (castTarget h₂ (castSource h₁ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) =
      castTarget h₂' (castSource h₁' (SymPlGH.Evaluation.Odd.Record.Expr.coupon k')) := by
  subst hk
  rw [SymPlGH.Evaluation.Odd.Record.mapSig_castTarget, mapSig_castSource]
  refine eq_of_heq ((castTarget_heq' _ _).trans ((castSource_heq' _ _).trans ((mapSig_coupon_heq f hin hout k).trans
    ((castSource_heq' _ _).symm.trans (castTarget_heq' _ _).symm))))

theorem mapSig_castSource_heq' (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    HEq (Expr.mapSig f hin hout (castSource h e)) (Expr.mapSig f hin hout e) := by
  subst h
  rfl

theorem mapSig_castTarget_heq' (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {u v v' : List (Fin n)} (h : v = v') (e : OExpr S u v) :
    HEq (Expr.mapSig f hin hout (castTarget h e)) (Expr.mapSig f hin hout e) := by
  subst h
  rfl

end Casts

/-! ## The gates of the enlarged strips along a map of coupon types -/

section GateY

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)
  (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)])
  (cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] [])

/-- **The gate of a letter on the enlarged leg along a map of coupon types** is the gate of the mapped rail coupons,
cups and caps. -/
theorem mapSig_gateY (y : Letter) :
    Expr.mapSig f hin hout (gateY lo A rot cup cap y) =
      gateY lo A (fun z => Expr.mapSig f hin hout (rot z)) (fun b => Expr.mapSig f hin hout (cup b))
        (fun b => Expr.mapSig f hin hout (cap b)) y := by
  simp only [gateY, legMid, leftPass, rightPass, rotSnake, cupDual, capDual, Expr.mapSig,
    SymPlGH.Evaluation.Odd.Record.mapSig_castTarget, mapSig_castSource]

end GateY

namespace EvenDatumCore'

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → L.K) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The genuine cup of a datum letter is the genuine cup of the letter in the datum with further coupons. -/
theorem oldSig_datumCup (b : Fin (C.datum f conj).letters) :
    oldSig C ks words table f conj (datumCup (C.datum f conj) b) =
      datumCup ((withKeys C ks words table).datum f conj) b := by
  apply Fin.ext
  have hc : (C.datum f conj).coupons = C.coupons := rfl
  have hc' : ((withKeys C ks words table).datum f conj).coupons = C.coupons + ks.length := rfl
  simp only [oldSig, datumCup, hc, hc']
  split_ifs with h
  · omega
  · simp only
    omega

/-- The genuine cap of a datum letter is the genuine cap of the letter in the datum with further coupons. -/
theorem oldSig_datumCap (b : Fin (C.datum f conj).letters) :
    oldSig C ks words table f conj (datumCap (C.datum f conj) b) =
      datumCap ((withKeys C ks words table).datum f conj) b := by
  apply Fin.ext
  have hc : (C.datum f conj).coupons = C.coupons := rfl
  have hc' : ((withKeys C ks words table).datum f conj).coupons = C.coupons + ks.length := rfl
  have hl : (C.datum f conj).letters = ((withKeys C ks words table).datum f conj).letters := rfl
  simp only [oldSig, datumCap, hc, hc', hl]
  split_ifs with h
  · omega
  · simp only
    omega

/-- A coupon of the datum is the old coupon of the datum with further coupons. -/
theorem oldSig_tableCoupon (k : Fin C.coupons) :
    oldSig C ks words table f conj (C.tableCoupon f conj k) =
      (withKeys C ks words table).tableCoupon f conj (oldIdx C ks words table k) := by
  apply Fin.ext
  simp [oldSig, EvenDatumCore.tableCoupon, oldIdx]

variable (nodup : κ.names.Nodup) (T : ReplayTable L.K) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (2 * κ.names.length) → Bool) (ℓ₀ : Fin (2 * κ.names.length))

/-- The rail coupons of the datum with further coupons: the old rail coupons. -/
abbrev oldRotIdx (s : Bool) (z : Letter) : Fin (withKeys C ks words table).coupons :=
  oldIdx C ks words table (rotIdx s z)

include rotIn in
theorem oldRotIn (s : Bool) (z : Letter) :
    ((withKeys C ks words table).couponWords (oldRotIdx C ks words table rotIdx s z)).1.map
      (withKeys C ks words table).lo = [(withKeys C ks words table).lo z,
        (withKeys C ks words table).lo (T.L.strand s, true)] := by
  rw [oldIdx_words]
  exact rotIn s z

include rotOut in
theorem oldRotOut (s : Bool) (z : Letter) :
    ((withKeys C ks words table).couponWords (oldRotIdx C ks words table rotIdx s z)).2.map
      (withKeys C ks words table).lo = [(withKeys C ks words table).lo (T.L.strand s, true),
        (withKeys C ks words table).lo z] := by
  rw [oldIdx_words]
  exact rotOut s z

theorem oldExpr_rotC (s : Bool) (z : Letter) :
    oldExpr C ks words table f conj (rotC C f conj T s (rotIdx s) (rotIn s) (rotOut s) z) =
      rotC (withKeys C ks words table) f conj T s (oldRotIdx C ks words table rotIdx s)
        (oldRotIn C ks words table T rotIdx rotIn s) (oldRotOut C ks words table T rotIdx rotOut s) z :=
  mapSig_castCoupon _ _ _ (oldSig_tableCoupon C ks words table f conj (rotIdx s z)) _ _ _ _

theorem oldExpr_cupL (b : Letter) :
    oldExpr C ks words table f conj (cupL C f conj b) = cupL (withKeys C ks words table) f conj b :=
  mapSig_castCoupon _ _ _ (oldSig_datumCup C ks words table f conj _) _ _ _ _

theorem oldExpr_capL (b : Letter) :
    oldExpr C ks words table f conj (capL C f conj b) = capL (withKeys C ks words table) f conj b :=
  mapSig_castCoupon _ _ _ (oldSig_datumCap C ks words table f conj _) _ _ _ _

theorem oldExpr_datumCupE (b : Fin (C.datum f conj).letters) :
    oldExpr C ks words table f conj (datumCupE (C.datum f conj) b) =
      datumCupE ((withKeys C ks words table).datum f conj) b :=
  mapSig_castCoupon _ _ _ (oldSig_datumCup C ks words table f conj _) _ _ _ _

/-- **The gate family of the enlarged strips of the route read over the datum with further coupons** is the gate family
over that datum at the old rail coupons. -/
theorem oldExpr_stripGate (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    oldExpr C ks words table f conj (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) =
      stripGate (withKeys C ks words table) f conj nodup T (oldRotIdx C ks words table rotIdx)
        (oldRotIn C ks words table T rotIdx rotIn) (oldRotOut C ks words table T rotIdx rotOut) line ℓ₀ a Q := by
  have hrot := funext (oldExpr_rotC C ks words table f conj T rotIdx rotIn rotOut false)
  have hrot' := funext (oldExpr_rotC C ks words table f conj T rotIdx rotIn rotOut true)
  have hcup := funext (oldExpr_cupL C ks words table f conj)
  have hcap := funext (oldExpr_capL C ks words table f conj)
  have hY : ∀ sh, HEq (oldExpr C ks words table f conj (legGate C f conj nodup T sh (rotIdx sh) (rotIn sh)
      (rotOut sh) line ℓ₀ a)) (legGate (withKeys C ks words table) f conj nodup T sh
        (oldRotIdx C ks words table rotIdx sh) (oldRotIn C ks words table T rotIdx rotIn sh)
        (oldRotOut C ks words table T rotIdx rotOut sh) line ℓ₀ a) := by
    intro sh
    have hr := funext (oldExpr_rotC C ks words table f conj T rotIdx rotIn rotOut sh)
    unfold legGate
    refine (mapSig_castSource_heq' _ _ _ _ _).trans ((mapSig_castTarget_heq' _ _ _ _ _).trans ?_)
    refine HEq.trans ?_ ((castTarget_heq' _ _).symm.trans (castSource_heq' _ _).symm)
    refine heq_of_eq ((mapSig_gateY _ _ _ _ _ _ _ _ _).trans ?_)
    exact (congrArg (fun r => gateY (S := ((withKeys C ks words table).datum f conj).signature) (loD C f conj)
      (T.L.strand sh) r _ _ _) hr).trans ((congrArg (fun c => gateY (S := ((withKeys C ks words table).datum f
      conj).signature) (loD C f conj) (T.L.strand sh) _ c _ _) hcup).trans (congrArg (fun c => gateY
      (S := ((withKeys C ks words table).datum f conj).signature) (loD C f conj) (T.L.strand sh) _ _ c _) hcap))
  apply eq_of_heq
  unfold stripGate
  by_cases h₀ : Q = legW C f conj T false
  · rw [dif_pos h₀]
    refine (mapSig_castSource_heq' _ _ _ _ _).trans ((mapSig_castTarget_heq' _ _ _ _ _).trans ((hY false).trans ?_))
    refine HEq.symm (HEq.trans (heq_of_eq (dif_pos (show Q = legW (withKeys C ks words table) f conj T false from h₀)))
      ?_)
    exact (castSource_heq' _ _).trans (castTarget_heq' _ _)
  rw [dif_neg h₀]
  refine HEq.trans ?_ (heq_of_eq (dif_neg (show ¬ Q = legW (withKeys C ks words table) f conj T false from h₀))).symm
  by_cases h₁ : Q = legW C f conj T true
  · rw [dif_pos h₁]
    refine (mapSig_castSource_heq' _ _ _ _ _).trans ((mapSig_castTarget_heq' _ _ _ _ _).trans ((hY true).trans ?_))
    refine HEq.symm (HEq.trans (heq_of_eq (dif_pos (show Q = legW (withKeys C ks words table) f conj T true from h₁)))
      ?_)
    exact (castSource_heq' _ _).trans (castTarget_heq' _ _)
  rw [dif_neg h₁]
  refine HEq.trans ?_ (heq_of_eq (dif_neg (show ¬ Q = legW (withKeys C ks words table) f conj T true from h₁))).symm
  refine (mapSig_castTarget_heq' _ _ _ _ _).trans (HEq.trans ?_ (castTarget_heq' _ _).symm)
  unfold cupGate
  refine (mapSig_castSource_heq' _ _ _ _ _).trans ((mapSig_castTarget_heq' _ _ _ _ _).trans
    (HEq.trans ?_ ((castTarget_heq' _ _).symm.trans (castSource_heq' _ _).symm)))
  simp only [Expr.mapSig]
  have hd := oldExpr_datumCupE C ks words table f conj (farOf line ℓ₀ a)
  unfold oldExpr at hd
  rw [hd]
  rfl

variable (far dualL : Fin (C.datum f conj).letters → Fin (C.datum f conj).letters)
  (nextPort : Fin (C.datum f conj).letters → List (Fin (C.datum f conj).letters) →
    List (Fin (C.datum f conj).letters))
  (gate : ∀ (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)),
    OExpr (C.datum f conj).signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

omit [StarRing L.K] in
/-- The outputs of the gates of a word subdivision do not depend on the coupons of the datum. -/
theorem stripOut_withKeys (Y : List (Fin (C.datum f conj).letters)) :
    ∀ W Q : List (Fin (C.datum f conj).letters),
      stripOut (R := C.datum f conj) far dualL nextPort W Q Y =
        stripOut (R := (withKeys C ks words table).datum f conj) far dualL nextPort W Q Y
  | [], _ => rfl
  | a :: W, Q => by
      simp only [stripOut]
      rw [stripOut_withKeys Y W (nextPort a Q)]
      rfl

omit [StarRing L.K] in
/-- The gate fold over the datum read over the datum with further coupons is the gate fold of the read gates. -/
theorem oldExpr_gateFold (W Q : List (Fin (C.datum f conj).letters)) :
    HEq (oldExpr C ks words table f conj (gateFold far dualL nextPort gate W Q))
      (gateFold (R := (withKeys C ks words table).datum f conj) far dualL nextPort
        (fun a Q => oldExpr C ks words table f conj (gate a Q)) W Q) := by
  induction W generalizing Q with
  | nil => rfl
  | cons a W ih =>
      unfold oldExpr at ih ⊢
      simp only [gateFold, Expr.mapSig]
      exact heq_comp_tensorMid _ (stripOut_withKeys C ks words table f conj far dualL nextPort _ W (nextPort a Q))
        _ _ (ih (nextPort a Q))

omit [StarRing L.K] in
/-- **The read gate of a word over the datum read over the datum with further coupons** is the read gate of the read
gates. -/
theorem oldExpr_readFold (W Q : List (Fin (C.datum f conj).letters)) :
    oldExpr C ks words table f conj (readFold far dualL nextPort gate W Q) =
      readFold (R := (withKeys C ks words table).datum f conj) far dualL nextPort
        (fun a Q => oldExpr C ks words table f conj (gate a Q)) W Q := by
  unfold readFold
  have hg := oldExpr_gateFold C ks words table f conj far dualL nextPort gate W Q
  unfold oldExpr at hg ⊢
  simp only [Expr.mapSig]
  congr 1
  · exact eq_of_heq ((mapSig_castTarget_heq _ _ _ _ _).trans (hg.trans (castTarget_heq _ _).symm))
  · congr 1
    · exact mapSig_readsOn _ _ _ _
    · congr 1
      exact mapSig_readsOn _ _ _ _

variable (stripL : ℕ → Bool) (good : Fin (2 * κ.names.length) → Prop)
  (leg : List (Fin (2 * κ.names.length)) → Prop)
  (stripOf : ℕ → Word → Word → Option (List (Fin (2 * κ.names.length))))
  (tab : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (tab' : ℕ → (u v : Word) → Option (OExpr ((withKeys C ks words table).datum f conj).signature
    (u.map (withKeys C ks words table).lo) (v.map (withKeys C ks words table).lo)))

/-- The leg ports over the datum with further coupons are those over the datum. -/
theorem withKeys_legPorts : legPorts (withKeys C ks words table) f conj T = legPorts C f conj T := rfl

/-- **The strip entries of a table read over the datum with further coupons are the read gates of its gates**: when
the strip entries of a table over the datum are the read gates of the gate family of the enlarged strips, and the table
over the datum with further coupons reads the same expressions at the strip labels, its strip entries are the read
gates of the gate family over the datum with further coupons at the old rail coupons. -/
theorem withKeys_strip
    (hstrip : ∀ l us vs e', stripL l = true → tab l us vs = some e' → ∃ W, (∀ a ∈ W, good a) ∧
      stripOf l us vs = some W ∧ leg (us.map C.lo) ∧
      ∃ hv : (W.map (farOf line ℓ₀) : List (Fin (C.datum f conj).letters)) ++
          (innerPort (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T)) W
          (us.map C.lo) ++ (W.map (dualOf (C.datum f conj) line ℓ₀)).reverse) = vs.map C.lo,
        e' = castTarget hv (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
          (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
          (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) W (us.map C.lo)))
    (htab : ∀ l us vs, stripL l = true → tab' l us vs = (tab l us vs).map fun e =>
      castSource (congrArg (List.map · us) (withKeys_lo C ks words table).symm)
        (castTarget (congrArg (List.map · vs) (withKeys_lo C ks words table).symm) (oldExpr C ks words table f conj e))) :
    ∀ l us vs e', stripL l = true → tab' l us vs = some e' → ∃ W, (∀ a ∈ W, good a) ∧
      stripOf l us vs = some W ∧ leg (us.map (withKeys C ks words table).lo) ∧
      ∃ hv : (W.map (farOf line ℓ₀) : List (Fin ((withKeys C ks words table).datum f conj).letters)) ++
          (innerPort (portNext ((withKeys C ks words table).datum f conj) line ℓ₀
          (legPorts (withKeys C ks words table) f conj T)) W (us.map (withKeys C ks words table).lo) ++
          (W.map (dualOf ((withKeys C ks words table).datum f conj) line ℓ₀)).reverse) =
            vs.map (withKeys C ks words table).lo,
        e' = castTarget hv (readFold (R := (withKeys C ks words table).datum f conj) (farOf line ℓ₀)
          (dualOf ((withKeys C ks words table).datum f conj) line ℓ₀)
          (portNext ((withKeys C ks words table).datum f conj) line ℓ₀ (legPorts (withKeys C ks words table) f conj T))
          (stripGate (withKeys C ks words table) f conj nodup T (oldRotIdx C ks words table rotIdx)
            (oldRotIn C ks words table T rotIdx rotIn) (oldRotOut C ks words table T rotIdx rotOut) line ℓ₀) W
          (us.map (withKeys C ks words table).lo)) := by
  intro l us vs e' hl he
  rw [htab l us vs hl] at he
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨W, hW, hs, hleg, hv, rfl⟩ := hstrip l us vs e₀ hl he₀
  refine ⟨W, hW, hs, hleg, hv, ?_⟩
  have h1 := SymPlGH.Evaluation.Odd.Record.mapSig_castTarget (oldSig C ks words table f conj)
    (oldSig_input C ks words table f conj) (oldSig_output C ks words table f conj) hv
    (readFold (farOf line ℓ₀) (dualOf (C.datum f conj) line ℓ₀)
      (portNext (C.datum f conj) line ℓ₀ (legPorts C f conj T))
      (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀) W (us.map C.lo))
  have h2 := (oldExpr_readFold C ks words table f conj _ _ _ _ W (us.map C.lo)).trans (congrArg (fun g =>
    readFold (R := (withKeys C ks words table).datum f conj) (farOf line ℓ₀)
      (dualOf ((withKeys C ks words table).datum f conj) line ℓ₀)
      (portNext ((withKeys C ks words table).datum f conj) line ℓ₀ (legPorts (withKeys C ks words table) f conj T))
      g W (us.map C.lo)) (funext fun a => funext fun Q =>
        oldExpr_stripGate C ks words table f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q))
  refine eq_of_heq ((castSource_heq' _ _).trans ((castTarget_heq' _ _).trans ?_))
  exact (heq_of_eq (h1.trans (congrArg (castTarget hv) h2))).trans
    ((castTarget_heq' _ _).trans (castTarget_heq' _ _).symm)

end EvenDatumCore'

end SymPlGH.Paper.Section14Record
