module

public import SymPlGH.Even.Direct.Route.RouteLiftedOccInputs
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Even.Direct.Typed.TypedCoreVanish
public import SymPlGH.Even.Direct.LabelledTextLifts
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftRecs

/-!
# The node facts of the strands at the lifts at the route

Section 10 and Lemmas 14.36 and 14.37, read in the labelled frame of Section 13.

The network of the strands at the lifts reads the untyped expansion of the route over the kept entries of its table
off the label of COPY (`RouteIslandC.liftTable`, `RouteIslandC.liftX`): the leaves of the island cores lie on the words
of the leaves, and the network has no table node at COPY. Its table entries are untwisted (Section 13: the table keys
have `d_f = 1`), and so are its read cups and caps (the mate law), so the node facts of the strands at the lifts
(`LiftedStrandInputs`) are those of the typed images (`liftedStrandInputs_route`, from
`LiftedLetters.liftedStrandInputs_of_typed`):

* the typed images of the kept entries are entries of the typed table of the route (`routeTypedTable_typed`), so they
  vanish off their strands where the typed table does, and they are forced up to their read layers (`D.forced`);
* the typed images of the read cups and caps are the read cups and caps of the typed words (`typedImage_readCup`,
  `typedImage_wordCapAt`), which vanish off the diagonal of their slots and are forced up to their reader layers;
* the permutations of the input and output words of a node are those of its expansion (`inPC_eq_wordPerm`,
  `outPC_eq_wordPerm`), and the leaves other than the occurrences carry the label `1` at their consistent labellings
  at the lifts (`top_eq_one_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The permutations of the words of a node -/

section Perms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The permutation of the input word of a node is that of the input word of its expansion.** -/
theorem inPC_eq_wordPerm (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) : EvenProg.inPC T X ws c = wordPerm T.σ E.1 := by
  unfold EvenProg.inPC
  rw [← EvenProg.inLettersC_spec X ws c hE]

/-- **The permutation of the output word of a node is that of the output word of its expansion.** -/
theorem outPC_eq_wordPerm (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) : EvenProg.outPC T X ws c = wordPerm T.σ E.2.1 := by
  unfold EvenProg.outPC
  rw [← outLettersC_spec X ws c hE]

end Perms

/-! ## The top labels of the leaves -/

section Tops

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]

variable (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)

include hreaders hB1 hact in
/-- **An untwisted node carries the label `1` at the lifts** where its typed image does at its consistent labellings. -/
theorem top_eq_one_of_typed (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (h : Expr.Untwisted T.σ e)
    (h1 : ∀ ℓT : Expr.Labels RT.Perms RT.readerCount (LiftedLetters.typedImage I ρ e h),
      RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e h) ℓT →
        RT.topLabel (LiftedLetters.typedImage I ρ e h) ℓT = 1)
    (ℓ : Expr.Labels RT.Perms R₀.readerCount e)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ e ℓ) :
    Expr.top e ℓ = 1 := by
  have hc' := (LiftedLetters.liftConsistentNode_iff_typed I laws R₀.readerCount hreaders B hB1 act hact ρ e h ℓ).mp
    hc
  rw [← LiftedLetters.top_typedImage I R₀.readerCount hreaders ρ e h ℓ, ← RT.topLabel_eq_top]
  exact h1 _ hc'

include I hreaders hB1 hact in
/-- **A reader layer carries the label `1` at the lifts.** -/
theorem top_readsOn_lift (ρ : H) (ls : List (Fin R₀.letters))
    (ℓ : Expr.Labels RT.Perms R₀.readerCount (readsOn (S := R₀.signature) ls))
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat B act R₀.readerCount ρ (readsOn ls) ℓ) :
    Expr.top (readsOn (S := R₀.signature) ls) ℓ = 1 := by
  refine top_eq_one_of_typed T I laws hreaders B hB1 act hact ρ (readsOn ls) (untwisted_readsOn T.σ ls) ?_ ℓ hc
  have key : ∀ (e' : OExpr RT.signature (T.word ls (leftLift T.σ ls ρ)) (T.word ls (leftLift T.σ ls ρ))),
      e' = readsOn (T.word ls (leftLift T.σ ls ρ)) → ∀ ℓT : Expr.Labels RT.Perms RT.readerCount e',
        RT.ConsistentNode laws e' ℓT → RT.topLabel e' ℓT = 1 := by
    intro e' he
    subst he
    exact readsOn_topLabel _
  exact key _ (typedImage_readsOn I ρ ls _)

end Tops

/-! ## The network at the lifts at the route -/

section Route

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (copyL : ℕ)

open Classical in
/-- **The entries of the network at the lifts** (for Lemma 10.6): the kept entries of the table (the leaves
on the words of the leaves) off the label `copyL` of COPY. -/
def liftTable (l : ℕ) (us vs : Word) : Option (OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)) :=
  if D.Keep l us vs ∧ l ≠ copyL then table l us vs else none

/-- **The expansion of the network at the lifts**: the untyped expansion of the route over its entries. -/
def liftX : CompressedExpansion (C.datum f conj).signature := C.routeExpansion f conj rail (D.liftTable copyL)

/-- An entry of the network at the lifts is a kept entry of the table off COPY. -/
theorem liftTable_some {l : ℕ} {us vs : Word} {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)}
    (h : D.liftTable copyL l us vs = some e₀) : table l us vs = some e₀ ∧ D.Keep l us vs ∧ l ≠ copyL := by
  unfold liftTable at h
  by_cases hk : D.Keep l us vs ∧ l ≠ copyL
  · rw [ite_eq_left hk] at h
    exact ⟨h, hk.1, hk.2⟩
  · rw [ite_eq_right hk] at h
    cases h


variable (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)

/-- **The node facts of the strands at the lifts at the route** (`LiftedStrandInputs`; Lemmas 14.36 and 14.37 at the
lifts): over the network at the lifts (`liftX`), with no strip label, the table clause and output read through the
typed images (`liftTabC`, `liftTabF`) and the coupon outputs at the lifts fitting those of the typed
datum (`hco`). The facts of the typed images of the table entries are those of the typed table of the route: they
vanish off their strands (`hV`, on the typed table), keep the selected parts off the summed letters (`hK`) and are
blind to the summed letters where their entries are (`hB`); the read cups and caps of the typed datum vanish off the
diagonal of their slots (`hcupL`, `hcapL` on the letters); the coupons carrying positions are untwisted (`hcarU`),
and so are the read cups and caps of the untyped datum (`hcupU`, `hcapRU`, `hcapU`, the mate law). -/
theorem liftedStrandInputs_route (hB1 : B 1 = 1)
    (act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms)
    (hact : ∀ g, act 1 g = g)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) =
      (C.datum f conj).readerCount a)
    (sm : Fin (C.datum f conj).letters → Bool) (smT : Fin (TD.datum f conj).letters → Bool)
    (hsm : ∀ l a, smT ((routeLifted TD f conj s).lo l a) = sm a)
    (couponOutT : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
      SelWord (TD.datum f conj))
    (couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel (C.datum f conj).readerCount → TSel (C.datum f conj).readerCount)
    (hco : ∀ ρ k g (tu : TSel (C.datum f conj).readerCount), TSel.letters tu = (C.datum f conj).signature.input k →
      couponOutT (I.coupon ρ k) g ((routeLifted TD f conj s).selWord (C.datum f conj).readerCount hreaders tu
        (leftLift (routeLifted TD f conj s).σ ((C.datum f conj).signature.input k) ρ)) =
      (routeLifted TD f conj s).selWord (C.datum f conj).readerCount hreaders (couponOutL ρ k g tu)
        (leftLift (routeLifted TD f conj s).σ ((C.datum f conj).signature.output k) ρ))
    (couponLettersL : ∀ ρ k g (tu : TSel (C.datum f conj).readerCount),
      TSel.letters tu = (C.datum f conj).signature.input k →
      TSel.letters (couponOutL ρ k g tu) = (C.datum f conj).signature.output k)
    (carriesT : Fin (TD.datum f conj).signature.coupons → Bool)
    (carries : Fin (C.datum f conj).signature.coupons → Bool)
    (couponLettersT : ∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
      (couponOutT k g su).letters = (TD.datum f conj).signature.output k)
    (couponSelT : CouponSelS laws smT couponOutT carriesT) (couponFlowT : CouponFlowS smT couponOutT)
    (hcar : ∀ ρ k, carriesT (I.coupon ρ k) = carries k)
    (hcarU : ∀ k, carries k = true →
      Expr.Untwisted (routeLifted TD f conj s).σ
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := (C.datum f conj).signature) k))
    (hV : ∀ l u v e', (D.tdX I hU railT).table l u v = some e' → Expr.VanishNodes laws carriesT e')
    (hK : ∀ l us vs e₀, table l us vs = some e₀ → D.Keep l us vs → l ≠ copyL → ∀ ρ h,
      KeepsSelS laws smT couponOutT (LiftedLetters.typedImage I ρ e₀ h))
    (hB : ∀ l us vs e₀, table l us vs = some e₀ → D.Keep l us vs → l ≠ copyL → Expr.SumBlind sm carries e₀ →
      ∀ ρ h, Expr.SumBlind smT carriesT (LiftedLetters.typedImage I ρ e₀ h))
    {tl : Letter → Equiv.Perm V → Letter} (hlo : ∀ x l, TD.lo (tl x l) = (routeLifted TD f conj s).lo l (C.lo x))
    (hmate : ∀ x, (routeLifted TD f conj s).σ (C.lo (dualLetter x)) = ((routeLifted TD f conj s).σ (C.lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) ((routeLifted TD f conj s).σ (C.lo x) * l) = dualLetter (tl x l))
    (hcup : ∀ ρ a, I.coupon ρ (datumCup (C.datum f conj) (C.lo a)) = datumCup (TD.datum f conj) (TD.lo (tl a ρ)))
    (hcap : ∀ ρ a, I.coupon ρ (datumCap (C.datum f conj) (C.lo a)) =
      datumCap (TD.datum f conj) (TD.lo (tl a (((routeLifted TD f conj s).σ (C.lo a))⁻¹ * ρ))))
    (hrailT : ∀ x l, railT (tl x l) = rail x)
    (hF : ∀ a, Forced (TD.datum f conj) laws
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (cups : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (cupRep 1))
    (hcupL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 →
      readCupT laws TD.lo (letterCupOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hF
        [a] p = 0)
    (hFc : ∀ a, Forced (TD.datum f conj) laws
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a))
    (caps : ∀ a, MapRep (TD.datum f conj).letterDim (TD.datum f conj).signatureMat
      (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) a) (capRep 1))
    (hcapL : ∀ a (p : ℕ → ℕ), p 0 ≠ p 1 →
      readCapT laws TD.lo (letterCapOf (R := TD.datum f conj) TD.lo (TD.lo_dual_datum (f := f) (conj := conj))) hFc
        [a] p = 0)
    (hcupU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w))
    (hcapRU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (readCap C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w))
    (hcapU : ∀ w, Expr.Untwisted (routeLifted TD f conj s).σ
      (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w))
    (ws : WordProgram) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
    (hr : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrT : ∀ a, (TD.datum f conj).readerCount a ≤ d) :
    (routeLifted TD f conj s).LiftedStrandInputs laws sm hreaders couponOutL (routeMat C f conj) B act (D.liftX copyL)
      ws (by exact letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)))
      (by exact letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail code hr carries
      (fun _ => false)
      (EvenProg.inPC (routeLifted TD f conj s) (D.liftX copyL) ws)
      (EvenProg.outPC (routeLifted TD f conj s) (D.liftX copyL) ws)
      ((routeLifted TD f conj s).liftTabC I laws hreaders (D.liftX copyL) ws (fun _ => false) couponOutT carriesT)
      ((routeLifted TD f conj s).liftTabF I laws hreaders (D.liftX copyL) ws couponOutL) := by
  have hXF : ∀ l us vs e₀, (D.liftX copyL).table l us vs = some e₀ → ∀ ρ h,
      ForcedR (TD.datum f conj) laws (LiftedLetters.typedImage I ρ e₀ h) := fun l us vs e₀ he ρ h =>
    LiftedLetters.forcedR_typedImage I laws B hB1 ρ e₀ h (D.forced l us vs e₀ (D.liftTable_some copyL he).1)
  have hcupF : ∀ (w : Word) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ
      (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w)),
      ForcedR (TD.datum f conj) laws (LiftedLetters.typedImage I ρ
        (readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w) h) :=
    fun w ρ h => LiftedLetters.forcedR_typedReadCup (R₀ := C.datum f conj) I laws hlo hmate hdual
    (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) hcup hF w ρ h
  have hcapF : ∀ (w : Word) (ρ : Equiv.Perm V) (h : Expr.Untwisted (routeLifted TD f conj s).σ
      (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w)),
      ForcedR (TD.datum f conj) laws (LiftedLetters.typedImage I ρ
        (wordCapAt C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) rail w)
        h) :=
    fun w ρ h => LiftedLetters.forcedR_typedWordCapAt (R₀ := C.datum f conj) I laws hlo hmate hdual
    (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) hcap hFc hrailT w ρ h
  refine LiftedLetters.liftedStrandInputs_of_typed (R₀ := C.datum f conj) (routeLifted TD f conj s) sm smT hsm I laws
    hreaders B hB1 act hact
    couponOutT couponOutL hco couponLettersL carriesT carries couponLettersT couponSelT couponFlowT hcar hcarU
    (D.liftX copyL) ws (fun _ => false) _ _ rail code hr hrT _ _
    (fun l us vs e₀ he => hU l us vs e₀ (D.liftTable_some copyL he).1) hXF
    (fun l us vs e₀ he ρ h => hK l us vs e₀ (D.liftTable_some copyL he).1 (D.liftTable_some copyL he).2.1
      (D.liftTable_some copyL he).2.2 ρ h)
    ?_
    (fun l us vs e₀ he _ hsb ρ h => hB l us vs e₀ (D.liftTable_some copyL he).1 (D.liftTable_some copyL he).2.1
      (D.liftTable_some copyL he).2.2 hsb ρ h)
    (fun _ hl => absurd hl Bool.false_ne_true)
    ?_ hcupU
    (fun w ρ h => LiftedLetters.vanishOffDiag_typedReadCup (R₀ := C.datum f conj) I laws hlo hmate hdual
      (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) code hrT hcup hF cups
      hcupL w ρ h)
    hcupF hcapRU
    (fun w _ ρ h => LiftedLetters.vanishOffDiag_typedReadCap (R₀ := C.datum f conj) I laws hlo hmate hdual
      (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) code hrT hcap hFc caps
      hcapL w ρ h)
    hcapU hcapF
    (fun c _ _ hE => inPC_eq_wordPerm (routeLifted TD f conj s) (D.liftX copyL) ws c hE)
    (fun c _ _ hE => outPC_eq_wordPerm (routeLifted TD f conj s) (D.liftX copyL) ws c hE) ?_
  · -- the typed images of the kept entries vanish off their strands
    intro l us vs e₀ he _ ρ h
    obtain ⟨he', hk, -⟩ := D.liftTable_some copyL he
    have key := routeTypedTable_typed (I := I) (hU := hU) (keep := D.Keep) D.datumWords D.closed ρ l us vs e₀ he' hk h
    obtain ⟨e'', he'', hσ⟩ := Option.map_eq_some_iff.mp key
    exact vanishNodes_of_sigma laws carriesT (Prod.mk.inj hσ).1 (hV l _ _ e'' he'')
  · -- the read cups of the network keep the selected parts off the summed letters
    intro W e₀ he
    simp only [liftX, EvenDatumCore.routeExpansion, datumExpansionAt] at he
    obtain rfl := Option.some.inj he
    exact ⟨hcupU W, fun ρ => LiftedLetters.keepsSelS_typedReadCup (R₀ := C.datum f conj) I laws hlo hmate hdual
      (C.lo_dual_datum (f := f) (conj := conj)) (TD.lo_dual_datum (f := f) (conj := conj)) hcup smT couponLettersT W ρ
      (hcupU W)⟩
  · -- the leaves other than the occurrences carry the label `1`
    intro c hleaf hocc E ps hE ρ ℓ hc
    cases c with
    | occ k => exact absurd rfl (hocc k)
    | read a =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact hc
    | identity w =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact hc
    | select ls =>
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact top_readsOn_lift (routeLifted TD f conj s) I laws hreaders B hB1 act hact ρ ls ℓ hc
    | table l s₁ t₁ =>
        obtain ⟨e₀, he, rfl, rfl⟩ := LiftedLetters.expandVars_table_inv hE
        have hU' := hU l _ _ e₀ (D.liftTable_some copyL he).1
        exact top_eq_one_of_typed (routeLifted TD f conj s) I laws hreaders B hB1 act hact ρ e₀ hU'
          (fun ℓT hcT => forcedR_topLabel _ (hXF l _ _ e₀ he ρ hU') ℓT hcT) ℓ hc
    | cup w =>
        simp only [CExpr.expandVars, liftX, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact top_eq_one_of_typed (routeLifted TD f conj s) I laws hreaders B hB1 act hact ρ _ (hcupU _)
          (fun ℓT hcT => forcedR_topLabel _ (hcupF _ ρ _) ℓT hcT) ℓ hc
    | cap w =>
        simp only [CExpr.expandVars, liftX, EvenDatumCore.routeExpansion, datumExpansionAt, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        exact top_eq_one_of_typed (routeLifted TD f conj s) I laws hreaders B hB1 act hact ρ _ (hcapU _)
          (fun ℓT hcT => forcedR_topLabel _ (hcapF _ ρ _) ℓT hcT) ℓ hc
    | comp _ _ => exact hleaf.elim
    | tensor _ _ => exact hleaf.elim

end RouteIslandC

end Route

end SymPlGH.Record.Direct
