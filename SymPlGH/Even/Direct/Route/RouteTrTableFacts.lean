module

public import SymPlGH.Even.Direct.Route.RouteTrTupleFacts
public import SymPlGH.Even.Direct.Route.RouteTermLeafRoute
public import SymPlGH.Even.Direct.Route.RouteTransportRowsRoute
public import SymPlGH.Even.Direct.RouteCore.RouteCoreWalkR
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkCapInputs
public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.Route.RouteVisitLeafOut
public import SymPlGH.Even.Direct.TermCombRoot
public import SymPlGH.Even.Direct.Route.RouteRuleTRoute

/-!
# The visit and the selections of a transport visit of the walk at the tuples of the domain

Section 14, Lemmas 14.36 and 14.37, at the lifts of the letters.

At a transport visit of the walk, where the condition of the walk holds at every tuple of the domain, the key of the
table has a single reference address with the slot of its new current at every tuple (`routeQt_transportToken`), the
input and the output of the transport have the typed letters of the source and target port words
(`routeTransport_typedLetters`), the output handle reads only the oracle values at the offset of the visit
(`routeTransport_den_congr`, `routeTransport_htw`), the input of the table is its input oracle value
(`rowVisits_inputCT_table_of_flowIL`), and the reader layers of the input and the output combine
(`routeTransport_readsAndLetters`). Together these are the visit and the selections of the transport
(`routeTrTupleFacts_of_table`), with the word of the visit and its two selection equations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

section LeafRoute

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hpos : ∀ a, 0 < readers a) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
  (hκ : ∀ i u, TypesNode T lo st tw P i u → TypesNode T lo st tw P i (κ i))
  (hΓ : ∀ j h, pv j h ∈ Γ) (hpvr : ∀ j h, (pv j h).right = tw h)
  (hpv4 : ∀ h, Comm4 hτ hq hop fun j => pv j h) (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label)
  (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
variable {laws : RT.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters) (hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a))
  (rail : Letter → Bool) (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (stripL : ℕ → Bool) (inProgram outP : CExpr R₀.signature → H) (hrL : ∀ a, readers a ≤ d)
  (wp : CExpr R₀.signature → List ℕ)
include hreaders in
/-- **At a transport table the key has a single reference address and the slot of its new current**
(Lemma 14.37): when the condition of the walk holds at every tuple of the domain `Dz` at a common offset,
the input oracle value is a reference at one address with a member `g z` at every tuple, and the slot of the new current
read at the turns of the oracle is `m z`. -/
theorem routeQt_transportToken [RT.PrincipalReaders]
    (hd' : ∀ a, loT (dualLetter a) = RT.dual (loT a)) {loN : ℕ → Letter → Fin RT.letters}
    {tp : Letter → ℕ → Fin RT.signature.coupons} {tin : ∀ x M, RT.signature.input (tp x M) = [loN M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), loN M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [loN N y, loN (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} (natural : ∀ x, Q x → ∀ N, RT.NaturalCoupon laws (tp x N))
    (htrans : ∀ (s t : ℕ × Bool) (e : OExpr R₀.signature ((portWordAt ws s).map lo₀) ((portWordAt ws t).map lo₀)),
      table₀ trLabel (portWordAt ws s) (portWordAt ws t) = some e → ∀ (ρ : H) (hU : Expr.Untwisted T.σ e) (i : ℕ)
        (fb : Bool), pw (eraseDecorated PT) i (!fb) =
          typedWordAt T lo₀ tl (portWordAt ws s) (leftLift T.σ ((portWordAt ws s).map lo₀) ρ) →
        TransportNodeT loT hd' PT loN cl tr tp tin tout capG Q i (!fb) ⟨_, _, LiftedLetters.typedImage I ρ e hU⟩)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g)
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt lo₀ hd₀ rail table₀) (letterCupOf lo₀ hd₀) ws c)
    (htabU : ∀ l u v e, table₀ l u v = some e → Expr.Untwisted T.σ e)
    {Z : Type} (Dz : Z → Prop) (z₀ : Z) (hz₀ : Dz z₀)
    (Dr : Z → DecoReading RT) (Or Ir : Z → ℕ → DecoSel RT RT.Perms)
    (a b : ℕ × Bool) (ρ : H) (off : ℕ) (y : Z → List (Fin d))
    (hIr : ∀ z, Dz z → ∀ i g fb, Ir z₀ off = .ref i g fb → ∃ g', Ir z off = .ref i g' fb)
    (hQ : ∀ z, Dz z → routeQt T readers act PT (Dr z) lo₀ hd₀ rail table₀ ws trLabel hr code A loT tl hrL wp
      (laws := laws) (mat := mat) (Or z) (Ir z) (.table trLabel a b) (y z) off ρ) :
    ∃ (e : OExpr R₀.signature ((portWordAt ws a).map lo₀) ((portWordAt ws b).map lo₀)),
      table₀ trLabel (portWordAt ws a) (portWordAt ws b) = some e ∧ Expr.Untwisted T.σ e ∧
      OracleShapeT T lo₀ tl ws PT trLabel (fun _ => false) (Ir z₀) (.table trLabel a b) ρ off (Or z₀ off) ∧
      ∃ (i : ℕ) (fb : Bool) (g : Z → RT.Perms) (m : Z → Σ a, Fin (RT.readerCount a)),
        (∀ z, Dz z → Ir z off = .ref i (g z) fb) ∧
        (∀ z, Dz z → slotSel (cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast
            (lastCur (pw (eraseDecorated PT) i (!fb)))))
          (selTurns hr (DecoSel.den PT (Dr z) (Or z off))) = [m z]) := by
  classical
  obtain ⟨e, he⟩ := routeQt_table_entry (h := hQ z₀ hz₀) ..
  have hU := htabU _ _ _ e he
  have hsh := ((hQ z₀ hz₀).2 trivial (fun q h => by cases h)).2
  obtain ⟨i, g₀, fb, hI₀, hpw⟩ := hsh.2 rfl
  have hT := htrans a b e he ρ hU i fb hpw
  let C := cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast
    (lastCur (pw (eraseDecorated PT) i (!fb))))
  have keys (z : Z) (hz : Dz z) : ∃ x : Fin (RT.readerCount C),
      slotSel C (selTurns hr (DecoSel.den PT (Dr z) (Or z off))) = [⟨C, x⟩] := by
    obtain ⟨ℓ', -, hv⟩ := routeQt_table_readVals (hreaders := hreaders) (I := I) (hA1 := hA1) (hact := hact)
      (hwp := hwp) (h := hQ z hz) (e := e) (hU := hU) (he := he) ..
    exact slotSel_transportNodeT loT hd' PT loN cl tr tp tin tout capG natural hT ℓ' _ hv
  let g (z : Z) := if hz : Dz z then (hIr z hz i g₀ fb hI₀).choose else g₀
  let m (z : Z) : Σ a, Fin (RT.readerCount a) :=
    ⟨C, if hz : Dz z then (keys z hz).choose else (keys z₀ hz₀).choose⟩
  refine ⟨e, he, hU, hsh, i, fb, g, m, ?_, ?_⟩
  · intro z hz
    dsimp only [g]
    rw [dite_eq_left hz]
    exact (hIr z hz i g₀ fb hI₀).choose_spec
  · intro z hz
    dsimp only [m]
    rw [dite_eq_left hz]
    exact (keys z hz).choose_spec

end LeafRoute
end SymPlGH.Record.Direct

end

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {P : DecoProgram}
  {cl : ℕ → Fin RT.letters} {tr : Letter → ℕ → ℕ} {trLabel : ℕ}

/-- **The input and the output of a transport have the typed letters of its port words** (Lemma 14.37): the
endpoints of the transport node at the key, the output with the travelling letters and the new current. -/
theorem routeTransport_typedLetters
    {hd' : ∀ a, loT (dualLetter a) = RT.dual (loT a)} {loN : ℕ → Letter → Fin RT.letters}
    {tp : Letter → ℕ → Fin RT.signature.coupons} {tin : ∀ x M, RT.signature.input (tp x M) = [loN M x, cl M]}
    {tout : ∀ x M, RT.signature.output (tp x M) = [cl (tr x M), loN M x]}
    {capG : ∀ (N : ℕ) (y : Letter), OExpr RT.signature [loN N y, loN (tr y N) (dualLetter y)] []}
    {Q : Letter → Prop} {i : ℕ} {fb : Bool} {g : RT.Perms}
    {Dr : DecoReading RT} {Or Ir : ℕ → DecoSel RT RT.Perms} {a b : ℕ × Bool} {off : ℕ}
    {σ : DecoSel RT RT.Perms} {v : List (Fin R₀.letters)} {lu lv : H} {w : Word}
    {e : OExpr RT.signature (T.word (w.map lo) lu) (T.word v lv)}
    {m : Σ a, Fin (RT.readerCount a)} {d : ℕ} {τ : List (Fin d)}
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hDlo : ∀ x, Dr.lo x = loT x)
    (hpw : pw (eraseDecorated P) i (!fb) = typedWordAt T lo tl w lu)
    (hT : TransportNodeT loT hd' P loN cl tr tp tin tout capG Q i (!fb) ⟨_, _, e⟩)
    (hin : InputCT (R₀ := R₀) P Dr trLabel Or Ir (.table trLabel a b) off 1 σ)
    (hIr : Ir off = .ref i g fb)
    (hslot : slotSel (cl (trW tr (pw (eraseDecorated P) i (!fb)).dropLast
        (lastCur (pw (eraseDecorated P) i (!fb))))) τ = [m]) :
    SelWord.letters (DecoSel.den P Dr σ) = T.word (w.map lo) lu ∧
      SelWord.letters (m :: (DecoSel.den P Dr (.ref i g fb)).dropLast) = T.word v lv := by
  have hi : SelWord.letters (DecoSel.den P Dr (.ref i g fb)) = T.word (w.map lo) lu := by
    have hp := hpw
    rw [pw_erase, Bool.not_not] at hp
    rw [letters_den_ref, hp, show Dr.lo = loT from funext hDlo]
    exact map_typedWordAt T lo tl loT hlo _ _
  refine ⟨(congrArg SelWord.letters (den_ref_of_inputCT P Dr trLabel Or Ir a b off σ hin hIr)).symm.trans hi, ?_⟩
  have hm := fst_of_slotSel_eq hslot
  obtain ⟨Y, N, hp, -, he, -⟩ := hT
  have hi' : foldWord loN tr Y N ++ [cl N] = T.word (w.map lo) lu := congrArg Sigma.fst he
  have ho' : cl (trW tr Y N) :: foldWord loN tr Y N = T.word v lv := congrArg (fun x => x.2.1) he
  rw [hp, List.dropLast_concat, lastCur_snoc] at hm
  change m.1 :: List.map Sigma.fst (DecoSel.den P Dr (.ref i g fb)).dropLast = _
  rw [hm, List.map_dropLast, show List.map Sigma.fst (DecoSel.den P Dr (.ref i g fb)) = _ from hi,
    ← hi', List.dropLast_concat, ho']

end SymPlGH.Record.Direct

end

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  NoDupRef ntok)
variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (lo₀ : Letter → Fin R₀.letters)
  (table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀)))
  (ws : WordProgram) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (cl : ℕ → Fin RT.letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers) (code : RT.Perms ↪ Fin d)
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **The output handle at a transport reads only the oracle values at its offset** (Lemma 14.37): it depends on the
input only through its untyped selection. -/
theorem routeTransport_den_congr (Or Ir Or₀ Ir₀ : ℕ → DecoSel RT RT.Perms)
    (a b : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ : H) (σ σ₀ : (AL).Sel)
    (hO : DecoSel.den PT DT (Or off) = DecoSel.den PT DT (Or₀ off))
    (hI : Ir off = Ir₀ off) (hd : (AL).den σ = (AL).den σ₀) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir (.table trLabel a b) y off ρ σ) =
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or₀ Ir₀ (.table trLabel a b) y off ρ σ₀) := by
  have hmo (O J : ℕ → DecoSel RT RT.Perms) (s : DecoSel RT RT.Perms) :
      (memoHoutS (R₀ := R₀) laws T I lo₀ table₀ ws PT DT couponOut cl tr trLabel hr O J
          (.table trLabel a b) ρ off s : DecoSel RT RT.Perms) = match J off with
        | .ref i _ fb => trOutB (decoAlg PT DT) (cl (trW tr (pw (eraseDecorated PT) i (!fb)).dropLast
            (lastCur (pw (eraseDecorated PT) i (!fb))))) (pw (eraseDecorated PT) i (!fb)).dropLast.length
            (selTurns hr (DecoSel.den PT DT (O off))) s
        | _ => s := ite_eq_left rfl
  rw [den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code Or Ir (c := .table trLabel a b) trivial y off ρ,
      den_tdHoutL_word T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
        couponOutL code Or₀ Ir₀ (c := .table trLabel a b) trivial y off ρ, hmo, hmo, hI, hO]
  cases Ir₀ off with
  | ref i g fb =>
    change untypeSel readers un hun ((decoAlg PT DT).den (trOutB _ _ _ _ σ.1)) =
      untypeSel readers un hun ((decoAlg PT DT).den (trOutB _ _ _ _ σ₀.1))
    unfold trOutB
    rw [(decoAlg PT DT).den_cat, (decoAlg PT DT).den_cat, (decoAlg PT DT).den_take _ σ.1,
      (decoAlg PT DT).den_take _ σ₀.1,
      untypeSel_append, untypeSel_append, untypeSel_take, untypeSel_take]
    change untypeSel readers un hun ((decoAlg PT DT).den σ.1) =
        untypeSel readers un hun ((decoAlg PT DT).den σ₀.1) at hd
    rw [hd]
  | _ => exact hd

/-- **The output handle at a transport is that of the walk with retyping** (Lemmas 14.24 and 14.37): at the same
oracle values at the offset. -/
theorem routeTransport_htw (hact1 : ∀ g, act 1 g = g)
    (hmul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hrtD : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      untypeSel readers un hun (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        untypeSel readers un hun (DecoSel.den PT DT σ))
    (stripL : ℕ → Bool) (Or Ir Or₀ Ir₀ : ℕ → DecoSel RT RT.Perms)
    (a b : ℕ × Bool) (y : List (Fin d)) (off : ℕ) (ρ l : H) (σ : (AL).Sel)
    (hO : DecoSel.den PT DT (Or off) = DecoSel.den PT DT (Or₀ off))
    (hI : Ir off = Ir₀ off) :
    (AL).den (tdHoutL (laws := laws) T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
        trLabel hr couponOutL code Or Ir (.table trLabel a b) y off ρ ((AL).move 1 l σ)) =
    (AL).den (tdHoutLR laws T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel
        hr
        couponOutL code lo P stripL Or₀ Ir₀ (.table trLabel a b) y off ρ σ) := by
  have hst : isStripT stripL trLabel (CExpr.table (S := R₀.signature) trLabel a b) = false := by simp [isStripT]
  unfold tdHoutLR
  rw [tdHoutLS_of_not T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr trLabel hr
    couponOutL code stripL Or₀ Ir₀ hst]
  apply routeTransport_den_congr T readers hreaders un hun act PT DT hunlo hS hcons I lo₀ table₀ ws couponOut cl tr
    trLabel hr couponOutL code Or Ir Or₀ Ir₀ a b y off ρ _ _ hO hI
  have hm : (AL).move 1 l σ = σ :=
    Subtype.ext (move_one_liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons hmul l σ)
  rw [hm, den_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtD]

end SymPlGH.Record.Direct

end

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Caps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {readers : Fin R₀.letters → ℕ} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {ws : WordProgram}
  {mv : RT.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) →
    List (Σ a : Fin R₀.letters, Fin (readers a))}
  {Z : Type} {AL : Z → LiftSelAlg R₀.letters readers RT.Perms H mv}
  {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel}
  {carries : Fin R₀.signature.coupons → Bool} {isIslandC : CExpr R₀.signature → Bool} {z : Z}
  {C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (AL z).Sel → Prop}
  {C' : CExpr R₀.signature → List (Fin d) → ℕ → H → (AL z).Sel → Prop} {lift : Fin R₀.letters → H}

/-- **The input of a transport table reached by the walk is its input oracle value** (Lemmas 14.36 and 14.37): from the
flow condition at a visit, at any turn oracle with the same input oracle. -/
theorem rowVisits_inputCT_table_of_flowIL (PT : DecoProgram) (DT : DecoReading RT) (trLabel : ℕ)
    (tm : (AL z).Sel → DecoSel RT RT.Perms) {Or Or' Ir : ℕ → DecoSel RT RT.Perms}
    (hinC : ∀ f g, inProgram (.comp f g) = inProgram f) (hinT : ∀ f g, inProgram (.tensor f g) = inProgram g * inProgram f)
    (hact1 : ∀ t, act t 1 = 1)
    (take_move : ∀ k g l σ, (AL z).take k ((AL z).move g l σ) = (AL z).move g l ((AL z).take k σ))
    (drop_move : ∀ k g l σ, (AL z).drop k ((AL z).move g l σ) =
      (AL z).move g (wordPerm lift ((((AL z).den σ).take k).map Sigma.fst) * l) ((AL z).drop k σ))
    (move_move_lift : ∀ a b l l' σ, (AL z).move a l' ((AL z).move b l σ) = (AL z).move (a * act (l'⁻¹ * l) b) l' σ)
    (hact' : ∀ g, act 1 g = g)
    (hrel : ∀ (f g : CExpr R₀.signature) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : RT.Perms) (t : H)
      (σ : (AL z).Sel), isIslandC (.comp f g) = false → occReadNode carries f g = false →
      EvenProg.FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
      (AL z).move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ
        ((AL z).move h (permLift (inProgram f) ρ) σ)) =
        outOL code act inProgram outP ws (AL z) (HoutL z) f (y.take (nVars f)) off ρ ((AL z).move h (permLift (inProgram f) ρ) σ))
    {v₀ : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d} {h₀ : RT.Perms} {s₀ : H} {σ₀ : (AL z).Sel}
    (hmv₀ : (AL z).move h₀ (permLift (inProgram v₀.node) v₀.ρ) σ₀ = v₀.σ z)
    (hfl₀ : EvenProg.FlowIL code act inProgram outP ws (AL z) (HoutL z) carries isIslandC C C' lift v₀.node (v₀.y z) v₀.off
      v₀.ρ h₀ s₀ σ₀)
    (hC : ∀ a b y' off ρ h t σ, C (.table trLabel a b) y' off ρ h t σ →
      InputCT (R₀ := R₀) PT DT trLabel Or Ir (.table trLabel a b) off 1
        (tm ((AL z).move h (permLift (inProgram (.table trLabel a b)) ρ) σ)))
    {v : RowVisit R₀.signature H Z (fun z => (AL z).Sel) d}
    (hv : RowVisits code act inProgram outP ws AL HoutL carries isIslandC v₀ v) {a b : ℕ × Bool}
    (hn : v.node = .table trLabel a b) :
    InputCT (R₀ := R₀) PT DT trLabel Or' Ir (.table trLabel a b) v.off 1 (tm (v.σ z)) := by
  obtain ⟨h, s, σ, hmv, hfl⟩ := EvenProg.rowVisits_flowIL hinC hinT hact1 take_move drop_move move_move_lift hact'
    hrel hmv₀ hfl₀ hv
  rw [hn] at hmv hfl
  rw [← hmv]
  exact hC a b _ _ _ _ _ _ hfl

end Caps
end SymPlGH.Record.Direct

end

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity.Structured

section Walk

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)



set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The oracle at the cast tuples of a context. -/
local notation "𝕆" x => routeO C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)
  (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
  (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
    (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k)
  (hact1 : ∀ t, act t 1 = 1)

include hcount hτ hΦall hτΦ couponLetters hact1 in
/-- **The reader layers of the leaves of the walk of the text combine** (Lemmas 14.35, 14.36 and 14.37): a leaf
reached from the root at the cast tuples is a leaf reached at the tuples of the text (`RowVisitsAt.exists_comap`),
whose input selection and the output of whose handle there have the letters of its input and output words at positions
whose codes combine (`routeVisit_posCodeIn`, `routeVisit_posCodeLeafOut`), read through the cast. -/
theorem routeTransport_readsAndLetters (S : CouponSignature (C₀.datum f conj).letters) :
    ∀ x (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d) (q' : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v q' →
        IsLeafC v.node → ∀ {E : Σ u v, OExpr (C₀.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars X (RW x).ws v.node = some (E, ps) →
          (∀ z, (𝔻 x) z → TSel.letters (((𝔸 x) z).den (v.σ z)) = E.1) ∧
        (∀ z, (𝔻 x) z → TSel.letters (((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z))) = E.2.1) ∧
        ReadsCombine (routeLiftedU C f conj s C₀) S hreaders hpos hq op (𝔻 x) (fun z => ((𝔸 x) z).den (v.σ z)) E.1
              (leftLift (routeLiftedU C f conj s C₀).σ E.1 v.ρ) ∧
            ReadsCombine (routeLiftedU C f conj s C₀) S hreaders hpos hq op (𝔻 x)
              (fun z => ((𝔸 x) z).den ((ℍ x) z v.node (v.y z) v.off v.ρ (v.σ z))) E.2.1
              (leftLift (routeLiftedU C f conj s C₀).σ E.2.1 v.ρ) := by
  intro x v q' hv hlf E ps hE
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  have hin := (routeVisit_posCodeIn (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := S) hv₁.row_visits hE)
  have hout := (routeVisit_posCodeLeafOut (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := S) hv₁.row_visits hlf hE)
  exact ⟨fun z dz => hin.1 _ dz, fun z dz => hout.1 _ dz,
    fun z₁ z₂ z₃ d₁ d₂ d₃ j => hin.2 _ _ _ d₁ d₂ d₃ j, fun z₁ z₂ z₃ d₁ d₂ d₃ j => hout.2 _ _ _ d₁ d₂ d₃ j⟩

end Walk

end SymPlGH.Record.Direct

end

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (selReadsLabelsOn)

section Route

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
/-- The typing of the route. -/
local notation "𝐑" => routeTyping X
set_option hygiene false in
/-- The section of the field of the letters of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
/-- The conjugation of the field of the letters of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
/-- The untyped datum of the route. -/
local notation "𝐓₀" => (routeDatumAt X (routeTyping X)).datum (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The coupons of the route. -/
local notation "𝐇" => routeCouponsAt X (routeTyping X)
set_option hygiene false in
/-- The key data of the route. -/
local notation "𝛋" => routeKeyData X (routeTyping X)


set_option hygiene false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
local notation "TDt" => routeTD X 𝐑
local notation "sT" => routePerm X
local notation "RtD" => (routeTD X 𝐑).datum 𝐟 𝐜
local notation "RtH" => Equiv.Perm (ClassVariant D DL DR C)
local notation "RtS" => routeLiftedU TDt 𝐟 𝐜 sT (routeDatumAt X 𝐑)
local notation "RtL" => (routeDatumAt X 𝐑).lo
local notation "RtY" => routeTypedLetter 𝛋.names sT
local notation "RtC" => stateCl TDt sT (RouteCurTD X) (routeM₀ X)
local notation "RtTr" => stateTrT 𝛋 sT (RouteCurTD X) (routeM₀ X)
local notation "RtB" => (routeTable X 𝐑).transportLabel
local notation "RtT" => (routeTableSide X).table
local notation "RtP" => typedDecoProgram RtS RtL RtY P
local notation "RtU" x:max => ((portWordAt ws x).map RtL)
local notation "RtV" x:max => leftLift (RtS).σ (RtU x) ρ
local notation "RtZ" => Fin N → Fin qw
local notation "RtA" z:max h:max => liftSelTyped RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z h)

/-- **The visit and the selections of a transport visit at the tuples of the domain** (Lemmas 14.36 and 14.37): at a
transport table visited by the walk where the condition of the walk holds at the tuples of the
domain, the facts of `RouteTrTupleFacts` at the given oracles, with the word of the visit and the selected input and
output words of the bent strip at every tuple of the domain. -/
theorem routeTrTupleFacts_of_table
    [((routeTD X 𝐑).datum 𝐟 𝐜).PrincipalReaders]
    (I : (RtS).CouponImage (routeMat (routeDatumAt X 𝐑) 𝐟 𝐜))
    (hI : I.coupon = routeTypedCoupon (routeTypedCouponsOf X 𝐑))
    (A : RtH → Matrix (RtD).Reg (RtD).Reg (routeLetters X).K.K)
    (act : RtH → (RtD).Perms → (RtD).Perms)
    (readers : Fin (𝐓₀).letters → ℕ)
    (hreaders : ∀ l a, (RtD).readerCount ((RtS).lo l a) = readers a)
    (un : Fin (RtD).letters → Fin (𝐓₀).letters)
    (hun : ∀ x, (RtD).readerCount x = readers (un x))
    (hunlo : ∀ l a, un ((RtS).lo l a) = a)
    (hS : (RtS).ActsOnSorts readers hreaders act)
    (hpos : ∀ a, 0 < readers a)
    (S' : CouponSignature (𝐓₀).letters)
    {dl : ℕ} (hrd : ∀ a, (RtD).readerCount a ≤ dl) (hrL : ∀ a, readers a ≤ dl)
    (code : (RtD).Perms ↪ Fin dl)
    (couponOut : Fin (RtD).signature.coupons → (RtD).Perms → SelWord RtD → SelWord RtD)
    (couponOutL : RtH → Fin (𝐓₀).signature.coupons → (RtD).Perms → TSel readers → TSel readers)
    (hA1 : A 1 = 1) (hact : ∀ g, act 1 g = g) (hmul : ∀ t a b, act t (a * b) = act t a * act t b)
    (hlo : ∀ x l, (TDt).lo (RtY x l) = (RtS).lo l (RtL x))
    (P : DecoProgram) (ws : WordProgram) (wp : CExpr (𝐓₀).signature → List ℕ)
    (hd₀ : ∀ a, RtL (dualLetter a) = (𝐓₀).dual (RtL a))
    (hwp : ∀ c, IsWordNode c → wp c = turnCoords (datumExpansionAt RtL hd₀ (routeRail X) RtT)
        (letterCupOf (R := 𝐓₀) RtL hd₀) ws c)
    (htabU : ∀ l u v e, RtT l u v = some e → Expr.Untwisted (RtS).σ e)
    {N qw : ℕ} (Dz : (RtZ) → Prop) (z₀ : RtZ) (hz₀ : Dz z₀)
    (op : Fin qw → Fin qw → Fin qw → Fin qw) (hq : (RtD).slotWidth ≤ qw)
    (Dr : (RtZ) → DecoReading RtD)
    (hDs : ∀ z, Dz z → ∀ g t, (((Dr z).selOf g (DecoLetter.dual t)).2 : ℕ) = ((Dr z).selOf g t).2)
    (hDlo : ∀ z, Dz z → ∀ x, (Dr z).lo x = (TDt).lo x)
    (hcons : ∀ z, Dz z → ∀ a g fb, SelWord.letters (DecoSel.den RtP (Dr z) (.ref a g fb)) =
      (RtS).word ((SelWord.letters (DecoSel.den RtP (Dr z) (.ref a g fb))).map un) (refLift RtS un RtP (Dr z) a fb))
    (fr : (RtZ) → WFrame (LiftSt RtH (RtD).Perms) (List (Tok RtD × (RtH × RtH))))
    (lift ρ : RtH) (hl : ρ = lift)
    (a b : ℕ × Bool) (off : ℕ) (y : (RtZ) → List (Fin dl))
    (hoff : ∀ z, Dz z → (fr z).2.2.2.1 = off)
    (Or Ir Or₀ : (RtZ) → ℕ → DecoSel RtD (RtD).Perms)
    (hO : ∀ z, Dz z → DecoSel.den RtP (Dr z) (Or z off) = DecoSel.den RtP (Dr z) (Or₀ z off))
    (href : ∀ z, Dz z → ∀ i g fb, Ir z₀ off = .ref i g fb → ∃ g', Ir z off = .ref i g' fb)
    (hQ : ∀ z, Dz z → routeQt RtS readers act RtP (Dr z) RtL hd₀ (routeRail X) RtT ws RtB hrd code A (TDt).lo RtY hrL wp
        (laws := routeTD_laws X 𝐑) (mat := routeMat (routeDatumAt X 𝐑) 𝐟 𝐜) (Or₀ z) (Ir z) (.table RtB a b) (y z) off ρ)
    (vσ : ∀ z (hz : Dz z), (RtA z hz).Sel)
    (hin : ∀ z (hz : Dz z), InputCT (R₀ := 𝐓₀) RtP (Dr z) RtB (Or z) (Ir z) (.table RtB a b) off 1 (vσ z hz).1)
    (tu tw : (RtZ) → TSel readers)
    (htu : ∀ z (hz : Dz z), (RtA z hz).den (vσ z hz) = tu z)
    (htw : ∀ z (hz : Dz z), (RtA z hz).den
      (tdHoutL (laws := routeTD_laws X 𝐑) RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)
        I RtL RtT ws couponOut RtC RtTr RtB hrd couponOutL code (Or z) (Ir z) (.table RtB a b)
        (y z) off ρ ((RtA z hz).move 1 1 (vσ z hz))) = tw z)
    (hletU : ∀ z, Dz z → TSel.letters (tu z) = RtU a)
    (hletV : ∀ z, Dz z → TSel.letters (tw z) = RtU b)
    (hpu : ReadsCombine RtS S' hreaders hpos hq op Dz tu (RtU a) (RtV a))
    (hpv : ReadsCombine RtS S' hreaders hpos hq op Dz tw (RtU b) (RtV b)) :
    ∃ F : RouteTrTupleFacts (X := X) (Dz := Dz) (op := op) (dl := dl) (P' := RtP) (Dr := Dr) (T' := RtS)
        (hreaders' := hreaders) (un' := un) (hun' := hun) (act' := act) (hunlo' := hunlo) (hS' := hS)
        (hcons' := hcons) (lift := lift) (fr := fr) (hrd := hrd) (hq := hq) (S' := S') (hpos := hpos) (trLabel := RtB),
      F.Or = Or ∧ F.Ir = Ir ∧ pw (eraseDecorated RtP) F.i (!F.fb) = routeTW (C₀ := routeDatumAt X 𝐑) TDt sT 𝐟 𝐜 ws a ρ ∧
      ∀ z, Dz z →
        (RtS).selWord readers hreaders (tu z) (RtV a) = DecoSel.den RtP (Dr z) (.ref F.i (F.g z) F.fb) ∧
        (RtS).selWord readers hreaders (tw z) (RtV b) =
          F.m z :: (DecoSel.den RtP (Dr z) (.ref F.i (F.g z) F.fb)).dropLast := by
  obtain ⟨e, he, hU, hsh, i, fb, g, m, hIr, hslot⟩ :=
    routeQt_transportToken (T := RtS) (R₀ := 𝐓₀) (A := A) (act := act) (hreaders := hreaders)
      RtL RtY (TDt).lo P I RtL hd₀ (routeRail X) RtT ws RtC RtTr RtB hrd code hrL wp
      (TDt).lo_dual_datum (routeTransportRows_natural X)
      (fun a b e he ρ hU i fb hpw => routeTransportNodeT X I hI ws RtP a b e he ρ hU i fb hpw)
      hA1 hact hwp htabU Dz z₀ hz₀ Dr Or₀ Ir a b ρ off y href hQ
  have hpw := routeTransport_hpw_of_shape (R₀ := 𝐓₀) RtS RtL RtY ws RtP RtB (fun _ => false)
    (Ir z₀) hsh (hIr z₀ hz₀)
  have hT := routeTransportNodeT X I hI ws RtP a b e he ρ hU i fb hpw
  have hs (z) (hz : Dz z) := hslot z hz
  have hw (z) (hz : Dz z) := routeTransport_typedLetters (e := LiftedLetters.typedImage I ρ e hU)
    hlo (hDlo z hz) hpw hT (hin z hz) (hIr z hz) (hs z hz)
  have hso (z) (hz : Dz z) : slotSel (RtC (trW RtTr (pw (eraseDecorated RtP) i (!fb)).dropLast
      (lastCur (pw (eraseDecorated RtP) i (!fb))))) (selTurns hrd (DecoSel.den RtP (Dr z) (Or z off))) = [m z] := by
    rw [hO z hz]
    exact hslot z hz
  refine ⟨{ l := ρ, hl := hl, i := i, fb := fb, wsT := ws, a := a, b := b, eT := e, he := he, hU := hU
            isStrip := fun _ => false
            hDs := hDs, hDlo := hDlo, g := g, m := m, Or := Or, Ir := Ir
            hIr := fun z hz => by rw [hoff z hz]; exact hIr z hz
            z₀ := z₀, hz₀ := hz₀, σt := Or₀ z₀ off
            hsh := by rw [hoff z₀ hz₀]; exact hsh
            hslot := fun z hz => by rw [hoff z hz]; exact hso z hz
            vσ := vσ, s₁ := a, t₁ := b
            hin := fun z hz => by rw [hoff z hz]; exact hin z hz
            u₁ := RtU a, l₁ := RtV a, tu := tu, htu := htu, hletU := hletU
            hletT := fun z hz => (hw z hz).1
            hpu := hpu, I' := I, lo₀ := RtL, table₀ := RtT, ws := ws, couponOut' := couponOut
            couponOutL := couponOutL, code' := code, yo := y, ρo := ρ, lo := 1
            u₂ := RtU b, l₂ := RtV b, tw := tw
            htw := fun z hz => by rw [hoff z hz]; exact htw z hz
            hletV := hletV, hletO := fun z hz => (hw z hz).2, hpv := hpv }, rfl, rfl, hpw, ?_⟩
  intro z hz
  constructor
  · rw [← htu z hz]
    exact (den_ref_eq_selWord RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz) RtB
      (Or z) (Ir z) a b off (vσ z hz) (hin z hz) (hIr z hz) _ _ (hw z hz).1).symm
  · rw [← htw z hz, den_tdHoutL_tr RtS readers hreaders un hun act RtP (Dr z) hunlo hS (hcons z hz)
      I RtL RtT ws couponOut RtC RtTr RtB hrd couponOutL code hmul (Or z) (Ir z) a b (y z) off ρ 1
      (vσ z hz) (hin z hz) (hIr z hz) (m z) (hso z hz)]
    exact selWord_untypeSel RtS readers hreaders un hun hunlo _ _ _ (hw z hz).2

end Route
end SymPlGH.Record.Direct

end
