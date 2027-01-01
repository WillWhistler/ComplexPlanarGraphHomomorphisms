module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrip
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKey
public import SymPlGH.Even.Direct.Typed.TypedImageSel
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows
public import SymPlGH.Evaluation.Odd.Record.MoritaAppend

/-!
# The block map of a word subdivision read through the word tables

See Lemma 14.36 (at a word subdivision the support at a column is the union over the visible classes `H` of the
set where `l^(-1)(c)` lies in `H` and the support of the child at `b_H`; the word table of a node of the decorated word
program, read at its positions relabelled by a member), Lemmas 14.32 and 14.37 (the strips read by reference), with
Lemma 14.37 (the keys of the typed tables; every strip entry is one node of the decorated program, read forward and
as its genuine dual under the unit).

The image of a column under the dual letters of a word subdivision (`stripColMap`) is the block map of the dual
suffix of the typed output selected word of the probe evaluator (`forcedBlock_eq_leftOf`,
`stripColMap_eq_leftOf_drop`). When the rows of the subdivision and of its child are related by `RouteStripRows`, the
untyped dual suffix of the output of the subdivision is the untyping of a typed selected word, and that word is typed at
its own left lift from the right lift of the visit, the image of a column is the block map of that word
(`RouteStripRows.stripColMap_eq`). At the second run of the strip value, a reference under the unit, this is the column
map premise of the word table at the key of that run (`RouteStripRows.stripColMap_eq_ref`).

The key of the node `(j, b)` of the second run (`stripNodeKey`) passes the typing condition of the typed tables exactly
when the port is typed at the left lift of its letters from the right lift (`typesPort_stripLift_iff`); read from that
lift, the typed port is the typed copy of the key (`typedDecoPort_permLift`). So a strip value typed at the running
lifts of its letters, whose second run is the port under a member of twist `1` read from that lift, types the key
(`typesNode_stripLift_of_typedSelL`).

The lengths at a subdivision: its expansion gives the output word of the strip coupon the length of the inputs of the
factors after it (`strip_outLen_eq`); two outer words of equal length around the input port have the length of the
word (`strip_outer_length`); and runs of the lengths of the outer words fill the output word (`strip_hg`,
`strip_hxy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The forced block of a word is its block map read from the right -/

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The forced block of a word is the block map of the reversed word.** -/
theorem forcedBlock_eq_leftOf (M : MoritaLines R laws) :
    ∀ (ds : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (c : Fin M.blocks),
      forcedBlock M ds c = M.leftOf ds.reverse c
  | [], c => rfl
  | d :: ds, c => by
      rw [List.reverse_cons, MoritaLines.leftOf_append]
      show (M.leftOf [d] c).bind (forcedBlock M ds) = _
      congr 1
      funext c'
      exact forcedBlock_eq_leftOf M ds c'

end Forced

/-! ## Typed selected words -/

section Sel

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- A typed selected word has the length of the selected word it types. -/
alias length_selWord_eq := SymPlGH.Evaluation.Odd.Record.LiftedLetters.length_selWord

end Sel

/-! ## The image of a column under the dual letters -/

section Map

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)} {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {laws : (C.datum f conj).Laws} {q : ℕ}
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b}
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] (s : Letter → Equiv.Perm R) {readers : Fin (2 * names.length) → ℕ}
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)) (liftOf : H' → Equiv.Perm R)

omit [Group H'] in
/-- **The image of a column under the dual letters of a word subdivision is the block map of the dual suffix** of the
typed output selected word of the probe evaluator, `stripLen` letters long (Lemma 14.32: `b = l^(-1)(c)`). -/
theorem stripColMap_eq_leftOf_drop (stripLen : CoreVisit.Of Wk → ℕ) (w : CoreVisit.Of Wk) (z : Fin N → Fin q)
    (col : Fin M.blocks) :
    stripColMap (M := M) s hreaders Wk liftOf stripLen w z col =
      M.leftOf ((tyW s hreaders Wk liftOf w z).drop ((tyW s hreaders Wk liftOf w z).length - stripLen w)) col := by
  unfold stripColMap
  rw [forcedBlock_eq_leftOf, List.take_reverse, List.reverse_reverse]

end Map

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj) A)
  {M : MoritaLines (C.datum f conj) laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * names.length)} {H' : Type}
  [Group H'] {mv : (C.datum f conj).Perms → H' → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) S' H' d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H' → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (liftOf : H' → Equiv.Perm R)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)

include hunlo in
/-- **The image of a column under the dual letters of a word subdivision is the block map of the word read on its dual
suffix** (Lemmas 14.32 and 14.36): when the untyped dual suffix of the output of the subdivision, `stripLen`
letters long, is the untyping of a typed selected word `σw`, typed at its own left lift from the right lift of the
visit, the image of every column under the dual letters is the block map of `σw`. -/
theorem RouteStripRows.stripColMap_eq {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (σw : SelWord (C.datum f conj)) (z : Fin N → Fin q) (hz : D z)
    (hdual : (Rw.tv z).drop ((Rw.tv z).length - stripLen w) = untypeSel readers un hun σw)
    (hlet : σw.letters = (routeLifted C f conj s).word (σw.letters.map un)
      (leftLift (routeLifted C f conj s).σ (σw.letters.map un) (liftOf w.row.ρ)))
    (col : Fin M.blocks) :
    M.leftOf σw col = stripColMap (M := M) s hreaders Wk liftOf stripLen w z col := by
  rw [stripColMap_eq_leftOf_drop, RouteStripRows.tyW_eq C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk
    Ev ok D op liftOf hS z hz, length_selWord_eq, LiftedLetters.selWord_drop, hdual]
  congr 1
  symm
  set k := (Rw.tv z).length - stripLen w with hk
  have hsplit : TSel.letters ((Rw.tv z).take k) ++ σw.letters.map un = Rw.v := by
    rw [← letters_untypeSel readers un hun σw, ← hdual, ← Rw.htv z, TSel.letters, TSel.letters, TSel.letters,
      ← List.map_append, List.take_append_drop]
  have hl : wordPerm (routeLifted C f conj s).σ (TSel.letters ((Rw.tv z).take k)) *
      leftLift (routeLifted C f conj s).σ Rw.v (liftOf w.row.ρ) =
      leftLift (routeLifted C f conj s).σ (σw.letters.map un) (liftOf w.row.ρ) := by
    rw [← hsplit]
    simp only [leftLift, wordPerm_append, mul_inv_rev]
    group
  rw [hl]
  exact selWord_untypeSel (routeLifted C f conj s) readers hreaders un hun hunlo σw _ _ hlet

include hunlo in
/-- **The image of a column under the dual letters of a word subdivision is the block map of a word table reference**
(Lemmas 14.36 and 14.37): when the untyped dual suffix of the output is the untyping of the selected word of
the reference `.ref a 1 o` of a decorated program under the unit, typed at its own left lift from the right lift of the
visit, the block map of the reference is the image of the column, on the domain. This is the column map premise of
`stripKey_wordTab` at the key `stripNodeKey` of the second run of the strip value. -/
theorem RouteStripRows.stripColMap_eq_ref {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
      TSel readers}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
      (stripChildOf Wk w)}
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    (PT : DecoProgram) (DT : (Fin N → Fin q) → DecoReading (C.datum f conj)) (a : ℕ) (o : Bool)
    (hdual : ∀ z, D z → ((Wk.AL z).den (w.sv z)).drop (((Wk.AL z).den (w.sv z)).length -
        (untypeSel readers un hun (DecoSel.den PT (DT z) (.ref a 1 o))).length) =
      untypeSel readers un hun (DecoSel.den PT (DT z) (.ref a 1 o)))
    (hm : ∀ z, D z → stripLen w = (DecoSel.den PT (DT z) (.ref a 1 o)).length)
    (hlet : ∀ z, D z → (DecoSel.den PT (DT z) (.ref a 1 o)).letters =
      (routeLifted C f conj s).word ((DecoSel.den PT (DT z) (.ref a 1 o)).letters.map un)
        (leftLift (routeLifted C f conj s).σ ((DecoSel.den PT (DT z) (.ref a 1 o)).letters.map un)
          (liftOf w.row.ρ)))
    (z : Fin N → Fin q) (hz : D z) (col : Fin M.blocks) :
    M.leftOf (DecoSel.den PT (DT z) (.ref a 1 o)) col = stripColMap (M := M) s hreaders Wk liftOf stripLen w z col := by
  have hsv : (Wk.AL z).den (w.sv z) = Rw.tv z := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := hS
    exact hv z hz
  have hd := hdual z hz
  rw [hsv, show (untypeSel readers un hun (DecoSel.den PT (DT z) (.ref a 1 o))).length = stripLen w by
    rw [hm z hz]; exact List.length_map _] at hd
  exact RouteStripRows.stripColMap_eq C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op liftOf
    un hun hunlo hS _ z hz hd (hlet z hz) col

/-! ## The lengths at a word subdivision -/

section Lengths

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- **The output word of the strip coupon of a word subdivision has the length of the inputs of the three factors
after it** (Lemma 14.37): the expansion of the composite composes the coupon with the tensor product of an identity, the
child and an identity. -/
theorem strip_outLen_eq {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
      some (E, ps)) :
    (portWordAt ws b).length = inLen ws (CExpr.identity (S := S) w₁) + inLen ws C + (portWordAt ws w₂).length := by
  obtain ⟨u, v, w', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv hE
  have h₁ := outLenC_spec X ws _ hf
  have h₂ := inLen_spec X ws _ hg
  simp only [outLenC] at h₁
  simp only [inLen] at h₂ ⊢
  omega

/-- **The outer words of a word subdivision have the length of its word** (Lemma 14.37,
`T = F · S · F^∨`): when the output word of the strip coupon is the left outer word, the input port and the right
outer word, of equal outer lengths (`StripWords`), and it is `k` letters, `i` letters and `k` letters long, `i` the
length of the input port, both outer words have `k` letters. -/
theorem strip_outer_length {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S}
    (hsw : StripWords ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂))))) (k i : ℕ)
    (hb : (portWordAt ws b).length = k + (i + k)) (hi : i = (portWordAt ws a).length) :
    (portWordAt ws w₁).length = k ∧ (portWordAt ws w₂).length = k := by
  obtain ⟨ht, hl⟩ := hsw
  rw [ht, List.length_append, List.length_append] at hb
  omega

variable {L : ExactFieldPresentation} {RT : RecordDatum L} (PT : DecoProgram) (DT : DecoReading RT)

/-- **The two runs of a strip value fill the outer words of the subdivision** (Lemma 14.37): the
output of the strip coupon
has the length of the inputs of the identity and the child and of the second run when the second run has the length of
the right outer word (`hg` of `outOL_strip_dual`). -/
theorem strip_hg {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
      some (E, ps)) (y : DecoSel RT RT.Perms) (hy : DecoSel.len PT y = (portWordAt ws w₂).length) :
    inLen ws (CExpr.identity (S := S) w₁) + inLen ws C + (DecoSel.den PT DT y).length = (portWordAt ws b).length := by
  rw [← DecoSel.len_eq PT DT y, hy, strip_outLen_eq hE]

/-- **The two runs of a strip value lie within the output word of its coupon** (`hxy` of `length_tdHoutLR_strip`) when
they have the lengths of the two outer words. -/
theorem strip_hxy {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {C : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor C (.identity w₂)))) =
      some (E, ps)) (x y : DecoSel RT RT.Perms) (hx : DecoSel.len PT x = (portWordAt ws w₁).length)
    (hy : DecoSel.len PT y = (portWordAt ws w₂).length) :
    DecoSel.len PT x + DecoSel.len PT y ≤ (portWordAt ws b).length := by
  rw [hx, hy, strip_outLen_eq hE]
  simp only [inLen]
  omega

end Lengths

/-! ## The typing of the key of a word subdivision -/

section Typing

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

omit [Fintype H] in
/-- **The lift of the typed copy of the key types the node exactly when the port is typed at the left lift of its
letters** from the right lift: forward at the right lift moved back over the letters of the node, as its dual at the
right lift moved forward over them. -/
theorem typesPort_stripLift_iff (j : ℕ) (b : Bool) (ρ : H) :
    TypesPort T lo st tw P (j, b) (if b then (wordPerm T.σ (tabNodeLetters lo P j))⁻¹ * ρ
        else wordPerm T.σ (tabNodeLetters lo P j) * ρ) ↔
      TypesNode T lo st tw P j (stripLift T lo P j b ρ) := by
  cases b
  · simp only [TypesPort, stripLift, Bool.false_eq_true, ite_false, inv_mul_cancel_left]
  · simp only [TypesPort, stripLift, ite_true]

omit [Fintype H] in
/-- **The left lift of the letters of a port from a right lift**: the right lift moved back over the letters of the
node forward, moved forward over them as its dual. -/
theorem permLift_decoSelLetters_ref (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (j : ℕ) (m : ℕ)
    (b : Bool) (ρ : H) :
    permLift (wordPerm T.σ (decoSelLetters lo P (DecoSel.ref (R := R₀) j m b))) ρ =
      if b then (wordPerm T.σ (tabNodeLetters lo P j))⁻¹ * ρ else wordPerm T.σ (tabNodeLetters lo P j) * ρ := by
  cases b
  · have e : ((decoWordAt P j false).map Prod.fst).map lo =
        ((((P.word j).map Prod.fst).reverse.map dualLetter).map lo) := by
      simp only [decoWordAt, Bool.false_eq_true, ite_false, List.map_map, List.map_reverse]
      rfl
    simp only [decoSelLetters, permLift, Bool.false_eq_true, ite_false]
    rw [e, wordPerm_dualRev T lo hmate, inv_inv]
  · simp only [decoSelLetters, permLift, decoWordAt, ite_true]

/-- **The typed port read from the left lift of its letters is the typed copy of the key**: the typed address of the
node at the lift `stripLift` from the right lift, in the orientation of the port. -/
theorem typedDecoPort_permLift (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (j m : ℕ) (b : Bool)
    (ρ : H) :
    typedDecoPort T lo P (j, b) (permLift (wordPerm T.σ (decoSelLetters lo P (DecoSel.ref (R := R₀) j m b))) ρ) =
      (typedAddr j (stripLift T lo P j b ρ), b) := by
  rw [permLift_decoSelLetters_ref T lo P hmate]
  cases b
  · simp only [typedDecoPort, stripLift, Bool.false_eq_true, ite_false, inv_mul_cancel_left]
  · simp only [typedDecoPort, stripLift, ite_true]

omit [Fintype H] in
/-- **A strip value typed at the running lifts of its letters types the key of the subdivision**
(Lemmas 14.36 and 14.37):
when the second run of the value is the port `(j, b)` under a member of twist `1`, read from the left lift of the
letters of the port before the right lift `ρ`, the lift of the typed copy of the key types the node. -/
theorem typesNode_stripLift_of_typedSelL (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (x : DecoSel R₀ ℕ) (j m : ℕ) (b : Bool) (ls : List H) (ρ : H)
    (hT : TypedSelL T lo st tw P (.cat x (.ref j m b)) ls)
    (hlift : (ls.drop (decoSelLetters lo P x).length).headD 1 =
      permLift (wordPerm T.σ (decoSelLetters lo P (DecoSel.ref (R := R₀) j m b))) ρ)
    (htw : tw m = 1) :
    TypesNode T lo st tw P j (stripLift T lo P j b ρ) := by
  have h := hT.2
  change TypesPort T lo st tw P (j, b) ((ls.drop (decoSelLetters lo P x).length).headD 1 * tw m) at h
  rw [htw, mul_one, hlift, permLift_decoSelLetters_ref T lo P hmate] at h
  exact (typesPort_stripLift_iff T lo st tw P j b ρ).mp h

end Typing

end SymPlGH.Record.Direct
