module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripWordMap
public import SymPlGH.Even.Direct.RouteStrip.RouteStripSuffix
public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.TD.TDOracleTableP

/-!
# The block map of a word subdivision at the word table of its strip node

See Lemmas 14.32, 14.36 and 14.37, with
Lemma 14.37 (every island strip reads the two runs of
one node under the unit, the address `0` of the group words being the unit).

At a word subdivision of a core read by the handle at the lifts, on an oracle value `x · y` of its strip coupon, the
output of the subdivision ends in the untyped selected word of `y` (`outOL_strip_dual`). At a table of the route the
strip value on a nonempty node `j`, split at its letter midpoint, is a run of `j` followed by the empty word and then
the reference under the unit to the typed copy of `j` at the lift `stripLift` of the key `stripNodeKey` followed by the
empty word (`tdOracleL_strip`, `tdOracleL_tableOracle_strip`, `stripValue_of_norm`), and the lift of the key types the
node when the value is typed at the running lifts of its letters (`typesNode_stripLift_of_run`; a node of the empty word
is typed at every lift, `typesNode_of_len_zero`). The letters of the copy are typed from the left lift of the letters of
the port (`stripLift_portLift`), so the dual suffix of the output is the selected word of the copy at its own left lift
and its block map is the image of every column under the dual letters (`RouteStripRows.stripColMap_eq_node`). The word
of the subdivision has the length of its right outer word (`RouteStripRows.stripLen_eq`), the outer words have the
length of the node when the target of the strip coupon is the source between two words of that length (`StripWords`,
from `ProbeWords`: `stripWords_of_probeWords`). Together these give the column map and the typing premises of the word
table at the key of the subdivision at the route, from the dual end of the output
(`RouteStripRows.routeStripWordMap_suffix`); at the walk at the typed datum the output ends so (`stripSuffix_of_walk`,
`RouteStripRows.routeStripWordMap_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)


/-! ## The outer words of a word subdivision -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {ws : WordProgram}
  {isLocal isStripP : CExpr R.signature → Bool}

end Words

/-! ## The typing of the strip node -/

section Typing

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

omit [Fintype H] in
/-- **A node of the empty word is typed by every twist**: its node is empty, or a concatenation, a dual or a
decoration of nodes of the empty word. -/
theorem typesNode_of_len_zero : ∀ (i : ℕ) (u : H), P.len i = 0 → TypesNode T lo st tw P i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u hi
    have hw : P.word i = [] := List.eq_nil_of_length_eq_zero hi
    have hr := DecoProgram.word_eq_node P i
    rw [hw] at hr
    have hlen : ∀ j, j < i → P.word j = [] → P.len j = 0 := fun j _ h => by
      unfold DecoProgram.len
      rw [h]
      rfl
    rw [TypesNode]
    cases hn : P.node i with
    | empty => trivial
    | letter p =>
        rw [hn] at hr
        simp [DecoNode.read] at hr
    | cat j k =>
        rw [hn] at hr
        simp only [DecoNode.read] at hr
        obtain ⟨hj, hk⟩ := List.append_eq_nil_iff.mp hr.symm
        refine ⟨?_, ?_⟩
        · split_ifs with h
          · exact ih j h u (hlen j h (by simpa [h] using hj))
        · split_ifs with h
          · exact ih k h _ (hlen k h (by simpa [h] using hk))
    | dual j =>
        rw [hn] at hr
        simp only [DecoNode.read] at hr
        dsimp only
        split_ifs with h
        · exact ih j h _ (hlen j h (by simpa [h] using hr.symm))
    | deco g j =>
        rw [hn] at hr
        simp only [DecoNode.read] at hr
        dsimp only
        split_ifs with h
        · exact ih j h _ (hlen j h (by simpa [h] using hr.symm))

omit [Fintype H] in
/-- **The lift after the first part of a run** of lifts along the letters of a concatenation with a nonempty second
part: the first lift moved over the letters of the first part. -/
theorem headD_drop_runLifts : ∀ (dx dz : List (Fin R₀.letters)) (ls : List H) (l : H), dz ≠ [] →
    ls.take (dx ++ dz).length = runLifts l ((dx ++ dz).map T.σ) →
      (ls.drop dx.length).headD 1 = wordPerm T.σ dx * l
  | [], z :: zs, ls, l, _, h => by
      cases ls with
      | nil => simp [runLifts] at h
      | cons y ls' =>
          simp only [List.nil_append, List.length_cons, List.take_succ_cons, List.map_cons, runLifts,
            List.cons.injEq] at h
          simp [h.1]
  | [], [], _, _, hz, _ => absurd rfl hz
  | d :: dx, dz, ls, l, hz, h => by
      cases ls with
      | nil => simp [runLifts] at h
      | cons y ls' =>
          simp only [List.cons_append, List.length_cons, List.take_succ_cons, List.map_cons, runLifts,
            List.cons.injEq] at h
          rw [List.length_cons, List.drop_succ_cons, headD_drop_runLifts dx dz ls' _ hz h.2, wordPerm_cons,
            mul_assoc]

omit [Fintype H] in
/-- **The lift of the second run of a strip value is the left lift of its letters before the right lift**: on lifts
running along the letters of the value from the left lift `π⁻¹ ρ` of the output, `π` the permutation of the letters of
the value. -/
theorem headD_drop_strip (dx dz : List (Fin R₀.letters)) (ls : List H) (ρ π : H) (hz : dz ≠ [])
    (hperm : wordPerm T.σ (dx ++ dz) = π)
    (hrun : ls.take (dx ++ dz).length = runLifts (π⁻¹ * ρ) ((dx ++ dz).map T.σ)) :
    (ls.drop dx.length).headD 1 = permLift (wordPerm T.σ dz) ρ := by
  rw [headD_drop_runLifts T dx dz ls _ hz hrun, ← hperm, wordPerm_append]
  simp only [permLift]
  group

omit [Fintype H] in
/-- **The second run of a strip value is typed at the key of its node** (Lemmas 14.36 and 14.37):
a strip value `x · .ref j m b` typed at the lifts `ls` of its letters, which run along its letters from the left lift
`π⁻¹ ρ` of the output, `π` the permutation of its letters and `m` of twist `1`, types the node `j` at the lift
`stripLift` of the copy read at the right lift `ρ`. -/
theorem typesNode_stripLift_of_run (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (x : DecoSel R₀ ℕ) (j m : ℕ) (b : Bool) (ls : List H) (ρ π : H)
    (hT : TypedSelL T lo st tw P (.cat x (.ref j m b)) ls)
    (hperm : wordPerm T.σ (decoSelLetters lo P (DecoSel.cat x (.ref (R := R₀) j m b))) = π)
    (hrun : ls.take (decoSelLetters lo P (DecoSel.cat x (.ref (R := R₀) j m b))).length =
      runLifts (π⁻¹ * ρ) ((decoSelLetters lo P (DecoSel.cat x (.ref (R := R₀) j m b))).map T.σ))
    (htw : tw m = 1) :
    TypesNode T lo st tw P j (stripLift T lo P j b ρ) := by
  by_cases hj : P.len j = 0
  · exact typesNode_of_len_zero T lo st tw P j _ hj
  have hz : decoSelLetters lo P (DecoSel.ref (R := R₀) j m b) ≠ [] := fun h => hj (by
    have := congrArg List.length h
    simpa [decoSelLetters] using this)
  exact typesNode_stripLift_of_typedSelL T lo st tw P hmate x j m b ls ρ hT
    (headD_drop_strip T _ _ ls ρ π hz hperm hrun) htw

end Typing

/-! ## The strip values of the typed oracle -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The strip values of the typed oracle of a table at the route read the key of their node under the unit**
(Lemma 14.37: every island strip reads the two runs of one node under the unit, the
address `0` of the group words the unit): when the listed value at a strip key is the pair of the two runs of a
nonempty node `j` under the address `0` split at its letter midpoint, each run followed by the empty word, the members
are read by `val` with `val 0 = 1`, and the lifts run along the letters of the value from the left lift `π⁻¹ ρ` of the
output, the typed value is a run of the typed copy of `j` and then the reference under the unit to the typed copy of
`j` at `stripLift`, each followed by the empty word. -/
theorem tdOracleL_tableOracle_strip (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (hval : val 0 = 1) (lifts : List (List H)) (off j : ℕ)
    (b₁ o : Bool) (hlk : turns.lookup off = some (.cat (.cat (.ref j 0 b₁) (.lit [])) (.cat (.ref j 0 o) (.lit []))))
    (ρ π : H)
    (hperm : wordPerm T.σ (decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 b₁) (.lit []))
      (.cat (.ref j 0 o) (.lit [])))) = π)
    (hrun : (lifts.getD off []).take (decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 b₁)
        (.lit [])) (.cat (.ref j 0 o) (.lit [])))).length =
      runLifts (π⁻¹ * ρ) ((decoSelLetters lo P (DecoSel.cat (.cat (.ref (R := R₀) (G := ℕ) j 0 b₁) (.lit []))
        (.cat (.ref j 0 o) (.lit [])))).map T.σ))
    (hj : P.len j ≠ 0) :
    ∃ (l₁ : H) (g₁ : RT.Perms), tdOracleL T lo hreaders₀ P (tableOracle turns val) lifts off =
      .cat (.cat (.ref (typedAddr j l₁) g₁ b₁) (.lit [])) (.cat (.ref (typedAddr j (stripLift T lo P j o ρ)) 1 o)
        (.lit [])) := by
  have hOb : tableOracle turns val off = .cat (.cat (.ref j 1 b₁) (.lit [])) (.cat (.ref j 1 o) (.lit [])) := by
    unfold tableOracle
    rw [hlk]
    simp [DecoSel.map, hval]
  have hz : decoSelLetters lo P (DecoSel.cat (.ref (R := R₀) (G := ℕ) j 0 o) (.lit [])) ≠ [] := fun h => hj (by
    have := congrArg List.length h
    simpa [decoSelLetters] using this)
  have hh := headD_drop_strip T (decoSelLetters lo P (DecoSel.cat (.ref (R := R₀) (G := ℕ) j 0 b₁) (.lit []))) _
    (lifts.getD off []) ρ π hz hperm hrun
  have hl : (decoWordAt P j o).length ≠ 0 := by rw [length_decoWordAt]; exact hj
  have hp := typedDecoPort_permLift T lo P hmate j 0 o ρ
  unfold tdOracleL
  rw [hOb]
  simp only [typedSelL, refLiftL, hl, ↓reduceIte, decoSelLetters, List.map_nil, List.append_nil] at hh hp ⊢
  rw [hh, hp]
  exact ⟨_, 1, rfl⟩

end Oracle

/-! ## The block map at the word table of the strip node -/

section Map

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
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))

include hmate in
/-- **The lift of the typed copy of the key is the left lift of the letters of its port**: the start lift of the typed
copy at `stripLift` is the right lift moved back over the letters of the port. -/
theorem stripLift_portLift (j : ℕ) (o : Bool) (ρ : Equiv.Perm R) :
    (if o then stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o ρ
      else decoNodePerm (routeLifted C f conj s) lo P j *
        stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o ρ) =
      leftLift (routeLifted C f conj s).σ (portLetters lo P j o) ρ := by
  cases o
  · simp only [stripLift, Bool.false_eq_true, ite_false, leftLift]
    rw [wordPerm_portLetters_false (routeLifted C f conj s) lo P hmate, inv_inv]
  · simp only [stripLift, ite_true, leftLift, portLetters, decoWordAt]
    rfl

include hunlo hmate hdl hlo in
/-- **The image of a column under the dual letters of a word subdivision is the block map of its strip node read at
the key** (Lemmas 14.32, 14.36 and 14.37): when the untyped dual suffix of the
output of the subdivision is the untyped selected word of the typed copy of the node `j` read in the orientation `o`
under the unit at the lift `stripLift` of the key `stripNodeKey (j, o)` at the typed lift of the visit, and the length
of the word is the length of the node, the block map of the copy is the image of every column, on the domain. -/
theorem RouteStripRows.stripColMap_eq_node {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
      nextPort gate couponOutL good stripLen w Rw Rc) (j : ℕ) (o : Bool)
    (hdual : ∀ z, D z → ((Wk.AL z).den (w.sv z)).drop (((Wk.AL z).den (w.sv z)).length -
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            (liftOf w.row.ρ))) 1 o))).length) =
      untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            (liftOf w.row.ρ))) 1 o)))
    (hm : stripLen w = P.len j) (z : Fin N → Fin q) (hz : D z) (col : Fin M.blocks) :
    M.leftOf (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
        (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
          (liftOf w.row.ρ))) 1 o)) col =
      stripColMap (M := M) s hreaders Wk liftOf stripLen w z col := by
  refine RouteStripRows.stripColMap_eq_ref C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op
    liftOf un hun hunlo hS _ DT _ o hdual (fun z _ => ?_) (fun z _ => ?_) z hz col
  · rw [← DecoSel.len_eq]
    show _ = (typedDecoProgram (routeLifted C f conj s) lo tl P).len _
    rw [len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl, hm]
  · rw [letters_den_typedAddr (routeLifted C f conj s) lo tl P (DT z) hmate hdl (hlo z),
      map_un_word (routeLifted C f conj s) un hunlo, stripLift_portLift C f conj s C₀ lo P hmate]

/-- **The word of a word subdivision has the length of its right outer word** (Lemma 14.37): when the
output word of the rows of the subdivision has the length of the output of its node and that of its child the length
of the output of the child, and the two outer words have one length. -/
theorem RouteStripRows.stripLen_eq {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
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
      nextPort gate couponOutL good stripLen w Rw Rc) (ws : WordProgram) {l : ℕ} {a b w₁ w₂ : ℕ × Bool}
    {Cc : CExpr S'}
    (hv : Rw.v.length = outLenC ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hc : Rc.v.length = outLenC ws Cc) (hw : (portWordAt ws w₁).length = (portWordAt ws w₂).length) :
    stripLen w = (portWordAt ws w₂).length := by
  obtain ⟨W, Q, Y, eC, -, hRv, -, hRc, -, -, -, hlen, -⟩ := hS
  rw [hRv] at hv
  rw [hRc] at hc
  simp only [outLenC, List.length_append, List.length_map, List.length_reverse] at hv
  omega

end Map

/-! ## The strip word map at the route -/

section At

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
  {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ}
  {mv : (C.datum f conj).Perms → Equiv.Perm R → TSel readers → TSel readers}
  {N : ℕ} (Wk : CoreWalk (C.datum f conj) (routeSignatureM C₀ f conj) (Equiv.Perm R) d' mv (Fin N → Fin q))
  (Ev : CoreEval Wk M hsize Λ val)
  (ok : Equiv.Perm R → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
  (un : Fin (C.datum f conj).letters → Fin (2 * names.length))
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (hunlo : ∀ l a, un ((routeLifted C f conj s).lo l a) = a)
  (lo : Letter → Fin (2 * names.length)) (tl : Letter → Equiv.Perm R → Letter) (P : DecoProgram)
  (DT : (Fin N → Fin q) → DecoReading (C.datum f conj))
  (hmate : ∀ x, (routeLifted C f conj s).σ (lo (dualLetter x)) = ((routeLifted C f conj s).σ (lo x))⁻¹)
  (hdl : ∀ x l, tl (dualLetter x) ((routeLifted C f conj s).σ (lo x) * l) = dualLetter (tl x l))
  (hlo : ∀ z x l, (DT z).lo (tl x l) = (routeLifted C f conj s).lo l (lo x))
  (hS' : (routeLifted C f conj s).ActsOnSorts readers hreaders Wk.act)
  (hcons : ∀ z (a : ℕ) (m : (C.datum f conj).Perms) (b : Bool),
    SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) (.ref a m b)) =
      (routeLifted C f conj s).word ((SelWord.letters (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P)
        (DT z) (.ref a m b))).map un) (refLift (routeLifted C f conj s) un (typedDecoProgram (routeLifted C f conj s)
          lo tl P) (DT z) a b))
  {mat : ∀ k, Matrix (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).output k))
    (WordIdx (routeLifted C f conj s).dim ((routeSignatureM C₀ f conj).input k)) L.K}
  (I : (routeLifted C f conj s).CouponImage mat) (lo₀ : Letter → Fin (2 * names.length))
  (table₀ : ℕ → (u v : Word) → Option (OExpr (routeSignatureM C₀ f conj) (u.map lo₀) (v.map lo₀)))
  (couponOut : Fin (C.datum f conj).signature.coupons → (C.datum f conj).Perms → SelWord (C.datum f conj) →
    SelWord (C.datum f conj))
  (cl : ℕ → Fin (C.datum f conj).letters) (tr : Letter → ℕ → ℕ) (trLabel : ℕ)
  (hr' : ∀ a, (C.datum f conj).readerCount a ≤ d')
  (couponOutL : Equiv.Perm R → Fin (routeSignatureM C₀ f conj).coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (stripL : ℕ → Bool) (Or Ir : ℕ → DecoSel (C.datum f conj) (C.datum f conj).Perms)

include hmate hdl in
/-- **A strip value of the route split at its letter midpoint reads the reference to its key**: a run of the typed
copy of `j` followed by the empty word, then the reference under the unit to the typed copy of `j` at `stripLift`
followed by the empty word, is a concatenation of two parts of the length of `j`, the second reading the selected word
of the reference at every reading. -/
theorem stripValue_of_norm {σ : DecoSel (C.datum f conj) (C.datum f conj).Perms} {j : ℕ} {o b₁ : Bool}
    {l₁ ρ : Equiv.Perm R} {g₁ : (C.datum f conj).Perms}
    (h : σ = .cat (.cat (.ref (typedAddr j l₁) g₁ b₁) (.lit []))
      (.cat (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o ρ))
        1 o) (.lit []))) :
    ∃ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, σ = .cat x y ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j ∧
      ∀ z, DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o ρ))
            1 o) := by
  refine ⟨_, _, h, ?_, ?_, fun z => ?_⟩
  · simp only [DecoSel.len, List.length_nil, add_zero]
    exact len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _
  · simp only [DecoSel.len, List.length_nil, add_zero]
    exact len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _
  · simp [DecoSel.den]

include hunlo hmate hdl hlo in
/-- **The block map of a word subdivision of a core of the route at the word table of its strip node, from the dual end
of its output** (Lemmas 14.32, 14.36 and 14.37): at a word
subdivision `w` whose oracle value at the strip coupon is a concatenation `x · y` of two parts of the length of the
node `j`, the second reading at every tuple the selected word of the reference under the unit to the typed copy of `j`
at the key `stripNodeKey (j, o)` of the right lift of the visit (`hOr`), whose output selected word ends on the domain
in the untyped selected word of `y` at every such value (`hsuf`), whose strip coupon has the source word between two
words of the length of `j` in its target (`hsw`, `hjw`), and whose rows are those of the expansions of its node and of
its child (`hRv`, `hRc`): on the domain, the block map of the copy is the image `stripColMap` of every column, and the
word of the subdivision has the length of `j`; and when the untyped strip value `x₀ · .ref j m₀ o` is typed at lifts
running along its letters from the left lift of the output, with `m₀` of twist `1`, the lift `stripLift` of the key
types the node `j`. -/
theorem RouteStripRows.routeStripWordMap_suffix {far dualL : Fin (2 * names.length) → Fin (2 * names.length)}
    {nextPort : Fin (2 * names.length) → List (Fin (2 * names.length)) → List (Fin (2 * names.length))}
    {gate : ∀ (a : Fin (2 * names.length)) (Q : List (Fin (2 * names.length))),
      SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    {good : Fin (2 * names.length) → List (Fin (2 * names.length)) → Prop}
    {stripLen : CoreVisit.Of Wk → ℕ} {w : CoreVisit.Of Wk}
    {Rw : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id w}
    {Rc : RouteVisitRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
      (stripChildOf Wk w)}
    (hS : RouteStripRows C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id far dualL
      nextPort gate couponOutL good stripLen w Rw Rc)
    {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr (routeSignatureM C₀ f conj)} (j : ℕ) (o : Bool)
    (hOr : P.len j ≠ 0 → ∃ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or w.row.off = .cat x y ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j ∧
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j ∧
      ∀ z, DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y =
        DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            w.row.ρ)) 1 o))
    (hsuf : ∀ z, D z → ∀ x y : DecoSel (C.datum f conj) (C.datum f conj).Perms, Or w.row.off = .cat x y →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) x = P.len j →
      DecoSel.len (typedDecoProgram (routeLifted C f conj s) lo tl P) y = P.len j →
      ((Wk.AL z).den (w.sv z)).drop (((Wk.AL z).den (w.sv z)).length -
        (untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y)).length) =
        untypeSel readers un hun (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z) y))
    {X : CompressedExpansion (routeSignatureM C₀ f conj)}
    {E : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {ps : List ℕ}
    (hE : CExpr.expandVars X Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) =
      some (E, ps))
    {Ec : Σ u v, OExpr (routeSignatureM C₀ f conj) u v} {pc : List ℕ}
    (hEc : CExpr.expandVars X Wk.ws Cc = some (Ec, pc)) (hRv : Rw.v = E.2.1) (hRc : Rc.v = Ec.2.1)
    (hsw : StripWords Wk.ws (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))))
    (hjw : (portWordAt Wk.ws b).length = P.len j + ((portWordAt Wk.ws a).length + P.len j))
    (st : ℕ × ℕ → Equiv.Perm R × Fin (2 * names.length)) (tw : ℕ → Equiv.Perm R)
    (x₀ : DecoSel (C₀.datum f conj).withMirrors ℕ) (m₀ : ℕ) (ls : List (Equiv.Perm R)) (π : Equiv.Perm R)
    (hT : TypedSelL (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P
      (.cat x₀ (.ref j m₀ o)) ls)
    (hperm : wordPerm (routeLifted C f conj s).σ (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))) = π)
    (hrun : ls.take (decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).length =
      runLifts (π⁻¹ * w.row.ρ) ((decoSelLetters lo P (DecoSel.cat x₀ (.ref j m₀ o))).map (routeLifted C f conj s).σ))
    (htw : tw m₀ = 1) :
    TypesNode (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo st tw P j
      (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o w.row.ρ) ∧
    stripLen w = P.len j ∧ ∀ z, D z → ∀ col,
      M.leftOf (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
          (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
            w.row.ρ)) 1 o)) col =
        stripColMap (M := M) s hreaders Wk id stripLen w z col := by
  obtain ⟨hw₁, hw₂⟩ := strip_outer_length hsw (P.len j) _ hjw rfl
  have hm : stripLen w = P.len j := by
    rw [RouteStripRows.stripLen_eq C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id hS Wk.ws
      (by rw [hRv]; exact outLenC_spec X Wk.ws _ hE) (by rw [hRc]; exact outLenC_spec X Wk.ws _ hEc)
      (by rw [hw₁, hw₂]), hw₂]
  refine ⟨typesNode_stripLift_of_run (routeLifted C f conj s) lo st tw P hmate x₀ j m₀ o ls w.row.ρ π hT hperm hrun
    htw, hm, fun z hz col => ?_⟩
  refine RouteStripRows.stripColMap_eq_node C f conj s laws CL C₀ A act readers hreaders code hr K ML Wk Ev ok D op id
    un hun hunlo lo tl P DT hmate hdl hlo hS j o (fun z hz => ?_) hm z hz col
  dsimp only [id]
  have hlen : (DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
      (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
        w.row.ρ)) 1 o)).length = P.len j := by
    rw [← DecoSel.len_eq]
    exact len_typedAddr_deco (routeLifted C f conj s) lo tl P hmate hdl _ _
  by_cases hj : P.len j = 0
  · have h0 : DecoSel.den (typedDecoProgram (routeLifted C f conj s) lo tl P) (DT z)
        (.ref (typedAddr j (stripLift (R₀ := (C₀.datum f conj).withMirrors) (routeLifted C f conj s) lo P j o
          w.row.ρ)) 1 o) = [] := List.eq_nil_of_length_eq_zero (hlen.trans hj)
    rw [h0]
    simp [untypeSel]
  obtain ⟨x, y, hOr', hx, hy, hyd⟩ := hOr hj
  rw [← hyd z]
  exact hsuf z hz x y hOr' hx hy

end At

end SymPlGH.Record.Direct
