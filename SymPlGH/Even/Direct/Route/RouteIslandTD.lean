module

public import SymPlGH.Even.Direct.Route.RouteTypedTable
public import SymPlGH.Even.Direct.Route.RouteIslandCore
public import SymPlGH.Even.Direct.Even.EvenRouteTableNatural
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHyps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenLeafExpansions
public import SymPlGH.Even.Direct.ExprSigmaFacts

/-!
# The island data of the route at the typed datum

Lemmas 14.24 and 14.37, at the
lifts of the letters.

The probe evaluator runs on the typed datum. From the data of the island cores at the untyped datum (`RouteIslandC`) it
reads its data there:

* the typed table (`RouteIslandC.tdTable`, `RouteIslandC.tdX`): the typed images of the entries at the typed words of
  their words, the leaf entries on the words of the leaves only. An entry of the typed table is the typed image of a
  kept entry at a right lift (`RouteIslandC.tdTable_some`). So the typed table is forced up to its read layers
  (`RouteIslandC.tdX_forcedLists`), the outputs of its closure and local entries are bounded (`RouteIslandC.td_out`),
  and its closure and local entries (`RouteIslandC.finite_tdLocals`) and its leaf entries
  (`RouteIslandC.finite_tdLeaves`) are among the typed images of finitely many entries at the lifts;
* the typed gate family of the strips (`RouteIslandC.tdFar`, `tdDual`, `tdNext`, `tdGate`): the typed images of the
  gates at the matched pairs and the cup extensions elsewhere, all forced (`RouteIslandC.forced_tdGate`);
* the ports of the typed strips (`RouteIslandC.TdPortOK`): the typed ports of the legs, kept by the matched steps along
  the typed words of good letters (`RouteIslandC.tdPort`);
* every typed strip entry is the read gate of its typed word on the typed family at a typed port of a leg, the identity
  of the leg on the empty word (`RouteIslandC.tdStrip`, `RouteIslandC.tdStrip_port`).

With a bank of the probe rows at the input words of length at most `K + 2` these are the data of the tables of the
island evaluation (`RouteIslandC.exists_routeEntryFactors`): a finite set of nonzero numbers, fixed once
(`RouteIslandC.routeEntryFactors`), such that on every ledger whose values contain it the tables exist with the
hypotheses of the probe evaluator at every instance (`RouteIslandC.routeTables_of_ledger`), with one probe
representative of every line (Lemma 14.37: `RouteIslandC.RouteLedgerTablesR`, `RouteIslandC.routeTablesR_of_ledger`).
The local representatives of the tables may contain moreover the local matrices of a finite family of further local
maps at every labelling and twist (Lemma 14.37: `RouteIslandC.RouteLedgerTablesG`,
`RouteIslandC.exists_routeEntryFactorsG`), as the gates of the transports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Expressions with their words -/

section Sigma

variable {n : ℕ} {S : CouponSignature n}

/-- An expression equal with its words to one on the same source is it, retyped at its target. -/
theorem exists_eq_castTarget_of_sigma {u v v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u v'}
    (h : (⟨u, v, e⟩ : Σ a b, OExpr S a b) = ⟨u, v', e'⟩) : ∃ hv : v' = v, e = castTarget hv e' := by
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨hv, h₃⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₂)
  subst hv
  exact ⟨rfl, eq_of_heq h₃⟩

end Sigma

/-! ## The typed images of the entries -/

section Images

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation}
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e')

/-- The typed image of the entry of the table at given words and a right lift. -/
def typedEntryImage (l : ℕ) (us vs : Word) (ρ : Equiv.Perm V) :
    Option (Σ a b, OExpr (TD.datum f conj).signature a b) :=
  match h : table l us vs with
  | some e₀ => some ⟨_, _, LiftedLetters.typedImage I ρ e₀ (hU l us vs e₀ h)⟩
  | none => none

/-- The typed entry image of a table entry is the typed image of the entry. -/
theorem typedEntryImage_of_eq {l : ℕ} {us vs : Word}
    {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (he₀ : table l us vs = some e₀)
    (ρ : Equiv.Perm V) :
    typedEntryImage I hU l us vs ρ = some ⟨_, _, LiftedLetters.typedImage I ρ e₀ (hU _ _ _ _ he₀)⟩ := by
  unfold typedEntryImage
  split
  · rename_i e₁ h₁
    cases he₀.symm.trans h₁
    rfl
  · rename_i h₁
    cases he₀.symm.trans h₁

/-- **The typed images of finitely many entries at the lifts are finitely many.** -/
theorem finite_typedEntryImages (xs : List (ℕ × Word × Word)) :
    {E : Σ a b, OExpr (TD.datum f conj).signature a b |
      ∃ x ∈ xs, ∃ ρ : Equiv.Perm V, typedEntryImage I hU x.1 x.2.1 x.2.2 ρ = some E}.Finite := by
  have hdom : {y : (ℕ × Word × Word) × Equiv.Perm V | y.1 ∈ xs}.Finite :=
    ((List.finite_toSet xs).prod Set.finite_univ).subset fun y hy => ⟨hy, Set.mem_univ _⟩
  refine ((hdom.image fun y => typedEntryImage I hU y.1.1 y.1.2.1 y.1.2.2 y.2).preimage
    (Option.some_injective _).injOn).subset ?_
  rintro E ⟨x, hx, ρ, h⟩
  exact ⟨(x, ρ), hx, h⟩

end Images

/-! ## The caps with unread rails -/

section Caps

/-- **The caps of the expansion with unread rail caps have bounded size at the words of bounded length**: the genuine
caps of the rail words and the read caps of the others. -/
theorem exists_exprSize_datumCapAt_le {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
    (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (N : ℕ) :
    ∃ M : ℕ, ∀ (w : Word) (e : OExpr R.signature ((WordNode.dualWord w ++ w).map lo) []), w.length ≤ N →
      (datumExpansionAt lo hdual rail table).cap w = some e → Expr.exprSize e ≤ M := by
  obtain ⟨M₁, h₁⟩ := exists_exprSize_datumCap_le lo hdual table N
  obtain ⟨M₂, h₂⟩ := exists_exprSize_wordCap_le lo (letterCapOf lo hdual)
    (fun a => by simp only [letterCapOf, exprSize_castTarget, exprSize_castSource, Expr.exprSize]) N
  refine ⟨max M₁ M₂, fun w e hw he => ?_⟩
  have he' : wordCapAt lo (letterCapOf lo hdual) rail w = e := Option.some.inj he
  subst he'
  unfold wordCapAt
  split_ifs
  · exact le_max_of_le_right (h₂ w hw)
  · exact le_max_of_le_left (h₁ w _ hw rfl)

end Caps

/-! ## The typed data of the island cores -/

section Island

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)
  (I : (routeLifted TD f conj s).CouponImage (routeMat C f conj))
  (hU : ∀ l u v e', table l u v = some e' → Expr.Untwisted (routeLifted TD f conj s).σ e') (railT : Letter → Bool)

/-- **The entries kept at the typed datum** (Lemma 14.37): the leaf entries on the words of the leaves, and
every other entry. -/
def Keep (l : ℕ) (_us vs : Word) : Prop := D.leafL l = true → vs ∈ D.Zs

/-- **The typed table of the route** (Lemma 13.25): the typed images of the kept entries at their typed words. -/
def tdTable : ℕ → (u v : Word) → Option (OExpr (TD.datum f conj).signature (u.map TD.lo) (v.map TD.lo)) :=
  routeTypedTable C TD f conj s I table hU D.Keep

/-- **The expansion of the route at the typed datum**, its caps unread at the words of the typed rail letters `railT`
(Lemma 14.37). -/
def tdX : CompressedExpansion (TD.datum f conj).signature := TD.routeExpansion f conj railT (D.tdTable I hU)

/-- The far letters of the typed gates: the line letters, `ℓ₀` for the others. -/
def tdFar : Fin (TD.datum f conj).letters → Fin (TD.datum f conj).letters := farOf (lineTest M) D.ℓ₀

/-- The dual letters of the typed gates: the duals of the far letters. -/
def tdDual : Fin (TD.datum f conj).letters → Fin (TD.datum f conj).letters :=
  dualOf (TD.datum f conj) (lineTest M) D.ℓ₀

/-- The ports after the typed gates. -/
def tdNext (a : Fin (TD.datum f conj).letters) (Q : List (Fin (TD.datum f conj).letters)) :
    List (Fin (TD.datum f conj).letters) :=
  typedNext (routeLifted TD f conj s) D.leg D.good (lineTest M) D.ℓ₀ a Q

/-- **The typed gate family of the strips** (Lemma 14.37 at the lifts): at a matched pair the typed image of the gate of
the
letter at the leg port, read at the lift of the pair; at any other pair the cup extension of the port. -/
def tdGate (a : Fin (TD.datum f conj).letters) (Q : List (Fin (TD.datum f conj).letters)) :
    OExpr (TD.datum f conj).signature Q ([D.tdFar a] ++ (D.tdNext a Q ++ [D.tdDual a])) :=
  typedGate (R₀ := C.datum f conj) (routeLifted TD f conj s) D.leg D.good (lineTest M) D.ℓ₀ D.far D.dualL D.nextPort
    D.gate D.gateLaws I a Q

/-- **The ports of the typed strips** (Lemma 14.37 at the typed datum): a typed port of a leg at a lift, read along the
typed word of a word of good letters from that lift. -/
def TdPortOK (W' Q' : List (Fin (TD.datum f conj).letters)) : Prop :=
  ∃ (W P : List (Fin (C.datum f conj).letters)) (l : Equiv.Perm V), D.leg P ∧ (∀ a ∈ W, D.good a) ∧
    W' = (routeLifted TD f conj s).word W l ∧ Q' = (routeLifted TD f conj s).word P l

open Classical in
/-- **The strip words of the typed table**: the typed word of the strip word of the entry read at the typed words. -/
def tdStripOf (l : ℕ) (u' v' : Word) : Option (List (Fin (TD.datum f conj).letters)) :=
  if h : ∃ x, TypedEntryAt C TD f conj s table D.Keep l u' v' x then
    (D.stripOf l h.choose.1 h.choose.2.1).map fun W => (routeLifted TD f conj s).word W h.choose.2.2
  else none

variable {D I hU}

/-- **An entry of the typed table is the typed image of a kept entry of the table at a right lift**, with their
words. -/
theorem tdTable_some {l : ℕ} {u' v' : Word} {e' : OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo)}
    (h : D.tdTable I hU l u' v' = some e') :
    ∃ hx : (∃ x, TypedEntryAt C TD f conj s table D.Keep l u' v' x),
      (⟨_, _, e'⟩ : Σ a b, OExpr (TD.datum f conj).signature a b) =
        ⟨_, _, LiftedLetters.typedImage I hx.choose.2.2 hx.choose_spec.choose
          (hU _ _ _ _ hx.choose_spec.choose_spec.1)⟩ := by
  unfold tdTable routeTypedTable at h
  by_cases hx : ∃ x, TypedEntryAt C TD f conj s table D.Keep l u' v' x
  · rw [dite_eq_left hx] at h
    cases h
    exact ⟨hx, (sigma_castSource _ _).trans ((sigma_castTarget _ _).trans (sigma_typedEntry _ _ _))⟩
  · rw [dite_eq_right hx] at h
    cases h

variable (D I hU) in
/-- **The typed table is forced up to its read layers** (Lemmas 14.24 and 14.34). -/
theorem tdX_forcedLists (hB1 : B 1 = 1) : (D.tdX I hU railT).ForcedLists (TD.datum f conj) laws :=
  TD.forcedLists_routeExpansion laws railT (D.tdTable I hU) fun _ _ _ _ he' => by
    obtain ⟨hx, hσ⟩ := tdTable_some he'
    exact forcedR_of_sigma hσ.symm (LiftedLetters.forcedR_typedImage I laws B hB1 _ _ _
      (D.forced _ _ _ _ hx.choose_spec.choose_spec.1))

/-- **The outputs of the closure and local entries of the typed table are bounded** by the bound of the ports. -/
theorem td_out (l : ℕ) (u' v' : Word) (e' : OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo))
    (hl : (D.closeL l || D.localL l) = true) (he' : D.tdTable I hU l u' v' = some e') : v'.length ≤ D.K := by
  obtain ⟨hx, -⟩ := tdTable_some he'
  rw [← hx.choose_spec.choose_spec.2.2.2, routeTypedWord, length_typedWordAt]
  exact D.hout l _ _ _ hl hx.choose_spec.choose_spec.1

variable (D I hU) in
/-- **The closure and local entries of the typed table are finitely many**: they are typed images of the finitely many
closure and local entries at the lifts. -/
theorem finite_tdLocals : {E : Σ a b, OExpr (TD.datum f conj).signature a b | ∃ (l : ℕ) (u' v' : Word)
    (e' : OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo)),
      (D.closeL l || D.localL l) = true ∧ D.tdTable I hU l u' v' = some e' ∧ E = ⟨_, _, e'⟩}.Finite := by
  refine (finite_typedEntryImages I hU D.locals).subset ?_
  rintro E ⟨l, u', v', e', hl, he', rfl⟩
  obtain ⟨hx, hσ⟩ := tdTable_some he'
  exact ⟨(l, hx.choose.1, hx.choose.2.1), D.locals_mem _ _ _ _ hl hx.choose_spec.choose_spec.1, hx.choose.2.2,
    (typedEntryImage_of_eq I hU hx.choose_spec.choose_spec.1 _).trans (congrArg some hσ.symm)⟩

variable (D I hU) in
/-- **The leaf entries of the typed table are finitely many**: they are typed images of the finitely many leaf entries
on the words of the leaves at the lifts. -/
theorem finite_tdLeaves : {E : Σ a b, OExpr (TD.datum f conj).signature a b | ∃ (l : ℕ) (u' v' : Word)
    (e' : OExpr (TD.datum f conj).signature (u'.map (D.tdX I hU railT).letterOf) (v'.map (D.tdX I hU railT).letterOf)),
      D.leafL l = true ∧ (D.tdX I hU railT).table l u' v' = some e' ∧ E = ⟨_, _, e'⟩}.Finite := by
  refine (finite_typedEntryImages I hU D.leafEntries).subset ?_
  rintro E ⟨l, u', v', e', hl, he', rfl⟩
  obtain ⟨hx, hσ⟩ := tdTable_some (D := D) (I := I) (hU := hU) he'
  exact ⟨(l, hx.choose.1, hx.choose.2.1),
    D.leafEntries_mem _ _ _ _ hl hx.choose_spec.choose_spec.1 (hx.choose_spec.choose_spec.2.1 hl), hx.choose.2.2,
    (typedEntryImage_of_eq I hU hx.choose_spec.choose_spec.1 _).trans (congrArg some hσ.symm)⟩

variable (D I hU) in
/-- The caps of the typed expansion have bounded size at the words of bounded length. -/
theorem tdX_cap (N : ℕ) : ∃ Mc : ℕ, ∀ (w : Word)
    (e₀ : OExpr (TD.datum f conj).signature ((WordNode.dualWord w ++ w).map (D.tdX I hU railT).letterOf) []),
      w.length ≤ N → (D.tdX I hU railT).cap w = some e₀ → Expr.exprSize e₀ ≤ Mc := by
  obtain ⟨Mc, hMc⟩ := exists_exprSize_datumCapAt_le (R := TD.datum f conj) TD.lo
    (TD.lo_dual_datum (f := f) (conj := conj)) railT (D.tdTable I hU) N
  exact ⟨Mc, fun w e₀ hw he => hMc w e₀ hw he⟩

/-! ## The typed gate family -/

variable (D I) in
/-- **The typed gates are forced** (Lemmas 14.24 and 14.37 at the lifts): the typed image of a gate
forced at every lift,
or
the cup extension. -/
theorem forced_tdGate (hB1 : B 1 = 1) (a : Fin (TD.datum f conj).letters) (Q : List (Fin (TD.datum f conj).letters)) :
    Forced (TD.datum f conj) laws (D.tdGate I a Q) := by
  unfold tdGate typedGate
  split_ifs with h
  · exact (forced_castSource _ _).mpr ((forced_castTarget _ _).mpr
      (LiftedLetters.forced_typedImage I laws B hB1 _ _ _ (D.gateForced _ _)))
  · exact (forced_castTarget _ _).mpr (forced_cupGate laws a Q)

/-- **The matched step keeps the ports of the typed strips** (Lemma 14.37): after a typed good letter at its lift, the
typed port of the leg at the lift after the letter, of the same length. -/
theorem tdPort (a' : Fin (TD.datum f conj).letters) (W' Q' : List (Fin (TD.datum f conj).letters))
    (h : D.TdPortOK (a' :: W') Q') : D.TdPortOK W' (D.tdNext a' Q') ∧ (D.tdNext a' Q').length = Q'.length := by
  obtain ⟨W, P, l, hP, hW, hW', rfl⟩ := h
  cases W with
  | nil => simp [LiftedLetters.word] at hW'
  | cons a W =>
      simp only [LiftedLetters.word, List.cons.injEq] at hW'
      obtain ⟨rfl, rfl⟩ := hW'
      have ha : D.good a := hW a List.mem_cons_self
      unfold tdNext
      erw [D.gateLaws.typedNext_matched hP ha l]
      exact ⟨⟨W, P, (routeLifted TD f conj s).σ a * l, hP, fun b hb => hW b (List.mem_cons_of_mem a hb), rfl, rfl⟩,
        ((routeLifted TD f conj s).length_word P _).trans ((routeLifted TD f conj s).length_word P l).symm⟩

/-! ## The typed strips -/

/-- A strip entry of the table at a right lift has the read gate of its typed word on the typed family as typed image,
at a typed port of a leg. -/
theorem tdStrip_entry {l : ℕ} (hl : D.stripL l = true) {us vs : Word} {ρ : Equiv.Perm V}
    {e₀ : OExpr (C.datum f conj).signature (us.map C.lo) (vs.map C.lo)} (he₀ : table l us vs = some e₀)
    (P : Expr.Untwisted (routeLifted TD f conj s).σ e₀) {u' : Word} (hu : routeTypedWord C TD f conj s us ρ = u') :
    ∃ W', (D.stripOf l us vs).map (fun W => (routeLifted TD f conj s).word W ρ) = some W' ∧
      D.TdPortOK W' (u'.map TD.lo) ∧
        (⟨_, _, LiftedLetters.typedImage I ρ e₀ P⟩ : Σ a b, OExpr (TD.datum f conj).signature a b) =
          ⟨_, _, readFold D.tdFar D.tdDual D.tdNext (D.tdGate I) W' (u'.map TD.lo)⟩ := by
  subst hu
  obtain ⟨W, hWg, hst, hleg, hv₀, rfl⟩ := D.strip l us vs e₀ hl he₀
  have hQ : (routeTypedWord C TD f conj s us ρ).map TD.lo = (routeLifted TD f conj s).word (us.map C.lo) ρ :=
    (map_typedWordAt_route C TD f conj s us _).trans
      (congrArg ((routeLifted TD f conj s).word (us.map C.lo)) (D.gateLaws.leftLift_leg hleg ρ))
  refine ⟨(routeLifted TD f conj s).word W ρ,
    (congrArg (Option.map fun W => (routeLifted TD f conj s).word W ρ) hst).trans rfl,
    ⟨W, us.map C.lo, ρ, hleg, hWg, rfl, hQ⟩, ?_⟩
  have hRF := TypedGateLaws.sigma_typedImage_readFold (R₀ := C.datum f conj) (T := routeLifted TD f conj s)
    (ℓ₀T := D.ℓ₀) I D.gateLaws hWg hleg ρ ((untwisted_castTarget hv₀ _).mp P)
  exact (congrArg (fun x => (⟨_, _, x⟩ : Σ a b, OExpr (TD.datum f conj).signature a b))
    (typedImage_castTarget I ρ hv₀ _ P)).trans ((sigma_castTarget _ _).trans (hRF.trans
      (congrArg (fun Q => (⟨_, _, readFold D.tdFar D.tdDual D.tdNext (D.tdGate I)
        ((routeLifted TD f conj s).word W ρ) Q⟩ : Σ a b, OExpr (TD.datum f conj).signature a b)) hQ.symm)))

/-- **Every typed strip entry is the read gate of its typed word on the typed family** (Lemma 14.37 at the
lifts), the typed word at a typed port of a leg; on the empty word the read gate is the identity of the leg. -/
theorem tdStrip (l : ℕ) (u' v' : Word) (e' : OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo))
    (hl : D.stripL l = true) (he' : D.tdTable I hU l u' v' = some e') :
    ∃ W', D.tdStripOf l u' v' = some W' ∧ D.TdPortOK W' (u'.map TD.lo) ∧
      ∃ hv : W'.map D.tdFar ++ (innerPort D.tdNext W' (u'.map TD.lo) ++ (W'.map D.tdDual).reverse) = v'.map TD.lo,
        e' = castTarget hv (readFold D.tdFar D.tdDual D.tdNext (D.tdGate I) W' (u'.map TD.lo)) := by
  unfold tdTable routeTypedTable at he'
  by_cases hx : ∃ x, TypedEntryAt C TD f conj s table D.Keep l u' v' x
  · rw [dite_eq_left hx] at he'
    cases he'
    rw [tdStripOf, dite_eq_left hx]
    obtain ⟨W', hst, hport, hσ⟩ := tdStrip_entry (I := I) hl hx.choose_spec.choose_spec.1
      (hU _ _ _ _ hx.choose_spec.choose_spec.1) hx.choose_spec.choose_spec.2.2.1
    exact ⟨W', hst, hport, exists_eq_castTarget_of_sigma ((sigma_castSource _ _).trans
      ((sigma_castTarget _ _).trans ((sigma_typedEntry _ _ _).trans hσ)))⟩
  · rw [dite_eq_right hx] at he'
    cases he'

/-- **The strip words of the typed strip entries are at typed ports of legs.** -/
theorem tdStrip_port (l : ℕ) (u' v' : Word) (e' : OExpr (TD.datum f conj).signature (u'.map TD.lo) (v'.map TD.lo))
    (W' : List (Fin (TD.datum f conj).letters)) (hl : D.stripL l = true) (he' : D.tdTable I hU l u' v' = some e')
    (hW' : D.tdStripOf l u' v' = some W') : D.TdPortOK W' (u'.map TD.lo) := by
  obtain ⟨W'', hst, hport, -⟩ := tdStrip l u' v' e' hl he'
  obtain rfl := Option.some.inj (hst.symm.trans hW')
  exact hport

/-! ## The tables of the island evaluation -/

variable (D I hU) in
/-- **The tables of the island evaluation of the route on the ledgers containing a set of numbers** (Lemma 14.37): on
every ledger whose values contain `F` there are tables whose ledger pays the proportionality
coefficients of the rows `rowL` of the occurrences against the representatives of the row evaluator and their
conjugates, whose row evaluator contains the lines of the bank `rep` and the read-offs of the probe representatives,
and whose handles satisfy the hypotheses of the probe evaluator on the typed expansion of the route at every instance
whose coupons have output selected words of their output letters, whose word coordinates are bounded and are the slots
of the readers at the table nodes, whose strip entries are the read gates of their words (Lemma 14.37) and whose leaf
labellings are unique. -/
def RouteLedgerTables {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ} {S : CouponSignature nT}
    {H : Type} {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
    {n : ℕ} (rep : Fin n → M.FullRow) (F : Set L.K) : Prop :=
  ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ), (∀ c ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) →
    ∃ (Tab : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tab),
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
      (∀ x, InLines rep x → InLines Tab.rep x) ∧
      (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
        (r : Fin P.n), InLines Tab.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧
      ∀ (wt : Λ → ℕ) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
        (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (ws : WordProgram)
        (wp : CExpr (TD.datum f conj).signature → List ℕ) (A : SelAlg (TD.datum f conj)) (O : ℕ → A.Sel)
        (Q : CExpr (TD.datum f conj).signature → A.Sel → Prop)
        (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
          SelWord (TD.datum f conj)),
        (∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
          (couponOut k g su).letters = (TD.datum f conj).signature.output k) →
        (∀ c : CExpr (TD.datum f conj).signature, IsWordNode c →
          ∀ {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
            CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
              ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) →
        (∀ l s t e', (D.tdX I hU railT).table l (portWordAt ws s) (portWordAt ws t) = some e' →
          wp (.table l s t) = readSlots e') →
        (∀ l s t W σ, D.stripL l = true → D.tdStripOf l (portWordAt ws s) (portWordAt ws t) = some W →
          Q (.table l s t) σ → (A.den σ).letters = W.map D.tdFar ++ (W.map D.tdDual).reverse) →
        (∀ c : CExpr (TD.datum f conj).signature, isLeafC D.leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
          {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2,
              ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ →
                ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ' → ℓ = ℓ') →
        ProbeHyps ML code hr ws wp A P (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
          (localH ML code hr ws wp A P (D.tdX I hU railT) O Q wt)
          (stripSH code ws (D.tdX I hU railT) A P O D.tdNext D.tdStripOf
            (gateH ML P D.tdFar D.tdDual D.tdNext (D.tdGate I) D.K wt) (idProbeH ML P wt) (idLH ML P D.K wt))
          (leafH ML code hr ws wp A P (D.tdX I hU railT) O Q wt) (D.tdX I hU railT) O Q D.K couponOut

variable (D I hU) in
/-- **The reduced tables of the island evaluation of the route on the ledgers containing a set of
numbers** (Lemma 14.37):
as `RouteLedgerTables`, the probe representatives spanning distinct lines. On every ledger
whose values contain `F` there are tables whose ledger pays the proportionality
coefficients of the rows `rowL` of the occurrences against the representatives of the row evaluator and their
conjugates, whose row evaluator contains the lines of the bank `rep` and the read-offs of the probe representatives,
and whose handles satisfy the hypotheses of the probe evaluator on the typed expansion of the route at every instance
whose coupons have output selected words of their output letters, whose word coordinates are bounded and are the slots
of the readers at the table nodes, whose strip entries are the read gates of their words (Lemma 14.37) and whose leaf
labellings are unique. -/
def RouteLedgerTablesR {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ} {S : CouponSignature nT}
    {H : Type} {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
    {n : ℕ} (rep : Fin n → M.FullRow) (F : Set L.K) : Prop :=
  ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ), (∀ c ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) →
    ∃ (Tab : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tab),
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
      (∀ x, InLines rep x → InLines Tab.rep x) ∧
      (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
        (r : Fin P.n), InLines Tab.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
      ∀ (wt : Λ → ℕ) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
        (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (ws : WordProgram)
        (wp : CExpr (TD.datum f conj).signature → List ℕ) (A : SelAlg (TD.datum f conj)) (O : ℕ → A.Sel)
        (Q : CExpr (TD.datum f conj).signature → A.Sel → Prop)
        (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
          SelWord (TD.datum f conj)),
        (∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
          (couponOut k g su).letters = (TD.datum f conj).signature.output k) →
        (∀ c : CExpr (TD.datum f conj).signature, IsWordNode c →
          ∀ {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
            CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
              ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) →
        (∀ l s t e', (D.tdX I hU railT).table l (portWordAt ws s) (portWordAt ws t) = some e' →
          wp (.table l s t) = readSlots e') →
        (∀ l s t W σ, D.stripL l = true → D.tdStripOf l (portWordAt ws s) (portWordAt ws t) = some W →
          Q (.table l s t) σ → (A.den σ).letters = W.map D.tdFar ++ (W.map D.tdDual).reverse) →
        (∀ c : CExpr (TD.datum f conj).signature, isLeafC D.leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
          {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2,
              ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ →
                ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ' → ℓ = ℓ') →
        ProbeHyps ML code hr ws wp A P (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
          (localH ML code hr ws wp A P (D.tdX I hU railT) O Q wt)
          (stripSH code ws (D.tdX I hU railT) A P O D.tdNext D.tdStripOf
            (gateH ML P D.tdFar D.tdDual D.tdNext (D.tdGate I) D.K wt) (idProbeH ML P wt) (idLH ML P D.K wt))
          (leafH ML code hr ws wp A P (D.tdX I hU railT) O Q wt) (D.tdX I hU railT) O Q D.K couponOut

variable (D I hU) in
/-- **The reduced tables of the island evaluation of the route with further local maps on the ledgers containing a set
of numbers** (Lemma 14.37): as `RouteLedgerTablesR`, the local representatives containing
moreover the local matrices of the members of a finite family `Gx` at every labelling and twist. On every ledger whose
values contain `F` there are tables whose ledger pays the proportionality
coefficients of the rows `rowL` of the occurrences against the representatives of the row evaluator and their
conjugates, whose row evaluator contains the lines of the bank `rep` and the read-offs of the probe representatives,
and whose handles satisfy the hypotheses of the probe evaluator on the typed expansion of the route at every instance
whose coupons have output selected words of their output letters, whose word coordinates are bounded and are the slots
of the readers at the table nodes, whose strip entries are the read gates of their words (Lemma 14.37) and whose leaf
labellings are unique. -/
def RouteLedgerTablesG {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ} {S : CouponSignature nT}
    {H : Type} {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
    {n : ℕ} (rep : Fin n → M.FullRow) {mG : ℕ}
    (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v) (F : Set L.K) : Prop :=
  ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ), (∀ c ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) →
    ∃ (Tab : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tab),
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
      (∀ x, InLines rep x → InLines Tab.rep x) ∧
      (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
        (r : Fin P.n), InLines Tab.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
      (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2)
        (h : (TD.datum f conj).Perms), ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
      ∀ (wt : Λ → ℕ) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
        (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (ws : WordProgram)
        (wp : CExpr (TD.datum f conj).signature → List ℕ) (A : SelAlg (TD.datum f conj)) (O : ℕ → A.Sel)
        (Q : CExpr (TD.datum f conj).signature → A.Sel → Prop)
        (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
          SelWord (TD.datum f conj)),
        (∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
          (couponOut k g su).letters = (TD.datum f conj).signature.output k) →
        (∀ c : CExpr (TD.datum f conj).signature, IsWordNode c →
          ∀ {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
            CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
              ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) →
        (∀ l s t e', (D.tdX I hU railT).table l (portWordAt ws s) (portWordAt ws t) = some e' →
          wp (.table l s t) = readSlots e') →
        (∀ l s t W σ, D.stripL l = true → D.tdStripOf l (portWordAt ws s) (portWordAt ws t) = some W →
          Q (.table l s t) σ → (A.den σ).letters = W.map D.tdFar ++ (W.map D.tdDual).reverse) →
        (∀ c : CExpr (TD.datum f conj).signature, isLeafC D.leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
          {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2,
              ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ →
                ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ' → ℓ = ℓ') →
        ProbeHyps ML code hr ws wp A P (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
          (localH ML code hr ws wp A P (D.tdX I hU railT) O Q wt)
          (stripSH code ws (D.tdX I hU railT) A P O D.tdNext D.tdStripOf
            (gateH ML P D.tdFar D.tdDual D.tdNext (D.tdGate I) D.K wt) (idProbeH ML P wt) (idLH ML P D.K wt))
          (leafH ML code hr ws wp A P (D.tdX I hU railT) O Q wt) (D.tdX I hU railT) O Q D.K couponOut

variable (D I hU) in
/-- **The reduced tables of the island evaluation of the route with further local maps, paying the coefficients of a
finite set of rows, on the ledgers containing a set of numbers** (Lemma 14.37): as
`RouteLedgerTablesG`, the ledger paying moreover the proportionality coefficients of the rows of `rows` against the
representatives of the row evaluator. -/
def RouteLedgerTablesRows {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ} {S : CouponSignature nT}
    {H : Type} {readers : Fin nT → ℕ}
    (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
    {n : ℕ} (rep : Fin n → M.FullRow) {mG : ℕ}
    (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v) (rows : Set M.FullRow) (F : Set L.K) : Prop :=
  ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ), (∀ c ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) →
    ∃ (Tab : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tab),
      (∀ c ∈ rowScales rows Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
      (∀ c ∈ couponScales rowL Tab.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
      (∀ x, InLines rep x → InLines Tab.rep x) ∧
      (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
        (r : Fin P.n), InLines Tab.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
      (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2)
        (h : (TD.datum f conj).Perms), ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
      ∀ (wt : Λ → ℕ) {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
        (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (ws : WordProgram)
        (wp : CExpr (TD.datum f conj).signature → List ℕ) (A : SelAlg (TD.datum f conj)) (O : ℕ → A.Sel)
        (Q : CExpr (TD.datum f conj).signature → A.Sel → Prop)
        (couponOut : Fin (TD.datum f conj).signature.coupons → (TD.datum f conj).Perms → SelWord (TD.datum f conj) →
          SelWord (TD.datum f conj)),
        (∀ k g (su : SelWord (TD.datum f conj)), su.letters = (TD.datum f conj).signature.input k →
          (couponOut k g su).letters = (TD.datum f conj).signature.output k) →
        (∀ c : CExpr (TD.datum f conj).signature, IsWordNode c →
          ∀ {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
            CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
              ∀ p ∈ wp c, p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) →
        (∀ l s t e', (D.tdX I hU railT).table l (portWordAt ws s) (portWordAt ws t) = some e' →
          wp (.table l s t) = readSlots e') →
        (∀ l s t W σ, D.stripL l = true → D.tdStripOf l (portWordAt ws s) (portWordAt ws t) = some W →
          Q (.table l s t) σ → (A.den σ).letters = W.map D.tdFar ++ (W.map D.tdDual).reverse) →
        (∀ c : CExpr (TD.datum f conj).signature, isLeafC D.leafL c = true → ∀ (y : List (Fin d)) (off : ℕ)
          {E : Σ u v, OExpr (TD.datum f conj).signature u v} {ps : List ℕ},
          CExpr.expandVars (D.tdX I hU railT) ws c = some (E, ps) →
            ∀ ℓ ℓ' : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2,
              ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ →
                ProbeAdmits laws code hr ws wp A (D.tdX I hU railT) O Q c y off E ps ℓ' → ℓ = ℓ') →
        ProbeHyps ML code hr ws wp A P (isLocalC D.closeL D.localL) (isStripC D.stripL) (isLeafC D.leafL)
          (localH ML code hr ws wp A P (D.tdX I hU railT) O Q wt)
          (stripSH code ws (D.tdX I hU railT) A P O D.tdNext D.tdStripOf
            (gateH ML P D.tdFar D.tdDual D.tdNext (D.tdGate I) D.K wt) (idProbeH ML P wt) (idLH ML P D.K wt))
          (leafH ML code hr ws wp A P (D.tdX I hU railT) O Q wt) (D.tdX I hU railT) O Q D.K couponOut

variable (D I hU) in
/-- The tables paying the coefficients of a set of rows are reduced tables with further local maps. -/
theorem routeLedgerTablesG_of_Rows {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {nT : ℕ}
    {S : CouponSignature nT} {H : Type} {readers : Fin nT → ℕ}
    {rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow}
    {n : ℕ} {rep : Fin n → M.FullRow} {mG : ℕ} {Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v}
    {rows : Set M.FullRow} {F : Set L.K} (h : D.RouteLedgerTablesRows I hU railT ML rowL rep Gx rows F) :
    D.RouteLedgerTablesG I hU railT ML rowL rep Gx F := by
  intro Λ _ val hval
  obtain ⟨Tab, P, Rd, -, h⟩ := h val hval
  exact ⟨Tab, P, Rd, h⟩

variable (D I hU) in
/-- The reduced tables with further local maps are reduced tables of the island evaluation of the route. -/
theorem routeLedgerTablesR_of_G {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {nT : ℕ}
    {S : CouponSignature nT} {H : Type} {readers : Fin nT → ℕ}
    {rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow}
    {n : ℕ} {rep : Fin n → M.FullRow} {mG : ℕ} {Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v}
    {F : Set L.K} (h : D.RouteLedgerTablesG I hU railT ML rowL rep Gx F) :
    D.RouteLedgerTablesR I hU railT ML rowL rep F := by
  intro Λ _ val hval
  obtain ⟨Tab, P, Rd, h₁, h₂, h₃, h₄, h₅, -, h₇⟩ := h val hval
  exact ⟨Tab, P, Rd, h₁, h₂, h₃, h₄, h₅, h₇⟩

variable (D I hU) in
/-- The reduced tables are tables of the island evaluation of the route. -/
theorem routeLedgerTables_of_reduced {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {nT : ℕ}
    {S : CouponSignature nT} {H : Type} {readers : Fin nT → ℕ}
    {rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
      (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
        tv.map Sigma.fst = v → Fin M.blocks → M.FullRow}
    {n : ℕ} {rep : Fin n → M.FullRow} {F : Set L.K} (h : D.RouteLedgerTablesR I hU railT ML rowL rep F) :
    D.RouteLedgerTables I hU railT ML rowL rep F := by
  intro Λ _ val hval
  obtain ⟨Tab, P, Rd, h₁, h₂, h₃, h₄, -, h₆⟩ := h val hval
  exact ⟨Tab, P, Rd, h₁, h₂, h₃, h₄, h₆⟩

section Factors

variable (D I hU) (hB1 : B 1 = 1) {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {nT : ℕ}
  {S : CouponSignature nT} {H : Type} [Finite H] {readers : Fin nT → ℕ}
  (rowL : H → ∀ {u v : List (Fin nT)} (e : OExpr S u v), Expr.Labels (TD.datum f conj).Perms readers e →
    (TD.datum f conj).Perms → H → ∀ tu tv : List (Σ a : Fin nT, Fin (readers a)), tu.map Sigma.fst = u →
      tv.map Sigma.fst = v → Fin M.blocks → M.FullRow)
  (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0) (inBlock outCol : Fin n → Fin M.blocks)
  (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r) (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
  (hbank : ProbeRowBank ML (D.K + 2))

include hB1 hrep hin hout' hbank in
/-- **The factors of the tables of the island evaluation of the route, paying the coefficients of a finite set of rows**
(Lemma 14.37, at the typed datum): as `exists_routeEntryFactorsG`, the ledger paying
moreover the proportionality coefficients of the rows of a finite set `rows` against the representatives of the row
evaluator. -/
theorem exists_routeEntryFactorsRows {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v)
    (rows : Set M.FullRow) (hrows : rows.Finite) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ D.RouteLedgerTablesRows I hU railT ML rowL rep Gx rows F := by
  obtain ⟨mL, Ex, hEx⟩ := exists_fin_enum (D.finite_tdLocals I hU)
  obtain ⟨mF, Fx, hFx⟩ := exists_fin_enum (finite_leafExpansions (D.tdX I hU railT) D.leafL
    (D.finite_tdLeaves I hU railT) (D.tdX_cap I hU railT))
  obtain ⟨F, hF, hF0, hcore⟩ := exists_islandTables_probeHyps_factorsRows ML rowL n rep hrep inBlock outCol hin hout'
    (D.tdX I hU railT) D.closeL D.localL D.stripL D.leafL D.K hbank (Fin.append Ex Gx) Fx
    (fun l us vs e' hl he' => by
      obtain ⟨i, hi⟩ := hEx _ ⟨l, us, vs, e', hl, he', rfl⟩
      exact ⟨Fin.castAdd mG i, by rw [Fin.append_left]; exact hi⟩)
    (fun ws c hc ht {_} {ps} hE => hFx _ ⟨ws, c, ps, hc, ht, hE⟩) D.tdFar D.tdDual D.tdNext (D.tdGate I)
    (gateTerm (D.tdGate I) (D.forced_tdGate I hB1)) (gateLabels (D.tdGate I) (D.forced_tdGate I hB1))
    D.tdStripOf (D.tdX_forcedLists I hU railT hB1)
    (fun l us vs e' hl he' => td_out (I := I) (hU := hU) l us vs e' hl he')
    D.TdPortOK (fun a W Q' h => tdPort a W Q' h)
    (fun l us vs e' hl he' => by
      obtain ⟨W', hst, -, hv⟩ := tdStrip (I := I) (hU := hU) l us vs e' hl he'
      exact ⟨W', hst, hv⟩)
    (fun l us vs e' W hl he' hW => tdStrip_port (I := I) (hU := hU) l us vs e' W hl he' hW)
    (fun a Q' => readSlots_forced _ (D.forced_tdGate I hB1 a Q'))
    (gateTerm_eq (D.tdGate I) (D.forced_tdGate I hB1)) (gateLabels_consistent (D.tdGate I) (D.forced_tdGate I hB1))
    (gate_topLabel (D.tdGate I) (D.forced_tdGate I hB1))
    (isLine_farOf (fun _ h => (lineTest_eq_true.mp h).1) D.line_ℓ₀)
    (isLine_dualOf (fun _ h => (lineTest_eq_true.mp h).2) D.line_ℓ₀) rows hrows
  refine ⟨F, hF, hF0, fun val hled => ?_⟩
  obtain ⟨Tab, P, Rd, h₁, h₂, hrs, h₃, h₄, h₅, hcx, h₇⟩ := hcore val hled
  exact ⟨Tab, P, Rd, hrs, h₁, h₂, h₃, h₄, h₅,
    fun E ⟨i, hi⟩ ℓ h => hcx E ⟨Fin.natAdd mL i, by rw [Fin.append_right]; exact hi⟩ ℓ h, h₇⟩

include hB1 hrep hin hout' hbank in
/-- **The factors of the tables of the island evaluation of the route, with the hypotheses of the probe evaluator at
every instance** (Lemma 14.37, at the typed datum): from a bank `rep` of the full
rows of the row evaluator, the rows `rowL` of the occurrences and a bank of the probe rows at the input words of length
at most `K + 2`, a finite set of nonzero numbers on whose ledgers the tables of the island evaluation exist, with one
probe representative of every line (Lemma 14.37) and the local matrices of the members of a finite family `Gx` of
further local maps among the local representatives (Lemma 14.37). -/
theorem exists_routeEntryFactorsG {mG : ℕ} (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ D.RouteLedgerTablesG I hU railT ML rowL rep Gx F := by
  obtain ⟨F, hF, hF0, h⟩ := D.exists_routeEntryFactorsRows I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout'
    hbank Gx ∅ Set.finite_empty
  exact ⟨F, hF, hF0, D.routeLedgerTablesG_of_Rows I hU railT h⟩

include hB1 hrep hin hout' hbank in
/-- **The factors of the tables of the island evaluation of the route, with the hypotheses of the probe evaluator at
every instance** (Lemma 14.37, at the typed datum): from a bank `rep` of the full
rows of the row evaluator, the rows `rowL` of the occurrences and a bank of the probe rows at the input words of length
at most `K + 2`, a finite set of nonzero numbers on whose ledgers the tables of the island evaluation exist, with one
probe representative of every line (Lemma 14.37). -/
theorem exists_routeEntryFactorsR :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ D.RouteLedgerTablesR I hU railT ML rowL rep F := by
  obtain ⟨F, hF, hF0, h⟩ := D.exists_routeEntryFactorsG I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank
    (Fin.elim0 : Fin 0 → Σ u v, OExpr (TD.datum f conj).signature u v)
  exact ⟨F, hF, hF0, D.routeLedgerTablesR_of_G I hU railT h⟩

/-- **The factors of the tables of the island evaluation of the route** (Lemma 14.37), fixed once. -/
def routeEntryFactors : Set L.K :=
  Classical.choose (D.exists_routeEntryFactorsR I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank)

/-- **On every ledger whose values contain the factors the reduced tables of the island evaluation of the route exist**,
with the hypotheses of the probe evaluator at every instance (Lemma 14.37). -/
theorem routeTablesR_of_ledger : D.RouteLedgerTablesR I hU railT ML rowL rep
    (D.routeEntryFactors I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank) :=
  (Classical.choose_spec
    (D.exists_routeEntryFactorsR I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank)).2.2

/-- **On every ledger whose values contain the factors the tables of the island evaluation of the route exist**, with
the hypotheses of the probe evaluator at every instance (Lemma 14.37). -/
theorem routeTables_of_ledger : D.RouteLedgerTables I hU railT ML rowL rep
    (D.routeEntryFactors I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank) :=
  D.routeLedgerTables_of_reduced I hU railT
    (D.routeTablesR_of_ledger I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank)

include hB1 hrep hin hout' hbank in
/-- **The factors of the tables of the island evaluation of the route paying the coefficients of a finite set of
rows** (Lemma 14.37), fixed once. -/
def routeEntryFactorsRows (rows : Set M.FullRow) (hrows : rows.Finite) : Set L.K :=
  Classical.choose (D.exists_routeEntryFactorsRows I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank
    (Fin.elim0 : Fin 0 → Σ u v, OExpr (TD.datum f conj).signature u v) rows hrows)

/-- **On every ledger whose values contain the factors paying a finite set of rows the reduced tables of the island
evaluation of the route exist, paying the coefficients of these rows**, with the hypotheses of the probe evaluator at
every instance (Lemma 14.37). -/
theorem routeTablesRows_of_ledger (rows : Set M.FullRow) (hrows : rows.Finite) :
    D.RouteLedgerTablesRows I hU railT ML rowL rep (Fin.elim0 : Fin 0 → Σ u v, OExpr (TD.datum f conj).signature u v)
      rows (D.routeEntryFactorsRows I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout' hbank rows hrows) :=
  (Classical.choose_spec (D.exists_routeEntryFactorsRows I hU railT hB1 ML rowL n rep hrep inBlock outCol hin hout'
    hbank (Fin.elim0 : Fin 0 → Σ u v, OExpr (TD.datum f conj).signature u v) rows hrows)).2.2

end Factors

end RouteIslandC

end Island

end SymPlGH.Record.Direct
