module

public import SymPlGH.Even.Direct.Route.RouteIslandDataL
public import SymPlGH.Even.Direct.Route.RouteIslandTD
public import SymPlGH.Evaluation.Odd.Record.MirrorReadFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuildL
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig
public import SymPlGH.Evaluation.Odd.Record.TypeLiftMirror
public import SymPlGH.Even.Direct.RouteStrip.RouteStripGateReads
public import SymPlGH.Even.Direct.Route.RouteTableLifts
public import SymPlGH.Even.Direct.Route.RouteMirrorTable
public import SymPlGH.Even.Direct.Route.RouteLiftTables

/-!
# The tables of the island evaluation at the lifts of the route

Lemma 14.37, read in the labelled frame
of Lemma 14.24 over the signature with mirrors Lemma 17.24.

The walk of an island core reads its nodes over the expansion of the route over the datum with mirrors: the table of
the route read there (`mirrorTable`), with the cups and caps of the letters (`routeMirrorX`). Its strip entries are
the read gates of the gates read in the datum with mirrors (`RouteIslandC.hX_mirror`, by `toMirrors_readFold`). The
gates, forced at every lift, have a unique consistent labelling at every right lift, with the top label `1`
(`exists_forced_liftCons`), and so do their images (`LiftedLetters.cons_mapSig`); they carry no readers
(`RouteIslandC.mGate_hgR`). The closure and local entries are finitely many, and so are the expansions of the leaves
on the words of the leaves (`RouteIslandC.leafWordsOK`) with tied leg words (`leafTieB`): they are the expansions
with the leaf entries kept on those words (`RouteIslandC.expandVars_mirrorXK`,
`RouteIslandC.finite_mirrorLeafExpansions`). With the bank of the probe rows at the lifts over the signature with
mirrors (`RouteIslandC.hbank_route`, from the full frame with the twists), the tables of the island evaluation at the
lifts exist on every ledger containing finitely many factors, and the
handles of their tables satisfy the hypotheses of the probe evaluator at the lifts, with the leaves on the words of the
leaves, at every instance meeting the conditions of the walk (`RouteIslandC.exists_routeTablesL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Forced expressions at the lifts -/

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K) (B : H → Matrix R.Reg R.Reg L.K)
  {act : H → R.Perms → R.Perms} (readers : Fin n → ℕ)

/-- **An expression whose coupons are natural at every lift and which has no reader has one labelling consistent at
every right lift, the only consistent one there, with the top label `1`** (Lemmas 14.24 and 14.37), when the lifts fix
the
unit permutation. -/
theorem exists_forced_liftCons (hact1 : ∀ t, act t 1 = 1) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ', R.LiftNatural laws dim σ P mat B ρ' k) e →
      ∃ ℓ : Expr.Labels R.Perms readers e, Expr.top e ℓ = 1 ∧ ∀ ρ : H,
        R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ ∧
          ∀ ℓ', R.LiftConsistentNode laws dim σ P mat B act readers ρ e ℓ' → ℓ' = ℓ
  | _, _, .coupon k, h => ⟨(1 : R.Perms), rfl, fun ρ => ⟨fun _ => rfl, fun ℓ' h' => h' (h ρ)⟩⟩
  | _, _, .id _, _ => ⟨(1 : R.Perms), rfl, fun _ => ⟨rfl, fun _ h' => h'⟩⟩
  | _, _, .read _, h => absurd h id
  | _, _, .comp f g, h => by
      obtain ⟨ℓf, tf, hf⟩ := exists_forced_liftCons hact1 f h.1
      obtain ⟨ℓg, tg, hg⟩ := exists_forced_liftCons hact1 g h.2
      refine ⟨((1 : R.Perms), ℓf, ℓg), rfl, fun ρ => ⟨⟨(hf ρ).1, (hg ρ).1, ?_⟩, fun ℓ' hc => ?_⟩⟩
      · dsimp only
        rw [tf, tg, hact1, mul_one]
      · obtain ⟨a, b, c⟩ := ℓ'
        obtain ⟨cf', cg', h1⟩ := hc
        have hb := (hf ρ).2 b cf'
        have hc' := (hg ρ).2 c cg'
        dsimp only at h1
        rw [hb, hc', tf, tg, hact1, mul_one] at h1
        rw [h1, hb, hc']
  | _, _, .tensor (v' := v') f g, h => by
      obtain ⟨ℓf, tf, hf⟩ := exists_forced_liftCons hact1 f h.1
      obtain ⟨ℓg, tg, hg⟩ := exists_forced_liftCons hact1 g h.2
      refine ⟨((1 : R.Perms), ℓf, ℓg), rfl, fun ρ => ⟨⟨(hf (leftLift σ v' ρ)).1, (hg ρ).1, ?_⟩,
        fun ℓ' hc => ?_⟩⟩
      · dsimp only
        rw [tf, tg, hact1, mul_one]
      · obtain ⟨a, b, c⟩ := ℓ'
        obtain ⟨cf', cg', h1⟩ := hc
        have hb := (hf (leftLift σ v' ρ)).2 b cf'
        have hc' := (hg ρ).2 c cg'
        dsimp only at h1
        rw [hb, hc', tf, tg, hact1, mul_one] at h1
        rw [h1, hb, hc']

end Forced

end SymPlGH.Evaluation.Odd.Record

/-! ## The data of the island cores in the datum with mirrors -/

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Route

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ} {V : Type} [Fintype V]
  [DecidableEq V] {L : ExactFieldPresentation} [StarRing L.K]
  {C : EvenDatumCore K' e names dimOf} {TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

/-- **The lifted letters of the route on the letters of the datum with mirrors** (the same lifted letters). -/
abbrev routeLiftedM (C : EvenDatumCore K' e names dimOf)
    (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (s : Letter → Equiv.Perm V) : LiftedLetters (TD.datum f conj) (C.datum f conj).withMirrors.letters (Equiv.Perm V) :=
  routeLifted TD f conj s

/-- The entries of an expansion at one key are at most one. -/
theorem finite_entriesAt {n : ℕ} {S : CouponSignature n} (Y : CompressedExpansion S) (x : ℕ × Word × Word) :
    {E : Σ a b, OExpr S a b | ∃ e', Y.table x.1 x.2.1 x.2.2 = some e' ∧ E = ⟨_, _, e'⟩}.Finite := by
  refine Set.Subsingleton.finite fun E₁ h₁ E₂ h₂ => ?_
  obtain ⟨e₁, he₁, rfl⟩ := h₁
  obtain ⟨e₂, he₂, rfl⟩ := h₂
  obtain rfl := Option.some.inj (he₁.symm.trans he₂)
  rfl

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The gates read in the datum with mirrors.** -/
def mGate (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    OExpr (routeSignatureM C f conj) Q ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) :=
  (C.datum f conj).toMirrors (D.gate a Q)

/-- **The gates in the datum with mirrors carry no readers** (the hypothesis `hgR` of `ProbeHypsL.toRouteDeco`). -/
theorem mGate_hgR (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    readSlots (D.mGate a Q) = [] :=
  (readSlots_toMirrors (C.datum f conj) (D.gate a Q)).trans (readSlots_of_forcedBy _ (D.gateForced a Q))

/-! ### The labels of the gates at the lifts -/

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)

include hact1 in
/-- The gate has labels at the lifts consistent with the datum. -/
theorem exists_gateLabelsL (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    ∃ ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q),
      SymPlGH.Evaluation.Odd.Record.Expr.top (D.gate a Q) ℓ = 1 ∧ ∀ ρ : Equiv.Perm V,
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
            ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q) ℓ ∧
          ∀ ℓ', (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
            ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q) ℓ' → ℓ' = ℓ :=
  exists_forced_liftCons (laws := laws) _ _ _ _ B readers hact1 (D.gate a Q) (D.gateForced a Q)

/-- **The labels of the gates**: the only labelling consistent at the lifts. -/
def gateLabelsL (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q) :=
  (D.exists_gateLabelsL readers hact1 a Q).choose

/-- **The labels of the gates in the datum with mirrors.** -/
def mGateLabels (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.mGate a Q) :=
  SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers (C.datum f conj).embedIdx
    (C.datum f conj).input_embedIdx (C.datum f conj).output_embedIdx (D.gate a Q) (D.gateLabelsL readers hact1 a Q)

/-- The gate is consistent exactly when its top passes. -/
theorem mGate_cons_iff (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters)
    (Q : List (Fin (C.datum f conj).letters))
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q)) :
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ (D.mGate a Q)
        (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers (C.datum f conj).embedIdx
          (C.datum f conj).input_embedIdx (C.datum f conj).output_embedIdx (D.gate a Q) ℓ) ↔
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q) ℓ :=
  (routeLifted TD f conj s).cons_mapSig (C.datum f conj).embedIdx (C.datum f conj).input_embedIdx
    (C.datum f conj).output_embedIdx (C.datum f conj).signatureMat_embedIdx B ρ (D.gate a Q) ℓ

/-- **The labels of the gates in the datum with mirrors are consistent at every lift** (`hgl`). -/
theorem mGate_hgl : ∀ (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)),
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ (D.mGate a Q)
      (D.mGateLabels readers hact1 a Q) :=
  fun ρ a Q => (D.mGate_cons_iff readers ρ a Q _).mpr ((D.exists_gateLabelsL readers hact1 a Q).choose_spec.2 ρ).1

/-- **A labelling of a gate in the datum with mirrors consistent at a lift is its label** (`hgate`, `htop`). -/
theorem mGate_eq_of_cons (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters)
    (Q : List (Fin (C.datum f conj).letters))
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.mGate a Q))
    (h : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ (D.mGate a Q) ℓg) :
    ℓg = D.mGateLabels readers hact1 a Q := by
  obtain ⟨ℓ, rfl⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (C.datum f conj).embedIdx
    (C.datum f conj).input_embedIdx (C.datum f conj).output_embedIdx (D.gate a Q) ℓg
  rw [((D.exists_gateLabelsL readers hact1 a Q).choose_spec.2 ρ).2 ℓ ((D.mGate_cons_iff readers ρ a Q ℓ).mp h)]
  rfl

include hact1 in
/-- A consistent gate has its top read. -/
theorem mGate_htop (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters))
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.mGate a Q))
    (h : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ (D.mGate a Q) ℓg) :
    SymPlGH.Evaluation.Odd.Record.Expr.top (D.mGate a Q) ℓg = 1 := by
  rw [D.mGate_eq_of_cons readers hact1 ρ a Q ℓg h]
  exact (SymPlGH.Evaluation.Odd.Record.Expr.top_labelsMap (C.datum f conj).embedIdx (C.datum f conj).input_embedIdx
    (C.datum f conj).output_embedIdx (D.gate a Q) _).trans (D.exists_gateLabelsL readers hact1 a Q).choose_spec.1

/-! ### The tables of the island evaluation at the lifts -/

variable {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLiftedM C TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

end RouteIslandC

end Route

end SymPlGH.Record.Direct
