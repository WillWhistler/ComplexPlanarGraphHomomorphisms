module

public import SymPlGH.Even.Direct.Route.RouteIslandTablesL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuildL
/-!
# The tables of the island evaluation at the lifts of the route on the table with the kept leaves

Lemma 14.37, read in the labelled frame
of Lemma 14.24.

The probe evaluator at the lifts reads the island cores of the route on the untyped expansion of the route with the leaf
entries kept on the words of the leaves (`RouteIslandC.keptTable`). Its closure and local entries are finitely many
(`RouteIslandC.finite_keptLocals`), and so are its leaf entries (`RouteIslandC.finite_keptLeaves`) and the expansions
of its leaves at every word program (`RouteIslandC.finite_keptLeafExpansions`). The gates carry their unique labels
consistent at every lift, of top label `1` (`RouteIslandC.gate_hgate`, `RouteIslandC.gate_hgl`,
`RouteIslandC.gate_htop`). So on every ledger whose values contain a finite set of nonzero numbers there are tables of
the island evaluation at the lifts paying a finite set of rows, whose handles satisfy the hypotheses of the probe
evaluator at the lifts at every instance meeting the conditions of the walk (`RouteIslandC.exists_routeTablesKL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) (railT : Letter → Bool)

set_option quotPrecheck false in
/-- The expansion of the route with the leaf entries kept on the words of the leaves. -/
local notation "XK" => C.routeExpansion f conj railT D.keptTable

/-- **The closure and local entries of the table with the kept leaves are finitely many.** -/
theorem finite_keptLocals : {E : Σ a b, OExpr (C.datum f conj).signature a b | ∃ (l : ℕ) (us vs : Word)
    (e' : OExpr (C.datum f conj).signature (us.map (XK).letterOf) (vs.map (XK).letterOf)),
      (D.closeL l || D.localL l) = true ∧ (XK).table l us vs = some e' ∧ E = ⟨_, _, e'⟩}.Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet D.locals) fun x _ => finite_entriesAt (XK) x).subset ?_
  rintro E ⟨l, us, vs, e', hl, he, rfl⟩
  exact Set.mem_biUnion (x := (l, us, vs)) (D.locals_mem l us vs e' hl (D.keptTable_some he).1) ⟨e', he, rfl⟩

/-- **The leaf entries of the table with the kept leaves are finitely many**: they are on the words of the leaves. -/
theorem finite_keptLeaves : {E : Σ a b, OExpr (C.datum f conj).signature a b | ∃ (l : ℕ) (us vs : Word)
    (e' : OExpr (C.datum f conj).signature (us.map (XK).letterOf) (vs.map (XK).letterOf)),
      D.leafL l = true ∧ (XK).table l us vs = some e' ∧ E = ⟨_, _, e'⟩}.Finite := by
  refine (Set.Finite.biUnion (List.finite_toSet D.leafEntries) fun x _ => finite_entriesAt (XK) x).subset ?_
  rintro E ⟨l, us, vs, e', hl, he, rfl⟩
  exact Set.mem_biUnion (x := (l, us, vs))
    (D.leafEntries_mem l us vs e' hl (D.keptTable_some he).1 ((D.keptTable_some he).2 hl)) ⟨e', he, rfl⟩

/-- **The expansions of the leaves with tied leg words over the table with the kept leaves are finitely many**
(Lemma 14.37), at every word program. -/
theorem finite_keptLeafExpansions : {E : Σ u v, OExpr (C.datum f conj).signature u v | ∃ (ws : WordProgram)
    (c : CExpr (C.datum f conj).signature) (ps : List ℕ), isLeafC D.leafL c = true ∧ LeafTie ws c ∧
      CExpr.expandVars (XK) ws c = some (E, ps)}.Finite :=
  finite_leafExpansions (XK) D.leafL (D.finite_keptLeaves railT)
    (exists_exprSize_datumCapAt_le (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) railT
      D.keptTable)

/-! ### The labels of the gates at the lifts -/

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}

include hact1 in
/-- **A labelling of a gate consistent at a lift is its label** (the hypothesis `hgate`). -/
theorem gate_hgate (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters))
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q))
    (h : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q) ℓg) :
    (routeLifted TD f conj s).unitL laws (routeMat C f conj) B readers hreaders ρ (D.gate a Q) ℓg =
      (routeLifted TD f conj s).unitL laws (routeMat C f conj) B readers hreaders ρ (D.gate a Q)
        (D.gateLabelsL readers hact1 a Q) := by
  rw [((D.exists_gateLabelsL readers hact1 a Q).choose_spec.2 ρ).2 ℓg h]
  rfl

/-- **The labels of the gates are consistent at every lift** (the hypothesis `hgl`). -/
theorem gate_hgl (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) :
    (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q)
      (D.gateLabelsL readers hact1 a Q) :=
  ((D.exists_gateLabelsL readers hact1 a Q).choose_spec.2 ρ).1

include hact1 in
/-- **A labelling of a gate consistent at a lift has the top label `1`** (the hypothesis `htop`). -/
theorem gate_htop (ρ : Equiv.Perm V) (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters))
    (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers (D.gate a Q))
    (h : (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ (D.gate a Q) ℓg) :
    SymPlGH.Evaluation.Odd.Record.Expr.top (D.gate a Q) ℓg = 1 := by
  rw [((D.exists_gateLabelsL readers hact1 a Q).choose_spec.2 ρ).2 ℓg h]
  exact (D.exists_gateLabelsL readers hact1 a Q).choose_spec.1

/-! ### The tables of the island evaluation at the lifts -/

variable {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

set_option maxHeartbeats 800000 in
/-- **The hypotheses of the probe evaluator at the lifts on the table with the kept leaves**
(Lemmas 14.24 and 14.37): at
every instance whose coupons have output selected words of their output
letters, whose word coordinates are bounded, whose permutations `inProgram` and `outP` are those of the expansions, whose
leaves other than occurrences have the top label `1` and whose admitted labellings at the lifts at the local coupons
and the leaves are unique, the handles of the probe tables `P` at the lifts at the ports of at most `K` letters satisfy
`ProbeHypsL`, the leaves of the probe evaluator being the leaves of the island data. -/
def KeptProbeHypsL (K : ℕ) {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val)
    (wt : Λ → ℕ) : Prop :=
  ∀ {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d)
    (hr : ∀ a, (TD.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
    (inProgram outP : CExpr (C.datum f conj).signature → Equiv.Perm V) (ws : WordProgram)
    (wp : CExpr (C.datum f conj).signature → List ℕ) (OA : SelAlg (TD.datum f conj))
    (AL : LiftSelAlg (C.datum f conj).letters readers (TD.datum f conj).Perms (Equiv.Perm V)
      ((routeLifted TD f conj s).moveSel readers hreaders)) (O : ℕ → OA.Sel)
    (Q : CExpr (C.datum f conj).signature → OA.Sel → Prop)
    (couponOutL : Equiv.Perm V → Fin (C.datum f conj).signature.coupons → (TD.datum f conj).Perms →
      TSel readers → TSel readers),
    (∀ ρ k g (tu : TSel readers), tu.letters = (C.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C.datum f conj).signature.output k) →
    (∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → inProgram c = wordPerm (routeLifted TD f conj s).σ E.1) →
    (∀ (c : CExpr (C.datum f conj).signature) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → outP c = wordPerm (routeLifted TD f conj s).σ E.2.1) →
    (∀ c : CExpr (C.datum f conj).signature, IsLeafC c → (∀ k, c ≠ .occ k) →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → ∀ (ρ : Equiv.Perm V)
      (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2),
        (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
            ((routeLifted TD f conj s).passage laws) (routeMat C f conj) B act readers ρ E.2.2 ℓ →
          SymPlGH.Evaluation.Odd.Record.Expr.top E.2.2 ℓ = 1) →
    (∀ c : CExpr (C.datum f conj).signature, IsWordNode c →
      ∀ {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) → ∀ p ∈ wp c,
        p < SymPlGH.Evaluation.Odd.Record.Expr.arity E.2.2) →
    (∀ (l : ℕ) (s₀ t : ℕ × Bool), (D.closeL l || D.localL l) = true → ∀ (ρ : Equiv.Perm V)
      (y : List (Fin d)) (off : ℕ) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws (.table l s₀ t) = some (E, ps) →
      ∀ ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B
          act readers) ρ (.table l s₀ t) y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B
          act readers) ρ (.table l s₀ t) y off E ps ℓ' → ℓ = ℓ') →
    (∀ c : CExpr (C.datum f conj).signature, isLeafC D.leafL c = true → ∀ (ρ : Equiv.Perm V) (y : List (Fin d))
      (off : ℕ) {E : Σ u v, OExpr (C.datum f conj).signature u v} {ps : List ℕ},
      CExpr.expandVars (XK) ws c = some (E, ps) →
      ∀ ℓ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers E.2.2,
        ProbeAdmitsL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B
          act readers) ρ c y off E ps ℓ →
        ProbeAdmitsL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B
          act readers) ρ c y off E ps ℓ' → ℓ = ℓ') →
    ProbeHypsL code hr hrL outP ws wp OA (routeLifted TD f conj s).σ AL P (isLocalC D.closeL D.localL)
      (isStripC D.stripL) (isLeafC D.leafL)
      (localHL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B act
        readers) P wt (routeLifted TD f conj s).σ (fun w l => (routeLifted TD f conj s).word w l)
        ((routeLifted TD f conj s).lmatTL laws (routeMat C f conj) B readers hreaders ML))
      (stripSHL code act inProgram outP ws (XK) AL P (routeLifted TD f conj s).σ D.far D.dualL D.nextPort D.stripOf
        (gateHL (routeLifted TD f conj s) (routeMat C f conj) B readers hreaders ML P D.far D.dualL D.nextPort
          D.gate (D.gateLabelsL readers hact1) K wt)
        (idProbeHL (routeLifted TD f conj s) (routeMat C f conj) B readers hreaders ML P wt)
        (idLHL (routeLifted TD f conj s) (routeMat C f conj) B readers hreaders ML P K wt))
      (leafHL code hr hrL ws wp OA (XK) O Q ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B act
        readers) P wt AL ((routeLifted TD f conj s).prowTL laws (routeMat C f conj) B readers hreaders ML))
      (XK) O Q K ((routeLifted TD f conj s).consTL laws (routeMat C f conj) B act readers)
      ((routeLifted TD f conj s).outSelL readers hreaders couponOutL)
      (fun w l => (routeLifted TD f conj s).word w l)
      (fun tw l => (routeLifted TD f conj s).selWord readers hreaders tw l)
      ((routeLifted TD f conj s).prowTL laws (routeMat C f conj) B readers hreaders ML)
      ((routeLifted TD f conj s).lmatTL laws (routeMat C f conj) B readers hreaders ML)

end RouteIslandC

end Route

end SymPlGH.Record.Direct
