module

public import SymPlGH.Even.Direct.Route.RouteIslandTablesKL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandBuildLG

/-!
# The tables of the island evaluation at the lifts of the route with the tables of the word handle

Lemmas 14.24 and 14.37.

The tables of the island evaluation at the lifts of the route on the table with the kept leaves
(`RouteIslandC.exists_routeTablesKL`) hold moreover the tables of the word handle at the typed datum: the local
matrices of a finite family `Gx` of local maps of the typed datum (the gates of the transports) at every labelling and
twist, the probe rows of the identities of one selected letter, and the probe rows of the typed datum at bounded input
words (`RouteIslandC.exists_routeTablesKLG`).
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

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  (readers : Fin (C.datum f conj).letters → ℕ) (hact1 : ∀ t, act t 1 = 1)
  {hreaders : ∀ l (a : Fin (C.datum f conj).letters),
    (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

include hact1 in
/-- **The tables of the island evaluation at the lifts of the route on the table with the kept leaves, paying a finite
set of rows, with the tables of the word handle and the hypotheses of the probe evaluator at the lifts at every
instance** (Lemmas 14.24 and 14.37): over the untyped expansion of the route with the leaf entries kept
on the words of the leaves, with the gates of the strips, from a bank `rep` of the full rows, the rows `rowL` of the
occurrences, a bank of the probe rows at the lifts at the input words of length at most `K + 2` and a finite set
`rows` of full rows, there is a finite set of nonzero numbers such that on every ledger whose values contain it there
are tables paying the coefficients of `rows` whose handles at the lifts satisfy `ProbeHypsL`, with the leaves of the
probe evaluator the leaves of the island data, at every instance meeting the conditions of the walk
(`exists_islandTablesL_probeHypsL_rows`); the local representatives contain moreover the local matrices of the
members of `Gx` at every labelling and twist, the probe rows of the identities of one selected letter are represented
by entries, and the probe rows of the typed datum at the input words of length at most `NTb` lie in the lines of the
probe tables (`exists_islandTablesL_probeHypsL_rowsG`). -/
theorem exists_routeTablesKLG {nT : ℕ} {S : CouponSignature nT} {H' : Type} [Finite H'] {readers' : Fin nT → ℕ}
    (rowL : H' → ∀ {u v : List (Fin nT)} (e : SymPlGH.Evaluation.Odd.Record.Expr S u v),
        SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers' e → (TD.datum f conj).Perms → H' →
      ∀ tu tv : List (Σ a : Fin nT, Fin (readers' a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
        Fin M.blocks → M.FullRow)
    (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout' : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (hTw : TwistLaws (TD.datum f conj) B act) (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
    (K : ℕ) (hKK : D.K ≤ K)
    (hbank : (routeLifted TD f conj s).ProbeRowBankL (routeMat C f conj) B readers hreaders ML (K + 2))
    (rows : Set M.FullRow) (hrows : rows.Finite) {mG : ℕ}
    (Gx : Fin mG → Σ u v, OExpr (TD.datum f conj).signature u v) (NTb : ℕ) (hbankT : ProbeRowBank ML NTb) :
    ∃ F : Set L.K, F.Finite ∧ (0 : L.K) ∉ F ∧ ∀ {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ),
      (∀ s ∈ F, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) →
      ∃ (Tb : EvenTables M hsize Λ val) (P : ProbeTables M hsize Λ val) (_ : ReadTables P Tb),
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ c ∈ couponScales rowL Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = (TD.datum f conj).conj c) ∧
        (∀ c ∈ rowScales rows Tb.rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = c) ∧
        (∀ x, InLines rep x → InLines Tb.rep x) ∧
        (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) (c : Fin M.blocks)
          (r : Fin P.n), InLines Tb.rep (M.readRow hsize [x] rfl c (P.rep r))) ∧ ReducedLinesP P.rep ∧
        (∀ E, (∃ i, Gx i = E) → ∀ (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount E.2.2)
          (h : (TD.datum f conj).Perms), ∃ a, P.lrep a = ML.lmat E.2.2 ℓ h ∧ P.lout a = E.2.1) ∧
        (∀ (x : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
          (t : (TD.datum f conj).Perms) (c : Fin M.blocks),
          ∃ e : P.Entry, P.Represents e (ML.prow (SymPlGH.Evaluation.Odd.Record.Expr.id [x.1]) 1 t [x] rfl c)) ∧
        (∀ {u v : List (Fin (TD.datum f conj).letters)}
          (e : SymPlGH.Evaluation.Odd.Record.Expr (TD.datum f conj).signature u v)
          (ℓ : Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount e), u.length ≤ NTb →
          (TD.datum f conj).ConsistentNode laws e ℓ → ∀ (h : (TD.datum f conj).Perms) (sv : SelWord (TD.datum f conj))
          (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) → ∀ c : Fin M.blocks,
          InLinesP P.rep (ML.prow e ℓ h sv ev c)) ∧
        ∀ wt : Λ → ℕ, D.KeptProbeHypsL railT readers hact1 ML K P wt (hreaders := hreaders) := by
  obtain ⟨mL, Ex, hEx⟩ := exists_fin_enum (D.finite_keptLocals railT)
  obtain ⟨mF, Fx, hFx⟩ := exists_fin_enum (D.finite_keptLeafExpansions railT)
  obtain ⟨F, hF, hF0, hcore⟩ := exists_islandTablesL_probeHypsL_rowsG (R₀ := C.datum f conj)
    (routeLifted TD f conj s) ML rowL n rep hrep inBlock outCol hin hout' hTw hT hR (XK) D.closeL D.localL D.stripL
    D.leafL (fun _ _ => true) K hbank Ex Fx
    (fun l us vs e' hl he' => hEx _ ⟨l, us, vs, e', hl, he', rfl⟩)
    (fun ws c hc _ ht {_} {ps} hE => hFx _ ⟨ws, c, ps, hc, ht, hE⟩) D.far D.dualL D.nextPort D.gate
    (D.gateLabelsL readers hact1) D.stripOf
    (fun l us vs e' hl he' => (D.hout_route railT l us vs e' hl he').trans hKK) D.LegOK D.hport_route (D.hX_route railT)
    (D.hportX_route railT) (fun ρ a Q' ℓg h => D.gate_hgate readers hact1 ρ a Q' ℓg h)
    (fun ρ a Q' => D.gate_hgl readers hact1 ρ a Q') (fun ρ a Q' ℓg h => D.gate_htop readers hact1 ρ a Q' ℓg h)
    rows hrows Gx NTb hbankT
  refine ⟨F, hF, hF0, fun val hled => ?_⟩
  obtain ⟨Tb, P, Rd, hcs, hcc, hrs, hTb, hRd, hred, hcG, hcI, hcB, hH⟩ := hcore val hled
  refine ⟨Tb, P, Rd, hcs, hcc, hrs, hTb, hRd, hred, hcG, hcI, hcB, ?_⟩
  intro wt d code hr hrL inProgram outP ws wp OA AL O Q couponOutL couponLetters hinP houtP htopL hwb huniqL huniqF
  have hcl : (fun c => isLeafC D.leafL c && (fun (_ : WordProgram) (_ : CExpr (C.datum f conj).signature) => true)
      ws c) = isLeafC D.leafL := funext fun c => Bool.and_true _
  have H := hH wt code hr hrL inProgram outP ws wp OA AL O Q couponOutL couponLetters hinP houtP htopL hwb huniqL
    (fun c hc => huniqF c (by rw [Bool.and_true] at hc; exact hc))
  rw [hcl] at H
  exact H

end RouteIslandC

end Route

end SymPlGH.Record.Direct
