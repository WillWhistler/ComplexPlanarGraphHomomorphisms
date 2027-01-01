module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreReadRouteC
public import SymPlGH.Evaluation.Odd.Record.KeyFunctions
public import SymPlGH.Even.Direct.Route.RouteNamedPorts
public import SymPlGH.Even.Direct.RouteCore.Notation

/-!
# The keys of the leaves and of the local maps of an island core at the route

Lemmas 14.36 and 14.37, at the lifts of the letters (Section 14).

At the route the leaves of the island cores are keyed by their shape keys with their numbers of variables
(`RouteIslandC.leafKeysNR`), the local maps by the listed local keys (`locKeysR`), with the bound `keyK` of the ports.
At an expression whose leaf and local tokens carry names of the datum, on the environment of the walk at the lifts at a
base holding the windows of the typed program, every leaf of the expression has decoded windows agreeing with the
windows of the erased program at its tokens, port words within the bound, its key listed, and its expansion and the
coordinates of its word nodes read off its key over the family of the programs; every local map has agreeing windows
at its table token and its key listed; the local keys are within the bound; and the word coordinates of a table entry
are the reader slots of its expansion (`routeCore_keyFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB WInfo wIsB windowsOf nameLetterProgram)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL)

section Keys

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)

/-- **The listed leaf keys with their numbers of variables**: every listed leaf key with every number of variables up
to the bound of the variables of the leaves. -/
def RouteIslandC.leafKeysNR : List ((List CToken × List (Word × Word)) × ℕ) :=
  (RI.leafKeysR railT).flatMap fun k => (List.range (RI.leafNVR railT + 1)).map fun n => (k, n)

theorem RouteIslandC.mem_leafKeysNR {k : List CToken × List (Word × Word)} (hk : k ∈ RI.leafKeysR railT) {n : ℕ}
    (hn : n ≤ RI.leafNVR railT) : (k, n) ∈ RI.leafKeysNR railT :=
  List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩⟩

end Keys

section RouteKeys

variable {K' : Type} [Field K'] {e' : K' →+* ℂ} {nms : List ℕ} {dimOf : ℕ → ℕ} {Vt : Type} [Fintype Vt]
  [DecidableEq Vt] {L : ExactFieldPresentation} [StarRing L.K]
  {Cd : EvenDatumCore K' e' nms dimOf} {TDd : EvenDatumCore K' e' (typedNames Vt nms) (typedDimOf dimOf)}
  {fd : ℂ → L.K} {cj : L.K →+* L.K} {sV : Letter → Equiv.Perm Vt} {laws : (TDd.datum fd cj).Laws}
  {B : Equiv.Perm Vt → Matrix (TDd.datum fd cj).Reg (TDd.datum fd cj).Reg L.K}
  {M : MoritaLines (TDd.datum fd cj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (Cd.datum fd cj).signature (u.map Cd.lo) (v.map Cd.lo))}
  {TR : ReplayTable L.K} {NT₀ : NodeTables (Cd.datum fd cj).signature} {states : Set MacroState}
  (RI : RouteIslandC Cd TDd fd cj sV laws B M rail table TR NT₀ states) (railT : Letter → Bool)
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

open scoped Notation.TL_2 Notation.XR_2 Notation.KR_2 Notation.CUP_2 Notation.UW_2
set_option hygiene false in
local notation "E0" => (EvenProg.envLP Tb LB Gl (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act
    code₀).run (((c, PF x), []), b₀)

/-- **The key facts of the leaves and of the local maps of an expression at the route** (Lemmas 14.36 and 14.37;
`leafKeysR_spec`, `locKeysR_spec`, `portsAgree_envL`, `expOfKeyU_shapeKey`, `coordsOfKeyU_shapeKey`,
`turnCoords_table`): at the program `PF x` of a family, an expression `c` with an expansion whose leaf tokens and
local tokens carry names of the datum, and a base `b₀` holding the windows of the typed program, the keys of the
leaves (`leafKeysNR`), of the local maps (`locKeysR`), the bound `keyK`, the decoded windows `uWinLP` of the
environment, the expansions and coordinates read off the keys over the family, and the word coordinates `routeWP`
have the facts of the keys of the blocks of the island cores. -/
theorem routeCore_keyFacts (code : (TDd.datum fd cj).Perms ↪ Fin d)
    (act : Equiv.Perm Vt → (TDd.datum fd cj).Perms → (TDd.datum fd cj).Perms) {d₀ : ℕ}
    (code₀ : (Cd.datum fd cj).Perms ↪ Fin d₀) (mate : ∀ x : Letter, sV (x.1, !x.2) = (sV x)⁻¹) {ι : Type}
    (PF : ι → DecoProgram) (x : ι) (c : CExpr (Cd.datum fd cj).signature) (b₀ : EvenProg.TDBase Tb Gl)
    (stripL : ℕ → Bool)
    (hc : ∃ (E : Σ u v, OExpr (Cd.datum fd cj).signature u v) (ps : List ℕ),
      CExpr.expandVars (XR) (eraseDecorated (PF x)) c = some (E, ps))
    (hnPW : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC RI.leafL s' = true →
      ∀ p ∈ CExpr.portWords (eraseDecorated (PF x)) s', (∀ a ∈ p.1, a.1 ∈ nms) ∧ ∀ a ∈ p.2, a.1 ∈ nms)
    (hties : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v → isLeafC RI.leafL s' = true →
      LeafTie (eraseDecorated (PF x)) s')
    (hnTok : ∀ s' q v, EvenProg.SubAt c 0 0 s' q v →
      (isLeafC RI.leafL s' = true ∨ isLocalC RI.closeL RI.localL s' = true) →
      ∀ t ∈ s'.tokens, TokNamed nms (eraseDecorated (PF x)) t)
    (hwins₀ : b₀.2.1 = windowsOf KR (eraseDecorated (typedDecoProgram (TL) (XR).letterOf (routeTypedLetter nms sV)
      (PF x)))) :
    (∀ s q v, EvenProg.SubAt c 0 0 s q v →
      coreKind (fun l => RI.closeL l || RI.localL l) stripL RI.leafL s = .leaf →
      (∀ t ∈ s.tokens, EvenProg.PortsAgree KR ((UW).run E0) (windowsOf KR (eraseDecorated (PF x))) t) ∧
      (∀ p ∈ CExpr.portWords (eraseDecorated (PF x)) s, p.1.length ≤ KR ∧ p.2.length ≤ KR) ∧
      (shapeKey (eraseDecorated (PF x)) s, nVars s) ∈ RI.leafKeysNR railT ∧
      expOfKeyU (XR) (fun ξ => eraseDecorated (PF ξ)) (shapeKey (eraseDecorated (PF x)) s) =
        CExpr.expandVars (XR) (eraseDecorated (PF x)) s ∧
      coordsOfKeyU (XR) (fun ξ => eraseDecorated (PF ξ)) (fun ξ => RI.routeWP railT (PF ξ))
          (shapeKey (eraseDecorated (PF x)) s) =
        wordCoords (eraseDecorated (PF x)) (XR) (RI.routeWP railT (PF x)) s) ∧
    (∀ l u v g q p, EvenProg.SubAt c 0 0 (.comp (.table l u v) g) q p →
      coreKind (fun l => RI.closeL l || RI.localL l) stripL RI.leafL (.comp (.table l u v) g) = .local →
      EvenProg.PortsAgree KR ((UW).run E0) (windowsOf KR (eraseDecorated (PF x))) (2, l, u, v) ∧
      ∀ e', (XR).table l (portWordAt (eraseDecorated (PF x)) u) (portWordAt (eraseDecorated (PF x)) v) = some e' →
        (l, portWordAt (eraseDecorated (PF x)) u, portWordAt (eraseDecorated (PF x)) v) ∈ RI.locKeysR railT) ∧
    (∀ k ∈ RI.locKeysR railT, k.2.1.length ≤ KR ∧ k.2.2.length ≤ KR) ∧
    (∀ l s t e, (XR).table l (portWordAt (eraseDecorated (PF x)) s) (portWordAt (eraseDecorated (PF x)) t) = some e →
      RI.routeWP railT (PF x) (.table l s t) = readSlots e) := by
  obtain ⟨hKLE, hKLEW, -⟩ := RI.locKeysR_spec railT
  have hag : ∀ t, TokNamed nms (eraseDecorated (PF x)) t →
      EvenProg.PortsAgree KR ((UW).run E0) (windowsOf KR (eraseDecorated (PF x))) t := fun t ht =>
    portsAgree_envL LB (TL) (XR) (nameLetterProgram nms) (routeLetter_val Cd) code act code₀
      (routeLifted_σ_lo_dual TDd fd cj sV Cd mate) (routeTypedLetter_dual TDd fd cj sV Cd mate) hwins₀
      (routeDecProgram_run nms sV) t ht
  refine ⟨fun s q v hs hk => ?_, fun l u v g q p hs hk => ?_, fun k hk => ?_, fun l s t e he => ?_⟩
  · have hl : isLeafC RI.leafL s = true :=
      (EvenProg.isLeafC_iff_kind (fun l => RI.closeL l || RI.localL l) stripL RI.leafL s).mpr hk
    obtain ⟨E, ps, hE⟩ := EvenProg.SubAt.expands hs hc
    obtain ⟨h1, h2, h3, -, -⟩ := RI.leafKeysR_spec railT (eraseDecorated (PF x)) s (hnPW s q v hs hl) hl
      (hties s q v hs hl) E ps hE
    refine ⟨fun t ht => hag t (hnTok s q v hs (Or.inl hl) t ht), fun p hp =>
      ⟨(h2 p hp).1.trans (RI.leafWR_le_keyK railT), (h2 p hp).2.trans (RI.leafWR_le_keyK railT)⟩,
      RI.mem_leafKeysNR railT h1 h3, expOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (PF ξ)) x s, ?_⟩
    exact coordsOfKeyU_shapeKey (XR) (fun ξ => eraseDecorated (PF ξ)) (fun ξ => RI.routeWP railT (PF ξ))
      (turnCoords_hwpU (XR) CUP (fun ξ => eraseDecorated (PF ξ))) x s
  · have hloc : (RI.closeL l || RI.localL l) = true := by
      simp only [coreKind] at hk
      split_ifs at hk with h1
      exact h1
    have hsf : EvenProg.SubAt c 0 0 (.table l u v) q p := EvenProg.SubAt.compL hs
    refine ⟨hag _ (hnTok _ q p hsf (Or.inr hloc) _ (by simp [CExpr.tokens])), fun e' he' => ?_⟩
    exact hKLE l hloc _ _ e' he'
  · exact ⟨(hKLEW k hk).1.trans (RI.locWR_le_keyK railT), (hKLEW k hk).2.trans (RI.locWR_le_keyK railT)⟩
  · exact turnCoords_table l s t e he

end RouteKeys

end SymPlGH.Record.Direct
