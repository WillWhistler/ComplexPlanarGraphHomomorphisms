module

public import SymPlGH.Even.Direct.Route.RouteMirrorSites
public import SymPlGH.Even.Direct.Route.RouteFISitesJ

/-!
# The word subdivisions of a visited core on the environment with mirrors, at the route

See Lemma 14.36 (at a word subdivision) and Lemma 14.37, read along the embedding of a datum into the
datum with mirrors.

The visited island cores listed on the environment of the walk are the visited cores of the expression with their
first tokens, numbers of tokens and right lifts (`fiCoresProgram_getElem`). The word subdivisions of a visited core listed
on the paired environment by `routeFISitesJP` are those of the walk of the core with its root mapped into the datum
with mirrors, at the kinds and the offsets of the environment of the mapped expression and at the words of
`routeFIStripJbProgram` (`routeMirror_sitesJ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL wenvLBits SubAt)

section Cores

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool) (ρ₀ σ₀ : H)

/-- **The visited island core at an index of the list of the program** (the core data of `fiCoresProgram`): its first
token, the first token of its enlarged root, the number of tokens of the root and its right lift. -/
theorem fiCoresProgram_getElem
    (offP : Program (WEnvL Tb Gl R₀ H d × ℕ) ℕ (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) NB)
    (inProgram outP : CExpr R₀.signature → H) (island : CExpr R₀.signature → Bool) (E0 : WEnvL Tb Gl R₀ H d)
    (c : CExpr R₀.signature) (hlen : ((EvenProg.elToks Tb LB Gl R₀ H d).run E0).length = c.tokens.length)
    (Ht : SegTokens (EvenProg.tagELP Tb LB Gl R₀ H d) (EvenProg.startELP Tb LB Gl R₀ H d) offP
      (routeIslOccP Tb LB Gl R₀ H d islandTokProgram carriesC) (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d))
      (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)) inProgram outP carriesC island E0 c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v →
      (EvenProg.islELP Tb LB Gl R₀ H d islandTokProgram).run (E0, EvenProg.rootAt q (.comp f g)) = island (.comp f g))
    {i : ℕ} (hi : i < ((fiCoresProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run E0).length)
    {y : ℕ × CExpr R₀.signature × ℕ × H} (hy : (visitedCores inProgram outP carriesC island c ρ₀ σ₀)[i]? = some y) :
    ((fiCoresProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run E0)[i] =
      (y.1, y.2.2.1, y.2.1.tokens.length, y.2.2.2) := by
  have hr := coreDataProgram_run _ _ _ _ _ offP _ _ _ _ ρ₀ σ₀ inProgram outP carriesC island E0 c hlen Ht hcore
  have h1 : ((fiCoresProgram Tb LB Gl R₀ H d islandTokProgram carriesC ρ₀ σ₀).run E0)[i]? =
      some (y.1, y.2.2.1, y.2.1.tokens.length, y.2.2.2) := by
    unfold fiCoresProgram
    rw [hr, List.getElem?_map, hy]
    rfl
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp h1
  exact h

end Cores

section Sites

variable {L : ExactFieldPresentation} {H : Type} [Group H] [Fintype H] [DecidableEq H] {R₀ : RecordDatum L}
  {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {letterP : Program (ℕ × Bool) ℕ PB NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram}
  {y : List (Fin d)} {b : EvenProg.TDBase Tb Gl}
  {RT' : RecordDatum L} {laws' : RT'.Laws} {M' : MoritaLines RT' laws'}
  {hsize' : ∀ b, 0 < M'.size b} {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {Tb' : EvenTables M' hsize' Λ' val'}
  {LB' : LedgerOps Λ'} {Gl' : List ℕ} {d' : ℕ}
  {T' : LiftedLetters RT' R₀.withMirrors.letters H} {act' : H → RT'.Perms → RT'.Perms}
  {X' : CompressedExpansion R₀.withMirrors.signature} {letterP' : Program (ℕ × Bool) ℕ PB NB}
  {letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val} {code' : RT'.Perms ↪ Fin d'} {d₀' : ℕ}
  {code₀' : R₀.withMirrors.Perms ↪ Fin d₀'} {P₀' : DecoProgram}
  {y' : List (Fin d')} {b' : EvenProg.TDBase Tb' Gl'} {e' : WEnvL Tb' Gl' R₀.withMirrors H d'}
  {locLP stripLP leafLP : Program ℕ Bool NB BB} {localL stripL leafL : ℕ → Bool}
  {I : Type} (eI : BitEncoding I) (lenP : Program I ℕ eI NB)
  (islCP : Program (WEnvL Tb Gl R₀ H d × ℕ) Bool (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB) BB)

/-- **The word subdivisions of a visited core at the route, on the environment with mirrors** (Lemma 14.36): the
listing of `routeFISitesJP` at a core `(p, a, |U|, ρ)` of the paired environment is the listing of the walk of the
core with its root `U` mapped into the datum with mirrors, read at the kinds and the offsets of the environment of
the mapped expression, with the words of `routeFIStripJbProgram` and no letters. -/
theorem routeMirror_sitesJ
    (offP : Program ((I × WEnvL Tb Gl R₀ H d) × ℕ) ℕ
      (prodBitEncoding (prodBitEncoding eI (wenvLBits Tb LB Gl R₀ H d)) NB) NB)
    (e : I × WEnvL Tb Gl R₀ H d)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e.2)
    (he' : (EvenProg.envLP Tb' LB' Gl' T' X' letterP' letter_run' code' act' code₀').run
      (((CExpr.mapSig R₀.embedIdx c, P₀'), y'), b') = e')
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    {inProgram outP : CExpr R₀.signature → H} {inP' outP' : CExpr R₀.withMirrors.signature → H}
    (hin : ∀ c, inP' (CExpr.mapSig R₀.embedIdx c) = inProgram c) (hout : ∀ c, outP' (CExpr.mapSig R₀.embedIdx c) = outP c)
    {carries : Fin R₀.signature.coupons → Bool} {carries' : Fin R₀.withMirrors.signature.coupons → Bool}
    (hc : ∀ k, carries' (R₀.embedIdx k) = carries k)
    {U : CExpr R₀.signature} {a wU w : ℕ} (hU : SubAt c 0 0 U a wU)
    (Ht : SegTokens (pairAtProgram eI _ (EvenProg.tagELP Tb LB Gl R₀ H d))
      (pairAtProgram eI _ (EvenProg.startELP Tb LB Gl R₀ H d)) offP (pairAtProgram eI _ islCP)
      (pairAtProgram eI _ (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)))
      (pairAtProgram eI _ (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d))) inProgram outP carries (isLeafC leafL) e U a w)
    (hlen : a + U.tokens.length ≤ ((pairOnProgram eI _ (EvenProg.elToks Tb LB Gl R₀ H d)).run e).length)
    (p : ℕ) (ρ : H) :
    (routeFISitesJP Tb LB Gl R₀ H d eI lenP code₀ locLP stripLP leafLP islCP).run ((p, a, U.tokens.length, ρ), e) =
      coreStripSites inP' outP' carries' (isLeafC leafL)
        (fun t => (EvenProg.routeKindP Tb' LB' Gl' R₀.withMirrors H d' code₀' locLP stripLP leafLP).run (e', t))
        (EvenProg.routeOffAt (LB := LB') e') (fun t => (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run (e, t))
        (fun _ => 0) (p, CExpr.mapSig R₀.embedIdx U, a, ρ) := by
  have hs := coreStripSitesProgram_run _ _ _ _ _ offP _ _ _
    (pairAtProgram eI _ (EvenProg.routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP)) (prodBitEncoding NB BB)
    (pairAtProgram eI _ (fiOffAtProgram Tb LB Gl R₀ H d)) (constant _ NB 0) (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP)
    inProgram outP carries (isLeafC leafL) e p U a w ρ Ht hlen
  have hm := EvenProg.routeMirror_coreStripSites he he' hlocL hstripL hleafL hin hout hc hU p ρ
    (fun t => (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run (e, t)) (fun _ => 0)
  refine Eq.trans ?_ hm.symm
  refine Eq.trans hs ?_
  simp only [pairAtProgram_run, fiOffAtProgram_run, constant_run]
  rfl

end Sites

end SymPlGH.Record.Direct
