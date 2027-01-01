module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Even.Direct.Core.CoreMapSigRoot

/-!
# The word subdivisions of a core in the expression with mirrors

See Lemma 14.36 (at a word subdivision) and Lemma 14.37, read along the embedding of a datum into the
datum with mirrors.

The map of the coupons keeps the tags of the tokens, so the word nodes before every token
(`map_wordInd_tokens_mapSig`); it keeps the sites of the tokens of a node (`tokenSitesOf_mapSig`) and the visits of
the walk of a core (`coreVisitSites_mapSig`) when the lifts of the ports, the carrying of positions and the island
test are read along the map. On the environments of an expression and of its map, the kind program and the offsets of
the word nodes agree at the root tokens of the subterms, so the word subdivisions of the walk of a core listed on the
environment of the mapped expression are those listed on the environment of the expression
(`routeMirror_coreStripSites`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken length_tokens_mapSig isLeafC_mapSig occReadNode_mapSig coreKind_mapSig)

section Tokens

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **The map of the coupons keeps the word nodes at every token.** -/
theorem map_wordInd_tokens_mapSig : ∀ c : CExpr S, (CExpr.mapSig f c).tokens.map wordInd = c.tokens.map wordInd
  | .occ _ => by simp [CExpr.mapSig, CExpr.tokens, wordInd]
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a b => by
      simp only [CExpr.mapSig, CExpr.tokens, List.map_append, map_wordInd_tokens_mapSig a,
        map_wordInd_tokens_mapSig b]
  | .tensor a b => by
      simp only [CExpr.mapSig, CExpr.tokens, List.map_append, map_wordInd_tokens_mapSig a,
        map_wordInd_tokens_mapSig b]

end Tokens

section Sites

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons) {H : Type} [Group H]
  {inProgram outP : CExpr S → H} {inP' outP' : CExpr S' → H}
  (hin : ∀ c, inP' (CExpr.mapSig f c) = inProgram c) (hout : ∀ c, outP' (CExpr.mapSig f c) = outP c)
  {carries : Fin S.coupons → Bool} {carries' : Fin S'.coupons → Bool} (hc : ∀ k, carries' (f k) = carries k)
  {island : CExpr S → Bool} {island' : CExpr S' → Bool} (hisl : ∀ c, island' (CExpr.mapSig f c) = island c)

include hin hout hc hisl in
/-- **The sites of the tokens of a mapped node are those of the node.** -/
theorem tokenSitesOf_mapSig (c : CExpr S) : ∀ (ρ s : H),
    tokenSitesOf inP' outP' carries' island' (CExpr.mapSig f c) ρ s = tokenSitesOf inProgram outP carries island c ρ s := by
  induction c with
  | comp a b iha ihb =>
      intro ρ s
      have h1 := hisl (.comp a b)
      simp only [CExpr.mapSig] at h1
      simp only [CExpr.mapSig, tokenSitesOf, h1, occReadNode_mapSig f hc, length_tokens_mapSig, iha, ihb]
  | tensor a b iha ihb =>
      intro ρ s
      have h1 := hin b
      have h2 := hout b
      simp only [CExpr.mapSig, tokenSitesOf, h1, h2, iha, ihb]
  | _ => intro ρ s; simp [CExpr.mapSig, tokenSitesOf, CExpr.tokens]

include hin hout hc hisl in
/-- **The visits of the walk of a mapped core are those of the core.** -/
theorem coreVisitSites_mapSig (U : CExpr S) (a : ℕ) (ρ : H) :
    coreVisitSites inP' outP' carries' island' (CExpr.mapSig f U) a ρ =
      coreVisitSites inProgram outP carries island U a ρ := by
  unfold coreVisitSites
  rw [length_tokens_mapSig, tokenSitesOf_mapSig f hin hout hc hisl]

end Sites

section Route

variable {L : ExactFieldPresentation} {H : Type} [Group H] [Fintype H] [DecidableEq H] {R₀ : RecordDatum L}
  {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ}
  {T : LiftedLetters RT R₀.letters H} {act : H → RT.Perms → RT.Perms}
  {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
  {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
  {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : SymPlGH.Record.Direct.DecoProgram}
  {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
  {RT' : RecordDatum L} {laws' : RT'.Laws} {M' : MoritaLines RT' laws'}
  {hsize' : ∀ b, 0 < M'.size b} {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {Tb' : EvenTables M' hsize' Λ' val'}
  {LB' : LedgerOps Λ'} {Gl' : List ℕ} {d' : ℕ}
  {T' : LiftedLetters RT' R₀.withMirrors.letters H} {act' : H → RT'.Perms → RT'.Perms}
  {X' : SymPlGH.Record.Direct.CompressedExpansion R₀.withMirrors.signature}
  {letterP' : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB SymPlGH.Record.Direct.CompileProg.NB}
  {letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val} {code' : RT'.Perms ↪ Fin d'} {d₀' : ℕ}
  {code₀' : R₀.withMirrors.Perms ↪ Fin d₀'} {P₀' : SymPlGH.Record.Direct.DecoProgram}
  {y' : List (Fin d')} {b' : TDBase Tb' Gl'} {e' : WEnvL Tb' Gl' R₀.withMirrors H d'}
  {locLP stripLP leafLP : Program ℕ Bool SymPlGH.Record.Direct.CompileProg.NB SymPlGH.Record.Direct.CompileProg.BB}
  {localL stripL leafL : ℕ → Bool}

/-- **The word subdivisions of a core listed on the environment of the expression with mirrors**
(Section 12): at an environment of an expression and one of its map into the datum with mirrors, the word subdivisions
of the walk of a core `(p, U, a, ρ)` with the mapped root, the lifts of the ports and the carrying of positions read
along the map, are those of the walk of the core, at the kinds and the offsets of the respective environments. -/
theorem routeMirror_coreStripSites
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (he' : (envLP Tb' LB' Gl' T' X' letterP' letter_run' code' act' code₀').run
      (((CExpr.mapSig R₀.embedIdx c, P₀'), y'), b') = e')
    (hlocL : ∀ l, locLP.run l = localL l) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hleafL : ∀ l, leafLP.run l = leafL l)
    {inProgram outP : CExpr R₀.signature → H} {inP' outP' : CExpr R₀.withMirrors.signature → H}
    (hin : ∀ c, inP' (CExpr.mapSig R₀.embedIdx c) = inProgram c) (hout : ∀ c, outP' (CExpr.mapSig R₀.embedIdx c) = outP c)
    {carries : Fin R₀.signature.coupons → Bool} {carries' : Fin R₀.withMirrors.signature.coupons → Bool}
    (hc : ∀ k, carries' (R₀.embedIdx k) = carries k)
    {U : CExpr R₀.signature} {a wU : ℕ} (hU : SubAt c 0 0 U a wU) (p : ℕ) (ρ : H) {G : Type} (jbAt : ℕ → G)
    (mAt : ℕ → ℕ) :
    coreStripSites inP' outP' carries' (isLeafC leafL)
        (fun t => (routeKindP Tb' LB' Gl' R₀.withMirrors H d' code₀' locLP stripLP leafLP).run (e', t))
        (routeOffAt (LB := LB') e') jbAt mAt (p, CExpr.mapSig R₀.embedIdx U, a, ρ) =
      coreStripSites inProgram outP carries (isLeafC leafL)
        (fun t => (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, t))
        (routeOffAt (LB := LB) e) jbAt mAt (p, U, a, ρ) := by
  unfold coreStripSites
  dsimp only
  have hv : coreVisitSites inP' outP' carries' (isLeafC leafL) (CExpr.mapSig R₀.embedIdx U) a ρ =
      coreVisitSites inProgram outP carries (isLeafC leafL) U a ρ :=
    coreVisitSites_mapSig R₀.embedIdx hin hout hc (isLeafC_mapSig R₀.embedIdx leafL) U a ρ
  rw [hv]
  refine List.flatMap_congr fun ts hts => ?_
  unfold coreVisitSites at hts
  obtain ⟨i, -, hmap⟩ := List.mem_filterMap.mp hts
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp hmap
  obtain ⟨s', q', v', hs', hr⟩ := tokenSitesOf_some inProgram outP carries (isLeafC leafL) U ρ 1 a wU i st hst
  have hsc := subAt_trans hU hs'
  have hsm := SubAt.mapSig R₀.embedIdx hsc
  have hroot : rootAt q' (CExpr.mapSig R₀.embedIdx s') = rootAt q' s' :=
    congrArg (fun k => q' + k - 1) (length_tokens_mapSig R₀.embedIdx s')
  have hk := routeKindP_kind he hlocL hstripL hleafL SubAt.refl s' q' v' hsc
  have hk' := routeKindP_kind he' hlocL hstripL hleafL SubAt.refl _ q' v' hsm
  have hk2 : (routeKindP Tb' LB' Gl' R₀.withMirrors H d' code₀' locLP stripLP leafLP).run (e', rootAt q' s') =
      (routeKindP Tb LB Gl R₀ H d code₀ locLP stripLP leafLP).run (e, rootAt q' s') := by
    have h1 : (routeKindP Tb' LB' Gl' R₀.withMirrors H d' code₀' locLP stripLP leafLP).run (e', rootAt q' s') =
        coreNodeKindCode (coreKind localL stripL leafL (CExpr.mapSig R₀.embedIdx s')) := hroot ▸ hk'
    rw [h1, hk]
    exact congrArg coreNodeKindCode (coreKind_mapSig R₀.embedIdx localL stripL leafL s')
  have ho := routeOffAt_root (LB := LB) he hsc
  have ho' := routeOffAt_root (LB := LB') he' hsm
  have hw : ((CExpr.mapSig R₀.embedIdx c).tokens.take q').map wordInd = (c.tokens.take q').map wordInd := by
    rw [List.map_take, List.map_take]
    exact congrArg (List.take q') (map_wordInd_tokens_mapSig R₀.embedIdx c)
  have ho2 : routeOffAt (LB := LB') e' (rootAt q' s') = routeOffAt (LB := LB) e (rootAt q' s') := by
    have h1 : routeOffAt (LB := LB') e' (rootAt q' s') =
        (((CExpr.mapSig R₀.embedIdx c).tokens.take q').map wordInd).sum := hroot ▸ ho'
    rw [h1, ho]
    exact congrArg List.sum hw
  dsimp only
  rw [← hr]
  simp only [hk2, ho2]

end Route

end SymPlGH.Evaluation.Odd.Record.EvenProg
