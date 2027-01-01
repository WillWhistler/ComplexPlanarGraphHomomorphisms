module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyFacts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripKeyRoot
public import SymPlGH.Even.Direct.Core.CoreRootWordFits
public import SymPlGH.Even.Direct.RouteStrip.RouteStripJb
public import SymPlGH.Even.Direct.Route.RouteOuterJb

/-!
# The node read at the key of a reached word subdivision from the root of the text

See Lemmas 14.36 and 14.37, in the labelled frame of Lemma 14.37.

At an island core `.comp cl U` reached by the walk of the text from a root at the offset `0`, under the premises at the
root of `coreReached_stripKeyFacts_root` (the strip tables of the root list one node read forward and then as its dual,
and the oracle table of the environment holds the typed oracle over the split table), at every reached word
subdivision the merged table lists a node `n` read forward and then as its dual at the offset of the subdivision, the
word kind there is `3`, the key read at its root token is `(n, false)`, and the nodes read at its left and right outer
identities are `(n, true)` and `(n, false)`, its offset being the offset at its root token
(`coreReached_stripKeyNode_root`): the
conditions move to the root of the walk of the core (`stripKeyFit_root`, `wordNodesFit_coreRoot`) and to the reached
subdivision (`wordNodesFit_coreReached`), where `routeStripJbAt_reached` reads the key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (envLP envOffProgram otAt TDBase WEnvL LedgerOps SubAt)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}

/-- **The node read at the key of a reached word subdivision of an island core, from the root of the text**
(Lemmas 14.36 and 14.37): the merged table lists a node `n` read forward and
then as its dual at the offset of the subdivision, the word kind there is `3`, the key at its root token is
`(n, false)`, and the nodes read at its left and right outer identities are `(n, true)` and `(n, false)`.
-/
theorem coreReached_stripKeyNode_root (LB : LedgerOps Λ) {T : LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ CompileProg.PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
    {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
    {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N qz : ℕ} (Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)) (Ev : CoreEval Wk M' hsize' Λ' val')
    (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (TL : LiftedLetters RT R₀.letters H) (X' : CompressedExpansion R₀.signature) (ws : WordProgram)
    (lo : Letter → Fin R₀.letters) (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a)
    (Pd : DecoProgram) (Tm : List (ℕ × DecoSel R₀ ℕ)) (vals : ℕ → RT.Perms)
    (lifts : List (List H)) (stripL : ℕ → Bool) (trLabel : ℕ) (htr : ∀ l, stripL l = true → l ≠ trLabel)
    {I : Type} (eI : BitEncoding I) (lenP : Program I ℕ eI NB) (xI : I) (P : DecoProgram)
    {island : CExpr R₀.signature → Bool}
    {v₀ vR : RowVisit R₀.signature H (Fin N → Fin qz) (fun z => (Wk.AL z).Sel) d'}
    (hv : RowVisits Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL carries island v₀ vR) (hv₀ : v₀.node = c)
    (hoff₀ : v₀.off = 0)
    {cl U : CExpr R₀.signature} (hn₀ : vR.node = .comp cl U) {t β : ℕ}
    (h₀ : ∃ vv, SubAt c 0 0 U t vv)
    (hoffp : vR.off + nWord cl = (envOffProgram Tb LB Gl R₀ H d).run (e, t))
    (houtP : ∀ g, Wk.outP g = EvenProg.outPC TL X' ws g)
    (hroot : ∀ ρ, WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b → stripL l = true → l ≠ trLabel →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (n < lenP.run xI ∧ ∃ (A : ℕ) (F : Word), portWordAt ws a = enlargedLegWord A ∧
          wordPerm TL.σ ((enlargedLegWord A).map X'.letterOf) = 1 ∧
          portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
          ((P.word n).map Prod.fst).map X'.letterOf = F.map X'.letterOf)) ρ c 0)
    (hot : ∀ off, off < nWord c → otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len (wordKinds stripL trLabel c) Tm) vals) lifts
        off).tokens)
    {w : CoreVisit.Of Wk} {tv st' : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries (CoreVisit.armCR Wk (CoreVisit.ofRow Wk vR) cl U, t, β) (w, tv, st'))
    {l : ℕ} {a b' w₁ w₂ : ℕ × Bool} {Cc : CExpr R₀.signature}
    (hn : w.row.node = .comp (.table l a b') (.tensor (.identity w₁) (.tensor Cc (.identity w₂))))
    (hs : stripL l = true) :
    ∃ n, (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
      (wordKinds stripL trLabel c).getD w.row.off 0 = 3 ∧
      EvenProg.routeStripJbAt LB e (EvenProg.rootAt tv w.row.node) = (n, false) ∧
      EvenProg.routeOuterJbAt LB e (w.row.off + 1) = (n, true) ∧
      EvenProg.routeOuterJbAt LB e (w.row.off + 1 + 1 + nWord Cc) = (n, false) ∧
      w.row.off = EvenProg.routeOffAt (LB := LB) e (EvenProg.rootAt tv w.row.node) := by
  have hroot₀ := hroot v₀.ρ
  have hfit₀ := stripKeyFit_root TL X' ws stripL trLabel htr
    (Qn := fun _ => True)
    (Ot := fun off => otAt e.2.2.2.2.1 off =
      (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len (wordKinds stripL trLabel c) Tm) vals) lifts
        off).tokens) v₀.ρ c
    (WordNodesFit.mono (fun _ _ _ h l a b hJ hsl htl => by
      obtain ⟨n, h1, -⟩ := h l a b hJ hsl htl
      exact ⟨n, h1, trivial⟩) v₀.ρ c 0 hroot₀) hot
  have hboth := WordNodesFit.and v₀.ρ c 0 hfit₀ hroot₀
  have hfit₁ := WordNodesFit.mono (Q' := fun _ J off => ∀ l a b, J = .table l a b → stripL l = true →
      ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        (wordKinds stripL trLabel c).getD off 0 = 3 ∧ otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ Pd (tableOracle (normTurns Pd.len (wordKinds stripL trLabel c) Tm) vals)
            lifts off).tokens ∧
        n < lenP.run xI ∧ ∃ (A : ℕ) (F : Word), portWordAt ws a = enlargedLegWord A ∧
          wordPerm TL.σ ((enlargedLegWord A).map X'.letterOf) = 1 ∧
          portWordAt ws b = F ++ (enlargedLegWord A ++ WordNode.dualWord F) ∧
          ((P.word n).map Prod.fst).map X'.letterOf = F.map X'.letterOf)
    (fun _ J off h l a b hJ hsl => by
      obtain ⟨n, hl, hk, ho⟩ := h.1 l a b hJ hsl
      obtain ⟨n', hl', hq⟩ := h.2 l a b hJ hsl (htr l hsl)
      have en : n' = n := by
        have e' := hl'.symm.trans hl
        simp only [DecoSel.cat.injEq, DecoSel.ref.injEq, and_true] at e'
        exact e'.1
      subst en
      exact ⟨n', hl, hk, ho, hq⟩) v₀.ρ c 0 hboth
  have hgen : ∀ (c' : CExpr R₀.signature) (o : ℕ), c' = c → o = 0 → WordNodesFit TL X' ws _ v₀.ρ c' o :=
    fun c' o h1 h2 => by
      subst h1
      subst h2
      exact hfit₁
  have hfitP := wordNodesFit_coreRoot TL X' ws Wk carries island houtP hv (hgen v₀.node v₀.off hv₀ hoff₀) hn₀
  have hW := wordNodesFit_coreReached TL X' ws Wk Ev leafL nC carries houtP hR hfitP
  rw [hn] at hW
  obtain ⟨n, hlk, hk, -⟩ := hW.1 l a b' rfl hs
  obtain ⟨n', hlk', hoffT, hj⟩ := EvenProg.routeStripJbAt_reached LB he Wk Ev leafL nC carries TL X' ws lo hreaders₀ Pd
    Tm
    (wordKinds stripL trLabel c) vals lifts stripL hR h₀ hoffp houtP
    (WordNodesFit.mono (fun _ _ _ h l a b hJ hs => (h l a b hJ hs).imp fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) _ _ _
      hfitP) hn hs
  obtain rfl : n' = n := by
    have e' := hlk'.symm.trans hlk
    simp only [DecoSel.cat.injEq, DecoSel.ref.injEq] at e'
    exact e'.1.1
  obtain ⟨n'', hlk'', h1, h2⟩ := EvenProg.routeOuterJbAt_reached LB he Wk Ev leafL nC carries TL X' ws lo hreaders₀
    Pd Tm (wordKinds stripL trLabel c) vals lifts stripL hR h₀ hoffp houtP
    (WordNodesFit.mono (fun _ _ _ h l a b hJ hs => (h l a b hJ hs).imp fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩) _ _ _
      hfitP) hn hs
  obtain rfl : n'' = n' := by
    have e' := hlk''.symm.trans hlk'
    simp only [DecoSel.cat.injEq, DecoSel.ref.injEq] at e'
    exact e'.1.1
  refine ⟨n'', hlk', hk, ?_, h1, h2, ?_⟩
  · rw [hn]
    exact hj
  · rw [hn]
    exact hoffT

end SymPlGH.Record.Direct
