module

public import SymPlGH.Even.Direct.Route.RouteFISitesJ
public import SymPlGH.Even.Direct.RouteStrip.RouteStripReads
public import SymPlGH.Even.Direct.Core.CoreWalkMapSig

/-!
# The words of the word subdivisions along a map of the coupons

See Lemmas 14.36 and 14.37, read along a map of coupon signatures (as the embedding
of a datum into the datum with mirrors).

A map of the coupons keeps the tags of the tokens of an expression (`CExpr.tokens_map_fst_mapSig`), hence its word
tokens, and the first tokens of the records of its subterms (`recsOf_map_fst_mapSig`). So on the environments of an
expression and of its map at the same base, the offset of the word nodes before the subterm at any token is the same
(`routeOffAt_envLP_mapSig`), the word read at the word table of the subdivision at any token is the same
(`routeStripJbAt_envLP_mapSig`), and the word of the paired environment of the expression is the word read on the
environment of the map whenever that is a node of the program of the context (`routeFIStripJbP_envLP_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **A map of the coupons keeps the tags of the tokens.** -/
theorem CExpr.tokens_map_fst_mapSig (c : CExpr S) :
    (CExpr.mapSig f c).tokens.map Prod.fst = c.tokens.map Prod.fst := by
  induction c with
  | comp a b iha ihb => simp only [CExpr.mapSig, CExpr.tokens, List.map_append, iha, ihb]
  | tensor a b iha ihb => simp only [CExpr.mapSig, CExpr.tokens, List.map_append, iha, ihb]
  | _ => simp [CExpr.mapSig, CExpr.tokens]

/-- **A map of the coupons keeps the word tokens.** -/
theorem CExpr.tokens_map_wordInd_mapSig (c : CExpr S) :
    (CExpr.mapSig f c).tokens.map EvenProg.wordInd = c.tokens.map EvenProg.wordInd := by
  have hw : EvenProg.wordInd = (fun a : ℕ => if 2 ≤ a ∧ a ≤ 5 then 1 else 0) ∘ Prod.fst := rfl
  rw [hw, ← List.map_map, ← List.map_map, CExpr.tokens_map_fst_mapSig f c]

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken DecoProgram WordProgram CompressedExpansion eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB PB)

section Recs

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d d' : ℕ} (code : R.Perms ↪ Fin d)
  (code' : R.withMirrors.Perms ↪ Fin d') (ws ws' : WordProgram) (y : List (Fin d)) (y' : List (Fin d'))
  (f : Fin R.signature.coupons → Fin R.withMirrors.signature.coupons)

/-- **A map of the coupons keeps the first tokens of the records of the subterms**, whatever the codes, the word
programs and the tuples of the variables. -/
theorem recsOf_map_fst_mapSig (c : CExpr R.signature) (q v v' : ℕ) :
    (recsOf code' ws' y' (CExpr.mapSig (S := R.signature) f c) q v').map Prod.fst =
      (recsOf code ws y c q v).map Prod.fst := by
  induction c generalizing q v v' with
  | comp a b iha ihb =>
      simp only [CExpr.mapSig, recsOf, List.map_append, List.map_cons, List.map_nil, recOf]
      rw [iha q v v', ihb _ (v + nVars a) _]
      exact congrArg (fun k => List.map Prod.fst (recsOf code ws y a q v) ++
        List.map Prod.fst (recsOf code ws y b (q + k) (v + nVars a)) ++ [q])
        (SymPlGH.Record.Direct.length_tokens_mapSig f a)
  | tensor a b iha ihb =>
      simp only [CExpr.mapSig, recsOf, List.map_append, List.map_cons, List.map_nil, recOf]
      rw [iha q v v', ihb _ (v + nVars a) _]
      exact congrArg (fun k => List.map Prod.fst (recsOf code ws y a q v) ++
        List.map Prod.fst (recsOf code ws y b (q + k) (v + nVars a)) ++ [q])
        (SymPlGH.Record.Direct.length_tokens_mapSig f a)
  | _ => (simp [CExpr.mapSig, recsOf, recOf, Function.comp_def]; try rfl)

/-- **The first token of the record at a position is kept by a map of the coupons.** -/
theorem recAt_fst_mapSig (c : CExpr R.signature) (p : ℕ) :
    (recAt (recsOf code' ws' y' (CExpr.mapSig (S := R.signature) f c) 0 0) p).1 =
      (recAt (recsOf code ws y c 0 0) p).1 := by
  unfold recAt
  have h := recsOf_map_fst_mapSig code code' ws ws' y y' f c 0 0 0
  calc ((recsOf code' ws' y' (CExpr.mapSig (S := R.signature) f c) 0 0).getD p (0, 0, 0, 1)).1
      = ((recsOf code' ws' y' (CExpr.mapSig (S := R.signature) f c) 0 0).map Prod.fst).getD p 0 :=
        (List.getD_map (l := recsOf code' ws' y' (CExpr.mapSig (S := R.signature) f c) 0 0)
          (d := ((0, 0, 0, 1) : ARec R.withMirrors.Perms)) Prod.fst).symm
    _ = ((recsOf code ws y c 0 0).map Prod.fst).getD p 0 := by rw [h]
    _ = ((recsOf code ws y c 0 0).getD p (0, 0, 0, 1)).1 :=
        List.getD_map (l := recsOf code ws y c 0 0) (d := ((0, 0, 0, 1) : ARec R.Perms)) Prod.fst

end Recs

section Env

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ Λ' : Type} [CommGroup Λ] [CommGroup Λ'] {val : Λ →* L.Kˣ} {val' : Λ' →* L.Kˣ}
  {Tb : EvenTables M hsize Λ val} {Tb' : EvenTables M hsize Λ' val'} {LB : LedgerOps Λ} {LB' : LedgerOps Λ'}
  {Gl Gl' : List ℕ} {R₀ : RecordDatum L} {H H' : Type} [Group H] [Fintype H] [DecidableEq H] [Group H']
  [Fintype H'] [DecidableEq H'] {d d' : ℕ}
  {T : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H}
  {T' : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.withMirrors.letters H'}
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R₀.withMirrors.signature}
  {letterP letterP' : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val} {code : RT.Perms ↪ Fin d} {code' : RT.Perms ↪ Fin d'}
  {act : H → RT.Perms → RT.Perms} {act' : H' → RT.Perms → RT.Perms} {d₀ d₀' : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {code₀' : R₀.withMirrors.Perms ↪ Fin d₀'} (f : Fin R₀.signature.coupons → Fin R₀.withMirrors.signature.coupons)

/-- **The offset of the word nodes before the subterm at a token is kept by a map of the coupons**: on the
environments of an expression and of its map, at any decorated programs, tuples and bases. -/
theorem routeOffAt_envLP_mapSig (c : CExpr R₀.signature) (P P' : DecoProgram) (y : List (Fin d))
    (y' : List (Fin d')) (b : TDBase Tb Gl) (b' : TDBase Tb' Gl') (t : ℕ) :
    routeOffAt (LB := LB') ((envLP Tb' LB' Gl' T' X' letterP' letter_run' code' act' code₀').run
      (((CExpr.mapSig (S := R₀.signature) f c, P'), y'), b')) t =
    routeOffAt (LB := LB) ((envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P), y), b)) t := by
  have hm := envLP_run Tb' LB' Gl' T' X' letterP' letter_run' code' act' code₀'
    (CExpr.mapSig (S := R₀.signature) f c) P' y' b'
  have h₀ := envLP_run Tb LB Gl T X letterP letter_run code act code₀ c P y b
  unfold routeOffAt
  rw [startELP_run, startELP_run, envOffP_run, envOffP_run, hm, h₀]
  dsimp only
  rw [recAt_fst_mapSig code₀ code₀' (eraseDecorated P) (eraseDecorated P') [] [] f c t, List.map_take,
    List.map_take]
  exact congrArg (fun l => (List.take (recAt (recsOf code₀ (eraseDecorated P) [] c 0 0) t).1 l).sum)
    (SymPlGH.Record.Direct.CExpr.tokens_map_wordInd_mapSig f c)

/-- **The word read at the word table of the subdivision at a token is kept by a map of the coupons**: on the
environments of an expression and of its map at the same base. -/
theorem routeStripJbAt_envLP_mapSig (c : CExpr R₀.signature) (P P' : DecoProgram) (y : List (Fin d))
    (y'' : List (Fin d')) (b : TDBase Tb Gl) (t : ℕ)
    {T'' : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.withMirrors.letters H}
    {act'' : H → RT.Perms → RT.Perms} {LB'' : LedgerOps Λ} :
    routeStripJbAt LB'' ((envLP Tb LB'' Gl T'' X' letterP' letter_run' code' act'' code₀').run
      (((CExpr.mapSig (S := R₀.signature) f c, P'), y''), b)) t =
    routeStripJbAt LB ((envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P), y), b)) t := by
  unfold routeStripJbAt
  have hm := envLP_run Tb LB'' Gl T'' X' letterP' letter_run' code' act'' code₀'
    (CExpr.mapSig (S := R₀.signature) f c) P' y'' b
  have h₀ := envLP_run Tb LB Gl T X letterP letter_run code act code₀ c P y b
  rw [routeOffAt_envLP_mapSig (T := T) (T' := T'') (act := act) (act' := act'') (LB := LB) (LB' := LB'')
    (letter_run := letter_run) (letter_run' := letter_run') (code := code) (code' := code') (code₀ := code₀)
    (code₀' := code₀') f c P P' y y'' b b t, hm, h₀]

end Env

end SymPlGH.Evaluation.Odd.Record.EvenProg

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps WEnvL TDBase)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {LB LB' : LedgerOps Λ} {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H]
  {d d' : ℕ} {T : LiftedLetters RT R₀.letters H} {T' : LiftedLetters RT R₀.withMirrors.letters H}
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R₀.withMirrors.signature}
  {letterP letterP' : Program (ℕ × Bool) ℕ PB NB} {letter_run : ∀ x, letterP.run x = (X.letterOf x).val}
  {letter_run' : ∀ x, letterP'.run x = (X'.letterOf x).val} {code : RT.Perms ↪ Fin d} {code' : RT.Perms ↪ Fin d'}
  {act act' : H → RT.Perms → RT.Perms} {d₀ d₀' : ℕ} {code₀ : R₀.Perms ↪ Fin d₀}
  {code₀' : R₀.withMirrors.Perms ↪ Fin d₀'}
  {I : Type} {eI : BitEncoding I} {lenP : Program I ℕ eI NB}

/-- **The word of a word subdivision on the paired environment of an expression is the word read on the environment
of its map** under a map of the coupons, at the same base, whenever that word is a node of the program of the context
(Lemmas 14.36 and 14.37). -/
theorem routeFIStripJbP_envLP_mapSig (f : Fin R₀.signature.coupons → Fin R₀.withMirrors.signature.coupons) (i : I)
    (c : CExpr R₀.signature) (P P' : DecoProgram) (y : List (Fin d)) (y' : List (Fin d')) (b : TDBase Tb Gl) (t : ℕ)
    (h : (EvenProg.routeStripJbAt LB' ((EvenProg.envLP Tb LB' Gl T' X' letterP' letter_run' code' act' code₀').run
      (((CExpr.mapSig (S := R₀.signature) f c, P'), y'), b)) t).1 < lenP.run i) :
    (routeFIStripJbProgram Tb LB Gl R₀ H d eI lenP).run
        ((i, (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P), y), b)), t) =
      EvenProg.routeStripJbAt LB' ((EvenProg.envLP Tb LB' Gl T' X' letterP' letter_run' code' act' code₀').run
        (((CExpr.mapSig (S := R₀.signature) f c, P'), y'), b)) t := by
  have e := EvenProg.routeStripJbAt_envLP_mapSig (T := T) (T'' := T') (act := act) (act'' := act') (LB := LB)
    (LB'' := LB') (letter_run := letter_run) (letter_run' := letter_run') (code := code) (code' := code')
    (code₀ := code₀) (code₀' := code₀') f c P P' y y' b t
  rw [e] at h ⊢
  exact routeFIStripJbProgram_eq Tb LB Gl R₀ H d eI lenP _ t h

end SymPlGH.Record.Direct
