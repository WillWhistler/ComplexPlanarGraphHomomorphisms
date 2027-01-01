module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripPrograms
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Typed.TypedSelLifts
public import SymPlGH.Even.Direct.RouteStrip.RouteStripOracleKey

/-!
# The node read at the word table of a word subdivision, off the oracle table of the environment

See Lemmas 14.36 and 14.37 (every island strip reads the two runs of one node), Theorem 14.1 and Lemma 14.37, at the
lifts of the letters (Lemma 14.37).

A typed term at the lifts of its letters has the references of the term, each at the typed address of its node with
its orientation (`refs_typedSelL_untyped`); so the key of its tokens is the node and the orientation of the last
reference of the untyped term (`stripKeyOfToks_typedSelL`). A strip value reading one node `n` forward and then as its
dual is split keeping its references, so the key of the typed oracle there is `(n, false)`, also on the empty node
(`stripKeyOfToks_tdOracleL_strip`). The word subdivision rooted at a token reads its word table at the key of the
oracle table of the environment at the offset of the token (`routeStripJbAt`, as a program `routeStripJbProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Keys

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The references of a typed term are those of the term at the typed addresses of their nodes**, with their
orientations. -/
theorem refs_typedSelL_untyped : ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H),
    (typedSelL T lo hreaders P σ ls).refs.map (fun r => ((r.1 - 1) / Fintype.card H, r.2.2)) =
      σ.refs.map fun r => (r.1, r.2.2)
  | .lit _, _ => rfl
  | .ref j g b, ls => by
      simp only [typedSelL, DecoSel.refs, List.map_cons, List.map_nil, typedDecoPort, typedAddr_div]
  | .cat x y, ls => by
      simp only [typedSelL, DecoSel.refs, List.map_append, refs_typedSelL_untyped x, refs_typedSelL_untyped y]
  | .dupRef _ _ _ _, _ => rfl

/-- The references of a typed term are as many as those of the term. -/
theorem length_refs_typedSelL (σ : DecoSel R₀ RT.Perms) (ls : List H) :
    (typedSelL T lo hreaders P σ ls).refs.length = σ.refs.length := by
  have h := congrArg List.length (refs_typedSelL_untyped T lo hreaders P σ ls)
  simpa only [List.length_map] using h

end Keys

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (typedSelL tdOracleL tableOracle normTurns refs_typedSelL_untyped length_refs_typedSelL
  refs_map_members refs_stripNorm normAt_strip lookup_normTurns DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

section Toks

variable {L : ExactFieldPresentation} {R : RecordDatum L} (H : Type) [Group H] [Fintype H]

/-- The addresses and orientations of the reference tokens of a term are those of its references. -/
theorem stripRefsOfToks_tokens (σ : DecoSel R R.Perms) :
    stripRefsOfToks σ.tokens = σ.refs.map fun r => (r.1, r.2.2) := by
  rw [← refsT_tokens σ]
  unfold stripRefsOfToks refsT
  rw [List.map_map]
  rfl

omit [Group H] in
/-- **The key of the tokens of a term**: the address of its last reference untyped, with its orientation. -/
theorem stripKeyOfToks_tokens (σ : DecoSel R R.Perms) :
    stripKeyOfToks H σ.tokens = (σ.refs.map fun r => ((r.1 - 1) / Fintype.card H, r.2.2)).getD
      (σ.refs.length - 1) (0, false) := by
  have key : ∀ (l : List (ℕ × Bool)) (k : ℕ),
      (l.map fun r => ((r.1 - 1) / Fintype.card H, r.2)).getD k (0, false) =
        (((l.getD k (0, false)).1 - 1) / Fintype.card H, (l.getD k (0, false)).2) := by
    intro l k
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases l[k]? <;> simp
  have hm : (σ.refs.map fun r => ((r.1 - 1) / Fintype.card H, r.2.2)) =
      (σ.refs.map fun r => (r.1, r.2.2)).map fun r => ((r.1 - 1) / Fintype.card H, r.2) := by
    rw [List.map_map]
    rfl
  unfold stripKeyOfToks
  rw [stripRefsOfToks_tokens, List.length_map, hm, key]

end Toks

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H)
  (lo : SymPlGH.Record.Direct.Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The key of a typed term is the node and the orientation of the last reference of the term.** -/
theorem stripKeyOfToks_typedSelL (σ : DecoSel R₀ RT.Perms) (ls : List H) :
    stripKeyOfToks H (typedSelL T lo hreaders P σ ls).tokens =
      (σ.refs.map fun r => (r.1, r.2.2)).getD (σ.refs.length - 1) (0, false) := by
  rw [stripKeyOfToks_tokens, refs_typedSelL_untyped, length_refs_typedSelL]

/-- **The key of the typed oracle at a strip** (Lemmas 14.36 and 14.37): where the listed value reads one node `n`
forward and then as its dual and the kind of the key is `3`, the split value keeps its two references, so the key of
the typed oracle over the split table is `(n, false)`, at every reading of the members and every lift. -/
theorem stripKeyOfToks_tdOracleL_strip (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (val : ℕ → RT.Perms)
    (lifts : List (List H)) (off n : ℕ)
    (hlk : (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false))
    (hk : kinds.getD off 0 = 3) :
    stripKeyOfToks H (tdOracleL T lo hreaders P (tableOracle (normTurns P.len kinds Tm) val) lifts off).tokens =
      (n, false) := by
  have hsome : Tm.lookup off = some (.cat (.ref n 0 true) (.ref n 0 false)) := by
    cases h : Tm.lookup off with
    | none => rw [h] at hlk; simp at hlk
    | some σ => rw [h] at hlk; exact congrArg some hlk
  have hob : tableOracle (normTurns P.len kinds Tm) val off =
      (SymPlGH.Record.Direct.stripNorm P.len (DecoSel.cat (.ref n 0 true) (.ref n 0 false))).map val := by
    unfold tableOracle
    rw [lookup_normTurns, hsome, hk, Option.map_some, normAt_strip, Option.getD_some]
  unfold tdOracleL
  rw [stripKeyOfToks_typedSelL, hob, refs_map_members, refs_stripNorm]
  rfl

end Oracle

section Route

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {Gl : List ℕ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}

/-- **The word read at the word table of the word subdivision rooted at a token** (Lemmas 14.36 and 14.37):
the key of the value of the oracle table of the turn slots of the environment at the offset of the token, the node
and the orientation of the second run of the strip value. -/
def routeStripJbAt (LB : LedgerOps Λ) (e : WEnvL Tb Gl R₀ H d) (t : ℕ) : ℕ × Bool :=
  stripKeyOfToks H (otAt e.2.2.2.2.1 (routeOffAt (LB := LB) e t))

/-- **The key at a reached word subdivision of a core is the node of its strip value** (Lemmas 14.36 and 14.37):
when at every strip table below the root of the core the listed value reads one node `n` forward and then as its dual
at a key of kind `3` and the oracle table of the environment holds there the typed oracle over the split table, the
key at the root token of a reached word subdivision is `(n, false)`, its offset that of the visit. -/
theorem routeStripJbAt_reached (LB : LedgerOps Λ) {T : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H}
    {act : H → RT.Perms → RT.Perms} {X : SymPlGH.Record.Direct.CompressedExpansion R₀.signature}
    {letterP : Program (ℕ × Bool) ℕ SymPlGH.Record.Direct.CompileProg.PB NB}
    {letter_run : ∀ x, letterP.run x = (X.letterOf x).val} {code : RT.Perms ↪ Fin d} {d₀ : ℕ}
    {code₀ : R₀.Perms ↪ Fin d₀} {c : SymPlGH.Record.Direct.CExpr R₀.signature} {P₀ : DecoProgram}
    {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {R' : RecordDatum L} {laws' : R'.Laws} {M' : MoritaLines R' laws'} {hsize' : ∀ b, 0 < M'.size b}
    {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} {readers : Fin R₀.letters → ℕ} {d' : ℕ}
    {mv : R'.Perms → H → List (Σ a : Fin R₀.letters, Fin (readers a)) → List (Σ a : Fin R₀.letters, Fin (readers a))}
    {N qz : ℕ} (Wk : CoreWalk R' R₀.signature H d' mv (Fin N → Fin qz)) (Ev : CoreEval Wk M' hsize' Λ' val')
    (leafL : ℕ → Bool) (nC : ℕ) (carries : Fin R₀.signature.coupons → Bool)
    (TL : SymPlGH.Evaluation.Odd.Record.LiftedLetters RT R₀.letters H)
    (X' : SymPlGH.Record.Direct.CompressedExpansion R₀.signature) (ws : SymPlGH.Record.Direct.WordProgram)
    (lo : SymPlGH.Record.Direct.Letter → Fin R₀.letters)
    (hreaders₀ : ∀ l a, RT.readerCount (TL.lo l a) = R₀.readerCount a) (P : DecoProgram)
    (Tm : List (ℕ × DecoSel R₀ ℕ)) (kinds : List ℕ) (vals : ℕ → RT.Perms) (lifts : List (List H))
    (stripL : ℕ → Bool) {p₀ : CoreVisit.Of Wk × ℕ × ℕ} {w : CoreVisit.Of Wk} {tv st' : ℕ}
    (hR : CoreReachedAt Wk Ev leafL nC carries p₀ (w, tv, st'))
    (h₀ : ∃ vv, SubAt c 0 0 p₀.1.row.node p₀.2.1 vv)
    (hoff₀ : p₀.1.row.off = (envOffProgram Tb LB Gl R₀ H d).run (e, p₀.2.1))
    (houtP : ∀ g, Wk.outP g = outPC TL X' ws g)
    (hfit : SymPlGH.Record.Direct.WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b →
      stripL l = true → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        kinds.getD off 0 = 3 ∧ otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) vals) lifts off).tokens)
      p₀.1.row.ρ p₀.1.row.node p₀.1.row.off)
    {l : ℕ} {a b' : ℕ × Bool} {g : SymPlGH.Record.Direct.CExpr R₀.signature}
    (hn : w.row.node = .comp (.table l a b') g) (hs : stripL l = true) :
    ∃ n, (Tm.lookup w.row.off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
      w.row.off = routeOffAt (LB := LB) e (rootAt tv (.comp (.table l a b') g)) ∧
      routeStripJbAt LB e (rootAt tv (.comp (.table l a b') g)) = (n, false) := by
  have hW : SymPlGH.Record.Direct.WordNodesFit TL X' ws (fun _ J off => ∀ l a b, J = .table l a b →
      stripL l = true → ∃ n, (Tm.lookup off).getD (.lit []) = .cat (.ref n 0 true) (.ref n 0 false) ∧
        kinds.getD off 0 = 3 ∧ otAt e.2.2.2.2.1 off =
          (tdOracleL TL lo hreaders₀ P (tableOracle (normTurns P.len kinds Tm) vals) lifts off).tokens)
      w.row.ρ w.row.node w.row.off :=
    SymPlGH.Record.Direct.wordNodesFit_coreReached TL X' ws Wk Ev leafL nC carries houtP hR hfit
  rw [hn] at hW
  obtain ⟨n, hlk, hk, hO⟩ := hW.1 l a b' rfl hs
  obtain ⟨⟨vv, hsub⟩, hoffw⟩ := coreReached_off Wk Ev leafL nC carries he hR h₀ hoff₀
  have htoks : e.1.1.1 = c.tokens := by rw [← he, envLP_run]
  have hoffT : w.row.off = routeOffAt (LB := LB) e (rootAt tv (.comp (.table l a b') g)) := by
    have hsub' : SubAt c 0 0 (.comp (.table l a b') g) tv vv := by
      rw [← hn]
      exact hsub
    rw [hoffw, routeOffAt_root he hsub', envOffP_run, htoks]
  refine ⟨n, hlk, hoffT, ?_⟩
  unfold routeStripJbAt
  rw [← hoffT, hO]
  exact stripKeyOfToks_tdOracleL_strip TL lo hreaders₀ P Tm kinds vals lifts _ n hlk hk

end Route

section RouteP

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type)
  [Group H] [Fintype H] [DecidableEq H] (d : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "PEL" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) NB

/-- The oracle table of the turn slots of the environment, as a program. -/
def routeOrTabProgram : Program (EL × ℕ) (OTab RT) PEL (otabBits RT) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((elBaseProgram Tb LB Gl R₀ H d).comp (projectFirst _ _))))

/-- The offset of the word nodes before the subterm rooted at a token, as a program. -/
def routeOffAtProgram : Program (EL × ℕ) ℕ PEL NB :=
  (envOffProgram Tb LB Gl R₀ H d).comp ((projectFirst _ _).fanout (startELP Tb LB Gl R₀ H d))

/-- The tokens of the value of the oracle table of the turn slots at the offset of a token, the empty word off the
table, as a program. -/
def routeOrTokProgram : Program (EL × ℕ) (List (Tok RT)) PEL (termBits RT) :=
  optCaseE ((firstOptionalValueForKey NB (termBits RT)).comp
    ((routeOffAtProgram Tb LB Gl R₀ H d).fanout (routeOrTabProgram Tb LB Gl R₀ H d))) (projectFirst _ _)
    (constant _ (termBits RT) [litTok []])

omit [Group H] in
/-- Running the program `routeOrTokProgram Tb LB Gl R₀ H d` on `(e, t)` returns `otAt e.2.2.2.2.1
(routeOffAt (LB := LB) e t)`. -/
theorem routeOrTokProgram_run (e : EL) (t : ℕ) :
    (routeOrTokProgram Tb LB Gl R₀ H d).run (e, t) = otAt e.2.2.2.2.1 (routeOffAt (LB := LB) e t) := by
  have ho : (routeOrTabProgram Tb LB Gl R₀ H d).run (e, t) = e.2.2.2.2.1 := rfl
  have hf : (routeOffAtProgram Tb LB Gl R₀ H d).run (e, t) = routeOffAt (LB := LB) e t := rfl
  unfold routeOrTokProgram otAt
  rw [optCaseE_run]
  simp only [Program.comp_run, Program.fanout_run, ho, hf]
  rw [show (firstOptionalValueForKey NB (termBits RT)).run (routeOffAt (LB := LB) e t, e.2.2.2.2.1) =
    e.2.2.2.2.1.2[e.2.2.2.2.1.1.idxOf (routeOffAt (LB := LB) e t)]? from rfl]
  cases e.2.2.2.2.1.2[e.2.2.2.2.1.1.idxOf (routeOffAt (LB := LB) e t)]? <;> rfl

/-- The word read at the word table of the word subdivision rooted at a token, as a program. -/
def routeStripJbProgram : Program (EL × ℕ) (ℕ × Bool) PEL (prodBitEncoding NB BB) :=
  stripKeyToksProgram H (routeOrTokProgram Tb LB Gl R₀ H d)

omit [Group H] in
/-- Running the program `routeStripJbProgram Tb LB Gl R₀ H d` on `(e, t)` returns `routeStripJbAt LB e t`. -/
@[simp] theorem routeStripJbProgram_run (e : EL) (t : ℕ) :
    (routeStripJbProgram Tb LB Gl R₀ H d).run (e, t) = routeStripJbAt LB e t := by
  rw [routeStripJbProgram, stripKeyToksProgram_run, routeOrTokProgram_run]
  rfl

end RouteP

end SymPlGH.Evaluation.Odd.Record.EvenProg
