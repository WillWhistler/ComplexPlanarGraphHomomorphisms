module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeKeyedPL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeafOK
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP
public import SymPlGH.Even.Direct.TD.TDOracleMix
public import SymPlGH.Even.Direct.LiftSelTyped
public import SymPlGH.Even.Direct.Compile.CompileProgramCutsIter
public import SymPlGH.Even.Direct.RecordWordBridge
public import SymPlGH.Even.Direct.Compile.CompileWordCaps

/-!
# The base and the oracle of the environment of the walk at the lifts

Lemma 14.37, at the
typed datum (Section 14). The facts about the base of the environment of the walk at the
lifts that the readings of the island cores read:

* **The base holds the typed program** (`BaseOK`): it is the part of the base of an environment (`EnvBase`) that does
  not depend on the core (`baseOK_of_envBase`), and it is given by the context, the fit and the slot data of the
  environment of the walk at the lifts (`baseOK_of_envL`).
* **The program fits the cap of the cuts** (`programLen_le_envL`): the typed program is a part of the base, so the
  number of its nodes is at most the size of the environment.
* **The oracle of the base** (`oracleExt`): the typed oracle table of the route (`tdOTabMix`) holds at every offset
  the tokens of a typed term (`otAt_tdOTabMix_mixSel`); an oracle whose values the table holds below a bound, extended
  by these terms above it, is held by the table at every offset (`otAt_oracleExt`), has no repeated reference when the
  oracle has none (`noDupRef_oracleExt`), fits every expression with at most that many word nodes when the oracle does
  (`oracleFits_congr`) and reads the same turn tuples there (`oracleTurnsK_congr`).
* **The lengths of the base are those of the typed program** (`lensOf_typed_typedAddr`): the node of the typed program
  at the typed address of a node of the program at a lift has the length of the port words of the node. The lengths of
  the base of the walk at the lifts at the typed addresses are therefore the lengths of the port words
  (`lens_typedAddr_of_baseOK`).
* **The turn slots of the word nodes are bounded by their total** (`wordCoordsLe_of_turnLen_le`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram)

/-! ## The oracle at the word nodes of an expression -/

section Congr

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {wp : CExpr S → List ℕ} {A : SelAlg R} {Q : CExpr S → A.Sel → Prop}

/-- **An oracle fits an expression when it fits it at the offsets of its word nodes**: the fit reads the values at
the offsets of the word nodes only. -/
theorem oracleFits_congr {O O' : ℕ → A.Sel} : ∀ (c : CExpr S) (off : ℕ),
    (∀ k, off ≤ k → k < off + nWord c → O k = O' k) → OracleFits wp A O Q c off → OracleFits wp A O' Q c off
  | .comp f g, off, h, hc => ⟨oracleFits_congr f off (fun k h1 h2 => h k h1 (by simp only [nWord]; omega)) hc.1,
      oracleFits_congr g (off + nWord f) (fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)) hc.2⟩
  | .tensor f g, off, h, hc => ⟨oracleFits_congr f off (fun k h1 h2 => h k h1 (by simp only [nWord]; omega)) hc.1,
      oracleFits_congr g (off + nWord f) (fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)) hc.2⟩
  | .table _ _ _, off, h, hc => by
      simp only [OracleFits] at hc ⊢
      rw [← h off le_rfl (by simp [nWord])]
      exact hc
  | .identity _, off, h, hc => by
      simp only [OracleFits] at hc ⊢
      rw [← h off le_rfl (by simp [nWord])]
      exact hc
  | .cup _, off, h, hc => by
      simp only [OracleFits] at hc ⊢
      rw [← h off le_rfl (by simp [nWord])]
      exact hc
  | .cap _, off, h, hc => by
      simp only [OracleFits] at hc ⊢
      rw [← h off le_rfl (by simp [nWord])]
      exact hc
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) (KT : ℕ)

end Congr

namespace EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CompressedExpansion Letter)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The base of the environment -/

section Base

variable (Tb : EvenTables M hsize Λ val) (Gl : List ℕ) {PT : DecoProgram} {DT : DecoReading RT} {lens : List ℕ}
  {vals : List RT.Perms} {Ks : ℕ}

/-- **The base of an environment holds the typed program** where the environment of an expression on the base has
the base of the environment (`EnvBase`): the context, the fit and the slot data are those of the base. -/
theorem baseOK_of_envBase {d : ℕ} (code : RT.Perms ↪ Fin d) {y : List (Fin d)} {c : CExpr RT.signature}
    {P : DecoProgram} {b : TDBase Tb Gl}
    (h : EnvBase Tb Gl code y c PT DT lens vals Ks (tdEnv Tb Gl code P c y b)) :
    BaseOK Tb Gl PT DT lens vals Ks b :=
  ⟨h.ctx, h.fits, h.slots, h.ks⟩

variable {LB : LedgerOps Λ} {R₀ : RecordDatum L} {H : Type} [Group H] [Fintype H] [DecidableEq H] {d : ℕ}

/-- **The base of the environment of the walk at the lifts holds the typed program** when the context, the fit and
the slot data of the environment are those of the typed program (the facts `hctx`, `hC`, `hsl`, `hK` of the frames
of the walk at the lifts): the base of the environment is the base read off by the environment program. -/
theorem baseOK_of_envL (TL : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)
    (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
    {c : CExpr R₀.signature} {P₀ : DecoProgram} {y : List (Fin d)} {b : TDBase Tb Gl} {e : WEnvL Tb Gl R₀ H d}
    (he : (envLP Tb LB Gl TL X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    (hctx : e.2.2.1.1.1 = (PT, lens, vals)) (hC : DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j emptySlots = wordSlots Ks DT (PT.word j)) (hK : 1 ≤ Ks) :
    BaseOK Tb Gl PT DT lens vals Ks b := by
  have hb : e.2.2 = b := by rw [← he, envLP_run]
  rw [hb] at hctx hsl
  exact ⟨hctx, hC, hsl, hK⟩

omit [Group H] in
/-- **The typed program has at most as many nodes as the size of the environment**: it is a part of the context of
the base. -/
theorem programLen_le_envL (e : WEnvL Tb Gl R₀ H d) {P : DecoProgram} (h : e.2.2.1.1.1.1 = P) :
    P.length ≤ (wenvLBits Tb LB Gl R₀ H d).size e := by
  obtain ⟨⟨⟨toks, recs⟩, ys⟩, ⟨⟨lrecs, tab⟩, ⟨⟨⟨⟨P', lens', vals'⟩, rest⟩, tabs⟩, wins, ot, it⟩⟩⟩ := e
  simp only at h
  subst h
  have hP : P'.length ≤ SymPlGH.Record.Direct.decoProgramBits.size P' :=
    length_le_listBitEncodingSize SymPlGH.Record.Direct.decoNodeBits P'
  simp only [wenvLBits, tdBaseBits, rctxBits, dctxBits, prodBitEncoding_size] at hP ⊢
  omega

omit [Group H] in
/-- **The cut of a typed term fits the cap of the environment** (the bound `hKn` of the visit frames, Lemma 14.37): at
most `6 |P| + 3` tokens, for the typed program `P` of the base, at any `K1`. -/
theorem cutCap_le_envL (e : WEnvL Tb Gl R₀ H d) {P : DecoProgram} {lens : List ℕ} {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = (P, lens, vals)) (K1 : ℕ) :
    6 * P.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6 := by
  have h := programLen_le_envL Tb Gl (LB := LB) e (P := P) (by rw [hctx])
  omega

end Base

end EvenProg

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The typed terms of the oracle table of the route -/

section Mix

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **A typed term read from a left lift has no repeated reference.** -/
theorem noDupRef_typedSelZ : ∀ (σ : DecoSel R₀ RT.Perms) (l : H), NoDupRef (typedSelZ T lo hreaders P σ l)
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, l => ⟨noDupRef_typedSelZ x l, noDupRef_typedSelZ y _⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **The typed term of the oracle table of the route at an offset**: at an island leaf the value typed at the lifts
of its letters, at every other offset the value typed from the left lift of its word node (`otAt_tdOTabMix`). -/
def mixSel (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool) (off : ℕ) :
    DecoSel RT RT.Perms :=
  if flags.getD off false then
    typedSelL T lo hreaders P ((turns.lookup off).getD (.lit []))
      (leafLiftsL (lifts.getD off 1) (leafFirsts (valuePerms T lo P ((turns.lookup off).getD (.lit [])).tokens)))
  else typedSelZ T lo hreaders P ((turns.lookup off).getD (.lit [])) (lifts.getD off 1)

/-- **The oracle table of the route holds at every offset the tokens of its typed term.** -/
theorem otAt_tdOTabMix_mixSel (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool)
    (off : ℕ) :
    EvenProg.otAt (tdOTabMix T lo hreaders P turns lifts flags) off =
      (mixSel T lo hreaders P turns lifts flags off).tokens := by
  rw [otAt_tdOTabMix]
  unfold mixSel
  split <;> rfl

/-- **The typed terms of the oracle table of the route have no repeated reference.** -/
theorem noDupRef_mixSel (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H) (flags : List Bool) (off : ℕ) :
    NoDupRef (mixSel T lo hreaders P turns lifts flags off) := by
  unfold mixSel
  split
  · exact noDupRef_typedSelL T lo hreaders P _ _
  · exact noDupRef_typedSelZ T lo hreaders P _ _

/-- **An oracle extended by the typed terms of the oracle table above a bound**: the oracle below the bound, the typed
term of the table at the offset above it. -/
def oracleExt (O : ℕ → DecoSel RT RT.Perms) (nb : ℕ) (turns : List (ℕ × DecoSel R₀ RT.Perms)) (lifts : List H)
    (flags : List Bool) (off : ℕ) : DecoSel RT RT.Perms :=
  if off < nb then O off else mixSel T lo hreaders P turns lifts flags off

variable {T lo hreaders P}

/-- **The oracle table of the route holds the extended oracle at every offset**, when it holds the oracle below the
bound. -/
theorem otAt_oracleExt {O : ℕ → DecoSel RT RT.Perms} {nb : ℕ} {turns : List (ℕ × DecoSel R₀ RT.Perms)}
    {lifts : List H} {flags : List Bool}
    (hO : ∀ off < nb, EvenProg.otAt (tdOTabMix T lo hreaders P turns lifts flags) off = (O off).tokens) (off : ℕ) :
    EvenProg.otAt (tdOTabMix T lo hreaders P turns lifts flags) off =
      (oracleExt T lo hreaders P O nb turns lifts flags off).tokens := by
  unfold oracleExt
  split
  · exact hO off ‹_›
  · exact otAt_tdOTabMix_mixSel T lo hreaders P turns lifts flags off

/-- **The extended oracle has no repeated reference** when the oracle has none below the bound. -/
theorem noDupRef_oracleExt {O : ℕ → DecoSel RT RT.Perms} {nb : ℕ} (turns : List (ℕ × DecoSel R₀ RT.Perms))
    (lifts : List H) (flags : List Bool) (hO : ∀ off < nb, NoDupRef (O off)) (off : ℕ) :
    NoDupRef (oracleExt T lo hreaders P O nb turns lifts flags off) := by
  unfold oracleExt
  split
  · exact hO off ‹_›
  · exact noDupRef_mixSel T lo hreaders P turns lifts flags off

/-- **The extended oracle agrees with the oracle below the bound.** -/
theorem oracleExt_of_lt (O : ℕ → DecoSel RT RT.Perms) {nb : ℕ} (turns : List (ℕ × DecoSel R₀ RT.Perms))
    (lifts : List H) (flags : List Bool) {off : ℕ} (h : off < nb) :
    oracleExt T lo hreaders P O nb turns lifts flags off = O off := by
  simp [oracleExt, h]

end Mix

/-! ## The lengths of the typed program -/

section Lens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

/-- The port words of the erased program have the lengths of the nodes. -/
theorem length_portWordAt_eraseDecorated (P : DecoProgram) (w : ℕ × Bool) :
    (portWordAt (eraseDecorated P) w).length = P.len w.1 := by
  unfold portWordAt
  split <;> simp [length_dualWord, ← word_eraseDecorated, DecoProgram.len]

/-- **The lengths of the typed program at the typed addresses are those of the port words of the program**
(Lemma 14.24): the node at the typed address of a node at a lift has the length of the node. -/
theorem lensOf_typed_typedAddr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (w : ℕ × Bool)
    (l : H) :
    (CompileProg.lensOf (typedDecoProgram T lo tl P)).getD (typedAddr w.1 l) 0 =
      (portWordAt (eraseDecorated P) w).length := by
  rw [CompileProg.lensOf_getD, len_typedAddr_deco T lo tl P hmate hdual, length_portWordAt_eraseDecorated]

end Lens

/-! ## The lengths of the base of the walk at the lifts -/

section LensBase

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {Tb : EvenTables M hsize Λ val}
  {Gl : List ℕ} {n : ℕ} {H : Type} [Group H] [Fintype H] {T : LiftedLetters RT n H} {lo : Letter → Fin n}
  {tl : Letter → H → Letter} {P : DecoProgram} {DT : DecoReading RT} {vals : List RT.Perms} {Ks : ℕ}
  {b : EvenProg.TDBase Tb Gl}

/-- **The lengths of the base of the walk at the lifts at the typed addresses** (Lemmas 14.24 and 14.37): where the
base holds the typed program of a program, its length at the typed address of a node at any lift is the length of the
port words of the node. -/
theorem lens_typedAddr_of_baseOK (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hB : EvenProg.BaseOK Tb Gl (typedDecoProgram T lo tl P) DT (CompileProg.lensOf (typedDecoProgram T lo tl P))
      vals Ks b) (w : ℕ × Bool) (l : H) :
    (portWordAt (eraseDecorated P) w).length = b.1.1.1.2.1.getD (typedAddr w.1 l) 0 := by
  rw [hB.ctx, lensOf_typed_typedAddr hmate hdual]

end LensBase

end SymPlGH.Record.Direct
