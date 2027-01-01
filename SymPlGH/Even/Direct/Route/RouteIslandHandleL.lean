module

public import SymPlGH.Even.Direct.TD.TDLeafPrograms
public import SymPlGH.Even.Direct.LiftSelTypedProg
public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Even.Direct.Route.RouteIslandHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeHookL

/-!
# The hook of the island cores of the walk at the lifts on the untyped core

Lemma 14.37 (the core of an island owner read as one block by the probe
evaluator) and Lemma 14.37, at the lifts of the letters (Lemma 14.24).

The walk at the lifts reaches an island core at the label and the twist `1` and reads it by its hook. The program of
the hook (`routeIslPL`) is the island hook at the lifts as a program (`islandHookPL`) on the environment of the walk at
the lifts: the probe walk at the lifts runs on the untyped core, with the cuts of annotated tokens at the context of
the typed program (`cutATokProgram`), and the input selected word is read by single-letter cuts up to two letters
(`tdDenLP`), which decides whether it has one letter and gives that letter.

On the environment of an expression, at a core in probe form, the program computes the island hook at the lifts
`islandHPL` at the lifts `T.σ` with the typed selected words `T.selWord` (`routeIslPL_run`), for every input selected
word, when the base carries the lengths of the ports, the expression expands, the handle programs read the handles at
the lifts and every state of the probe walk fits the cap of the fold; `routeIslPL_walk` is this equation at the frames
of the walk at the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram_run entProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits)

/-! ## The input selected word read up to two letters -/

section Den

variable {L : ExactFieldPresentation} {RT R₀ : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x))

/-- **The input read by single-letter cuts up to two letters** is the untyped selected word of the first two letters
of the term, where the environment carries a typed program fitting the reading with its slot data. -/
theorem tdDenLP_two_run {K : ℕ} (hK : 1 ≤ K) (PT : DecoProgram) (DT : DecoReading RT) (lens : List ℕ)
    (vals : List RT.Perms) (e : WEnvL Tb Gl R₀ H d) (hctx : e.2.2.1.1.1 = (PT, lens, vals))
    (hC : EvenProg.DCtx.Fits (PT, lens, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K DT ((PT).word j))
    (tab : List (H × H)) (σ : DecoSel RT RT.Perms) (hσ : NoDupRef σ)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a))) :
    (tdDenLP Tb LB Gl R₀ d readers un hun eSl 2).run (e, encTyped T un tab σ) =
      untypeSel readers un hun ((DecoSel.den PT DT σ).take 2) := by
  simp only [tdDenLP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    EvenProg.elBaseProgram_run, mapWithProgram_run, entProgram_run, constant_run, EvenProg.denPrefixProgram_run, mapFramedList_run, hctx]
  rw [show (encTyped T un tab σ).map (fun a => a.1) = σ.tokens from map_fst_encTyped T un tab σ,
    EvenProg.denPrefix_tokens PT DT hK lens vals hC _ hsl σ hσ 2]
  rfl

/-- A list has one letter exactly when its first two letters are that letter. -/
theorem take_two_eq_singleton {α : Type} (l : List α) (x : α) : l.take 2 = [x] ↔ l = [x] := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> simp

end Den

/-! ## The hook of the island cores at the lifts -/

section IslandL

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ASt" => List (Tok RT × (H × H))
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) ASt
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The program of the hook of the island cores of the walk at the lifts** (Lemma 14.37): the island
hook at the lifts as a program on the environment of the walk at the lifts, with the cuts of annotated tokens at the
context of the typed program, the input read by single-letter cuts up to two letters, the blocks of the probe walk
tested on their tokens with the label programs `locLP` and `stripLP`, at the cap `Cw (n + 1)^ew` of the probe fold. -/
def routeIslPL (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) :
    Program (EL × (WFrame (LiftSt H RT.Perms) ASt × ASt)) (Fin M.blocks → Tb.Entry)
      (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
        (aToksBits RT H))) (colBits Tb LB) :=
  EvenProg.islandHookPL Tb LB Gl R₀ H d Pt Rd T readers hreaders (aToksBits RT H) act code₀ locLP stripLP
    (moveATokSP T readers hreaders un hun act) Cw ew
    (tdDenLP Tb LB Gl R₀ d readers un hun (EvenProg.tslotBits (R₀ := R₀) readers) 2)
    (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT))
    locHPL leafHPL stripVPL

/-- **The probe walk at the lifts on a core fits the cap of the fold**: from the visit of the root of `J` at the
right lift `ρ`, the label and the twist `1`, with the output term `sv`, every state reached within the fuel of the
core has size at most `Cw (n + 1)^ew`, `n` the size of the input of the fold. -/
def ProbeFitsL (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) (e : EL) (J : CExpr R₀.signature)
    (q v off : ℕ) (ρ : H) (sv : ASt) : Prop :=
  ∀ k, k ≤ 4 * J.tokens.length →
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (EvenProg.wgStBitsC (liftStBits RT H) (aToksBits RT H)
        (EvenProg.pcBits Pt LB))).size
      (e, (EvenProg.probeStepFL Tb LB Gl R₀ H d Pt (aToksBits RT H) act code₀ locLP stripLP
          (moveATokSP T readers hreaders un hun act) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
          (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) locHPL leafHPL stripVPL e)^[k]
        ([(0, EvenProg.rootAt q J, v, off, (ρ, 1, 1), sv)], [])) ≤
      Cw * ((prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
        (EvenProg.wgStBitsC (liftStBits RT H) (aToksBits RT H) (EvenProg.pcBits Pt LB)))
        (listBitEncoding unitBitEncoding)).size
          ((e, ([(0, EvenProg.rootAt q J, v, off, (ρ, 1, 1), sv)], [])), List.replicate (4 * J.tokens.length) ()) +
            1) ^ ew

/-- **At the visit of the root of a core the program of the hook computes the island hook at the lifts**, at a
selection algebra `A` whose terms `tm` denote at the reading and whose cuts are those of the annotated tokens
Lemmas 14.24 and 14.37: on the environment of the expression, whose base carries the lengths of the ports
and a typed program fitting the reading with its slot data, at a core in probe form, for every input selected word,
when the expression expands, the table reads the lifts, the handle programs read the handles at the lifts and every
state of the probe walk fits the cap of the fold. -/
theorem routeIslPL_run_alg (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (tm : A.Sel → DecoSel RT RT.Perms) (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lensOf P, vals)) (hfits : EvenProg.DCtx.Fits (P, lensOf
      P, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hden : ∀ σ, A.den σ = untypeSel readers un hun (DecoSel.den P D (tm σ))) (hnd : ∀ σ, NoDupRef (tm σ))
    (htk : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.take k σ)))
    (hdr : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.drop k σ)))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {closeL localL stripL leafL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → A.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → A.Sel → Fin M.blocks → Pt.Entry}
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        locHPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          LH f (EvenProg.yseg y v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ)))) col) x =
          SH f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1
            st.2.2 σ col x)
    (hleafv : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        leafHPL.run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          fun col => PH s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    {J : CExpr R₀.signature} {q v : ℕ} (hJ : EvenProg.SubAt c 0 0 J q v)
    (hpf : ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) J) (off : ℕ) (ρ : H)
    (τ sv : A.Sel)
    (hbound : ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP Cw ew locHPL leafHPL
      stripVPL e J q v off ρ (encTyped T un e.2.1.2 (tm sv))) :
    (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew locHPL leafHPL
        stripVPL).run
        (e, ((10, EvenProg.rootAt q J, v, off, (ρ, 1, 1), encTyped T un e.2.1.2 (tm τ)), encTyped T un e.2.1.2 (tm
          sv))) =
      fun col => islandHPL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) T.σ A Pt Rd (T.selWord readers hreaders) closeL localL stripL LH SH PH J
        (EvenProg.yseg y v J) off ρ τ sv col := by
  have htoks : e.1.1.1 = c.tokens := by
    rw [← he, EvenProg.envLP_run]
  have hrecs : e.1.1.2 = EvenProg.recsOf code₀ (eraseDecorated P₀) [] c 0 0 := by
    rw [← he, EvenProg.envLP_run]
  have hslice : EvenProg.sliceAt e.1.1.1 e.1.1.2 (EvenProg.rootAt q J) = J.tokens := by
    rw [← EvenProg.sliceELP_run (T := Tb) (LB := LB) (Gl := Gl) (R₀ := R₀) (H := H) (d := d)
      (e, EvenProg.rootAt q J), ← he]
    exact EvenProg.sliceELP_root (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
      (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hJ
  have lay := EvenProg.probeLayoutL_envL (T := Tb) (LB := LB) (Gl := Gl) (TL := T) (X := X) (letterP := letterP)
    (letter_run := letter_run) (code := code) (act := act) (code₀ := code₀) c P₀ y b hlocL hstripL hlen hc
  rw [he] at lay
  have lv := EvenProg.probeLeavesL_envL (PT := Pt) (eSt := aToksBits RT H)
    (enc := fun σ : A.Sel => encTyped T un e.2.1.2 (tm σ)) (Inv := fun _ => True) htoks hrecs y hlocL hstripL hdisjF
    hloc hsv hleafv
  have hden1 : ∀ x, (tdDenLP Tb LB Gl R₀ d readers un hun (EvenProg.tslotBits (R₀ := R₀) readers) 2).run
      (e, encTyped T un e.2.1.2 (tm τ)) = [x] ↔ A.den τ = [x] := fun x => by
    rw [tdDenLP_two_run Tb LB Gl d T readers un hun hks P D (lensOf P) vals e hctx hfits hsl e.2.1.2 (tm τ) (hnd τ),
      hden τ]
    rw [show untypeSel readers un hun ((DecoSel.den P D (tm τ)).take 2) =
      (untypeSel readers un hun (DecoSel.den P D (tm τ))).take 2 by simp [untypeSel, List.map_take]]
    exact take_two_eq_singleton _ x
  exact EvenProg.islandHookPL_eq Tb LB Gl R₀ H d Pt Rd T readers hreaders (aToksBits RT H) act code₀ locLP stripLP
    (moveATokSP T readers hreaders un hun act) Cw ew _ _ _ locHPL leafHPL stripVPL e lay lv (fun _ => rfl) hact
    (fun σ n _ => htk σ n) (fun σ n _ => hdr σ n)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hJ hpf hslice off (ρ, 1, 1) τ sv trivial hden1 hbound

/-- **The island equation in the form of the walk at the lifts** at a selection algebra `A` with terms `tm` (the
hypothesis `hislP` of `tdEntryP_run_td`): at
every island core of the expression of the environment, at the frame of its end with its input and the output of the
core on the input, when every island core has the probe form and the probe walk on it fits the cap of the fold. -/
theorem routeIslPL_walk_alg (A : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
    (tm : A.Sel → DecoSel RT RT.Perms) (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List RT.Perms} {Ks : ℕ} (hctx : e.2.2.1.1.1 = (P, lensOf P, vals)) (hfits : EvenProg.DCtx.Fits (P, lensOf
      P, vals) D)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hden : ∀ σ, A.den σ = untypeSel readers un hun (DecoSel.den P D (tm σ))) (hnd : ∀ σ, NoDupRef (tm σ))
    (htk : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.take k σ)))
    (hdr : ∀ σ k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (encTyped T un e.2.1.2 (tm σ), k)) =
      encTyped T un e.2.1.2 (tm (A.drop k σ)))
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {closeL localL stripL leafL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → A.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → A.Sel → Fin M.blocks → Pt.Entry}
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        locHPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          LH f (EvenProg.yseg y v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 (tm σ)))) col) x =
          SH f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1
            st.2.2 σ col x)
    (hleafv : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : A.Sel), True →
        leafHPL.run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 (tm σ))) =
          fun col => PH s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    (isIslandC : CExpr R₀.signature → Bool)
    (HOUT : CExpr R₀.signature → List (Fin d) → ℕ → H → A.Sel → A.Sel)
    (hpf : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g))
    (hfit : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : A.Sel),
        ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP Cw ew locHPL leafHPL stripVPL e
          (.comp f g) q v off ρ (encTyped T un e.2.1.2 (tm (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) A HOUT (.comp f g)
            (EvenProg.yseg y v (.comp f g)) off ρ τ)))) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ : A.Sel),
      (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew locHPL leafHPL
          stripVPL).run
          (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 (tm τ)),
            encTyped T un e.2.1.2 (tm (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) A HOUT (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ)))) =
        fun col => islandHPL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) T.σ A Pt Rd (T.selWord readers hreaders) closeL localL stripL LH SH PH (.comp f g)
          (EvenProg.yseg y v (.comp f g)) off ρ τ
          (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) A HOUT (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ) col :=
  fun f g q v hs hi off ρ τ =>
    routeIslPL_run_alg Tb LB Gl R₀ d T readers hreaders un hun act P D Pt Rd code₀ locLP stripLP Cw ew A tm X letterP
      letter_run code c P₀ y b e he hctx hfits hsl hks hden hnd htk hdr hact hlen hc locHPL leafHPL stripVPL hlocL
      hstripL hdisjF hloc hsv hleafv hs (hpf f g q v hs hi) off ρ τ _ (hfit f g q v hs hi off ρ τ)

end IslandL

/-! ## The hook of the island cores at the relifting algebra -/

section IslandLR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (Cw ew : ℕ)

local notation "PT" => typedDecoProgram T lo tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
variable [RT.PrincipalReaders]

set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ASt" => List (Tok RT × (H × H))
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) ASt
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))

/-- **The island equation in the form of the walk at the lifts at the relifting algebra** (`routeIslPL_walk_alg` at
`liftSelReliftTD`): its terms denote at the typed reading and its cuts are those of the typed terms. -/
theorem routeIslPL_walkR (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
    (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) (c : CExpr R₀.signature)
    (P₀ : DecoProgram) (y : List (Fin d)) (b : EvenProg.TDBase Tb Gl) (e : EL)
    (he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e)
    {vals : List RT.Perms} {Ks : ℕ}
    (hctx : e.2.2.1.1.1 = (PT, lensOf PT, vals)) (hfits : EvenProg.DCtx.Fits (PT, lensOf PT, vals) DT)
    (hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots Ks DT ((PT).word j)) (hks : 1 ≤ Ks)
    (hact : ∀ g, act 1 g = g)
    (hlen : ∀ w, (portWordAt (eraseDecorated P₀) w).length = b.1.1.1.2.1.getD (typedAddr w.1 (1 : H)) 0)
    (hc : ∃ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X (eraseDecorated P₀) c = some (E, ps))
    {closeL localL stripL leafL : ℕ → Bool}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → (ART).Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → (ART).Sel → Fin M.blocks → Pt.Entry}
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB))
    (hlocL : ∀ l, locLP.run l = (closeL l || localL l)) (hstripL : ∀ l, stripLP.run l = stripL l)
    (hdisjF : ∀ l, leafL l = true → (closeL l || localL l) = false ∧ stripL l = false)
    (hloc : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isLocalC closeL localL f = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), True →
        locHPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 σ.1)) =
          LH f (EvenProg.yseg y v f) off st.1 st.2.1 st.2.2)
    (hsv : ∀ f w₁ C w₂ q v,
      EvenProg.SubAt c 0 0 (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) q v →
      isLocalC closeL localL f = false →
      isStripC stripL (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂)))) = true →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), True → ∀ (x : Fin M.blocks → Pt.Entry) (col : Fin M.blocks),
        applyVal Pt ((stripVPL.run (e, (0, EvenProg.rootAt q f, v, off, st, encTyped T un e.2.1.2 σ.1))) col) x =
          SH f (.identity w₁) C (.identity w₂)
            (EvenProg.yseg y v (.comp f (.tensor (.identity w₁) (.tensor C (.identity w₂))))) off st.1 st.2.1
            st.2.2 σ col x)
    (hleafv : ∀ s q v, EvenProg.SubAt c 0 0 s q v → isLeafC leafL s = true → (∀ f g, s ≠ .tensor f g) →
      (∀ f g, s = .comp f g → isLocalC closeL localL f = false ∧ isStripC stripL (.comp f g) = false) →
      ∀ off (st : LiftSt H RT.Perms) (σ : (ART).Sel), True →
        leafHPL.run (e, (0, EvenProg.rootAt q s, v, off, st, encTyped T un e.2.1.2 σ.1)) =
          fun col => PH s (EvenProg.yseg y v s) off st.1 st.2.1 st.2.2 σ col)
    (isIslandC : CExpr R₀.signature → Bool)
    (HOUT : CExpr R₀.signature → List (Fin d) → ℕ → H → (ART).Sel → (ART).Sel)
    (hpf : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ProbeForm (isLocalC closeL localL) (isStripC stripL) (isLeafC leafL) (.comp f g))
    (hfit : ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
      ∀ off (ρ : H) (τ : (ART).Sel),
        ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP Cw ew locHPL leafHPL stripVPL e
          (.comp f g) q v off ρ (encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
            (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
            (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) :
    ∀ f g q v, EvenProg.SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off (ρ : H) (τ : (ART).Sel),
      (routeIslPL Tb LB Gl R₀ d T readers hreaders un hun act Pt Rd code₀ locLP stripLP Cw ew locHPL leafHPL
          stripVPL).run
          (e, ((10, EvenProg.rootAt q (.comp f g), v, off, (ρ, 1, 1), encTyped T un e.2.1.2 τ.1),
            encTyped T un e.2.1.2 (outOL code act (EvenProg.inPC T X (eraseDecorated P₀))
              (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) (ART) HOUT (.comp f g)
              (EvenProg.yseg y v (.comp f g)) off ρ τ).1)) =
        fun col => islandHPL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
          (eraseDecorated P₀) T.σ (ART) Pt Rd (T.selWord readers hreaders) closeL localL stripL LH SH PH (.comp f g)
          (EvenProg.yseg y v (.comp f g)) off ρ τ
          (outOL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
            (eraseDecorated P₀) (ART) HOUT (.comp f g) (EvenProg.yseg y v (.comp f g)) off ρ τ) col :=
  routeIslPL_walk_alg Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) Pt Rd code₀ locLP stripLP Cw ew (ART)
    (fun σ => σ.1) X letterP letter_run code c P₀ y b e he hctx hfits hsl hks (fun _ => rfl) (fun σ => σ.2)
    (fun σ k => by
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx]
      exact cutATok_take_encTyped T un (PT) (DT) vals hfits e.2.1.2 σ.1 σ.2 k)
    (fun σ k => by
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx]
      exact cutATok_drop_encTyped T un (PT) (DT) vals hfits e.2.1.2 σ.1 σ.2 k)
    hact hlen hc locHPL leafHPL stripVPL hlocL hstripL hdisjF hloc hsv hleafv isIslandC HOUT hpf hfit

end IslandLR

/-! ## The island equation at the relifting algebra -/

section IslandR

open SymPlGH.Evaluation.Odd.Record.EvenProg (LIn linBits EnvBase tdEnv)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (Im : T.CouponImage mat) (code : RT.Perms ↪ Fin d)
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  (locHP : Program (LIn Tb Gl d) Pt.LEntry (linBits Tb LB Gl d) (plBits Pt LB))
  (leafHP : Program (LIn Tb Gl d) (Fin M.blocks → Pt.Entry) (linBits Tb LB Gl d) (pcolBits Pt LB))
  (stripVP : Program (LIn Tb Gl d) (Fin M.blocks → StripVal Pt) (linBits Tb LB Gl d) (svColBits Pt LB))
  (locLP stripLP : Program ℕ Bool NB BB)

local notation "PT" => typedDecoProgram T lo tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un lo tl P₁ (DT) hmate hdual hlo hunlo
variable [RT.PrincipalReaders]

set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS

end IslandR

end SymPlGH.Record.Direct
