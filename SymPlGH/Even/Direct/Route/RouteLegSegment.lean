module

public import SymPlGH.Even.Direct.LiftSelReliftProg
public import SymPlGH.Even.Direct.Route.RouteSupportWalk
public import SymPlGH.Even.Direct.TD.TDVisitFrames
public import SymPlGH.Evaluation.Odd.Record.Row.RowLegSegment

/-!
# The segment of the legs of the tokens at the route

See Lemma 14.36 (at a fixed local node the readings at the bounded local legs of the leaves are
positions and lists, whose fibres are computed by Lemma 12.4, the value at a
complete assignment being the label), read through the transition tables of the fixed local nodes of Lemma 14.37.

The legs of the tokens of the text are the labels of a segment with one list of values (`legsSeg`): `By + Kd` markers
per token, the label `ℓ` being the leg `ℓ % (By + Kd)` of the token `ℓ / (By + Kd)`, computed by the program of the
legs at the typed datum (`tdLegP`) at the codes of the variables read off the tuple (`routeLegLab`). At every context
the walk of the supports of the text is the walk at the typed datum (`RouteLegTD`: the same word program,
permutations, root and output handles, the selection algebras of the typed terms at readings of its tuples, and the
facts of the frames of the walk at the lifts at every tuple of its domain), so

* `routeLegLab_visit`: at the root token of every node reached by the walk at the tuples of the record, the legs are
  the codes of its variables and the slots of the first letters of its input selection (`legValue`);
* `legsSeg_congruent`: the labels of the segment are label congruences on the domain: at the root token of a node
  these legs are positions and lists (`routeVisit_legs_congruent`), and at a token that is the root of no node the
  label is constant (`tdLegP_run_idle`);
* `routeLegLab_mem`: every label takes its values in `List.finRange r`;
* `routeLegs_le_length`: the legs of the root token of a node are among the labels of the segment.

The walk at the typed datum is read through a selection algebra equal to that of the walk of the text
(`RowVisit.recastAL`, `RowVisitsAt.recastAL`), and its facts at a tuple are the hypotheses of the frames of the walk at
the lifts (`TDLegFrames`, `TDLegFrames.legP_run_visit`, `TDLegFrames.legP_run_idle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

/-! ## A walk read at an equal selection algebra -/

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Recast

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type}
  {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {Z : Type} {AL₁ AL₂ : Z → LiftSelAlg n readers R.Perms H mv}

/-- **A node of the walk read at an equal selection algebra**: the same subterm, offset, right lift and codes, the input
selection cast along the equality. -/
def RowVisit.recastAL (h : AL₁ = AL₂) (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) :
    RowVisit S H Z (fun z => (AL₂ z).Sel) d :=
  ⟨v.node, v.off, v.ρ, v.y, fun z => cast (congrArg (fun A : Z → LiftSelAlg n readers R.Perms H mv => (A z).Sel) h)
    (v.σ z)⟩

/-- The subterm of the cast node is that of the node. -/
theorem RowVisit.recastAL_node (h : AL₁ = AL₂) (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) :
    (v.recastAL h).node = v.node :=
  rfl

/-- The selected word of the cast input selection is that of the input selection. -/
theorem RowVisit.den_recastAL (h : AL₁ = AL₂) (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) (z : Z) :
    (AL₂ z).den ((v.recastAL h).σ z) = (AL₁ z).den (v.σ z) := by
  subst h
  rfl

/-- The cast of the empty selection is the empty selection. -/
theorem RowVisit.recastAL_lit (h : AL₁ = AL₂) (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) (z : Z)
    (hz : v.σ z = (AL₁ z).lit []) : (v.recastAL h).σ z = (AL₂ z).lit [] := by
  subst h
  exact hz

/-- Casting back along the converse equality returns the node. -/
theorem RowVisit.recastAL_symm (h : AL₁ = AL₂) (v : RowVisit S H Z (fun z => (AL₁ z).Sel) d) :
    (v.recastAL h).recastAL h.symm = v := by
  subst h
  rfl

variable [Group H] {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **The nodes reached by a walk are reached by the walk at an equal selection algebra, equal output handles, equal
permutations and an equal word program**, cast along the equality. -/
theorem RowVisitsAt.recastAL {inP₁ inP₂ outP₁ outP₂ : CExpr S → H} {ws₁ ws₂ : SymPlGH.Record.Direct.WordProgram}
    (h : AL₁ = AL₂) {HoutL₁ : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL₁ z).Sel → (AL₁ z).Sel}
    {HoutL₂ : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL₂ z).Sel → (AL₂ z).Sel} (hH : HEq HoutL₁ HoutL₂)
    (hi : inP₁ = inP₂) (ho : outP₁ = outP₂) (hw : ws₁ = ws₂) {v₀ v : RowVisit S H Z (fun z => (AL₁ z).Sel) d}
    {q : ℕ} (hv : RowVisitsAt code act inP₁ outP₁ ws₁ AL₁ HoutL₁ carries island v₀ v q) :
    RowVisitsAt code act inP₂ outP₂ ws₂ AL₂ HoutL₂ carries island (v₀.recastAL h) (v.recastAL h) q := by
  subst h hi ho hw
  obtain rfl := eq_of_heq hH
  exact hv

end Recast

/-! ## Label congruences read through a map of the tuples -/

section Congruences

variable {D Q : Type} {N N' : ℕ} (op : D → D → D → D)

/-- **A label congruence read through a map commuting with the operation coordinatewise is a label congruence.** -/
theorem labelCongruence_comap {P : (Fin N → D) → Prop} {g : (Fin N → D) → Q} (φ : (Fin N' → D) → Fin N → D)
    (hφ : ∀ a b c, φ (SymPlGH.Core.tupleTernaryOperation op a b c) =
      SymPlGH.Core.tupleTernaryOperation op (φ a) (φ b) (φ c))
    (hg : SymPlGH.Core.LabelCongruence op P g) :
    SymPlGH.Core.LabelCongruence op (fun z => P (φ z)) (fun z => g (φ z)) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  simp only [hφ]
  exact hg _ _ _ _ _ _ ha hb hc ha' hb' hc' e₁ e₂ e₃

/-- **A label equal on a preserved domain to a label congruence is a label congruence.** -/
theorem labelCongruence_congr_on {P : (Fin N → D) → Prop} {f g : (Fin N → D) → Q}
    (hg : SymPlGH.Core.LabelCongruence op P g) (hP : SymPlGH.PreservesRelation op P) (hfg : ∀ z, P z → f z = g z) :
    SymPlGH.Core.LabelCongruence op P f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have h₁ : P (SymPlGH.Core.tupleTernaryOperation op a b c) := hP a b c ha hb hc
  have h₂ : P (SymPlGH.Core.tupleTernaryOperation op a' b' c') := hP a' b' c' ha' hb' hc'
  rw [hfg _ h₁, hfg _ h₂]
  rw [hfg a ha, hfg a' ha'] at e₁
  rw [hfg b hb, hfg b' hb'] at e₂
  rw [hfg c hc, hfg c' hc'] at e₃
  exact hg _ _ _ _ _ _ ha hb hc ha' hb' hc' e₁ e₂ e₃

/-- **A label constant on a preserved domain is a label congruence.** -/
theorem labelCongruence_const_on {P : (Fin N → D) → Prop} {f : (Fin N → D) → Q} (k : Q)
    (hP : SymPlGH.PreservesRelation op P) (hf : ∀ z, P z → f z = k) : SymPlGH.Core.LabelCongruence op P f :=
  labelCongruence_congr_on op (g := fun _ => k) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hP hf

end Congruences

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits colBits
  SmallToks ntok WRes wgRsBits)

/-! ## The facts of the frames of the walk at the lifts at a tuple -/

section Frames

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (H : Type) [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (leafRP leafOP : Program (WEnvL Tb Gl R₀ H d × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))))
    (WRes (Fin M.blocks → Tb.Entry) (List (Tok RT × (H × H))))
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H)))
    (wgRsBits (aToksBits RT H) Tb LB))
  (islandColP : Program (WEnvL Tb Gl R₀ H d × (WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) ×
      List (Tok RT × (H × H)))) (Fin M.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (wgFrBits (liftStBits RT H) (aToksBits RT H))
      (aToksBits RT H))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB)
  (carriesC : Fin R₀.signature.coupons → Bool)
  {I : Type} (eI : BitEncoding I)
  (envInP : Program (I × List (Fin d)) (((CExpr R₀.signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding eI (listBitEncoding (finBitEncoding d))) (EvenProg.envLInBits Tb LB Gl (R₀ := R₀) (d := d)))
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {d₀ : ℕ}
  (code₀ : R₀.Perms ↪ Fin d₀)
  (mvProgram : ATokMoveEP T readers hreaders un hun act (wenvLBits Tb LB Gl R₀ H d))
  (PT : DecoProgram) {Z : Type} (DZ : Z → DecoReading RT)
  (A : Z → LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (tm : (z : Z) → (A z).Sel → DecoSel RT RT.Perms)
  (Cw ew : ℕ)

local notation "EL" => WEnvL Tb Gl R₀ H d

/-- The selected words at the lifts at the readings of the tuples, with their terms `tm`. -/
local notation "ALZ" => A

/-- **The facts of the walk at the lifts at a tuple** (Lemmas 14.36 and 14.37): on an input whose
expression `c`, decorated program `P₀` and base `b` are read off by `envInP` with a tuple `y` of at most the number of
variables of `c`, at the reading of a point `z`, the leaf programs compute the leaf functions of the walk (`lv`), the
term operations of the annotated tokens are those of the typed terms (`ops`), the traces stay small (`so`), the
condition of the walk holds at the root (`hfl`), the cap is that of the program of an entry (`hCw`, `hew`, `hLW`,
`hJB`, `hKn`), and the environment carries the typed program `PT` fitting the reading with its slot data (`hctx`,
`hC`, `hsl`): the hypotheses of `tdVisitFrameP_frames` and `tdLegP_run_visit`. -/
structure TDLegFrames (x : I) (y : List (Fin d)) (c : CExpr R₀.signature) (P₀ : DecoProgram)
    (b : EvenProg.TDBase Tb Gl) (z : Z)
    (HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel)
    (isIslandC : CExpr R₀.signature → Bool) : Type where
  K0 : ℕ
  K1 : ℕ
  henv : envInP.run (x, y) = (((c, P₀), y), b)
  hy : y.length ≤ nVars c
  e : EL
  he : (EvenProg.envLP Tb LB Gl T X letterP letter_run code act code₀).run (((c, P₀), y), b) = e
  HL : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → ((ALZ) z).Sel → Fin M.blocks → Tb.Entry
  hisl : ∀ s : CExpr R₀.signature, islandTokProgram.run s.tokens = isIslandC s
  C : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → ((ALZ) z).Sel → Prop
  C' : CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → Prop
  LW : ℕ
  JB : ℕ
  Kn : ℕ
  lv : EvenProg.WalkLeavesL code act (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) ((ALZ) z) (HoutL z) Tb HL carriesC isIslandC
    (fun σ : ((ALZ) z).Sel => encTyped T un e.2.1.2 (tm z σ)) (fun _ => True) C C' y
    (fun p yv off h σ => leafRP.run (e, (0, p, yv, off, h, σ)))
    (fun p yv off h σ => leafOP.run (e, (5, p, yv, off, h, σ)))
    (fun p yv off h σ sv => islandColP.run (e, ((10, p, yv, off, h, σ), sv))) c
  ops : EvenProg.WalkOpsL act ((ALZ) z) (HoutL z) (fun σ : ((ALZ) z).Sel => encTyped T un e.2.1.2 (tm z σ))
    (fun _ => True) T.σ (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
    (fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
    (fun g l τ => mvProgram.run (e, (g, (l, τ))))
    (fun a b => (catAP (RT := RT) (H := H)).run (a, b))
  so : EvenProg.TraceOpsL code act (EvenProg.inPC T X (eraseDecorated P₀))
    (EvenProg.outPC T X (eraseDecorated P₀)) (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC
    (fun _ => True) (fun σ : ((ALZ) z).Sel => SmallToks LW JB (tm z σ)) (fun σ : ((ALZ) z).Sel => ntok (tm z σ)) Kn C
      C' T.σ y c
  hfl : EvenProg.FlowIL code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC C C' T.σ c y 0 1 1 1 (((ALZ) z).lit [])
  hCw : Cw = walkFoldCL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
    (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP) * (K1 + 1 + 1) ^ walkFoldEL RT Tb LB H K0
      (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP) (EvenProg.progOutC islandColP)
      (EvenProg.progOutE islandColP)
  hew : ew = walkFoldEL RT Tb LB H K0 (EvenProg.progOutC leafRP) (EvenProg.progOutE leafRP)
    (EvenProg.progOutC islandColP) (EvenProg.progOutE islandColP)
  hLW : LW ≤ 3 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + K0
  hJB : Nat.size JB ≤ (wenvLBits Tb LB Gl R₀ H d).size e + K1
  hKn : Kn ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6
  hact1 : ∀ t, act t 1 = 1
  hact' : ∀ g, act 1 g = g
  hmv₀ : ∀ l, ((ALZ) z).move 1 l (((ALZ) z).lit []) = ((ALZ) z).lit []
  hone : EvenProg.CompRelifts code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
    (eraseDecorated P₀) ((ALZ) z) (HoutL z) carriesC isIslandC (fun _ => True) C C' T.σ
  K : ℕ
  hK : 1 ≤ K
  lens : List ℕ
  vals : List RT.Perms
  hctx : e.2.2.1.1.1 = (PT, lens, vals)
  hC : EvenProg.DCtx.Fits (PT, lens, vals) (DZ z)
  hsl : ∀ j, e.2.2.1.1.2.1.getD j EvenProg.emptySlots = EvenProg.wordSlots K (DZ z) (PT.word j)

variable {Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X letterP
  letter_run code code₀ mvProgram PT DZ A tm Cw ew}

/-- **At the root token of a node reached from a root, the program of the legs returns the legs of the node**
(Lemma 14.36): `tdLegP_run_visit` under the facts of the frames of the walk at the lifts at a tuple, from a root
node at the expression, the offset `0`, the right lift `1`, the tuple and the empty word. -/
theorem TDLegFrames.legP_run_visit
    (hlit : ∀ z, tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders []))
    (hdenT : ∀ z σ, ((ALZ) z).den σ = untypeSel readers un hun (DecoSel.den PT (DZ z) (tm z σ)))
    (hnd : ∀ z σ, EvenProg.NoDupRef (tm z σ)) {x : I} {y : List (Fin d)} {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (F : TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC)
    (By Kd rV : ℕ) (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a)))
    (v₀ : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = ((ALZ) z).lit [])
    {v : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d} {q : ℕ}
    (hv : RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
      (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q) (j : ℕ) :
    (tdLegP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew By Kd rV hd hs dflt eSl).run (((x, y), EvenProg.rootAt q v.node), j) =
      legValue By rV hd hs dflt (v.y z) ((((ALZ) z).den (v.σ z)).take Kd) j :=
  tdLegP_run_visit_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X letterP letter_run code code₀ mvProgram PT DZ A tm hlit hdenT hnd F.hK F.lens F.vals By Kd rV hd hs dflt eSl F.K0
      F.K1
    Cw ew x y c P₀ b F.henv F.hy F.e F.he z HoutL F.HL isIslandC F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew
    F.hLW F.hJB F.hKn F.hact1 F.hact' F.hmv₀ F.hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ F.hctx F.hC F.hsl hv j

/-- **At a token that is the root of no node reached from a root, the program of the legs returns `dflt`**
(`tdLegP_run_idle` under the facts of the frames of the walk at the lifts at a tuple). -/
theorem TDLegFrames.legP_run_idle
    (hlit : ∀ z, tm z (((ALZ) z).lit []) = DecoSel.lit (retypeSel T readers hreaders [])) {x : I} {y : List (Fin d)}
      {c : CExpr R₀.signature} {P₀ : DecoProgram}
    {b : EvenProg.TDBase Tb Gl} {z : Z}
    {HoutL : (z : Z) → CExpr R₀.signature → List (Fin d) → ℕ → H → ((ALZ) z).Sel → ((ALZ) z).Sel}
    {isIslandC : CExpr R₀.signature → Bool}
    (F : TDLegFrames Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
      envInP X letterP letter_run code code₀ mvProgram PT DZ A tm Cw ew x y c P₀ b z HoutL isIslandC)
    (By Kd rV : ℕ) (hd : d ≤ rV) (hs : Fintype.card (Σ a : Fin R₀.letters, Fin (readers a)) ≤ rV) (dflt : Fin rV)
    (eSl : BitEncoding (Σ a : Fin R₀.letters, Fin (readers a)))
    (v₀ : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (hv₀ : v₀.node = c) (hoff₀ : v₀.off = 0)
    (hρ₀ : v₀.ρ = 1) (hy₀ : v₀.y z = y) (hσ₀ : v₀.σ z = ((ALZ) z).lit []) (p : ℕ)
    (hp : ∀ (v : RowVisit R₀.signature H Z (fun z => ((ALZ) z).Sel) d) (q : ℕ),
      RowVisitsAt code act (EvenProg.inPC T X (eraseDecorated P₀)) (EvenProg.outPC T X (eraseDecorated P₀))
        (eraseDecorated P₀) (ALZ) HoutL carriesC isIslandC v₀ v q → EvenProg.rootAt q v.node ≠ p) (j : ℕ) :
    (tdLegP Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI envInP X
        letterP letter_run code code₀ mvProgram Cw ew By Kd rV hd hs dflt eSl).run (((x, y), p), j) = dflt :=
  tdLegProgram_run_idle_alg Tb LB Gl R₀ H d T readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carriesC eI
    envInP X letterP letter_run code code₀ mvProgram A tm hlit By Kd rV hd hs dflt eSl F.K0 F.K1 Cw ew x y c P₀ b
    F.henv F.hy F.e F.he z HoutL F.HL isIslandC F.hisl F.C F.C' F.lv F.ops F.so F.hfl F.hCw F.hew F.hLW F.hJB F.hKn
    F.hact1 F.hact' F.hmv₀ F.hone v₀ hv₀ hoff₀ hρ₀ hy₀ hσ₀ p hp j

end Frames

/-! ## The legs of the tokens at the route -/

section Legs

attribute [local instance] Classical.propDecidable

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws) {q : ℕ}
  (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (C₀.datum f conj).letters → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLiftedU C f conj s C₀).lo l a) = readers a)
  (hq : (C.datum f conj).slotWidth ≤ q) {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d)
  (hrd : ∀ a, (C.datum f conj).readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (M : MoritaLines (C.datum f conj) laws)
  (τ : Equiv.Perm V → Equiv.Perm (Σ t, Fin ((C.datum f conj).slots t)))
  (X : CompressedExpansion (C₀.datum f conj).signature) (Asel : SymPlGH.Evaluation.Odd.Record.SelAlg (C.datum f conj))
  (Φ : Finset (C.datum f conj).sorts) (words : List GroupWordNode) (op : Fin q → Fin q → Fin q → Fin q)
  (hop : TwistOperation ((C.datum f conj).sortFrame hq Φ) op)
  (couponOutL : Equiv.Perm V → Fin (C₀.datum f conj).signature.coupons → (C.datum f conj).Perms → TSel readers →
    TSel readers)
  (carries : Fin (C₀.datum f conj).signature.coupons → Bool) (island : CExpr (C₀.datum f conj).signature → Bool)
  {Context : Type} (arity : Context → ℕ)
  (RW : Context → RouteWalkAt C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
    couponOutL carries island)
  (harity : ∀ x, arity x = ∑ j, LiftedLetters.textWidth (routeLiftedU C f conj s C₀) laws hq (RW x).e₀
    (CExpr.selectOf X (RW x).ws (RW x).hE) j)

set_option hygiene false in
/-- The cast of a context. -/
local notation "𝕔" x => routeCast C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The selection algebras at the cast tuples of a context. -/
local notation "𝔸" x => routeAL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The output handles at the cast tuples of a context. -/
local notation "ℍ" x => routeHoutL C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The domain at the cast tuples of a context. -/
local notation "𝔻" x => RouteD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
  couponOutL carries island arity RW harity x
set_option hygiene false in
/-- The root at the cast tuples of a context. -/
local notation "ℝ" x => routeWalkRoot C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island arity RW harity x

variable {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {lawsT : (C.datum f conj).Laws}
  {MT : MoritaLines (C.datum f conj) lawsT} {hsizeT : ∀ b, 0 < MT.size b} (Tb : EvenTables MT hsizeT Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (un : Fin (C.datum f conj).letters → Fin (C₀.datum f conj).letters)
  (hun : ∀ x, (C.datum f conj).readerCount x = readers (un x))
  (leafRP leafOP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (WRes (Fin MT.blocks → Tb.Entry) (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))))
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V)) (aToksBits (C.datum f conj) (Equiv.Perm V))))
    (wgRsBits (aToksBits (C.datum f conj) (Equiv.Perm V)) Tb LB))
  (islandColP : Program (WEnvL Tb Gl (C₀.datum f conj) (Equiv.Perm V) d ×
      (WFrame (LiftSt (Equiv.Perm V) (C.datum f conj).Perms)
        (List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V))) ×
      List (Tok (C.datum f conj) × (Equiv.Perm V × Equiv.Perm V)))) (Fin MT.blocks → Tb.Entry)
    (prodBitEncoding (wenvLBits Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d)
      (prodBitEncoding (wgFrBits (liftStBits (C.datum f conj) (Equiv.Perm V))
        (aToksBits (C.datum f conj) (Equiv.Perm V))) (aToksBits (C.datum f conj) (Equiv.Perm V)))) (colBits Tb LB))
  (islandTokProgram : Program (List CToken) Bool (listBitEncoding ctokenBits) BB) (bits : BitEncoding Context)
  (envInP : Program (Context × List (Fin d))
    (((CExpr (C₀.datum f conj).signature × DecoProgram) × List (Fin d)) × EvenProg.TDBase Tb Gl)
    (prodBitEncoding bits (listBitEncoding (finBitEncoding d)))
    (EvenProg.envLInBits Tb LB Gl (R₀ := C₀.datum f conj) (d := d)))
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) {d₀ : ℕ}
  (code₀ : (C₀.datum f conj).Perms ↪ Fin d₀) (Cw ew By Kd r : ℕ) (hd : d ≤ r)
  (hs : Fintype.card (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)) ≤ r) (dl : Fin r)
  (eSl : BitEncoding (Σ a : Fin (C₀.datum f conj).letters, Fin (readers a)))
  (codesP : Program (Context × List (Fin q)) (List (Fin d)) (prodBitEncoding bits (listBitEncoding (finBitEncoding q)))
    (listBitEncoding (finBitEncoding d)))

set_option hygiene false in
/-- The program of the legs at the typed datum of the route. -/
local notation "𝕃" => tdLegP Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀) readers hreaders
  un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
  (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) Cw ew By Kd r hd hs dl eSl

/-- **The label of the legs** at a context, a label `ℓ` and a tuple of the record (Lemma 14.36): the leg
`ℓ % (By + Kd)` of the node at the token `ℓ / (By + Kd)`, by the program of the legs at the codes of the variables
read off the tuple. -/
def routeLegLab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  (𝕃).run (((x, codesP.run (x, List.ofFn a)), ℓ / (By + Kd)), ℓ % (By + Kd))

set_option hygiene false in
/-- The labels of the legs. -/
local notation "𝕝" => routeLegLab C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP leafOP
  islandColP islandTokProgram bits envInP letterP letter_run code₀ Cw ew By Kd r hd hs dl eSl codesP

/-- **The segment of the legs of the tokens** (Lemmas 14.36 and 12.4): `By + Kd` labels per token of
`toksP`, the label `ℓ` being the leg `ℓ % (By + Kd)` of the node at the token `ℓ / (By + Kd)` (`routeLegLab`), read by
the query of the legs (`legQueryProgram`), every label read with the values `List.finRange r`. -/
def legsSeg {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    LabelSegment bits q r arity :=
  uniformSegment (legMarkersProgram (By + Kd) toksP) (List.finRange r) (𝕝) (legQueryProgram (By + Kd) codesP (𝕃))
    (fun x ℓ a => legQueryProgram_run (By + Kd) codesP (𝕃) x ℓ (List.ofFn a))

/-- **The labels of the segment of the legs are the labels of the legs** (`routeLegLab`). -/
theorem legsSeg_lab {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    (legsSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram
      bits envInP letterP letter_run code₀ Cw ew By Kd r hd hs dl eSl codesP toksP).lab = 𝕝 := by
  unfold legsSeg uniformSegment
  rfl

variable (hunlo : ∀ l a, un ((routeLiftedU C f conj s C₀).lo l a) = a)
  (hS : (routeLiftedU C f conj s C₀).ActsOnSorts readers hreaders act)
  (hτ : SlotTwist (routeLiftedU C f conj s C₀) A act readers hreaders τ)

/-- **The walk of the text at a context is the walk at the typed datum** (Lemmas 14.36 and 14.37): its
word program and permutations are those of a decorated program `P₀`, its offset is `0` and its root input selection
is empty; its selection algebras are the relifting algebras at the readings at the typed datum of its tuples
(`liftSelReliftTD`) and its output handles are handles `HoutL` of these; at every tuple `z` of its domain the walk at
the lifts at the codes of the tuple, with the base `b z`, has the facts of its frames (`TDLegFrames`); and `PT` is the
typed decorated program of `P₀` and `DT z` the reading at the typed datum of a reading `D₀ z` with values `vals z`
(`tdReading`). -/
structure RouteLegTD (x : Context) : Type where
  P₀ : DecoProgram
  b : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → EvenProg.TDBase Tb Gl
  PT : DecoProgram
  DT : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → DecoReading (C.datum f conj)
  tl : Letter → Equiv.Perm V → Letter
  loT : Letter → Fin (C.datum f conj).letters
  hcount : ∀ a, (C₀.datum f conj).readerCount (un a) = (C.datum f conj).readerCount a
  D₀ : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → DecoReading (C₀.datum f conj)
  vals : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE → ℕ → (C.datum f conj).Perms
  κ : ℕ → Equiv.Perm V
  hlo : ∀ x' l, loT (tl x' l) = (routeLiftedU C f conj s C₀).lo l (X.letterOf x')
  hdual : ∀ x' l, tl (dualLetter x') ((routeLiftedU C f conj s C₀).σ (X.letterOf x') * l) = dualLetter (tl x' l)
  hmate : ∀ x', (routeLiftedU C f conj s C₀).σ (X.letterOf (dualLetter x')) =
    ((routeLiftedU C f conj s C₀).σ (X.letterOf x'))⁻¹
  HoutL : (z : RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE) → CExpr (C₀.datum f conj).signature →
    List (Fin d) → ℕ → Equiv.Perm V → (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals z) κ hun hunlo
      hlo hdual hmate hS).Sel → (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals z) κ hun hunlo hlo
      hdual hmate hS).Sel
  hws : (RW x).ws = eraseDecorated P₀
  hinP : (RW x).inProgram = EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated P₀)
  houtP : (RW x).outP = EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated P₀)
  hoff₀ : (RW x).off₀ = 0
  hAL : ∀ z, (RW x).AL z = (liftSelReliftTD X.letterOf tl loT hτ P₀ (D₀ z) un hcount (vals z) κ hun hunlo hlo hdual
    hmate hS)
  hσ₀ : ∀ z, (RW x).σ₀ z = ((RW x).AL z).lit []
  hHoutL : HEq (RW x).HoutL HoutL
  frames : ∀ z, (RW x).D z → TDLegFrames Tb LB Gl (C₀.datum f conj) (Equiv.Perm V) d (routeLiftedU C f conj s C₀)
    readers hreaders un hun act leafRP leafOP islandColP islandTokProgram carries bits envInP X letterP letter_run code code₀
    (moveRtProgram (routeLiftedU C f conj s C₀) readers hreaders un hun act) PT DT (fun z => (liftSelReliftTD X.letterOf tl
      loT hτ P₀ (D₀ z) un hcount (vals z) κ hun hunlo hlo hdual hmate
      hS)) (fun _ σ => σ.1) Cw ew x (List.ofFn ((RW x).cz z)) (RW x).c P₀ (b z) z HoutL island
  hPT : PT = typedDecoProgram (routeLiftedU C f conj s C₀) X.letterOf tl P₀
  hDT : ∀ z, DT z = tdReading (D₀ z) loT un hcount (vals z) P₀ act κ

set_option hygiene false in
/-- The walk at the typed datum at every context. -/
local notation "𝕋𝔻" => ∀ x, RouteLegTD C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op
  hop couponOutL carries island RW Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP letter_run
  code₀ Cw ew hunlo hS hτ x

set_option hygiene false in
/-- The selection algebras of the walk of the text at a context are those of the walk at the typed datum. -/
local notation "𝕙" x => funext (RouteLegTD.hAL (TD x))

/-- **The legs at the root token of a node of the walk are the legs of the node** (Lemma 14.36; the hypothesis
`hlab` of `routeSupport_leafF`): at the root token of every node reached by the walk at the tuples of the record, the
label `j < By + Kd` of the token is the code of the variable `j` of the node or the slot of the letter `j - By` of the
first `Kd` letters of its input selection (`legValue`). The node is read on the tuples of the text
(`RowVisitsAt.exists_comap`) and at the selection algebra of the walk at the typed datum (`RowVisitsAt.recastAL`),
where the program of the legs returns its legs at the codes of the tuple (`TDLegFrames.legP_run_visit`). -/
theorem routeLegLab_visit (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a))) (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t) :
    ∀ j < By + Kd, ∀ z, (𝔻 x) z → (𝕝) x (EvenProg.rootAt t v.node * (By + Kd) + j) z =
      legValue By r hd hs dl (v.y z) ((((𝔸 x) z).den (v.σ z)).take Kd) j := by
  intro j hj a ha
  obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
  dsimp only [RowVisit.comap]
  have hv₂ := RowVisitsAt.recastAL (𝕙 x) (TD x).hHoutL (TD x).hinP (TD x).houtP (TD x).hws hv₁
  have hF := ((TD x).frames ((𝕔 x) a) ha).legP_run_visit (hlit := fun _ => by rfl)
      (hdenT := fun z _ => by rw [(TD x).hPT, (TD x).hDT z]; rfl) (hnd := fun _ σ => by exact σ.2) By Kd r hd
    hs dl eSl ((RW x).root.recastAL (𝕙 x)) rfl
    (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _ _ ((TD x).hσ₀ _)) hv₂ j
  rw [RowVisit.recastAL_node] at hF
  have hB : 0 < By + Kd := by omega
  have hdiv : (EvenProg.rootAt t v₁.node * (By + Kd) + j) / (By + Kd) = EvenProg.rootAt t v₁.node := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (EvenProg.rootAt t v₁.node * (By + Kd) + j) % (By + Kd) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hw : (((x, codesP.run (x, List.ofFn a)), (EvenProg.rootAt t v₁.node * (By + Kd) + j) / (By + Kd)),
      (EvenProg.rootAt t v₁.node * (By + Kd) + j) % (By + Kd)) =
      (((x, List.ofFn ((RW x).cz ((𝕔 x) a))), EvenProg.rootAt t v₁.node), j) := by
    rw [hcodes x a ha, hdiv, hmod]
  have h₂ : legValue By r hd hs dl (v₁.y ((𝕔 x) a))
        (((liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ ((𝕔 x) a)) un (TD x).hcount
          ((TD x).vals ((𝕔 x) a)) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS).den ((v₁.recastAL (𝕙
            x)).σ ((𝕔 x) a))).take Kd) j =
      legValue By r hd hs dl (v₁.y ((𝕔 x) a)) ((((RW x).AL ((𝕔 x) a)).den (v₁.σ ((𝕔 x) a))).take Kd) j :=
    congrArg (fun tu : TSel readers => legValue By r hd hs dl (v₁.y ((𝕔 x) a)) (tu.take Kd) j)
      (RowVisit.den_recastAL (𝕙 x) v₁ ((𝕔 x) a))
  exact (congrArg (𝕃).run hw).trans (hF.trans h₂)

/-- **The labels of the segment of the legs are label congruences on the domain** (Lemma 14.36: the readings
at the local legs are positions and lists; Lemma 12.4). At a token that is the root of a node reached by the walk,
the label is a leg of the node (`routeLegLab_visit`), a label congruence on the tuples of the text
(`routeVisit_legs_congruent`) read through the cast of the tuples (`labelCongruence_comap`); at a token that is the
root of no such node it is constant on the domain (`TDLegFrames.legP_run_idle`: a node of the walk at the typed datum
read back at the walk of the text would be a node of the walk at that token). -/
theorem legsSeg_congruent (TD : 𝕋𝔻)
    (hcodes : ∀ x a, (𝔻 x) a → codesP.run (x, List.ofFn a) = List.ofFn ((RW x).cz ((𝕔 x) a)))
    (hpos : ∀ a, 0 < readers a) (hcount : ∀ x, 0 < (C.datum f conj).readerCount x)
    (hΦall : ∀ x, (C.datum f conj).letterSort x ∈ Φ) (hτΦ : ∀ t x, (τ t x).1 ∈ Φ ↔ x.1 ∈ Φ)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (C₀.datum f conj).signature.input k →
      (couponOutL ρ k g tu).letters = (C₀.datum f conj).signature.output k) (hact1 : ∀ t, act t 1 = 1)
    {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα)) :
    (legsSeg C f conj s C₀ act readers hreaders code X carries arity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram
      bits envInP letterP letter_run code₀ Cw ew By Kd r hd hs dl eSl codesP toksP).Congruent op fun x => 𝔻 x := by
  intro x lv hlv
  have hlv' : lv ∈ (List.range ((legMarkersProgram (By + Kd) toksP).run x).length).map fun ℓ => (ℓ, List.finRange r) := by
    rw [← uniformSegment_rdsP_run (legMarkersProgram (By + Kd) toksP) (List.finRange r) (𝕝) (legQueryProgram (By + Kd) codesP (𝕃))
      (fun x ℓ a => legQueryProgram_run (By + Kd) codesP (𝕃) x ℓ (List.ofFn a)) x]
    exact hlv
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hlv'
  rw [List.mem_range, length_legMarkersP_run] at hℓ
  rw [legsSeg_lab]
  show SymPlGH.Core.LabelCongruence op (𝔻 x) ((𝕝) x ℓ)
  have hDx : PreservesRelation op (𝔻 x) := preservesRelation_comp op (𝕔 x) (fun _ _ _ => rfl) (RW x).hD
  by_cases hvis : ∃ (v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q)
      (fun z => ((𝔸 x) z).Sel) d) (t : ℕ),
      RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t ∧
        EvenProg.rootAt t v.node = ℓ / (By + Kd)
  · obtain ⟨v, t, hv, hp⟩ := hvis
    have hB : 0 < By + Kd := by
      rcases Nat.eq_zero_or_pos (By + Kd) with h | h
      · rw [h, Nat.mul_zero] at hℓ
        exact absurd hℓ (Nat.not_lt_zero _)
      · exact h
    have hlab := routeLegLab_visit C f conj s laws C₀ A act readers hreaders hq code hrd hrL M τ X Asel Φ words op hop
      couponOutL carries island arity RW harity Tb LB Gl un hun leafRP leafOP islandColP islandTokProgram bits envInP letterP
      letter_run code₀ Cw ew By Kd r hd hs dl eSl codesP hunlo hS hτ TD hcodes x hv (ℓ % (By + Kd)) (Nat.mod_lt _ hB)
    have hℓeq : EvenProg.rootAt t v.node * (By + Kd) + ℓ % (By + Kd) = ℓ := by
      rw [hp]
      exact Nat.div_add_mod' ℓ (By + Kd)
    rw [hℓeq] at hlab
    obtain ⟨v₁, hv₁, rfl⟩ := RowVisitsAt.exists_comap (𝕔 x) hv
    intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
    have hy₀ : ∀ z, (List.ofFn ((RW x).cz z)).length ≤ nVars (RW x).c := fun z => by
      have h := ((TD x).frames ((𝕔 x) a) ha).hy
      rw [List.length_ofFn] at h ⊢
      exact h
    obtain ⟨E, qs, hE'⟩ := expands_of_rowVisits code act (RW x).inProgram (RW x).outP (RW x).ws (RW x).AL (RW x).HoutL
      carries island X (RW x).root ⟨_, _, (RW x).hE⟩ v₁ hv₁.row_visits
    have hcong := routeVisit_legs_congruent (T := routeLiftedU C f conj s C₀) (laws := laws) (M := M)
      (mat := routeMat C₀ f conj) (A := A) (act := act) (hreaders := hreaders) (hpos := hpos) (hcount := hcount)
      (hq := hq) (code := code) (hr := hrd) (hrL := hrL) (hτ := hτ) (X := X) (ws := (RW x).ws) (wp := (RW x).wp)
      (Asel := Asel) (inProgram := (RW x).inProgram) (outP := (RW x).outP) (hinP := (RW x).hinP) (houtP := (RW x).houtP)
      (hE := (RW x).hE) (Φ := Φ) (π := (RW x).π) (hτπ := (RW x).hτπ) (hπ := (RW x).hπ) (G := (RW x).G)
      (hΦ := (RW x).hΦ) (words := words) (hΦall := hΦall) (hτΦ := hτΦ) (hop := hop) (closed := (RW x).closed)
      (dflt := (RW x).dflt) (D := (RW x).D) (hD := (RW x).hD) (hDt := (RW x).hDt) (cz := (RW x).cz)
      (hdec := (RW x).hdec) (AL := (RW x).AL) (HoutL := (RW x).HoutL) (couponOutL := couponOutL)
      (couponLetters := couponLetters) (O := (RW x).O) (Qo := (RW x).Qo) (Q := (RW x).Q) (hQc := (RW x).hQc)
      (hQt := (RW x).hQt) (hQ1 := fun z hz ρ g y off σ h => (RW x).hQ1 z hz ρ g y off _ σ h) (hact1 := hact1)
      (hwb := (RW x).hwb) (hout := (RW x).hout) (hcoup := (RW x).hcoup) (hnat := (RW x).hnat)
      (hunt := (RW x).hunt) (off₀ := (RW x).off₀) (σ₀ := (RW x).σ₀) (hQ₀ := (RW x).hQ₀) (hden₀ := (RW x).hden₀)
      (hfit₀ := (RW x).hfit₀) (ℓ₀ := (RW x).ℓ₀) (hℓ₀ := (RW x).hℓ₀) (sv := (RW x).sv) (Wm := (RW x).Wm)
      (lit := (RW x).lit) (refOK := (RW x).refOK) (htv := (RW x).htv) (hrail := (RW x).hrail)
      (hcover := (RW x).hcover₀) (carries := carries) (island := island) (S' := routeSignatureM C₀ f conj) By Kd hd hs
      dl hy₀ hv₁.row_visits hE' (ℓ % (By + Kd))
    exact labelCongruence_congr_on op (labelCongruence_comap op (𝕔 x) (fun _ _ _ => rfl) hcong) hDx
      (fun z hz => hlab z hz) a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  · refine labelCongruence_const_on op dl hDx fun a ha => ?_
    have hp : ∀ (v₂ : RowVisit (C₀.datum f conj).signature (Equiv.Perm V)
        (RouteTuples C f conj s laws C₀ hq X (RW x).ws (RW x).hE)
        (fun z => (liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
          ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS).Sel) d) (k : ℕ),
        RowVisitsAt code act (EvenProg.inPC (routeLiftedU C f conj s C₀) X (eraseDecorated (TD x).P₀))
          (EvenProg.outPC (routeLiftedU C f conj s C₀) X (eraseDecorated (TD x).P₀)) (eraseDecorated (TD x).P₀)
          (fun z => (liftSelReliftTD X.letterOf (TD x).tl (TD x).loT hτ (TD x).P₀ ((TD x).D₀ z) un (TD x).hcount
          ((TD x).vals z) (TD x).κ hun hunlo (TD x).hlo (TD x).hdual (TD x).hmate hS)) (TD x).HoutL carries island
            ((RW x).root.recastAL (𝕙 x)) v₂ k →
        EvenProg.rootAt k v₂.node ≠ ℓ / (By + Kd) := by
      intro v₂ k hv₂ hk
      have h₁ := RowVisitsAt.recastAL (𝕙 x).symm (TD x).hHoutL.symm (TD x).hinP.symm (TD x).houtP.symm
        (TD x).hws.symm hv₂
      rw [RowVisit.recastAL_symm] at h₁
      exact hvis ⟨_, k, RowVisitsAt.comap (𝕔 x) h₁, hk⟩
    have hF := ((TD x).frames ((𝕔 x) a) ha).legP_run_idle (hlit := fun _ => by rfl) By Kd r hd hs dl eSl ((RW
      x).root.recastAL (𝕙
      x)) rfl
      (TD x).hoff₀ rfl rfl (RowVisit.recastAL_lit (𝕙 x) _ _ ((TD x).hσ₀ _)) (ℓ / (By + Kd)) hp (ℓ % (By + Kd))
    exact (congrArg (fun w => (𝕃).run (((x, w), ℓ / (By + Kd)), ℓ % (By + Kd))) (hcodes x a ha)).trans hF

/-- **The legs of the root token of a node of the walk are labels of the segment** (the hypothesis `hlegs` of
`routeSupport_leafF`): the subterm of a node reached with its first token `t` ends within the expression of the root
(`RowVisitsAt.end_le`), so its root token is a token of the expression, and the segment has `By + Kd` labels per
token. -/
theorem routeLegs_le_length {α : Type} {eα : BitEncoding α} (toksP : Program Context (List α) bits (listBitEncoding eα))
    (htoks : ∀ x, (toksP.run x).length = (RW x).c.tokens.length) (x : Context)
    {v : RowVisit (C₀.datum f conj).signature (Equiv.Perm V) (Fin (arity x) → Fin q) (fun z => ((𝔸 x) z).Sel) d}
    {t : ℕ} (hv : RowVisitsAt code act (RW x).inProgram (RW x).outP (RW x).ws (𝔸 x) (ℍ x) carries island (ℝ x) v t) :
    EvenProg.rootAt t v.node * (By + Kd) + (By + Kd) ≤ ((legMarkersProgram (By + Kd) toksP).run x).length := by
  rw [length_legMarkersP_run, htoks]
  have h₁ : t + v.node.tokens.length ≤ (RW x).c.tokens.length := hv.end_le
  have h₂ := EvenProg.tokens_length_pos v.node
  have h₃ : EvenProg.rootAt t v.node + 1 ≤ (RW x).c.tokens.length := by
    unfold EvenProg.rootAt
    omega
  calc EvenProg.rootAt t v.node * (By + Kd) + (By + Kd) = (EvenProg.rootAt t v.node + 1) * (By + Kd) := by ring
    _ ≤ (RW x).c.tokens.length * (By + Kd) := Nat.mul_le_mul_right _ h₃

end Legs

end SymPlGH.Record.Direct
