module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamFacts
public import SymPlGH.Paper.Section14CompositeRotationDiscSeamNodes
public import SymPlGH.Paper.Section14PlusDiscRootPairings
public import SymPlGH.Paper.Section14RecordPlusEntryValuesLifts
public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14RecordPlusValueLegsS

/-!
# The letters of the expansion of a node and of its parts in the family (Section 14.10, Lemma 14.47)

The expansion of a node in `D⁺` and the written-out parts of the node in the family with the seams (its disc, its
construction (C1), the local tensor in its port) denote the value of the node (`node_den`, `nodes_val`, with the seams
inserted where they are, `Record.partsAt'_rel`), so their input and output letters are those of the source and target
strings of the value of the node (`Record.xAt_letters`, `Record.partsAt'_letters`). Hence the expansion and the parts
have the same input and output letters, and the target of the expansion has the length of the front
(`Record.nodeLetters_disc`, `Record.nodeLetters_body`, `Record.nodeLetters_port`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- The parts of a subterm are parts of the term. -/
theorem Term.parts_of_sub {W A : Type} : ∀ (t : Term W A) (p : List Step) (t' : Term W A), t.sub p = some t' →
    ∀ a ∈ t'.parts, a ∈ t.parts
  | t, [], t', h, a, ha => by simp only [Term.sub, Option.some.injEq] at h; subst h; exact ha
  | .comp f g, Step.compL :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.parts_of_sub f p t' h a ha]
  | .comp f g, Step.compR :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.parts_of_sub g p t' h a ha]
  | .tensor f g, Step.tens_l :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.parts_of_sub f p t' h a ha]
  | .tensor f g, Step.tens_r :: p, t', h, a, ha => by
      simp only [Term.sub] at h; simp [Term.parts, Term.parts_of_sub g p t' h a ha]
  | .atom _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .ident _, _ :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_l :: _, _, h, _, _ => by simp [Term.sub] at h
  | .comp _ _, Step.tens_r :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compL :: _, _, h, _, _ => by simp [Term.sub] at h
  | .tensor _ _, Step.compR :: _, _, h, _, _ => by simp [Term.sub] at h

/-- The parts of the juxtaposition of two constructions (C1) one after the other: those of the first, then those of
the second. -/
theorem Body.parts_term_append {W A : Type} (K : Kinds W A) : ∀ a b : Body W A,
    ((a.append b).term K).parts = (a.term K).parts ++ (b.term K).parts
  | .nil, b => by simp [Body.append, Body.term, Term.parts]
  | .disc d r, b => by simp [Body.append, Body.term, Term.parts, Body.parts_term_append K r b]
  | .leg w r, b => by simp [Body.append, Body.term, Term.parts, Body.parts_term_append K r b]

/-- **The parts of every node with the seams have the seams inserted into its parts**: the discs and the
constructions (C1) related where defined on both sides, the local tensors in their ports equal. -/
theorem Record.partsAt'_rel (K : RecordKit) (r : Record) (hS : SeamWiresExist Cat r.program cands) (i : ℕ) :
    NodeRel Cat r.program leg (Record.partsAt' Cat leg cands K r i) (Record.partsAt Cat leg K r i) := by
  have hF := partsFromWith_rel (Cat := Cat) (ws := r.program) (leg := leg) K (r.exprLegs K) (Record.gapPlan Cat K r)
    (rotMapDisc' Cat r.program leg cands K (r.exprLegs K))
    (fun dJ' dJ h i tR tL j k => rotMapDisc'_rel Cat r.program leg cands hS K (r.exprLegs K) h i tR tL j k)
    0 r.exprs List.Forall₂.nil
  unfold Record.partsAt' Record.partsAt
  rcases Nat.lt_or_ge i (partsFrom Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) 0 [] r.exprs).length
    with hi | hi
  · rw [List.getD_eq_getElem _ _ (hF.length_eq ▸ hi), List.getD_eq_getElem _ _ hi]
    simpa using hF.get (i := i) (hF.length_eq ▸ hi) hi
  · rw [List.getD_eq_default _ _ (hF.length_eq ▸ hi), List.getD_eq_default _ _ hi]
    exact nodeRel_none

end SymPlGH.Paper.Section14Composite

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐥" => P.X.letterOf

/-- **The letters of a typed composite of parts that denote their values**: at the input the letters of its source,
at the output those of its target. -/
theorem flatten_letters (h : PieceHyps Cat ws dimE) {t : Term Letter (Section14Composite.Piece P)}
    (ht : t.Typed 𝐊) (hp : PartsDen Cat ws t) :
    inLettersC P.X 𝐖 (flatten Cat ws t) = (t.src 𝐊).map 𝐥 ∧ outLettersC P.X 𝐖 (flatten Cat ws t) = (t.tgt 𝐊).map 𝐥 := by
  have hd := cden_flatten h (pieceVal 𝐖) (kindsVal_pieceVal Cat ws) t ht
    hp.1 hp.2
  obtain ⟨e, ps, he, -⟩ := hd
  refine ⟨?_, ?_⟩
  · have h1 := EvenProg.inLettersC_spec P.X 𝐖 _ he
    rw [← Term.val_src (d := dimE) (kindsVal_pieceVal Cat ws)]
    exact h1.symm
  · have h1 := outLettersC_spec P.X 𝐖 _ he
    rw [← Term.val_tgt (d := dimE) (kindsVal_pieceVal Cat ws)]
    exact h1.symm

/-! ## The expansion and the parts of a node -/

section Node

variable {K : RecordKit} {r : Record} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}

local notation "𝐖ʳ" => Cat.plusProgram r.program
local notation "𝐊ʳ" => plusKinds Cat r.program
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐕" => nodeValue K r

/-- The hypotheses of the value at the legs of `D⁺`, from those at any legs. -/
theorem Record.valueHyps_rleg (H : ValueHyps Cat dimE K wk m leg r) : ValueHyps Cat dimE K wk m (rleg) r :=
  { H with legs := legsRead_stdLegS _ _ }

/-- **The letters of the expansion of a node in `D⁺`**: those of the source and the target strings of the value of
the node. -/
theorem Record.xAt_letters (H : ValueHyps Cat dimE K wk m leg r) {i : ℕ} (hi : i < r.exprs.length)
    {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = (expandW wk (𝐕 i).src).map 𝐥 ∧
      outLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = (expandW wk (𝐕 i).tgt).map 𝐥 := by
  have HT := Record.valueHyps_rleg H
  obtain ⟨N, ⟨e, ps, he, -⟩, hs, ht, -⟩ := node_den HT i hi c hc
  have hx : Record.xAt Cat K r i = c := by simp [Record.xAt, hc]
  rw [hx, ← hs, ← ht]
  exact ⟨(EvenProg.inLettersC_spec P.X 𝐖ʳ _ he).symm, (outLettersC_spec P.X 𝐖ʳ _ he).symm⟩

/-- **The parts of a node in the family with the seams**: its disc, its construction (C1) and the local tensor in its
port are typed composites of parts that denote their values, from the source string to the target string of the value
of the node; their input and output letters are those of the two strings. -/
theorem Record.partsAt'_letters (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ} (hi : i < r.exprs.length) :
    (∀ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ →
      Δ.Valid 𝐊ʳ ∧ PartsDen Cat r.program (Δ.term 𝐊ʳ) ∧ Δ.port = expandW wk (𝐕 i).src ∧
        Δ.front 𝐊ʳ = expandW wk (𝐕 i).tgt ∧
        inLettersC P.X 𝐖ʳ (flatten Cat r.program (Δ.term 𝐊ʳ)) = (expandW wk (𝐕 i).src).map 𝐥 ∧
        outLettersC P.X 𝐖ʳ (flatten Cat r.program (Δ.term 𝐊ʳ)) = (expandW wk (𝐕 i).tgt).map 𝐥) ∧
    (∀ b, (Record.partsAt' Cat leg cands K r i).body = some b →
      b.Valid 𝐊ʳ ∧ PartsDen Cat r.program (b.term 𝐊ʳ) ∧ b.src = expandW wk (𝐕 i).src ∧
        b.front 𝐊ʳ = expandW wk (𝐕 i).tgt ∧
        inLettersC P.X 𝐖ʳ (flatten Cat r.program (b.term 𝐊ʳ)) = (expandW wk (𝐕 i).src).map 𝐥 ∧
        outLettersC P.X 𝐖ʳ (flatten Cat r.program (b.term 𝐊ʳ)) = (expandW wk (𝐕 i).tgt).map 𝐥) ∧
    (∀ t, (Record.partsAt' Cat leg cands K r i).port = some t →
      t.Typed 𝐊ʳ ∧ PartsDen Cat r.program t ∧ t.src 𝐊ʳ = expandW wk (𝐕 i).src ∧ t.tgt 𝐊ʳ = expandW wk (𝐕 i).tgt ∧
        inLettersC P.X 𝐖ʳ (flatten Cat r.program t) = (expandW wk (𝐕 i).src).map 𝐥 ∧
        outLettersC P.X 𝐖ʳ (flatten Cat r.program t) = (expandW wk (𝐕 i).tgt).map 𝐥) := by
  obtain ⟨hRd, hRb, hRp⟩ := Record.partsAt'_rel Cat leg cands K r hS i
  have hV := nodes_val HD hnc hrot i hi
  obtain ⟨S, T, hL, -, -, -⟩ := HD.typed i hi
  have hok := parts_ok HD hnc i hi S T hL
  have hval := kindsVal_pieceVal (pw := 𝐖ʳ) Cat r.program
  refine ⟨fun Δ hΔ => ?_, fun b hb => ?_, fun t ht => ?_⟩
  · rw [hΔ] at hRd
    rcases orel_elim hRd with ⟨h1, -⟩ | ⟨Δ', Δ₀, h1, h0, hr⟩
    · cases h1
    cases h1
    obtain ⟨pd, -, rd⟩ := hV.1 Δ₀ h0
    have v₀ : Δ₀.Valid 𝐊ʳ := (hok.1 Δ₀ h0).1
    obtain ⟨-, hs₀, ht₀⟩ := Disc.term_typed 𝐊ʳ Δ₀ v₀
    have v : Δ.Valid 𝐊ʳ := SeamRel.valid hr v₀
    obtain ⟨ty, hs, ht⟩ := Disc.term_typed 𝐊ʳ Δ v
    have pd' : PartsDen Cat r.program (Δ.term 𝐊ʳ) :=
      SeamRel.termGood hr (fun l hl => seamTerm_partsDen HD.pieces HD.legs hl) (by simp) pd
    have hp : Δ.port = expandW wk (𝐕 i).src := by
      rw [SeamRel.port hr, ← hs₀, ← Term.val_src (d := dimE) hval, rd.1]
    have hf : Δ.front 𝐊ʳ = expandW wk (𝐕 i).tgt := by
      rw [SeamRel.front hr, ← ht₀, ← Term.val_tgt (d := dimE) hval, rd.2.1]
    obtain ⟨li, lo⟩ := flatten_letters HD.pieces ty pd'
    exact ⟨v, pd', hp, hf, by rw [li, hs, hp], by rw [lo, ht, hf]⟩
  · rw [hb] at hRb
    rcases orel_elim hRb with ⟨h1, -⟩ | ⟨b', b₀, h1, h0, hr⟩
    · cases h1
    cases h1
    obtain ⟨pd, -, rd⟩ := hV.2.1 b₀ h0
    have v₀ : b₀.Valid 𝐊ʳ := (hok.2.1 b₀ h0).1
    obtain ⟨-, hs₀, ht₀⟩ := Body.term_typed 𝐊ʳ b₀ v₀
    have v : b.Valid 𝐊ʳ := BodyRel.valid hr v₀
    obtain ⟨ty, hs, ht⟩ := Body.term_typed 𝐊ʳ b v
    have pd' : PartsDen Cat r.program (b.term 𝐊ʳ) :=
      BodyRel.termGood hr (fun l hl => seamTerm_partsDen HD.pieces HD.legs hl) (by simp) pd
    have hp : b.src = expandW wk (𝐕 i).src := by
      rw [BodyRel.src hr, ← hs₀, ← Term.val_src (d := dimE) hval, rd.1]
    have hf : b.front 𝐊ʳ = expandW wk (𝐕 i).tgt := by
      rw [BodyRel.front hr, ← ht₀, ← Term.val_tgt (d := dimE) hval, rd.2.1]
    obtain ⟨li, lo⟩ := flatten_letters HD.pieces ty pd'
    exact ⟨v, pd', hp, hf, by rw [li, hs, hp], by rw [lo, ht, hf]⟩
  · rw [hRp] at ht
    obtain ⟨pd, ty, rd⟩ := hV.2.2 t ht
    have hp : t.src 𝐊ʳ = expandW wk (𝐕 i).src := by rw [← Term.val_src (d := dimE) hval, rd.1]
    have hf : t.tgt 𝐊ʳ = expandW wk (𝐕 i).tgt := by rw [← Term.val_tgt (d := dimE) hval, rd.2.1]
    obtain ⟨li, lo⟩ := flatten_letters HD.pieces ty pd
    exact ⟨ty, pd, hp, hf, by rw [li, hp], by rw [lo, hf]⟩

/-- **The expansion of a node and its disc in the family with the seams**: the same input letters and output letters,
and the target of the expansion as long as the front of the disc. -/
theorem Record.nodeLetters_disc (HD : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : (Record.partsAt' Cat leg cands K r i).disc = some Δ) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program (Δ.term 𝐊ʳ)) ∧
      outLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = outLettersC P.X 𝐖ʳ (flatten Cat r.program (Δ.term 𝐊ʳ)) ∧
      ∀ o, (runTgt 𝐖ʳ (Record.xAt Cat K r i) o).length = (Δ.front 𝐊ʳ).length := by
  obtain ⟨xi, xo⟩ := Record.xAt_letters HD hi hc
  obtain ⟨-, -, -, hf, di, do'⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).1 Δ hΔ
  refine ⟨by rw [xi, di], by rw [xo, do'], fun o => ?_⟩
  rw [length_runTgt_outL (X := P.X), xo, hf, List.length_map]

/-- **The expansion of a node and its construction (C1) in the family with the seams**: the same input letters and
output letters, and the target of the expansion as long as the front of the construction. -/
theorem Record.nodeLetters_body (HD : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {b : Body Letter (Section14Composite.Piece P)} (hb : (Record.partsAt' Cat leg cands K r i).body = some b) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program (b.term 𝐊ʳ)) ∧
      outLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = outLettersC P.X 𝐖ʳ (flatten Cat r.program (b.term 𝐊ʳ)) ∧
      ∀ o, (runTgt 𝐖ʳ (Record.xAt Cat K r i) o).length = (b.front 𝐊ʳ).length := by
  obtain ⟨xi, xo⟩ := Record.xAt_letters HD hi hc
  obtain ⟨-, -, -, hf, di, do'⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).2.1 b hb
  refine ⟨by rw [xi, di], by rw [xo, do'], fun o => ?_⟩
  rw [length_runTgt_outL (X := P.X), xo, hf, List.length_map]

/-- **The expansion of a node and the local tensor in its port**: the same input letters and output letters, hence
targets of the same length. -/
theorem Record.nodeLetters_port (HD : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {t : Term Letter (Section14Composite.Piece P)} (ht : (Record.partsAt' Cat leg cands K r i).port = some t) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program t) ∧
      outLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = outLettersC P.X 𝐖ʳ (flatten Cat r.program t) ∧
      ∀ o o', (runTgt 𝐖ʳ (Record.xAt Cat K r i) o).length = (runTgt 𝐖ʳ (flatten Cat r.program t) o').length ∧
        (runTgt 𝐖ʳ (Record.xAt Cat K r i) o).length = (t.tgt 𝐊ʳ).length := by
  obtain ⟨xi, xo⟩ := Record.xAt_letters HD hi hc
  obtain ⟨-, -, -, hf, di, do'⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).2.2 t ht
  refine ⟨by rw [xi, di], by rw [xo, do'], fun o o' => ⟨?_, ?_⟩⟩
  · rw [length_runTgt_outL (X := P.X), length_runTgt_outL (X := P.X), xo, do']
  · rw [length_runTgt_outL (X := P.X), xo, hf, List.length_map]

/-! ## At the places of the node in the disc of the root -/

section Link

variable {ext : ExtLetterEs} {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {Δr : Disc Letter (Section14Composite.Piece P)}

local notation "𝐎" => outPC T P.X 𝐖ʳ

/-- The parts of a disc of the family of the root, whose parts denote their values on listed letters, have listed
bends. -/
theorem bendsListed_of_famDiscAt (hr : PartsDen Cat r.program (Δr.term 𝐊ʳ)) {Pth : List Step}
    {F : Disc Letter (Section14Composite.Piece P)} (h : FamDiscAt Δr Pth F) : BendsListed Cat (F.term 𝐊ʳ) :=
  fun a ha _ => (hr.1 a (Term.parts_of_sub _ Pth _ (FamDiscAt.sub h) a ha)).2.2

variable (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
include hact hone hσ

/-- **The expansion of a node and its disc at a place in the disc of the root** (`Record.DLinkDisc`, with the cups
placed later): the same input letters and output permutations, and the target of the expansion as long as the front
of the disc before the cups. -/
theorem Record.nodeLetters_dLinkDisc (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) (hr : PartsDen Cat r.program (Δr.term 𝐊ʳ)) {i o : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {Pth : List Step} {F : Disc Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkDisc Cat K r leg cands ext Δr i o Pth F σ E') :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program (F.term 𝐊ʳ)) ∧
      𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (F.term 𝐊ʳ)) ∧
      ∃ Δ, (Record.partsAt' Cat leg cands K r i).disc = some Δ ∧ DiscInsAt 𝐊ʳ Δ F σ ∧
        InsAgree T code act P.X 𝐖ʳ (flatten Cat r.program (Δ.term 𝐊ʳ)) (flatten Cat r.program (F.term 𝐊ʳ)) ∧
        ∀ o', (runTgt 𝐖ʳ (Record.xAt Cat K r i) o').length = (Δ.front 𝐊ʳ).length := by
  obtain ⟨Δ, hΔ, hfam, hins, -⟩ := hlink
  obtain ⟨li, lo, hl⟩ := Record.nodeLetters_disc HD hnc hrot hS hi hc hΔ
  have hag := DiscIns.agree (code := code) hact hone hσ hins.toAt.forget (bendsListed_of_famDiscAt hr hfam)
  refine ⟨by rw [li]; exact hag.input, ?_, Δ, hΔ, hins.toAt, hag, hl⟩
  rw [← hag.output]
  simp only [outPC, lo]

/-- **The expansion of a node and its construction (C1) at a place in the disc of the root** (`Record.DLinkBody`, with
the cups placed later): the same input letters and output permutations, and the target of the expansion as long as the
front of the construction before the cups. -/
theorem Record.nodeLetters_dLinkBody (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) (hr : PartsDen Cat r.program (Δr.term 𝐊ʳ)) {i o : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {Pth : List Step} {Bimg Bpost : Body Letter (Section14Composite.Piece P)} {σ : ℕ → ℕ} {E' : List LetterEntry}
    (hlink : Record.DLinkBody Cat K r leg cands ext Δr i o Pth Bimg Bpost σ E') :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program (Bimg.term 𝐊ʳ)) ∧
      𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program (Bimg.term 𝐊ʳ)) ∧
      ∃ b, (Record.partsAt' Cat leg cands K r i).body = some b ∧ BodyInsAt 𝐊ʳ b Bimg σ ∧
        InsAgree T code act P.X 𝐖ʳ (flatten Cat r.program (b.term 𝐊ʳ)) (flatten Cat r.program (Bimg.term 𝐊ʳ)) ∧
        ∀ o', (runTgt 𝐖ʳ (Record.xAt Cat K r i) o').length = (b.front 𝐊ʳ).length := by
  obtain ⟨b, hb, ⟨Pd, q, lam, Bpre, hfam, -⟩, hins, -⟩ := hlink
  obtain ⟨li, lo, hl⟩ := Record.nodeLetters_body HD hnc hrot hS hi hc hb
  have hbl : BendsListed Cat (Bimg.term 𝐊ʳ) := by
    intro a ha _
    refine (hr.1 a (Term.parts_of_sub _ Pd _ (FamDiscAt.sub hfam) a ?_)).2.2
    have h1 : a ∈ ((Bpre.append (Bimg.append Bpost)).term 𝐊ʳ).parts := by
      rw [Body.parts_term_append, Body.parts_term_append]
      exact List.mem_append_right _ (List.mem_append_left _ ha)
    cases lam <;> simp [Disc.term, Term.parts, h1]
  have hag := BodyIns.agree (code := code) hact hone hσ hins.toAt.forget hbl
  refine ⟨by rw [li]; exact hag.input, ?_, b, hb, hins.toAt, hag, hl⟩
  rw [← hag.output]
  simp only [outPC, lo]

omit hact hone hσ in
/-- **The expansion of a node and the local tensor in its port at a place in the disc of the root**
(`Record.DLinkPort`): the same input letters and output permutations, and targets of the same length. -/
theorem Record.nodeLetters_dLinkPort (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K)
    (hS : SeamWiresExist Cat r.program cands) {i o : ℕ}
    (hi : i < r.exprs.length) {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K i = some c)
    {Pth : List Step} {t : Term Letter (Section14Composite.Piece P)}
    (hlink : Record.DLinkPort Cat K r leg cands ext Δr i o Pth t) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r i) = inLettersC P.X 𝐖ʳ (flatten Cat r.program t) ∧
      𝐎 (Record.xAt Cat K r i) = 𝐎 (flatten Cat r.program t) ∧
      ∀ o o', (runTgt 𝐖ʳ (Record.xAt Cat K r i) o).length = (runTgt 𝐖ʳ (flatten Cat r.program t) o').length := by
  obtain ⟨li, lo, hl⟩ := Record.nodeLetters_port HD hnc hrot hS hi hc hlink.1
  exact ⟨li, by simp only [outPC, lo], fun o o' => (hl o o').1⟩

end Link

/-! ## The node inside a rotation and inside a closing -/

section Children

/-- **The letters of the expansion of a node in `D⁺`** are those of its source and target items. -/
theorem Record.xAt_letters_legs (H : ValueHyps Cat dimE K wk m leg r) {a : ℕ} (ha : a < r.exprs.length)
    {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K a = some c) {la : List Item × List Item}
    (hla : r.exprLegs K a = some la) :
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) = (discLetters Cat r.program la.1).map 𝐥 ∧
      outLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) = (discLetters Cat r.program la.2).map 𝐥 := by
  obtain ⟨S, T', hL, hws, hwt, hin⟩ := H.typed a ha
  rw [hla] at hL
  obtain rfl := Option.some.inj hL
  obtain ⟨xi, xo⟩ := Record.xAt_letters H ha hc
  have hS : discLetters Cat r.program S = expandW wk (𝐕 a).src := by
    rw [discLetters, pws_ports H.pieces H.laws.dims.wl S (fun it h => hin it (List.mem_append_left _ h)), hws,
      flatW_eq H.laws.dims.wl]
  have hT : discLetters Cat r.program T' = expandW wk (𝐕 a).tgt := by
    rw [discLetters, pws_ports H.pieces H.laws.dims.wl T' (fun it h => hin it (List.mem_append_right _ h)), hwt,
      flatW_eq H.laws.dims.wl]
  exact ⟨by rw [xi, hS], by rw [xo, hT]⟩

/-- **The output letters of the expansion of a node whose target items are cut**: those of the first part, then those
of the second. -/
theorem Record.xAt_out_split (H : ValueHyps Cat dimE K wk m leg r) {a : ℕ} (ha : a < r.exprs.length)
    {c : CExpr P.R.signature} (hc : r.plusAt Cat (rleg) K a = some c) {la : List Item × List Item}
    (hla : r.exprLegs K a = some la) {n : ℕ} {cc : List Item × List Item} (hs : splitItems r.program n la.2 = some cc) :
    outLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) =
      (discLetters Cat r.program cc.1 ++ discLetters Cat r.program cc.2).map 𝐥 := by
  rw [(Record.xAt_letters_legs H ha hc hla).2, (splitItems_spec r.program n la.2 cc hs).1, discLetters_append]

/-- **The node of a rotation** (`.rotate a k`): an earlier node whose source items are empty; its expansion and its
disc have no input letters, the same output letters, targets of the same length, and the output letters of the
expansion are those of the two parts of its cut target. -/
theorem Record.rotate_child (HD : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i a k : ℕ}
    (hi : i < r.exprs.length) (he : r.exprs[i]? = some (.rotate a k)) :
    a < i ∧ ∃ la, r.exprLegs K a = some la ∧ la.1 = [] ∧
      ∀ c, r.plusAt Cat (rleg) K a = some c →
        inLen 𝐖ʳ (Record.xAt Cat K r a) = 0 ∧
        (∀ cc, splitItems r.program k la.2 = some cc → outLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) =
          (discLetters Cat r.program cc.1 ++ discLetters Cat r.program cc.2).map 𝐥) ∧
        ∀ da, (Record.partsAt' Cat leg cands K r a).disc = some da →
          inLen 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) = 0 ∧
          outLettersC P.X 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) = outLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) ∧
          ∀ o o', (runTgt 𝐖ʳ (Record.xAt Cat K r a) o).length =
            (runTgt 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) o').length := by
  obtain ⟨S, T', hL, -, -, -⟩ := HD.typed i hi
  have hE := exprLegs_eq K r i hi
  have hei : r.exprs[i] = .rotate a k := by
    rw [List.getElem?_eq_getElem hi] at he; exact Option.some.inj he
  rw [hei, hL] at hE
  obtain ⟨la, henv, h0⟩ := legs_rotate hE.symm
  by_cases hai : a < i
  swap
  · simp [hai] at henv
  simp only [hai, ↓reduceIte] at henv
  have ha : a < r.exprs.length := by omega
  refine ⟨hai, la, henv, h0, fun c hc => ?_⟩
  obtain ⟨xi, -⟩ := Record.xAt_letters_legs HD ha hc henv
  have hin : inLen 𝐖ʳ (Record.xAt Cat K r a) = 0 := by
    rw [← length_inLettersC P.X, xi, h0]; rfl
  refine ⟨hin, fun cc hs => Record.xAt_out_split HD ha hc henv hs, fun da hda => ?_⟩
  obtain ⟨li, lo, -⟩ := Record.nodeLetters_disc HD hnc hrot hS ha hc hda
  refine ⟨?_, lo.symm, fun o o' => ?_⟩
  · rw [← length_inLettersC P.X, ← li, length_inLettersC P.X, hin]
  · rw [length_runTgt_outL (X := P.X), length_runTgt_outL (X := P.X), lo]

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}

/-- A string followed by its dual string has the trivial permutation. -/
theorem wordPerm_append_dualWord_one
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹) :
    ∀ w : Word, wordPerm T.σ ((w ++ WordNode.dualWord w).map 𝐥) = 1
  | [] => by simp [WordNode.dualWord]
  | a :: w => by
      have ih := wordPerm_append_dualWord_one hσ w
      have e : ((a :: w) ++ WordNode.dualWord (a :: w)).map 𝐥 =
          𝐥 a :: ((w ++ WordNode.dualWord w).map 𝐥 ++ [𝐥 (dualLetter a)]) := by
        rw [dualWord_cons]; simp
      rw [e, wordPerm_cons, wordPerm_append, ih]
      simp [hσ]

/-- **The output permutation of a front with a capped pair**: a word `L Y Y^∨ R` has the permutation of `L R`. -/
theorem wordPerm_capFront (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (L Y R : Word) :
    wordPerm T.σ ((L ++ Y ++ dualStr 𝐊ʳ Y ++ R).map 𝐥) = wordPerm T.σ ((L ++ R).map 𝐥) := by
  rw [dualStr_eq, show L ++ Y ++ WordNode.dualWord Y ++ R = L ++ ((Y ++ WordNode.dualWord Y) ++ R) by simp,
    List.map_append, List.map_append, wordPerm_append, wordPerm_append, wordPerm_append_dualWord_one hσ, List.map_append,
    wordPerm_append, mul_one]

/-- The output letters of the identities of two lists of ports beside a cap. -/
theorem outLettersC_idCapId (ps₁ ps₂ : List (ℕ × Bool)) (q : ℕ × Bool) :
    outLettersC P.X 𝐖ʳ (.tensor (Cat.idPorts r.program ps₁) (.tensor (.cap q) (Cat.idPorts r.program ps₂))) =
      (Cat.pws r.program ps₁ ++ Cat.pws r.program ps₂).map 𝐥 := by
  simp [outLettersC, (rot_idPorts_letters Cat r.program ps₁).2, (rot_idPorts_letters Cat r.program ps₂).2]

/-- **The node of a closing**: its expansion and its disc (inside the pairing `L Y Y^∨ R` of the disc of the closing)
have the output permutation of the identities of the ports of `L` and `R` beside the cap, in `D⁺` and in the disc;
the same input letters, and the target of the expansion as long as the front of the disc. -/
theorem Record.close_child (HD : ValueHyps Cat dimE K wk m leg r)
    (hnc : NoColourLegs Cat K r) (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹) {i a : ℕ}
    (hi : i < r.exprs.length) (ha : a < r.exprs.length) {c : CExpr P.R.signature}
    (hc : r.plusAt Cat (rleg) K a = some c) {da : Disc Letter (Section14Composite.Piece P)} {c₁ d₂ : List Item}
    {Y : Word} {pp : Section14Composite.Piece P} (q : ℕ × Bool)
    (hΔ : (Record.partsAt' Cat leg cands K r i).disc =
      some (.pairing da (discLetters Cat r.program c₁) Y (discLetters Cat r.program d₂) pp))
    (hda : (Record.partsAt' Cat leg cands K r a).disc = some da) :
    outPC T P.X 𝐖ʳ (Record.xAt Cat K r a) = outPC T P.X 𝐖ʳ (.tensor (Cat.idPorts r.program (Cat.ports r.program c₁))
      (.tensor (.cap q) (Cat.idPorts r.program (Cat.ports r.program d₂)))) ∧
    outPC T P.X 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) = outPC T P.X 𝐖ʳ
      (.tensor (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program c₁)))
        (.tensor (.cap q)
          (Cat.idPorts r.program (Section14Composite.leafPorts Cat r.program (discLetters Cat r.program d₂))))) ∧
    inLettersC P.X 𝐖ʳ (Record.xAt Cat K r a) = inLettersC P.X 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) ∧
    ∀ o, (runTgt 𝐖ʳ (Record.xAt Cat K r a) o).length = (da.front 𝐊ʳ).length := by
  obtain ⟨v, -⟩ := (Record.partsAt'_letters HD hnc hrot hS hi).1 _ hΔ
  obtain ⟨-, hfr, -⟩ := v
  obtain ⟨-, -, -, hf, -, dout⟩ := (Record.partsAt'_letters HD hnc hrot hS ha).1 da hda
  obtain ⟨li, lo, hl⟩ := Record.nodeLetters_disc HD hnc hrot hS ha hc hda
  have hD : outPC T P.X 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) =
      wordPerm T.σ ((discLetters Cat r.program c₁ ++ discLetters Cat r.program d₂).map 𝐥) := by
    simp only [outPC]; rw [dout, ← hf, hfr, wordPerm_capFront hσ]
  have hW := HD.pieces.listed
  have h1 := pws_leafPorts (ws := r.program) _ (pws_listedW Cat r.program hW (Cat.ports r.program c₁))
  have h2 := pws_leafPorts (ws := r.program) _ (pws_listedW Cat r.program hW (Cat.ports r.program d₂))
  refine ⟨?_, ?_, li, hl⟩
  · rw [show outPC T P.X 𝐖ʳ (Record.xAt Cat K r a) = outPC T P.X 𝐖ʳ (flatten Cat r.program (da.term 𝐊ʳ)) by
      simp only [outPC, lo], hD]
    simp only [outPC, outLettersC_idCapId]; rfl
  · rw [hD]
    simp only [outPC, outLettersC_idCapId]
    unfold discLetters at h1 h2 ⊢
    rw [h1, h2]

end Children

end Node

end SymPlGH.Paper.Section14Record
