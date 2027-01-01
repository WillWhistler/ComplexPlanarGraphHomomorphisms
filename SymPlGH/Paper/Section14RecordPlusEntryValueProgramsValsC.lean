module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsStartC
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTables

/-!
# The values of the decorations from the tuples (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of a decoration node (`Record.decoValD`, with the values from the starts of the runs `Record.startSteps`) is
read off the contexts, the tables of the ribbons and of the corrections, and the tuples of the chains from the starts
of the letter nodes (`decoValC`, `decoValC_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CoreProg (wordLens)

section ValsC

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- **The value of the decoration node `h`**, from the contexts, the tables of the ribbons (`rib`, `rv`), of the
corrections (`refT`) and the tuples of the chains from the starts of the letter nodes (`sc`). -/
def decoValC (cx : SVC G VG) (cc : CCtx) (rib rv refT : List VG) (sc : ℕ → List SSC) (h : ℕ) : VG :=
  let cd := SymPlGH.Record.Direct.wordNodeCode (cc.1.getD h .empty)
  let Y := cd.2.1
  let cY := SymPlGH.Record.Direct.wordNodeCode (cc.1.getD Y .empty)
  if cd.1 = 3 then
    refAtC' TL hτ cx cc rv refT h * slotEndC TL hτ cx cc rv Y h 0 *
      (if cY.1 = 1 ∨ cY.1 = 2 then startValK TL hτ cx cc rib (sc Y) else (refAtC' TL hτ cx cc rv refT Y)⁻¹)
  else 1

/-- The values from the starts of the runs of the letter nodes. -/
abbrev Record.startValOf (r : Record) (y : List (Fin d)) (Y : ℕ) : VG :=
  Record.startVal Cat K TL hτ code r y (Record.startSteps Cat K r Y)

/-- **The value of a decoration node from the tuples is its value** (`Record.decoValD`). -/
theorem decoValC_eq (r : Record) (y : List (Fin d)) (h : ℕ) :
    decoValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program))
        (fun Y => (Record.startSteps Cat K r Y).map StartStep.code) h =
      Record.decoValD Cat K TL hτ code r y (Record.startValOf Cat K TL hτ code r y) h := by
  unfold decoValC Record.decoValD
  simp only [refAtC'_eq, slotEndC_eq, refAt_refTable, startValK_eq]
  have hc : (Record.cctx Cat K r).1 = Record.tws Cat K r := rfl
  rw [hc]
  cases hn : (Record.tws Cat K r).getD h .empty with
  | empty => rfl
  | letter a o => cases o <;> rfl
  | dual x => rfl
  | cat Y b =>
      rw [show SymPlGH.Record.Direct.wordNodeCode (.cat Y b) = (3, Y, b) from rfl]
      dsimp only
      rw [if_pos rfl]
      unfold Record.isLetterNode
      have key : ∀ nd : NativeOwner.WordNode ℕ ℕ, ((SymPlGH.Record.Direct.wordNodeCode nd).1 = 1 ∨
          (SymPlGH.Record.Direct.wordNodeCode nd).1 = 2) ↔
          (match nd with | .letter _ _ => true | _ => false) = true := by
        intro nd
        rcases nd with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> simp [SymPlGH.Record.Direct.wordNodeCode]
      simp only [key]
      rfl

/-- **The member of a word node** with the leaf `o` and the tokens `ts`, from the contexts, the tables and the tuples
`xc` of the chain from the start to the letter of its leaf of its own. -/
def memberValC (cx : SVC G VG) (cc : CCtx) (rib rv refT : List VG) (xc : List SSC) (o : ℕ) (ts : List CToken) : VG :=
  let t := ts.headD noTokV
  let q := t.2.2.1
  let cq := SymPlGH.Record.Direct.wordNodeCode (cc.1.getD q.1 .empty)
  if (t.1 = 4 ∨ t.1 = 5) ∧ ¬ (cq.1 = 1 ∨ cq.1 = 2) then
    (match rootPieceIdxC (P := P) cc q.1 (o, 0, 0, q.2) with
      | some k => prefixValC TL hτ cx cc rv q.1 k
      | none => 1) * (refAtC' TL hτ cx cc rv refT q.1)⁻¹
  else startValK TL hτ cx cc rib xc

/-- The values of the chains from the starts to the letters of the leaves of their own. -/
abbrev Record.extraValOf (r : Record) (y : List (Fin d)) (e : ℕ × ℕ × CExpr P.R.signature) : VG :=
  Record.startVal Cat K TL hτ code r y (Record.extraSteps Cat K r e)

theorem isLit_code (nd : NativeOwner.WordNode ℕ ℕ) :
    ((SymPlGH.Record.Direct.wordNodeCode nd).1 = 1 ∨ (SymPlGH.Record.Direct.wordNodeCode nd).1 = 2) ↔
      (match nd with | .letter _ _ => true | _ => false) = true := by
  rcases nd with _ | ⟨a, _ | _⟩ | ⟨x, y⟩ | x <;> simp [SymPlGH.Record.Direct.wordNodeCode]

/-- **The member of a word node from the tuples is its member** (`Record.nodeMember`). -/
theorem memberValC_eq (r : Record) (y : List (Fin d)) (e : ℕ × ℕ × CExpr P.R.signature)
    (hc : ∀ f g, e.2.2 ≠ .comp f g) (ht : ∀ f g, e.2.2 ≠ .tensor f g) :
    memberValC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r)
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program))
        (ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + 1))
        (refTable Cat K TL hτ code r y (Cat.n0 r.program))
        ((Record.extraSteps Cat K r e).map StartStep.code) e.2.1 e.2.2.tokens =
      Record.nodeMember Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y) e := by
  obtain ⟨off, o, c⟩ := e
  unfold memberValC Record.nodeMember
  simp only [startValK_eq]
  have hcc : (Record.cctx Cat K r).1 = Record.tws Cat K r := rfl
  cases c with
  | cup q =>
      simp only [CExpr.tokens, List.headD_cons, hcc]
      unfold isLitNode
      rw [show Cat.plusProgram r.program = Record.tws Cat K r from rfl]
      have hk := isLit_code ((Record.tws Cat K r).getD q.1 .empty)
      unfold Record.memberValD
      rw [show ((o, 0, 0, q.2) : OB) = (⟨o, 0, 0, q.2⟩ : OccBlock).code from rfl, rootPieceIdxC_eq, refAtC'_eq,
        refAt_refTable]
      split_ifs with h1 h2 h2
      · exact absurd (hk.mpr h2) h1.2
      · cases Record.rootPieceIdx Cat K r q.1 ⟨o, 0, 0, q.2⟩ with
        | none => rfl
        | some k => simp only [prefixValC_eq]
      · rfl
      · exact absurd ⟨Or.inl trivial, fun h => h2 (hk.mp h)⟩ h1
  | cap q =>
      simp only [CExpr.tokens, List.headD_cons, hcc]
      unfold isLitNode
      rw [show Cat.plusProgram r.program = Record.tws Cat K r from rfl]
      have hk := isLit_code ((Record.tws Cat K r).getD q.1 .empty)
      unfold Record.memberValD
      rw [show ((o, 0, 0, q.2) : OB) = (⟨o, 0, 0, q.2⟩ : OccBlock).code from rfl, rootPieceIdxC_eq, refAtC'_eq,
        refAt_refTable]
      split_ifs with h1 h2 h2
      · exact absurd (hk.mpr h2) h1.2
      · cases Record.rootPieceIdx Cat K r q.1 ⟨o, 0, 0, q.2⟩ with
        | none => rfl
        | some k => simp only [prefixValC_eq]
      · rfl
      · exact absurd ⟨Or.inr trivial, fun h => h2 (hk.mp h)⟩ h1
  | occ _ => simp [CExpr.tokens]
  | read _ => simp [CExpr.tokens]
  | select _ => simp [CExpr.tokens]
  | table _ _ _ => simp [CExpr.tokens]
  | identity _ => simp [CExpr.tokens]
  | comp f g => exact absurd rfl (hc f g)
  | tensor f g => exact absurd rfl (ht f g)

end ValsC

end SymPlGH.Paper.Section14Record
