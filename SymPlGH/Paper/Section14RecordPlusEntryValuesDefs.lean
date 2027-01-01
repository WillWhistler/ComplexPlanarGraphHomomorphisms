module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesSteps
public import SymPlGH.Paper.Section14RecordPlusEntryValuesChain
public import SymPlGH.Paper.Section14RecordPlusRunsChainEnds
public import SymPlGH.Paper.Section14RecordPlusEntryDecoProgram

/-!
# The values of the steps of the ribbons of `D⁺` (Section 14.10, Lemma 14.47; Lemma 14.37)

A step of a chain of occurrences of a node of the program in `D⁺` (`Record.occStepData`) is a band at a composite or
the two sides of a crossing. Its value, a pair of `G ⋊ H` (the list of the leaves with its change of lift), is the
same for all the letters of the node (Lemma 14.47): at a band the pair of the band at the place of the letter
`0` (`srcPair`), at a crossing the change of lift of the letter `0` (`liftPair`), inverted when the step is taken
backwards (`Record.stepVal`). The values of the ribbons are the products of these along their pieces
(`Record.ribbonVal` at `Record.stepVal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- The leaf `o` of an expression with its right lift at the right lift `1`. -/
def leafAt (ws : WordProgram) (c : CExpr P.R.signature) (o : ℕ) : Option (CExpr P.R.signature × G) :=
  ((leafInfo (outP := outPC TL P.X ws) 1 c 0).find? fun e => e.1 == o).map Prod.snd

/-- **The value of a step of a chain of occurrences of the node `X`** at the text tuple `y`, from the block `B` to the
block `B'`: at a band the pair of the band at the place of the letter `0`, at a crossing the change of lift of the
letter `0` from the source to the target; inverted when the step is taken backwards; `1` when `B` and `B'` are not
adjacent. -/
def Record.stepVal (r : Record) (y : List (Fin d)) (X : ℕ) (B B' : OccBlock) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  let ws := Record.tws Cat K r
  let c := Record.plusD Cat K r
  match Record.occStepData Cat K r X B B' with
  | some (.band i k fwd) =>
      let e := (compInfo (outP := outPC TL P.X ws) 1 c 0 0).getD i (1, c, c, 0, 0)
      let v := srcPair hτ code (inPC TL P.X ws) (outPC TL P.X ws) P.X ws e.1 (permLift (inPC TL P.X ws e.2.2.1) e.1)
        e.2.2.1 (e.2.2.2.1 + nVars e.2.1) y k
      if fwd then v else v⁻¹
  | some (.cross o fwd) =>
      match leafAt TL ws c o with
      | some (ℓ, ρ) =>
          let S := if fwd then B else B'
          let T' := if fwd then B' else B
          let js := (blockLetter ws X S 0).2
          let jt := (blockLetter ws X T' 0).2 - (inLettersC P.X ws ℓ).length
          let v := liftPair hτ (wordPerm TL.σ ((inLettersC P.X ws ℓ).take js) * permLift (inPC TL P.X ws ℓ) ρ)
            (wordPerm TL.σ ((outLettersC P.X ws ℓ).take jt) * permLift (outPC TL P.X ws ℓ) ρ)
          if fwd then v else v⁻¹
      | none => 1
  | none => 1

/-- **The value of the ribbon of a flattened node of `D⁺`** at the text tuple `y`, from its first end to its last. -/
def Record.ribbonValD (r : Record) (y : List (Fin d)) (X : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  Record.ribbonVal Cat K (Record.stepVal Cat K TL hτ code r y) r X

/-! ## The effective references -/

/-- **A decoration node of the flattened program**: its word is the concatenation of its child with itself (the
erasure of a decoration). -/
def Record.isDecoNode (r : Record) (X : ℕ) : Bool :=
  match (Record.tws Cat K r).getD X .empty with
  | .cat _ b => b == X
  | _ => false

/-- **The place of the piece of the slot `c` of the parent `i`** in the ribbon of `X`. -/
def Record.slotPieceIdx (r : Record) (X i c : ℕ) : Option ℕ :=
  (((Record.chainOfF Cat K r X).map Prod.fst).getD []).findIdx? fun p => p.src == .slot i c

/-- **The place of the piece of the occurrence `B`** in the ribbon of `X`. -/
def Record.rootPieceIdx (r : Record) (X : ℕ) (B : OccBlock) : Option ℕ :=
  (((Record.chainOfF Cat K r X).map Prod.fst).getD []).findIdx? fun p => p.src == .root B

/-- **The value from the first end of the ribbon of `X` to the place where the first end of the ribbon of the parent
`i` arrives through its slot `c`** (`e_{X,i}`). -/
def Record.slotEnd (r : Record) (y : List (Fin d)) (X i c : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match Record.slotPieceIdx Cat K r X i c with
  | some k => Record.endVal Cat K (Record.stepVal Cat K TL hτ code r y) r X k
  | none => 1

/-- **The parent of `X` through a slot without decoration**: a flattened parent with a ribbon that is not a decoration
node. -/
def Record.plainParent (r : Record) (X : ℕ) : Option (ℕ × ℕ) :=
  (Record.flatSlots Cat K r X).find? fun ic => !Record.isDecoNode Cat K r ic.1 && (Record.chainOfF Cat K r ic.1).isSome

/-- **The reference occurrence of `X`** (fuel: the later nodes still to read): the first end of its ribbon, or, through
a slot without decoration, the reference occurrence of the parent seen through the slot. -/
def Record.refOccF (r : Record) : ℕ → ℕ → OccBlock
  | 0, X => ((Record.chainOfF Cat K r X).map fun C => C.2.1).getD ⟨0, 0, 0, false⟩
  | fuel + 1, X =>
      match Record.plainParent Cat K r X with
      | some (i, c) =>
          match Record.slotOf Cat K r i c with
          | some s => subBlock (Record.flen Cat K r i) s.2.1 (Record.flen Cat K r X) s.2.2 (Record.refOccF r fuel i)
          | none => ⟨0, 0, 0, false⟩
      | none => ((Record.chainOfF Cat K r X).map fun C => C.2.1).getD ⟨0, 0, 0, false⟩

/-- **The reference occurrence of `X`.** -/
def Record.refOcc (r : Record) (X : ℕ) : OccBlock := Record.refOccF Cat K r (Cat.n0 r.program + 1) X

/-- **The correction from the first end of the ribbon of `X` to its reference** (`t_X`, fuel: the later nodes still
to read): `1` at a node without a parent through a slot without decoration; through such a slot of a parent `C`, the
correction of `C` after the value from the first end of `X` to the first end of `C` (`t_C · e_{X,C}`). -/
def Record.refCorrF (r : Record) (y : List (Fin d)) : ℕ → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G
  | 0, _ => 1
  | fuel + 1, X =>
      match Record.plainParent Cat K r X with
      | some (i, c) => Record.refCorrF r y fuel i * Record.slotEnd Cat K TL hτ code r y X i c
      | none => 1

/-- **The correction from the first end of the ribbon of `X` to its reference** (`t_X`). -/
def Record.refCorr (r : Record) (y : List (Fin d)) (X : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  Record.refCorrF Cat K TL hτ code r y (Cat.n0 r.program + 1) X

/-- **The value of the decoration node `h`** (`b = t_h · e_{Y,h} · t_Y⁻¹` for its child `Y`): at a leaf of a spelling,
whose reference is the start of the run of its letter, `t_Y⁻¹` is the value `startVal Y` from that start to the first
end of the ribbon of `Y`. -/
def Record.decoValD (r : Record) (y : List (Fin d)) (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G) (h : ℕ) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match (Record.tws Cat K r).getD h .empty with
  | .cat Y _ =>
      Record.refCorr Cat K TL hτ code r y h * Record.slotEnd Cat K TL hτ code r y Y h 0 *
        (if Record.isLetterNode Cat K r Y then startVal Y else (Record.refCorr Cat K TL hτ code r y Y)⁻¹)
  | _ => 1

/-- **The member of an occurrence `B` of the flattened node `X`** (`a_o = prefix(o) · t_X⁻¹`): the value from the
reference of `X` to `B`. -/
def Record.memberValD (r : Record) (y : List (Fin d)) (X : ℕ) (B : OccBlock) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  (match Record.rootPieceIdx Cat K r X B with
    | some k => Record.prefixVal Cat K (Record.stepVal Cat K TL hτ code r y) r X k
    | none => 1) * (Record.refCorr Cat K TL hτ code r y X)⁻¹

end SymPlGH.Paper.Section14Record
