module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandSlots

/-!
# The strand data of the ordinary record

See Lemma 17.27. The letters of all programs are read from one table indexed by the slots
(`Slot`): at a configuration `τ` the letter of a guarded slot is its graded letter at the transitions of the key of
the slot at `τ` (`trs`; at the transitions of the tags of `τ`, `tagTrs`), the letter of a reader slot acts at the
transition of each strand coordinate, with the matrix-index part read from the tags of `τ` themselves (`fr` on a
guarded slot, `frR` on a reader slot, at the transition of each strand coordinate), so that it can depend on the
centre points of the tags (Lemma 17.16); the letter of a configuration-free slot is the fixed matrix
`plainM`. One constant letter, the identity,
is the identity letter of the witness. The program of every role and of every reader lists its moves
with the slots of their letters (`roleProg`, `readerL`), and at every configuration it is the
program of the role at the transitions of its configuration (`progMoves_*`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

/-- **The transitions of the tags**: every slot read at the transitions of the three tags of its configuration. -/
abbrev tagTrs {G : Type} {N D : ℕ} (tagTr : Fin D → G) : SlotKey N → Config D → G × G × G :=
  fun _ τ => (tagTr τ.1, tagTr τ.2.1, tagTr τ.2.2)

variable {G : Type} [CommGroup G] [DecidableEq G] {N L C : ℕ}
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K] {D : ℕ} [NeZero D]
  (trs : SlotKey N → Config D → G × G × G) (fr : Slot N L C → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) K)
  (frR : Slot N L C → Fin D → G → Matrix (Fin n) (Fin n) K) (frSh : Slot N L C → Config D → ZMod 2)
  (plainM : Slot N L C → Matrix (Fin sd) (Fin sd) K)

/-- **The letter of a slot at a configuration.** -/
def tabLetter (s : Slot N L C) (τ : Config D) : Matrix (Fin sd) (Fin sd) K × ZMod 2 :=
  (if s.Plain then plainM s else if s.IsReader then readerL crd fun h => frR s τ.1 h else
    slotLetter crd s (trs s.key τ).1 (trs s.key τ).2.1 (trs s.key τ).2.2 (fr s τ.1 τ.2.1 τ.2.2),
    frSh s τ)

/-- The number of tables: one per slot. -/
abbrev slotCount (N L C : ℕ) : ℕ := Fintype.card (Slot N L C)

instance : Nonempty (Slot N L C) := ⟨.copyR⟩

instance : NeZero (slotCount N L C) := ⟨Fintype.card_ne_zero⟩

instance : NeZero (lettersOf 1 (slotCount N L C) D) := ⟨by simp [lettersOf]⟩

/-- The table of a slot. -/
def kindOf (s : Slot N L C) : Fin (slotCount N L C) := Fintype.equivFin _ s

/-- The tables of letters at configurations. -/
def slotTab (κ : Fin (slotCount N L C)) (τ : Config D) : Matrix (Fin sd) (Fin sd) K × ZMod 2 :=
  tabLetter crd trs fr frR frSh plainM ((Fintype.equivFin _).symm κ) τ

/-- The letter table: the identity, then one letter per slot and configuration. -/
def strandTab : Fin (lettersOf 1 (slotCount N L C) D) → Matrix (Fin sd) (Fin sd) K :=
  TabOf (fun _ : Fin 1 => (1 : Matrix (Fin sd) (Fin sd) K)) (slotTab crd trs fr frR frSh plainM)

/-- The letter of a table at a configuration. -/
def strandTabOf (κ : Fin (slotCount N L C)) (τ : Config D) : Fin (lettersOf 1 (slotCount N L C) D) × ZMod 2 :=
  tabOf (c := 1) (slotTab crd trs fr frR frSh plainM) κ τ

/-- The strand table of a slot kind. -/
theorem strandTab_kind (s : Slot N L C) (τ : Config D) :
    strandTab crd trs fr frR frSh plainM (strandTabOf crd trs fr frR frSh plainM (kindOf s) τ).1 =
      (tabLetter crd trs fr frR frSh plainM s τ).1 := by
  simp [strandTab, strandTabOf, TabOf_tabOf, slotTab, kindOf]

/-! ## The programs of the roles -/

section Programs

variable {W : Type} (words : W → List (LineLetter N)) (blockC : W → Fin C)

/-- A tabled move of a slot. -/
abbrev slotE (kind : Fin 4) (pos : ℕ) (s : Slot N L C) :
    LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C) :=
  tabEntry kind pos (kindOf s)

/-- A crossing. -/
abbrev crossE (pos : ℕ) : LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C) := plainEntry 0 pos 0 0

/-- **The program of a role**, its letters read from the tables of its slots. -/
def roleProg : CompiledRole N W → List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C))
  | .root => [slotE 2 0 .rootU]
  | .counit => [slotE 3 0 .counitU]
  | .copy => [slotE 1 0 .copyR, slotE 1 1 .copyC, slotE 2 1 .copyU]
  | .split o => [slotE 1 0 (.split o 0), slotE 1 1 (.split o 1), slotE 1 2 (.split o 2), slotE 1 3 (.split o 3),
      slotE 2 3 (.split o 4)]
  | .cup o => [slotE 1 0 (.cup o 0), slotE 1 1 (.cup o 1), slotE 2 1 (.cup o 2), slotE 2 2 (.cup o 3),
      slotE 2 3 (.cup o 4)]
  | .cap o => [slotE 3 3 (.cap o 0), slotE 3 2 (.cap o 1), slotE 3 1 (.cap o 2), slotE 3 0 (.cap o 3)]
  | .edge o => [crossE 0, crossE 1, crossE 2, crossE 1, crossE 0,
      slotE 1 0 (.edge o 0), slotE 1 1 (.edge o 1), slotE 1 2 (.edge o 2), slotE 1 3 (.edge o 3)]
  | .evenField r => [slotE 3 0 (.even r 0), slotE 1 0 (.even r 1), slotE 1 1 (.even r 2)]
  | .oddField r o => [slotE 3 0 (.oddF r o 0), slotE 1 0 (.oddF r o 1), slotE 1 1 (.oddF r o 2),
      slotE 2 1 (.oddF r o 3)]
  | .oddLeaf r o => [slotE 3 0 (.leaf r o 0), slotE 3 1 (.leaf r o 1), slotE 3 0 (.leaf r o 2)]
  | .exch ℓ o => [crossE 1, crossE 0, crossE 2, crossE 1, crossE 3, crossE 2, crossE 4, crossE 3,
      slotE 1 0 (.exch ℓ o 0), slotE 1 1 (.exch ℓ o 1), slotE 1 2 (.exch ℓ o 2), slotE 1 3 (.exch ℓ o 3),
      slotE 1 4 (.exch ℓ o 4), slotE 1 5 (.exch ℓ o 5)]
  | .swap ℓ ℓ' => [crossE 1, crossE 0, crossE 2, crossE 1, slotE 1 0 (.swap ℓ ℓ')]
  | .block w => [slotE 1 0 (.blockA (blockC w) 0), slotE 1 1 (.blockA (blockC w) 1)] ++
      (words w).reverse.map fun ℓ => slotE 2 0 (.lineCup ℓ)

/-- The moves of a program at a configuration. -/
def progMoves (P : List (LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C))) (τ : Config D) :
    List (Move K sd) :=
  P.map fun e => (localMove (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh
      plainM) τ e).1

/-- The local move of a slot entry. -/
theorem progMoves_slotE (kind : Fin 4) (pos : ℕ) (s : Slot N L C) (τ : Config D) :
    (localMove (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh plainM) τ
      (slotE kind pos s)).1 =
      (if kind = 0 then Move.cross pos else if kind = 1 then .mat pos (tabLetter crd trs fr frR frSh plainM s
          τ).1
        else if kind = 2 then .cup pos (tabLetter crd trs fr frR frSh plainM s τ).1
        else .cap pos (tabLetter crd trs fr frR frSh plainM s τ).1) := by
  rw [localMove_tabEntry, strandTab_kind]

/-- The local move of a crossing entry. -/
theorem progMoves_crossE (pos : ℕ) (τ : Config D) :
    (localMove (strandTab crd trs fr frR frSh plainM) (strandTabOf crd trs fr frR frSh plainM) τ
      (crossE (N := N) (L := L) (C := C) (D := D) pos)).1 = Move.cross pos := by
  simp [crossE, localMove_plainEntry]

/-- **The copy program at a configuration** is the copy at the transitions of its tags. -/
theorem progMoves_copy (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC .copy) τ =
      copyMoves crd (trs .copy τ).1 (trs .copy τ).2.1 (trs .copy τ).2.2 (fr .copyR τ.1 τ.2.1 τ.2.2)
        (fr .copyC τ.1 τ.2.1 τ.2.2) (fr .copyU τ.1 τ.2.1 τ.2.2) := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp only [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL, copyMoves, CopyOK]
  split_ifs <;> simp_all


/-- **The split program** at a configuration. -/
theorem progMoves_split (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.split o)) τ =
      (splitT crd (trs (.split o) τ).1 (trs (.split o) τ).2.1 (trs (.split o) τ).2.2
        (fr (.split o 0) τ.1 τ.2.1 τ.2.2) (fr (.split o 1) τ.1 τ.2.1 τ.2.2) (fr (.split o 2) τ.1 τ.2.1 τ.2.2)
        (fr (.split o 3) τ.1 τ.2.1 τ.2.2) (fr (.split o 4) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL, splitT, TMove.toMove]

/-- **The cup program** at a configuration. -/
theorem progMoves_cup (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.cup o)) τ =
      (cupT crd (trs (.cup o) τ).1 (trs (.cup o) τ).2.1 (trs (.cup o) τ).2.2 (fr (.cup o 0) τ.1 τ.2.1 τ.2.2)
        (fr (.cup o 1) τ.1 τ.2.1 τ.2.2) (fr (.cup o 2) τ.1 τ.2.1 τ.2.2) (fr (.cup o 3) τ.1 τ.2.1 τ.2.2)
        (fr (.cup o 4) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL, cupT, TMove.toMove]

/-- **The cap program** at a configuration. -/
theorem progMoves_cap (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.cap o)) τ =
      (capT crd (trs (.cap o) τ).1 (trs (.cap o) τ).2.1 (fr (.cap o 0) τ.1 τ.2.1 τ.2.2) (fr (.cap o 1) τ.1 τ.2.1 τ.2.2)
        (fr (.cap o 2) τ.1 τ.2.1 τ.2.2)
        (fr (.cap o 3) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL, capT, TMove.toMove]

/-- **The edge program** at a configuration. -/
theorem progMoves_edge (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.edge o)) τ =
      (edgeT crd (trs (.edge o) τ).1 (trs (.edge o) τ).2.1 (fr (.edge o 0) τ.1 τ.2.1 τ.2.2)
        (fr (.edge o 1) τ.1 τ.2.1 τ.2.2) (fr (.edge o 2) τ.1 τ.2.1 τ.2.2)
        (fr (.edge o 3) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE, progMoves_crossE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL, edgeT, TMove.toMove]

/-- **The evenField program** at a configuration. -/
theorem progMoves_evenField (r : Fin N) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.evenField r)) τ =
      (evenFieldT crd 1 (trs (.even r) τ).1 (trs (.even r) τ).2.1 (fr (.even r 0) τ.1 τ.2.1 τ.2.2) (fr (.even r 1) τ.1
          τ.2.1 τ.2.2)
        (fr (.even r 2) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, evenFieldT, TMove.toMove]

/-- **The oddField program** at a configuration. -/
theorem progMoves_oddField (r : Fin N) (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.oddField r o)) τ =
      (oddFieldT crd 1 (trs (.oddF r o) τ).1 (trs (.oddF r o) τ).2.1 (fr (.oddF r o 0) τ.1 τ.2.1 τ.2.2)
        (fr (.oddF r o 1) τ.1 τ.2.1 τ.2.2)
        (fr (.oddF r o 2) τ.1 τ.2.1 τ.2.2) (fr (.oddF r o 3) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, oddFieldT, TMove.toMove]

/-- **The oddLeaf program** at a configuration. -/
theorem progMoves_oddLeaf (r : Fin N) (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.oddLeaf r o)) τ =
      (oddLeafT crd 1 (trs (.leaf r o) τ).1 (fr (.leaf r o 0) τ.1 τ.2.1 τ.2.2) (fr (.leaf r o 1) τ.1 τ.2.1 τ.2.2)
        (fr (.leaf r o 2) τ.1 τ.2.1 τ.2.2)).map TMove.toMove := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, oddLeafT, TMove.toMove]

/-- **The root program** is the cup of its fixed letter. -/
theorem progMoves_root (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC .root) τ = [.cup 0 (plainM .rootU)] := by
  simp [progMoves, roleProg, progMoves_slotE, tabLetter, Slot.Plain]

/-- **The counit program** is the cap of its letter at the unit transition, zero unless the counit is read at the
unit transition. -/
theorem progMoves_counit (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC .counit) τ =
      [.cap 0 (cfgL crd ((trs .counit τ).1 = 1) 1 1 (fr .counitU τ.1 τ.2.1 τ.2.2))] := by
  simp only [progMoves, roleProg, List.map_cons, List.map_nil, progMoves_slotE]
  simp only [tabLetter, Slot.Plain, Slot.IsReader, Slot.key, slotLetter, slotOK, slotIO, cfgL]
  split_ifs <;> simp_all

/-- **The exch program** at a configuration: the exchange from the grade of its first tag to that of its second. -/
theorem progMoves_exch (ℓ : LineLetter N) (o : Bool) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.exch ℓ o)) τ =
      (exchT crd 1 (trs (.exch ℓ o) τ).1 (trs (.exch ℓ o) τ).2.1 (fun j => fr (.exch ℓ o j) τ.1 τ.2.1 τ.2.2)).map
        TMove.toMove := by
  simp [progMoves, roleProg, progMoves_slotE, progMoves_crossE, tabLetter, Slot.Plain, Slot.IsReader, Slot.key,
    slotLetter,
    slotOK, slotIO, exchT, exchCrosses, TMove.toMove]

/-- **The swap program** is configuration-free. -/
theorem progMoves_swap (ℓ ℓ' : LineLetter N) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.swap ℓ ℓ')) τ =
      swapMoves (G := G) (plainM (.swap ℓ ℓ')) := by
  simp [progMoves, roleProg, progMoves_slotE, progMoves_crossE, tabLetter, Slot.Plain, swapMoves, swapCrosses,
    TMove.toMove]

/-- **The block program** is configuration-free. -/
theorem progMoves_block (w : W) (τ : Config D) :
    progMoves crd trs fr frR frSh plainM (roleProg words blockC (.block w)) τ =
      [.mat 0 (plainM (.blockA (blockC w) 0)), .mat 1 (plainM (.blockA (blockC w) 1))] ++
        (words w).reverse.map fun ℓ => .cup 0 (plainM (.lineCup ℓ)) := by
  simp [progMoves, roleProg, progMoves_slotE, tabLetter, Slot.Plain]


/-! ## The transitions carried by every role -/

/-- The number of strands of a compiled letter. -/
def ksOf : CompiledLetter N → ℕ
  | .odd _ => 4
  | _ => 2

variable (par : Fin sd → ZMod 2)

/-- **Every role program has the widths of its words.** -/
theorem role_range (k : CompiledRole N W) (τ : Config D) :
    InRange (progMoves crd trs fr frR frSh plainM (roleProg words blockC k) τ) (k.input.map ksOf).sum ∧
      widthOut (progMoves crd trs fr frR frSh plainM (roleProg words blockC k) τ) (k.input.map ksOf).sum =
        ((k.output words).map ksOf).sum := by
  cases k with
  | root =>
    rw [progMoves_root]
    simp [CompiledRole.input, CompiledRole.output, ksOf, InRange, MoveInRange, widthOut, widthAfter]
  | counit =>
    rw [progMoves_counit]
    simp [CompiledRole.input, CompiledRole.output, ksOf, InRange, MoveInRange, widthOut, widthAfter]
  | copy => rw [progMoves_copy]; exact copyMoves_range crd _ _ _ _ _ _
  | split o =>
    rw [progMoves_split]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using splitT_range crd _ _ _ _ _ _ _ _
  | cup o =>
    rw [progMoves_cup]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using cupT_range crd _ _ _ _ _ _ _ _
  | edge o =>
    rw [progMoves_edge]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using edgeT_range crd _ _ _ _ _ _
  | cap o => rw [progMoves_cap]; simpa [CompiledRole.input, CompiledRole.output, ksOf] using capT_range crd _ _ _ _ _ _
  | evenField r =>
    rw [progMoves_evenField]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using evenFieldT_range crd _ _ _ _ _ _
  | oddField r o =>
    rw [progMoves_oddField]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using oddFieldT_range crd _ _ _ _ _ _ _
  | oddLeaf r o =>
    rw [progMoves_oddLeaf]
    simpa [CompiledRole.input, CompiledRole.output, ksOf] using oddLeafT_range crd _ _ _ _ _
  | exch ℓ o =>
    rw [progMoves_exch]
    simpa [CompiledRole.input, CompiledRole.output, ksOf, CompiledLetter.ofLine] using exchT_range crd _ _ _ _
  | swap ℓ ℓ' =>
    rw [progMoves_swap]
    simpa [CompiledRole.input, CompiledRole.output, ksOf, CompiledLetter.ofLine] using swapMoves_range (G := G) _
  | block w =>
    rw [progMoves_block]
    have hc : ∀ (us : List (LineLetter N)) (v : ℕ), InRange (us.map fun ℓ => Move.cup 0 (plainM (.lineCup ℓ))) v ∧
        widthOut (us.map fun ℓ => Move.cup 0 (plainM (.lineCup ℓ))) v = v + 2 * us.length := by
      intro us
      induction us with
      | nil => intro v; exact ⟨trivial, rfl⟩
      | cons u us ih =>
        intro v
        obtain ⟨i1, i2⟩ := ih (v + 2)
        refine ⟨⟨by simp [MoveInRange], i1⟩, ?_⟩
        show widthOut _ (widthAfter _ v) = _
        simp only [widthAfter] at i2 ⊢
        rw [i2]; simp; ring
    obtain ⟨c1, c2⟩ := hc (words w).reverse 2
    have hin : ((CompiledRole.block w : CompiledRole N W).input.map ksOf).sum = 2 := by
      simp [CompiledRole.input, ksOf]
    have hout : (((CompiledRole.block w : CompiledRole N W).output words).map ksOf).sum = 2 + 2 * (words w).length := by
      simp [CompiledRole.output, ksOf, List.map_map, Function.comp_def, List.sum_replicate]
      ring
    rw [hin, hout]
    refine ⟨inRange_append _ _ _ (by simp [InRange, MoveInRange, widthAfter])
      (by simpa [widthOut, widthAfter] using c1), ?_⟩
    rw [widthOut_append]
    simpa [widthOut, widthAfter] using c2

end Programs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
