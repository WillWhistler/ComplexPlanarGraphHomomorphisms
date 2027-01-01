module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivLeafBaseP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandCopyValP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingNodeRefsKit

/-!
# The values of the private decorated program as one list (Section 14.10, Lemma 14.47; Lemma 14.37)

The values read by the oracle of the private expression are one list (`Record.privValues`): at an address `h` below
the length `M` of the decorated program with the input references (`Record.privP0I`), the value of the decoration of
`D⁺` at `h` below the decorated program of `D⁺`, the value of the copies after it (`Record.privCopyVal`) and, after
the decorated program with the copies, the values of the input nodes of the transports (`Record.privInVal`: the value
of the chain to the source letter or the member of the occurrence of the port, at the word node of `D⁺` at the same
site); after them, the members of the word nodes (`Record.privMembers`), so that the member of the word node at the offset `off`
stands at `off + M` (`privValues_member`). Over the base of leaves at this list the group words read it
(`pairValue_leafBase_list`). The list is a program from programs of its parts (`valListP`, `valListP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run appP appP_run)

/-! ## The list -/

section List

variable {V : Type} [One V]

/-- **The list of the values**: below `M` the decoration values (`dv` below `pd`, `cv` after), then the members. -/
def valList (M pd : ℕ) (dv : List V) (cv : ℕ → V) (mem : List V) : List V :=
  (List.range M).map (fun h => if h < pd then dv.getD h 1 else cv h) ++ mem

theorem valList_deco (M pd : ℕ) (dv : List V) (cv : ℕ → V) (mem : List V) {h : ℕ} (hh : h < M) :
    (valList M pd dv cv mem).getD h 1 = if h < pd then dv.getD h 1 else cv h := by
  unfold valList
  rw [List.getD_append _ _ _ _ (by simpa using hh)]
  simp [List.getD_eq_getElem?_getD, hh]

theorem valList_member (M pd : ℕ) (dv : List V) (cv : ℕ → V) (mem : List V) (off : ℕ) :
    (valList M pd dv cv mem).getD (off + M) 1 = mem.getD off 1 := by
  unfold valList
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

end List

/-! ## At a record -/

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
  {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ)

/-- **The value of an input node of a transport** of the evaluation expression (Lemma 14.46): at
the address `h` after `Record.privP0C`, in the block of five nodes of the word node `u = (h - |P0C|) / 5`, whose table
reads the concatenation of the node `x` with a letter, at the leaf `o'` of the word node of `D⁺` at the same site:
the decoration `1` of the travelling word takes the value of the chain to the source letter `0` when `x` is one
letter of a letter node `q` (`Record.srcValM`), and otherwise the member of the direct occurrence of the port `(q, b)`
read by `x` at `o'` (`Record.srcValY`, `x` the node `q` below the flattened prefix or its dual after it), times the product of the values of the
decorations of the letter of `x` when `x` has one letter (a name of `q`); the decoration `3` of the current takes the
value of the chain to the source letter `|x|`. Every other address, and every address off the sites, takes `1`. -/
def Record.privInVal (r : Record) (y : List (Fin d)) (h : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  let E := eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)
  let i := h - (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length
  let cg := SymPlGH.Record.Direct.wordNodeCode (E.getD (Record.privInPort Cat Ev K starts r (i / 5)) .empty)
  let n := (E.word cg.2.1).length
  let cx := SymPlGH.Record.Direct.wordNodeCode (E.getD cg.2.1 .empty)
  let q := if cg.2.1 < Cat.n0 r.program then cg.2.1 else if cx.1 = 4 then cx.2.1 else cg.2.1
  let b := if cg.2.1 < Cat.n0 r.program then false else decide (cx.1 = 4)
  let qc := (SymPlGH.Record.Direct.wordNodeCode ((Record.tws Cat K r).getD q .empty)).1
  match Record.privSiteMap Cat Ev K starts r (i / 5, 0, .select []) with
  | none => 1
  | some e' =>
    if cg.1 = 3 then
      if i % 5 = 3 then Record.srcValM Cat K r TL hτ code y e'.2.1 n
      else if i % 5 = 1 then
        if n = 1 then
          if qc = 1 ∨ qc = 2 then Record.srcValM Cat K r TL hτ code y e'.2.1 0
          else Record.srcValY Cat K r TL hτ code y q b e'.2.1 *
            Record.decoProd Cat K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)
              (decoLetterAt (Record.privP0C Cat Ev wl K starts slL dlL varOf r) cg.2.1 0).2.2
        else if qc = 1 ∨ qc = 2 then 1 else Record.srcValY Cat K r TL hτ code y q b e'.2.1
      else 1
    else 1

/-- **The value of a decoration after the decorated program of `D⁺`**: the value of the copies and the strip nodes
below `Record.privP0C`, the value of the input nodes after it. -/
def Record.privAfterVal (r : Record) (y : List (Fin d)) (h : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  if h < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length then
    Record.privCopyVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y (Record.startValOf Cat K TL hτ code r y) h
  else Record.privInVal Cat Ev wl K starts slL dlL TL hτ code varOf r y h

/-- **The values read by the oracle of the private expression of a record**, at the text tuple `y`: the values of the
decorations of `D⁺`, then the values of the copies and of the input nodes (`Record.privAfterVal`), below the length of
`Record.privP0I`, then the members of the word nodes (the island cores at `1`). -/
def Record.privValues (r : Record) (y : List (Fin d)) : List (RT.Perms ⋊[actHom hτ.act hτ.mul] G) :=
  valList (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length (Record.privPlusDeco Cat wl K varOf r).length
    (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y))
    (Record.privAfterVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y)
    (Record.privMembers Cat Ev K starts 1 (Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y))
      (fun _ => 1) r)

/-- **The member of the word node at an offset stands after the decorations.** -/
theorem privValues_member (r : Record) (y : List (Fin d)) (off : ℕ) :
    (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).getD
        (off + (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length) 1 =
      (Record.privMembers Cat Ev K starts 1
        (Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y)) (fun _ => 1) r).getD off 1 :=
  valList_member _ _ _ _ _ off

/-- **The value of the decoration word at an address below `Record.privP0C`.** -/
theorem privValues_deco (r : Record) (y : List (Fin d)) {h : ℕ}
    (hh : h < (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) :
    (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).getD h 1 =
      if h < (Record.privPlusDeco Cat wl K varOf r).length then
        (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).getD h 1
      else Record.privCopyVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y
        (Record.startValOf Cat K TL hτ code r y) h := by
  have hI : h < (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length := by
    unfold Record.privP0I
    rw [List.length_append]
    omega
  rw [Record.privValues, valList_deco _ _ _ _ _ hI]
  split_ifs
  · rfl
  · unfold Record.privAfterVal
    rw [if_pos hh]

/-- **The value of the decoration word at an address of the decorated program of `D⁺`.** -/
theorem privValues_plusDeco (r : Record) (y : List (Fin d)) {h : ℕ}
    (hh : h < (Record.privPlusDeco Cat wl K varOf r).length) :
    (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).getD h 1 =
      (Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y)).getD h 1 := by
  have h1 := length_privPlusDeco_le Cat Ev wl K starts varOf r
  have h2 : (Record.privP0 Cat Ev wl K starts varOf r).length ≤
      (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length := by
    unfold Record.privP0C
    simp only [List.length_append]
    omega
  rw [privValues_deco Cat Ev wl K starts X slL dlL TL hτ code varOf r y (by omega), if_pos hh]

/-- **The value of the decoration word at an input node**, after `Record.privP0C` and below `Record.privP0I`. -/
theorem privValues_in (r : Record) (y : List (Fin d)) {h : ℕ}
    (hh : (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length ≤ h)
    (hh' : h < (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length)
    (hpd : (Record.privPlusDeco Cat wl K varOf r).length ≤ (Record.privP0C Cat Ev wl K starts slL dlL varOf r).length) :
    (Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y).getD h 1 =
      Record.privInVal Cat Ev wl K starts slL dlL TL hτ code varOf r y h := by
  rw [Record.privValues, valList_deco _ _ _ _ _ hh', if_neg (by omega)]
  unfold Record.privAfterVal
  rw [if_neg (by omega)]

end Record

/-! ## The labels of the fresh letters read variables at the index `0` -/

section LabZero

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ)

/-- **Every letter of a word of the decorated program of `D⁺` carries a label with the index `0`.** -/
theorem plusDecoProgram_word_lab2 (r : Record) (i : ℕ) (t : DecoLetter)
    (ht : t ∈ (Record.plusDecoProgram Cat wl K r).word i) : t.2.1.2 = 0 := by
  obtain ⟨p, hp, -, hl⟩ := exists_letterNode_of_mem_word _ i t ht
  rw [hl]
  unfold Record.plusDecoProgram plusDeco at hp
  rcases List.mem_append.mp hp with h | h
  · obtain ⟨a, j, hp'⟩ := label_of_letter_mem_decoFlat wl _ _ p h
    rw [hp']
    rfl
  · unfold liftWords at h
    obtain ⟨n, -, hn⟩ := List.mem_map.mp h
    cases n with
    | letter a o =>
        simp only [liftWordNode, DecoNode.letter.injEq] at hn
        rw [← hn]
    | _ => simp [liftWordNode] at hn

/-- **Every letter of a word of the decorated program of `D⁺` at private variables carries a label with the index
`0`.** -/
theorem privPlusDeco_word_lab2 (r : Record) (i : ℕ) (t : DecoLetter)
    (ht : t ∈ (Record.privPlusDeco Cat wl K varOf r).word i) : t.2.1.2 = 0 := by
  rw [word_privPlusDeco] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact plusDecoProgram_word_lab2 Cat wl K r i u hu

/-- **A decorated letter of the decorated program of `D⁺` at private variables carries a label with the index `0`**,
the default letter included. -/
theorem decoLetterAt_privPlusDeco_snd (r : Record) (a j : ℕ) :
    (decoLetterAt (Record.privPlusDeco Cat wl K varOf r) a j).2.1.2 = 0 := by
  unfold decoLetterAt
  by_cases hk : j < ((Record.privPlusDeco Cat wl K varOf r).word a).length
  · rw [List.getD_eq_getElem _ _ hk]
    exact privPlusDeco_word_lab2 Cat wl K varOf r _ _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    rfl

/-- **The label of a fresh letter of an input reference has the index `0`** (`Record.privInLab`), at a name of a
flattened node as at a start of a run. -/
theorem privInLab_snd (r : Record) (u o k : ℕ) : (Record.privInLab Cat Ev wl K starts varOf r u o k).2 = 0 := by
  unfold Record.privInLab
  split
  · rfl
  · dsimp only
    split_ifs <;> first | rfl | exact decoLetterAt_privPlusDeco_snd Cat wl K varOf r _ _

end LabZero

/-! ## The program -/

section Prog

variable {V : Type} [Group V] [Fintype V] {Z : Type} {eZ : BitEncoding Z} {A : Type} {eA : BitEncoding A}
  (posProgram : Program Z (List A) eZ (listBitEncoding eA)) (pdP : Program Z ℕ eZ NB)
  (dvP : Program Z (List V) eZ (listBitEncoding (valB V)))
  (cvP : Program (ℕ × Z) V (prodBitEncoding NB eZ) (valB V)) (memP : Program Z (List V) eZ (listBitEncoding (valB V)))

/-- **The list of the values**, as a program: below the length of `posProgram` the decoration values, then the members. -/
def valListP : Program Z (List V) eZ (listBitEncoding (valB V)) :=
  appP (mapWithProgram (positionsP posProgram) (ifProgram (ltP (entProgram NB) (inProgram pdP)) (getDP (entProgram NB) (inProgram dvP) 1) cvP)) memP

theorem valListP_run (z : Z) :
    (valListP posProgram pdP dvP cvP memP).run z =
      valList (posProgram.run z).length (pdP.run z) (dvP.run z) (fun h => cvP.run (h, z)) (memP.run z) := by
  simp only [valListP, appP_run, mapWithProgram_run, positionsP_run, valList]
  congr 1
  apply List.map_congr_left
  intro h _
  simp only [ifProgram_run, ltP_run, entProgram_run, inProgram_run, getDP_run]
  split_ifs <;> simp_all

theorem valList_congr {V : Type} [One V] (M pd : ℕ) (dv : List V) {cv cv' : ℕ → V} (mem : List V)
    (h : ∀ k < M, pd ≤ k → cv k = cv' k) : valList M pd dv cv mem = valList M pd dv cv' mem := by
  unfold valList
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' : k < M := by simpa using hk
  split_ifs with hp
  · rfl
  · exact h k hk' (by omega)

/-- **The program prints the values read by the oracle of the private expression of a record**, when its parts print
the decorated program with the input references, the length of the decorated program of `D⁺`, the values of its
decorations, the values of the copies at the addresses after it and the members of the word nodes. -/
theorem valListP_privValues {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word)
    (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
    {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
    (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
    {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ) {Z : Type} {eZ : BitEncoding Z}
    (posProgram : Program Z DecoProgram eZ decoProgramBits) (pdP : Program Z ℕ eZ NB)
    (dvP : Program Z (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
      (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))))
    (cvP : Program (ℕ × Z) (RT.Perms ⋊[actHom hτ.act hτ.mul] G) (prodBitEncoding NB eZ)
      (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
    (memP : Program Z (List (RT.Perms ⋊[actHom hτ.act hτ.mul] G)) eZ
      (listBitEncoding (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))))
    (z : Z) (r : Record) (y : List (Fin d))
    (hpos : posProgram.run z = Record.privP0I Cat Ev wl K starts slL dlL varOf r)
    (hpd : pdP.run z = (Record.privPlusDeco Cat wl K varOf r).length)
    (hdv : dvP.run z = Record.decoVals Cat wl K r TL hτ code y (Record.startValOf Cat K TL hτ code r y))
    (hcv : ∀ h < (Record.privP0I Cat Ev wl K starts slL dlL varOf r).length,
      (Record.privPlusDeco Cat wl K varOf r).length ≤ h →
      cvP.run (h, z) = Record.privAfterVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y h)
    (hmem : memP.run z = Record.privMembers Cat Ev K starts 1
      (Record.memberVals Cat K r TL hτ code y (Record.extraValOf Cat K TL hτ code r y)) (fun _ => 1) r) :
    (valListP posProgram pdP dvP cvP memP).run z = Record.privValues Cat Ev wl K starts X slL dlL TL hτ code varOf r y := by
  rw [valListP_run, hpos, hpd, hdv, hmem, Record.privValues]
  exact valList_congr _ _ _ _ fun k hk hp => hcv k hk hp

end Prog

end SymPlGH.Paper.Section14Record
