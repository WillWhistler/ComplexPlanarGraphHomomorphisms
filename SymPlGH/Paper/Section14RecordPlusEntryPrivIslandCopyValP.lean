module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandValP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoCopyBaseP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoStripsP

/-!
# The values of the decorations of the copies, address by address, as a program (Section 14.10, Step
'decorations'; Lemma 14.37)

An address is the letter `k` of the copy at `b` exactly when it is `b + 2k + 1` (`find?_copyLetter_range`). So the value
of the decoration at an address of the copies (`Record.privCopyVal`) is the value of the letter of the first copy
holding it, `1` elsewhere, and it is a program from a program of the values of the letters of the copies
(`privCopyValP`, `privCopyValP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB RB ifProgram ifProgram_run andP andP_run optCase optCase_run)
open SymPlGH.Record.Direct.CoreProg (entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run flatMapWithProgram
  flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run leP leP_run ltP ltP_run subP subP_run addP addP_run
  singleProgram singleProgram_run)

/-- **The letter of a copy at an address**: the address `h` is the letter `k` of the copy at `b` of `n` letters
exactly when `h = b + 2k + 1` with `k < n`. -/
theorem find?_copyLetter_range (b n h : ℕ) :
    (List.range n).find? (fun k => copyLetter b k == h) =
      if b + 1 ≤ h ∧ (h - b - 1) % 2 = 0 ∧ (h - b - 1) / 2 < n then some ((h - b - 1) / 2) else none := by
  split_ifs with hc
  · rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [copyLetter]; omega, (h - b - 1) / 2, by simpa using hc.2.2, by simp, fun j hj => ?_⟩
    simp [copyLetter]; omega
  · rw [List.find?_eq_none]
    intro k hk
    simp only [List.mem_range] at hk
    simp only [copyLetter, beq_iff_eq]
    omega

theorem findSome?_eq_head_flatMap {α β : Type} (f : α → Option β) :
    ∀ l : List α, l.findSome? f = (l.flatMap fun a => (f a).toList).head?
  | [] => rfl
  | a :: l => by
      rw [List.findSome?_cons, List.flatMap_cons]
      cases f a with
      | some b => rfl
      | none => simpa using findSome?_eq_head_flatMap f l

section Prog

variable {V : Type} [Group V] [Fintype V] {Z : Type} {eZ : BitEncoding Z}
  (csP : Program Z (List (ℕ × Word)) eZ CsB) (bP : Program Z ℕ eZ NB)
  (ivProgram : Program ((ℕ × ℕ) × Z) V (prodBitEncoding (prodBitEncoding NB NB) eZ) (valB V)) (hP : Program Z ℕ eZ NB)

/-- **The value of the decoration at an address of the copies**, as a program from the values `ivProgram` of the letters
of the copies. -/
def copyValP : Program Z V eZ (valB V) :=
  let cw : Program ((ℕ × Word) × Z) (ℕ × Word) _ CwB := entProgram CwB
  let off := (projectFirst NB RB).comp cw
  let base := copyBaseP (inProgram csP) (inProgram bP) off
  let h := inProgram hP
  let m := subP (subP h base) (natProgram 1)
  let kk : Program ((ℕ × Word) × Z) ℕ _ NB :=
    (projectFirst NB NB).comp (naturalDivMod.comp (m.fanout (natProgram 2)))
  let rr : Program ((ℕ × Word) × Z) ℕ _ NB := (projectSecond NB NB).comp (naturalDivMod.comp (m.fanout (natProgram 2)))
  let cond := andP (leP (addP base (natProgram 1)) h) (andP (isNatProgram rr 0) (ltP kk (lengthProgram ((projectSecond NB RB).comp cw))))
  (optionGetD (valB V) 1).comp (headOptP (flatMapWithProgram csP
    (ifProgram cond (singleProgram (ivProgram.comp ((off.fanout kk).fanout (projectSecond _ _)))) (constant _ _ []))))

theorem copyValP_run (z : Z) (val : ℕ → ℕ → V)
    (hiv : ∀ cw ∈ csP.run z, ∀ k < cw.2.length, ivProgram.run ((cw.1, k), z) = val cw.1 k) :
    (copyValP csP bP ivProgram hP).run z =
      ((csP.run z).findSome? fun cw =>
        ((List.range cw.2.length).find? fun k =>
          copyLetter (copyBase (bP.run z) (csP.run z) cw.1) k == hP.run z).map (val cw.1)).getD 1 := by
  rw [findSome?_eq_head_flatMap]
  simp only [copyValP, Program.comp_run, optionGetD_run, headOptP_run, flatMapWithProgram_run]
  congr 2
  apply List.flatMap_congr
  intro cw hcw
  rw [find?_copyLetter_range]
  simp only [ifProgram_run, andP_run, leP_run, addP_run, copyBaseP_run, inProgram_run, natProgram_run, isNatProgram_run, ltP_run,
    lengthProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, entProgram_run, naturalDivMod_run, subP_run,
    singleProgram_run, constant_run, Program.fanout_run]
  split_ifs with h1 h2 h2
  · rw [hiv cw hcw _ (by simp at h1; omega)]; rfl
  · simp at h1; omega
  · simp at h1; omega
  · rfl

/-- **The value of the decoration at an address of the copies and the strip nodes**, as a program: at the decoration
node of a strip the value `memP` of the strip, else the value of the letter of a copy (`copyValP`). -/
def privCopyValP {V : Type} [Group V] [Fintype V] {Z : Type} {eZ : BitEncoding Z}
    (ssP : Program Z (List (ℕ × (ℕ × Bool))) eZ (listBitEncoding SsB)) (sbP : Program Z ℕ eZ NB)
    (memP : Program ((ℕ × (ℕ × Bool)) × Z) V (prodBitEncoding SsB eZ) (valB V))
    (csP : Program Z (List (ℕ × Word)) eZ CsB) (bP : Program Z ℕ eZ NB)
    (ivProgram : Program ((ℕ × ℕ) × Z) V (prodBitEncoding (prodBitEncoding NB NB) eZ) (valB V)) (hP : Program Z ℕ eZ NB) :
    Program Z V eZ (valB V) :=
  optCase (findP ssP (eqNatV (stripAddrP (inProgram ssP) (inProgram sbP) ((projectFirst NB PB).comp (entProgram SsB))) (inProgram hP))
      (0, (0, false))) (0, (0, false)) memP (copyValP csP bP ivProgram hP)

/-- **The program prints the values of the decorations of the copies and the strip nodes of a record**, when its parts
print the strip entries, the base of the strip nodes, the member factors of the strips, the leaf entries, the length of
the decorated program `Record.privP0` and the values of the letters of the copies. -/
theorem privCopyValP_run {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word)
    (K : RecordKit) (starts : ℕ → ℕ → ℕ → Bool) (X : CompressedExpansion P.R.signature) (slL dlL : ℕ → Bool)
    {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
    (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
    {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
    {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (varOf : ℕ → ℕ) {Z : Type} {eZ : BitEncoding Z}
    (ssP : Program Z (List (ℕ × (ℕ × Bool))) eZ (listBitEncoding SsB)) (sbP : Program Z ℕ eZ NB)
    (memP : Program ((ℕ × (ℕ × Bool)) × Z) (RT.Perms ⋊[actHom hτ.act hτ.mul] G) (prodBitEncoding SsB eZ)
      (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G)))
    (csP : Program Z (List (ℕ × Word)) eZ CsB) (bP : Program Z ℕ eZ NB)
    (ivProgram : Program ((ℕ × ℕ) × Z) (RT.Perms ⋊[actHom hτ.act hτ.mul] G) (prodBitEncoding (prodBitEncoding NB NB) eZ)
      (valB (RT.Perms ⋊[actHom hτ.act hτ.mul] G))) (hP : Program Z ℕ eZ NB) (z : Z) (r : Record) (y : List (Fin d))
    (startVal : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] G)
    (hss : ssP.run z = Record.privStripCores Cat Ev K starts slL r)
    (hsb : sbP.run z = Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
    (hmem : ∀ cw ∈ Record.privStripCores Cat Ev K starts slL r,
      memP.run (cw, z) = Record.privStripMember Cat Ev K starts slL TL hτ code r y cw.1)
    (hcs : csP.run z = Record.privCores Cat Ev K starts slL dlL r)
    (hb : bP.run z = (Record.privP0 Cat Ev wl K starts varOf r).length)
    (hiv : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      ivProgram.run ((cw.1, k), z) = Record.privIslVal Cat Ev wl K starts X slL dlL TL hτ code r y startVal cw.1 k) :
    (privCopyValP ssP sbP memP csP bP ivProgram hP).run z =
      Record.privCopyVal Cat Ev wl K starts X slL dlL TL hτ code varOf r y startVal (hP.run z) := by
  have hf : ((ssP.run z).find? fun a =>
      (eqNatV (stripAddrP (inProgram ssP) (inProgram sbP) ((projectFirst NB PB).comp (entProgram SsB))) (inProgram hP)).run (a, z)) =
      (Record.privStripCores Cat Ev K starts slL r).find? fun cw =>
        stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
          (Record.privStripCores Cat Ev K starts slL r) cw.1 == hP.run z := by
    rw [hss]
    congr 1
    funext a
    simp only [eqNatV_run, stripAddrP_run, inProgram_run, Program.comp_run, projectFirst_run, entProgram_run, hss, hsb]
    rw [Bool.eq_iff_iff]
    simp
  unfold privCopyValP Record.privCopyVal
  rw [optCase_run, findP_run, hf]
  cases hfe : (Record.privStripCores Cat Ev K starts slL r).find? (fun cw =>
      stripAddr (Record.privStripBase Cat Ev wl K starts slL dlL varOf r)
        (Record.privStripCores Cat Ev K starts slL r) cw.1 == hP.run z) with
  | some cw => exact hmem cw (List.mem_of_find?_eq_some hfe)
  | none =>
      dsimp only
      rw [copyValP_run csP bP ivProgram hP z _ (by rw [hcs]; exact hiv), hcs, hb]
      congr 1
      apply findSome?_congr_mem
      intro cw hcw
      rw [privCopyBase_leaf Cat Ev wl K starts slL dlL varOf r hcw]

end Prog

end SymPlGH.Paper.Section14Record
