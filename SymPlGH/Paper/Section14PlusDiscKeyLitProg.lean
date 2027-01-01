module

public import SymPlGH.Paper.Section14PlusDiscKeyRotToks
public import SymPlGH.Paper.Section14RecordPlusDecoProgramEvents

/-!
# The tokens of the keys of a local tensor with its legs, as programs (Lemma 14.36)

The tokens of the keys of the legs of a word are read letter by letter, the test of the legs by a program
(`legKeyToks_eq`, `legKeyToksP`); with the token of the local tensor between its source and its target they are the
tokens of the keys of a local tensor with its legs (`occKeyToksP`). Tokens of keys with given entries are printed by
`dkTokP`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  natProgram natProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram
  lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run addP addP_run)

/-! ## The keys of the legs of a word, letter by letter -/

theorem legKeyToks_eq (has : ℕ → ℕ → ℕ → Letter → Bool) (i j : ℕ) : ∀ (offset : ℕ) (w : Word),
    legKeyToks has i j offset w = (w.mapIdx fun k a => (k, a)).flatMap fun p =>
      if has i j (offset + p.1) p.2 then [keyTok (.leg i j (offset + p.1) 0)] else []
  | _, [] => rfl
  | offset, a :: rest => by
      rw [legKeyToks, legKeyToks_eq has i j (offset + 1) rest, List.mapIdx_cons, List.flatMap_cons]
      congr 1
      rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
      simp only [List.flatMap_map]
      apply List.flatMap_congr
      intro p _
      simp only [Nat.add_assoc, Nat.add_comm 1 p.2]

/-! ## The programs -/

/-- The encoding of the address of a leg: the node, the local tensor, the leg and the letter. -/
abbrev LegQB : BitEncoding (ℕ × (ℕ × (ℕ × Letter))) := prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))

section Prog

variable {Z : Type} {eZ : BitEncoding Z}

/-- **A token with given entries**: `(k, a, (b, s), (c, t))`. -/
def dkTokP (k : ℕ) (aZ bZ : Program Z ℕ eZ NB) (s : Bool) (cZ : Program Z ℕ eZ NB) (t : Bool) :
    Program Z CToken eZ ctokenBits :=
  (constant eZ NB k).fanout (aZ.fanout ((bZ.fanout (constant eZ BB s)).fanout (cZ.fanout (constant eZ BB t))))

@[simp] theorem dkTokP_run (k : ℕ) (aZ bZ : Program Z ℕ eZ NB) (s : Bool) (cZ : Program Z ℕ eZ NB) (t : Bool)
    (z : Z) : (dkTokP k aZ bZ s cZ t).run z = (k, aZ.run z, (bZ.run z, s), (cZ.run z, t)) := by
  simp [dkTokP, constant_run]

variable (hasZ : Program ((ℕ × (ℕ × (ℕ × Letter))) × Z) Bool (prodBitEncoding LegQB eZ) BB)
  (iZ jZ : Program Z ℕ eZ NB)

/-- **The tokens of the keys of the legs of a word**, from the leg `offZ` on, the test of the legs by `hasZ`. -/
def legKeyToksP (offZ : Program Z ℕ eZ NB) (wZ : Program Z Word eZ WB) : Program Z (List CToken) eZ TB :=
  let z : Program ((ℕ × Letter) × Z) Z (prodBitEncoding (prodBitEncoding NB PB) eZ) eZ := projectSecond _ eZ
  let ent := entProgram (eI := eZ) (prodBitEncoding NB PB)
  let i' := iZ.comp z
  let j' := jZ.comp z
  let o := addP (offZ.comp z) ((projectFirst NB PB).comp ent)
  flatMapWithProgram (enumProgram wZ)
    (ifProgram (hasZ.comp ((i'.fanout (j'.fanout (o.fanout ((projectSecond NB PB).comp ent)))).fanout z))
      (singleProgram (dkTokP 1 i' j' false o false)) (constant _ TB []))

theorem legKeyToksP_run (has : Z → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ i j o a z, hasZ.run ((i, (j, (o, a))), z) = has z i j o a) (offZ : Program Z ℕ eZ NB)
    (wZ : Program Z Word eZ WB) (z : Z) :
    (legKeyToksP hasZ iZ jZ offZ wZ).run z = legKeyToks (has z) (iZ.run z) (jZ.run z) (offZ.run z) (wZ.run z) := by
  rw [legKeyToks_eq]
  simp only [legKeyToksP, flatMapWithProgram_run, enumProgram_run]
  apply List.flatMap_congr
  intro p _
  simp [ifProgram_run, hh, keyTok, constant_run]

/-- **The tokens of the keys of a local tensor with its legs.** -/
def occKeyToksP (uZ vZ : Program Z Word eZ WB) : Program Z (List CToken) eZ TB :=
  appP (appP (legKeyToksP hasZ iZ jZ (constant eZ NB 0) uZ)
      (singleProgram (dkTokP 0 iZ jZ false (constant eZ NB 0) false)))
    (legKeyToksP hasZ iZ jZ (lengthProgram uZ) vZ)

theorem occKeyToksP_run (has : Z → ℕ → ℕ → ℕ → Letter → Bool)
    (hh : ∀ i j o a z, hasZ.run ((i, (j, (o, a))), z) = has z i j o a) (uZ vZ : Program Z Word eZ WB) (z : Z) :
    (occKeyToksP hasZ iZ jZ uZ vZ).run z = occKeyToks (has z) (iZ.run z) (jZ.run z) (uZ.run z) (vZ.run z) := by
  simp only [occKeyToksP, appP_run, singleProgram_run, legKeyToksP_run hasZ iZ jZ has hh, occKeyToks]
  simp [keyTok, constant_run, lengthProgram_run]

end Prog

end SymPlGH.Paper.Section14Record
