module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreStripSites
public import SymPlGH.Even.Direct.Core.CoreListOps

/-!
# The index of the union at a left outer identity, as a program

Lemma 14.36 (the decoration clause), Lemma 14.38 (the programs of the record).

The unions of the fibres of the top labels follow the word tables of the island cores, one block of `nG + 1`
definitions per key and table, the union last (`unionBlocks`). A left outer identity at the word offset `off` reads the
union of the key of its word subdivision, the first key at the offset `off - 1` (`keyIxOf`), at its table `t`
(`unionIdxOf`; `0` at an offset of no key, `unionIdxOf_lt`); as a program of the start of the unions, the keys, the
offset and the table (`unionIdxProgram`, `unionIdxProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run ltP ltP_run)

section Index

variable {H G : Type}

/-- **The number of the first key at the offset `o`.** -/
def keyIxOf (keys : List (ℕ × H × G × ℕ)) (o : ℕ) : ℕ := (keys.map fun k => if k.1 = o then 1 else 0).idxOf 1

/-- **The index of the union at a left outer identity** at the word offset `off` and the table `t`, after the unions
start at `s`: the last definition of the block of the key at the offset `off - 1` and the table `t`, when a key has
that offset, and `0` otherwise. -/
def unionIdxOf (s : ℕ) (keys : List (ℕ × H × G × ℕ)) (nt nG off t : ℕ) : ℕ :=
  if keyIxOf keys (off - 1) < keys.length then s + (keyIxOf keys (off - 1) * nt + t) * (nG + 1) + nG else 0

/-- **At an offset of a key the index is the last definition of the block of the key and the table.** -/
theorem unionIdxOf_of_lt {s : ℕ} {keys : List (ℕ × H × G × ℕ)} {nt nG off t : ℕ}
    (h : keyIxOf keys (off - 1) < keys.length) :
    unionIdxOf s keys nt nG off t = s + (keyIxOf keys (off - 1) * nt + t) * (nG + 1) + nG := by
  simp only [unionIdxOf, h, ite_true]

/-- **The index of a union lies in the block of the unions**, below `s + |keys| · nt · (nG + 1)`, at every table
`t < nt` and every offset, when the unions start after `0`. -/
theorem unionIdxOf_lt {s : ℕ} (hs : 0 < s) (keys : List (ℕ × H × G × ℕ)) {nt : ℕ} (nG off : ℕ) {t : ℕ}
    (ht : t < nt) : unionIdxOf s keys nt nG off t < s + keys.length * nt * (nG + 1) := by
  unfold unionIdxOf
  split_ifs with h
  · have h₁ : keyIxOf keys (off - 1) * nt + t + 1 ≤ keys.length * nt := by
      have h₂ : (keyIxOf keys (off - 1) + 1) * nt ≤ keys.length * nt := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h₂
      omega
    have h₃ : (keyIxOf keys (off - 1) * nt + t + 1) * (nG + 1) ≤ keys.length * nt * (nG + 1) :=
      Nat.mul_le_mul_right _ h₁
    rw [Nat.add_mul, Nat.one_mul] at h₃
    omega
  · omega

/-- **The first key at its own offset is the key**, when no earlier key has that offset. -/
theorem keyIxOf_eq {keys : List (ℕ × H × G × ℕ)} {i : ℕ} (hi : i < keys.length)
    (hfst : ∀ j < i, (keys.getD j keys[i]).1 ≠ keys[i].1) : keyIxOf keys keys[i].1 = i := by
  unfold keyIxOf List.idxOf
  have hl : i < (keys.map fun k => if k.1 = keys[i].1 then 1 else 0).length := by simpa using hi
  rw [List.findIdx_eq hl]
  refine ⟨by simp, fun j hj => ?_⟩
  have hjk : j < keys.length := Nat.lt_trans hj hi
  have h := hfst j hj
  rw [List.getD_eq_getElem _ _ hjk] at h
  simp [h]

end Index

section Program

variable {H G : Type} [Fintype H] {I E : Type} {eI : BitEncoding I} {eE : BitEncoding E} (eG : BitEncoding G)
  (eP : Program I E eI eE) (offP tP : Program I ℕ eI NB) (sP : Program E ℕ eE NB)
  (keysProgram : Program E (List (ℕ × H × G × ℕ)) eE (listBitEncoding (stripSiteBits eG))) (nt nG : ℕ)

/-- **The index of the union at a left outer identity, as a program**: `unionIdxOf` at the start `sP`, the keys
`keysProgram`, the offset `offP` and the table `tP`. -/
def unionIdxProgram : Program I ℕ eI NB :=
  let bodyP : Program ((ℕ × H × G × ℕ) × I) ℕ (prodBitEncoding (stripSiteBits (H := H) eG) eI) NB :=
    ifProgram (equal.comp (((projectFirst _ _).comp (projectFirst _ _)).fanout
        (EvenProg.subP (offP.comp (projectSecond _ _)) (constant _ NB 1))))
      (constant _ NB 1) (constant _ NB 0)
  let ixP : Program I ℕ eI NB :=
    SymPlGH.Record.Direct.CoreProg.idxOfProgram (constant _ NB 1)
      (SymPlGH.Record.Direct.CoreProg.mapWithProgram (keysProgram.comp eP) bodyP)
  ifProgram (ltP ixP (SymPlGH.Record.Direct.CoreProg.lengthProgram (keysProgram.comp eP)))
    (EvenProg.addP (EvenProg.addP (sP.comp eP)
      (SymPlGH.Record.Direct.CoreProg.natMulProgram (EvenProg.addP (SymPlGH.Record.Direct.CoreProg.natMulProgram ixP
        (constant _ NB nt)) tP) (constant _ NB (nG + 1)))) (constant _ NB nG)) (constant _ NB 0)

/-- **The program of the index of the union reads `unionIdxOf`.** -/
theorem unionIdxProgram_run (i : I) :
    (unionIdxProgram eG eP offP tP sP keysProgram nt nG).run i =
      unionIdxOf (sP.run (eP.run i)) (keysProgram.run (eP.run i)) nt nG (offP.run i) (tP.run i) := by
  simp only [unionIdxProgram, unionIdxOf, keyIxOf, EvenProg.addP_run, SymPlGH.Record.Direct.CoreProg.natMulProgram_run,
    Program.comp_run, constant_run, SymPlGH.Record.Direct.CoreProg.idxOfProgram_run,
    SymPlGH.Record.Direct.CoreProg.mapWithProgram_run, ifProgram_run, equal_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, EvenProg.subP_run, decide_eq_true_eq, ltP_run, SymPlGH.Record.Direct.CoreProg.lengthProgram_run]
  exact if_congr Iff.rfl rfl rfl

end Program

end SymPlGH.Evaluation.Odd.Record
