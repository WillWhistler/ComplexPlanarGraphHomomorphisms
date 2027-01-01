module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralPhys
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeCodes

/-!
# Numberings of the physical node types with a dictionary

See Section 15 (Theorem 15.20, Step 7).

Through a numbering `pc` of the slot permutations and a numbering `dc` of the entries of a dictionary, the node types
with a dictionary are numbered (`xncode`), and so are the physical node types (`xpcode`); both numberings are
injective for injective `pc` and `dc` and bounded, which gives the numberings of the physical node and edge types
(`xphysCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {D : R.NodeDict} {d m : ℕ} (pc : R.Perms → Fin d)
  (dc : D.idx → Fin m)

/-- **The number of a node type with a dictionary.** -/
def xncode : XNode R D → ℕ
  | .base ν => 3 * R.dcode pc ν
  | .state j => 1 + 3 * (dc j).val
  | .insert j => 2 + 3 * (dc j).val

/-- A bound for the numbers of the node types with a dictionary. -/
def xnBound (d m : ℕ) : ℕ := 3 * (8 * R.dpayBound d + m)

/-- The number of a node type is below the bound. -/
theorem xncode_lt (ν : XNode R D) : R.xncode pc dc ν < R.xnBound d m := by
  cases ν with
  | base ν => have := R.dcode_lt pc ν; simp only [xncode, xnBound]; omega
  | state j => have := (dc j).isLt; simp only [xncode, xnBound]; omega
  | insert j => have := (dc j).isLt; simp only [xncode, xnBound]; omega

/-- For injective numberings, the number of a node type is injective. -/
theorem xncode_inj (hpc : Function.Injective pc) (hdc : Function.Injective dc) {ν ν' : XNode R D}
    (h : R.xncode pc dc ν = R.xncode pc dc ν') : ν = ν' := by
  cases ν <;> cases ν' <;> simp only [xncode] at h <;> try omega
  · rename_i a b
    rw [R.dcode_inj pc hpc (show R.dcode pc a = R.dcode pc b by omega)]
  · rename_i a b
    rw [hdc (Fin.ext (show (dc a).val = (dc b).val by omega))]
  · rename_i a b
    rw [hdc (Fin.ext (show (dc a).val = (dc b).val by omega))]

/-- The tag of a physical node type with a dictionary. -/
def xptag : XPNode R D → ℕ
  | .root _ => 0
  | .inner _ _ => 1
  | .slot _ _ => 2
  | .blankJoin => 3
  | .blankEnd => 4
  | .blankLetter _ => 5

/-- The payload of a physical node type with a dictionary. -/
def xppay : XPNode R D → ℕ
  | .root s => s.toNat
  | .inner s ν => s.toNat + 2 * R.xncode pc dc ν
  | .slot s o => s.toNat + 2 * R.ocode o
  | .blankJoin => 0
  | .blankEnd => 0
  | .blankLetter a => a.val

/-- **The number of a physical node type with a dictionary.** -/
def xpcode (p : XPNode R D) : ℕ := R.xptag p + 6 * R.xppay pc dc p

/-- A bound for the payloads of the physical node types with a dictionary. -/
def xppayBound (d m : ℕ) : ℕ := 2 * R.xnBound d m + 2 * (R.letters + 1) + R.letters + 1

/-- The tag of a physical node is below six. -/
theorem xptag_lt (p : XPNode R D) : R.xptag p < 6 := by cases p <;> simp [xptag]

/-- The payload of a physical node is below the payload bound. -/
theorem xppay_lt (p : XPNode R D) : R.xppay pc dc p < R.xppayBound d m := by
  cases p with
  | root s => cases s <;> simp [xppay, xppayBound]
  | inner s ν =>
    have := R.xncode_lt pc dc ν
    have hs : s.toNat < 2 := by cases s <;> simp
    simp only [xppay, xppayBound]
    omega
  | slot s o =>
    have := R.ocode_lt o
    have hs : s.toNat < 2 := by cases s <;> simp
    simp only [xppay, xppayBound]
    omega
  | blankJoin => simp [xppay, xppayBound]
  | blankEnd => simp [xppay, xppayBound]
  | blankLetter a => have := a.isLt; simp only [xppay, xppayBound]; omega

/-- The physical node code is below six times the payload bound. -/
theorem xpcode_lt (p : XPNode R D) : R.xpcode pc dc p < 6 * R.xppayBound d m := by
  have h1 := R.xptag_lt p
  have h2 := R.xppay_lt pc dc p
  have : R.xpcode pc dc p < 6 * (R.xppay pc dc p + 1) := by
    simp only [xpcode]
    omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_left 6 h2)

/-- For injective numberings, the physical node code is injective. -/
theorem xpcode_inj (hpc : Function.Injective pc) (hdc : Function.Injective dc) {p p' : XPNode R D}
    (h : R.xpcode pc dc p = R.xpcode pc dc p') : p = p' := by
  obtain ⟨ht, hp⟩ := mixed_inj (R.xptag_lt p) (R.xptag_lt p') h
  cases p <;> cases p' <;> simp only [xptag, xppay] at ht hp <;> try omega
  · rename_i s s'
    cases s <;> cases s' <;> simp_all
  · obtain ⟨rfl, e⟩ := toNat_inj hp
    rw [R.xncode_inj pc dc hpc hdc e]
  · obtain ⟨rfl, e⟩ := toNat_inj hp
    rw [R.ocode_inj e]
  · rfl
  · rfl
  · rw [Fin.ext hp]

instance : Nonempty (XPNode R D) := ⟨.blankEnd⟩

/-- **The numbering of the physical node and edge types with a dictionary** through the numberings `pc` of the slot
permutations and `dc` of the entries. -/
def xphysCodes (hpc : Function.Injective pc) (hdc : Function.Injective dc) : R.XPhysCodes D where
  nodes := 6 * R.xppayBound d m
  enc p := ⟨R.xpcode pc dc p, R.xpcode_lt pc dc p⟩
  dec := Function.invFun fun p => (⟨R.xpcode pc dc p, R.xpcode_lt pc dc p⟩ : Fin (6 * R.xppayBound d m))
  dec_enc := Function.leftInverse_invFun (f := fun p => (⟨R.xpcode pc dc p, R.xpcode_lt pc dc p⟩ :
    Fin (6 * R.xppayBound d m))) fun _ _ e => R.xpcode_inj pc dc hpc hdc (Fin.val_eq_of_eq e)
  edges := R.letters + 3
  encE e := ⟨R.ecode e, R.ecode_lt e⟩
  decE := Function.invFun fun e => (⟨R.ecode e, R.ecode_lt e⟩ : Fin (R.letters + 3))
  decE_encE := Function.leftInverse_invFun (f := fun e => (⟨R.ecode e, R.ecode_lt e⟩ :
    Fin (R.letters + 3))) fun _ _ h => R.ecode_inj (Fin.val_eq_of_eq h)

/-- The numbering of the physical node types is the physical node code. -/
theorem xphysCodes_enc (hpc : Function.Injective pc) (hdc : Function.Injective dc) (p : XPNode R D) :
    ((R.xphysCodes pc dc hpc hdc).enc p).val = R.xpcode pc dc p := rfl

/-- The numbers of the physical node types are positive in number. -/
theorem xphysCodes_nodes_pos (hpc : Function.Injective pc) (hdc : Function.Injective dc) :
    0 < (R.xphysCodes pc dc hpc hdc).nodes :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (R.xpcode_lt pc dc (.blankEnd : XPNode R D))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
