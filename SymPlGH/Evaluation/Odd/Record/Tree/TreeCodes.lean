module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePhys

/-!
# Numbering the physical node and edge types

The physical node and edge types of a record are numbered by explicit arithmetic: a tag and a
payload in mixed radix, the slot permutations through a numbering `pc : R.Perms → Fin d`. The
numbering is injective, so it has a left inverse, and it gives the physical tree alphabet
(`physCodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

/-- Mixed radix is injective on the low digit range. -/
theorem mixed_inj {m a a' b b' : ℕ} (ha : a < m) (ha' : a' < m) (h : a + m * b = a' + m * b') :
    a = a' ∧ b = b' := by
  have hm : 0 < m := by omega
  have h1 : a = a' := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hm (by omega)⟩

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {d : ℕ} (pc : R.Perms → Fin d)

/-- The number of an optional letter. -/
def ocode : Option (Fin R.letters) → ℕ
  | none => 0
  | some a => a.val + 1

/-- The code of an optional letter is below the number of letters plus one. -/
theorem ocode_lt (o : Option (Fin R.letters)) : R.ocode o < R.letters + 1 := by
  cases o with
  | none => simp [ocode]
  | some a => simp [ocode, a.isLt]

/-- The code of optional letters is injective. -/
theorem ocode_inj {o o' : Option (Fin R.letters)} (h : R.ocode o = R.ocode o') : o = o' := by
  cases o <;> cases o' <;> simp_all [ocode, Fin.val_inj]

/-- A bound for the reader slots. -/
def readerBound : ℕ := ∑ a, R.readerCount a

/-- Every reader count is at most the reader bound. -/
theorem readerCount_le (a : Fin R.letters) : R.readerCount a ≤ R.readerBound :=
  Finset.single_le_sum (f := R.readerCount) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- The tag of a distributed node type. -/
def dtag : DNode R → ℕ
  | .pair => 0
  | .cupRoot => 1
  | .state _ _ => 2
  | .grow _ _ => 3
  | .cup _ _ => 4
  | .read _ _ => 5
  | .twist _ _ => 6
  | .insert _ _ => 7

/-- The payload of a distributed node type. -/
def dpay : DNode R → ℕ
  | .pair => 0
  | .cupRoot => 0
  | .state k g => k.val + R.signature.coupons * (pc g).val
  | .grow k g => k.val + R.signature.coupons * (pc g).val
  | .cup k g => k.val + R.signature.coupons * (pc g).val
  | .read a i => a.val + R.letters * i.val
  | .twist o h => R.ocode o + (R.letters + 1) * (pc h).val
  | .insert k g => k.val + R.signature.coupons * (pc g).val

/-- The number of a distributed node type. -/
def dcode (ν : DNode R) : ℕ := R.dtag ν + 8 * R.dpay pc ν

/-- The tag of a node is below eight. -/
theorem dtag_lt (ν : DNode R) : R.dtag ν < 8 := by cases ν <;> simp [dtag]

/-- For injective permutation codes, the node code is injective. -/
theorem dcode_inj (hpc : Function.Injective pc) {ν ν' : DNode R} (h : R.dcode pc ν = R.dcode pc ν') :
    ν = ν' := by
  obtain ⟨ht, hp⟩ := mixed_inj (R.dtag_lt ν) (R.dtag_lt ν') h
  have kg : ∀ (k k' : Fin R.signature.coupons) (g g' : R.Perms),
      k.val + R.signature.coupons * (pc g).val = k'.val + R.signature.coupons * (pc g').val →
      k = k' ∧ g = g' := by
    intro k k' g g' e
    obtain ⟨e1, e2⟩ := mixed_inj k.isLt k'.isLt e
    exact ⟨Fin.ext e1, hpc (Fin.ext e2)⟩
  cases ν <;> cases ν' <;> simp only [dtag, dpay] at ht hp <;> try omega
  · rfl
  · rfl
  · obtain ⟨rfl, rfl⟩ := kg _ _ _ _ hp
    rfl
  · obtain ⟨rfl, rfl⟩ := kg _ _ _ _ hp
    rfl
  · rename_i a i a' i'
    obtain ⟨e1, e2⟩ := mixed_inj a.isLt a'.isLt hp
    obtain rfl : a = a' := Fin.ext e1
    obtain rfl : i = i' := Fin.ext e2
    rfl
  · rename_i o h o' h'
    obtain ⟨e1, e2⟩ := mixed_inj (R.ocode_lt o) (R.ocode_lt o') hp
    rw [R.ocode_inj e1, hpc (Fin.ext e2)]
  · obtain ⟨rfl, rfl⟩ := kg _ _ _ _ hp
    rfl
  · obtain ⟨rfl, rfl⟩ := kg _ _ _ _ hp
    rfl


/-- Mixed-radix pairs are bounded: `a + m b < m c` for `a < m` and `b < c`. -/
theorem mixed_lt {m a b c : ℕ} (ha : a < m) (hb : b < c) : a + m * b < m * c := by
  have h : m * (b + 1) ≤ m * c := Nat.mul_le_mul_left m hb
  rw [Nat.mul_succ] at h
  omega

/-- A bound for the payloads of the distributed node types. -/
def dpayBound (d : ℕ) : ℕ :=
  R.signature.coupons * d + R.letters * R.readerBound + (R.letters + 1) * d + 1

/-- The payload of a node is below the payload bound. -/
theorem dpay_lt (ν : DNode R) : R.dpay pc ν < R.dpayBound d := by
  have kg : ∀ (k : Fin R.signature.coupons) (g : R.Perms),
      k.val + R.signature.coupons * (pc g).val < R.signature.coupons * d :=
    fun k g => mixed_lt k.isLt (pc g).isLt
  cases ν with
  | pair => simp [dpay, dpayBound]
  | cupRoot => simp [dpay, dpayBound]
  | state k g => have := kg k g; simp only [dpay, dpayBound]; omega
  | grow k g => have := kg k g; simp only [dpay, dpayBound]; omega
  | read a i =>
    have := mixed_lt a.isLt (lt_of_lt_of_le i.isLt (R.readerCount_le a))
    simp only [dpay, dpayBound]
    omega
  | twist o h =>
    have := mixed_lt (R.ocode_lt o) (pc h).isLt
    simp only [dpay, dpayBound]
    omega
  | cup k g => have := kg k g; simp only [dpay, dpayBound]; omega
  | insert k g => have := kg k g; simp only [dpay, dpayBound]; omega

/-- The node code is below eight times the payload bound. -/
theorem dcode_lt (ν : DNode R) : R.dcode pc ν < 8 * R.dpayBound d := by
  have h1 := R.dtag_lt ν
  have h2 := R.dpay_lt pc ν
  have : R.dcode pc ν < 8 * (R.dpay pc ν + 1) := by
    simp only [dcode]
    omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_left 8 h2)

/-- The tag of a physical node type. -/
def ptag : PNode R → ℕ
  | .root _ => 0
  | .inner _ _ => 1
  | .slot _ _ => 2
  | .blankJoin => 3
  | .blankEnd => 4
  | .blankLetter _ => 5

/-- The payload of a physical node type. -/
def ppay : PNode R → ℕ
  | .root s => s.toNat
  | .inner s ν => s.toNat + 2 * R.dcode pc ν
  | .slot s o => s.toNat + 2 * R.ocode o
  | .blankJoin => 0
  | .blankEnd => 0
  | .blankLetter a => a.val

/-- **The number of a physical node type.** -/
def pcode (p : PNode R) : ℕ := R.ptag p + 6 * R.ppay pc p

/-- A bound for the payloads of the physical node types. -/
def ppayBound (d : ℕ) : ℕ := 2 * (8 * R.dpayBound d) + 2 * (R.letters + 1) + R.letters + 1

/-- The tag of a physical node is below six. -/
theorem ptag_lt (p : PNode R) : R.ptag p < 6 := by cases p <;> simp [ptag]

/-- The payload of a physical node is below the payload bound. -/
theorem ppay_lt (p : PNode R) : R.ppay pc p < R.ppayBound d := by
  cases p with
  | root s => cases s <;> simp [ppay, ppayBound]
  | inner s ν =>
    have := R.dcode_lt pc ν
    have hs : s.toNat < 2 := by cases s <;> simp
    simp only [ppay, ppayBound]
    omega
  | slot s o =>
    have := R.ocode_lt o
    have hs : s.toNat < 2 := by cases s <;> simp
    simp only [ppay, ppayBound]
    omega
  | blankJoin => simp [ppay, ppayBound]
  | blankEnd => simp [ppay, ppayBound]
  | blankLetter a => have := a.isLt; simp only [ppay, ppayBound]; omega

/-- The physical node code is below six times the payload bound. -/
theorem pcode_lt (p : PNode R) : R.pcode pc p < 6 * R.ppayBound d := by
  have h1 := R.ptag_lt p
  have h2 := R.ppay_lt pc p
  have : R.pcode pc p < 6 * (R.ppay pc p + 1) := by
    simp only [pcode]
    omega
  exact lt_of_lt_of_le this (Nat.mul_le_mul_left 6 h2)

/-- `s + 2 a` determines `s` and `a`. -/
theorem toNat_inj {s s' : Bool} {a a' : ℕ} (h : s.toNat + 2 * a = s'.toNat + 2 * a') :
    s = s' ∧ a = a' := by
  have hs : s.toNat < 2 := by cases s <;> simp
  have hs' : s'.toNat < 2 := by cases s' <;> simp
  obtain ⟨e1, e2⟩ := mixed_inj hs hs' h
  exact ⟨by cases s <;> cases s' <;> simp_all, e2⟩

/-- For injective permutation codes, the physical node code is injective. -/
theorem pcode_inj (hpc : Function.Injective pc) {p p' : PNode R} (h : R.pcode pc p = R.pcode pc p') :
    p = p' := by
  obtain ⟨ht, hp⟩ := mixed_inj (R.ptag_lt p) (R.ptag_lt p') h
  cases p <;> cases p' <;> simp only [ptag, ppay] at ht hp <;> try omega
  · rename_i s s'
    cases s <;> cases s' <;> simp_all
  · obtain ⟨rfl, e⟩ := toNat_inj hp
    rw [R.dcode_inj pc hpc e]
  · obtain ⟨rfl, e⟩ := toNat_inj hp
    rw [R.ocode_inj e]
  · rfl
  · rfl
  · rw [Fin.ext hp]

/-- The number of a physical edge type. -/
def ecode : PEdge R → ℕ
  | .root => 0
  | .aug none => 1
  | .aug (some o) => 2 + R.ocode o

/-- The edge code is below the number of letters plus three. -/
theorem ecode_lt (e : PEdge R) : R.ecode e < R.letters + 3 := by
  rcases e with _ | _ | o
  · simp [ecode]
  · simp [ecode]
  · have := R.ocode_lt o; simp only [ecode]; omega

/-- The edge code is injective. -/
theorem ecode_inj {e e' : PEdge R} (h : R.ecode e = R.ecode e') : e = e' := by
  rcases e with _ | _ | o <;> rcases e' with _ | _ | o' <;> simp only [ecode] at h <;> try omega
  · rfl
  · rfl
  · rw [R.ocode_inj (by omega : R.ocode o = R.ocode o')]

instance : Nonempty (PNode R) := ⟨.blankEnd⟩

instance : Nonempty (PEdge R) := ⟨.root⟩

/-- **The numbering of the physical node and edge types** through the numbering `pc` of the slot
permutations. -/
def physCodes (hpc : Function.Injective pc) : R.PhysCodes where
  nodes := 6 * R.ppayBound d
  enc p := ⟨R.pcode pc p, R.pcode_lt pc p⟩
  dec := Function.invFun fun p => (⟨R.pcode pc p, R.pcode_lt pc p⟩ : Fin (6 * R.ppayBound d))
  dec_enc := Function.leftInverse_invFun (f := fun p => (⟨R.pcode pc p, R.pcode_lt pc p⟩ :
    Fin (6 * R.ppayBound d))) fun _ _ e => R.pcode_inj pc hpc (Fin.val_eq_of_eq e)
  edges := R.letters + 3
  encE e := ⟨R.ecode e, R.ecode_lt e⟩
  decE := Function.invFun fun e => (⟨R.ecode e, R.ecode_lt e⟩ : Fin (R.letters + 3))
  decE_encE := Function.leftInverse_invFun (f := fun e => (⟨R.ecode e, R.ecode_lt e⟩ :
    Fin (R.letters + 3))) fun _ _ h => R.ecode_inj (Fin.val_eq_of_eq h)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
