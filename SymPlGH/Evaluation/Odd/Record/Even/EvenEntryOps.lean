module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Evaluation.Odd.Record.Even.EvenMemoBits
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FixedProgramTable
public import SymPlGH.Complexity.Structured.FiniteProgramSelection
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# The entry operations of the even evaluator as programs

Lemma 14.37. An entry of the even evaluator is undefined, zero, or a ledger with a
representative of a line (`EvenTables.Entry`); a column is an entry for every block. The composite step, the tensor
step and the root step (`EvenTables.compE`, `tensE`, `rootE`) read the finite tables of the lines and multiply ledgers,
so they are programs given a program multiplying ledgers (`LedgerOps`): `compEP`, `tensEP`, `rootEP`. A column is
kept as a finite table (`colBits`), computed one program per block (`colTableProgram`) and read at a computed block
(`colGetProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run optCase optCase_run)

/-- **The ledgers as data of programs**: an encoding, a program multiplying two ledgers, and a weight (the bit
length of the largest exponent) that grows by at most one under a product and bounds the encoded size linearly. -/
structure LedgerOps (Λ : Type) [CommGroup Λ] where
  bits : BitEncoding Λ
  mulP : Program (Λ × Λ) Λ (prodBitEncoding bits bits) bits
  mul_run : ∀ a b, mulP.run (a, b) = a * b
  wt : Λ → ℕ
  wt_mul : ∀ a b, wt (a * b) ≤ max (wt a) (wt b) + 1
  wt_le : ∀ a, wt a ≤ bits.size a
  sizeK : ℕ
  size_le : ∀ a, bits.size a ≤ sizeK * (wt a + 1)

/-! ## Optional optional values -/

section OBind

variable {A B : Type}

/-- The bind of an entry: undefined stays undefined, zero stays zero, a value is continued. -/
def obind (x : Option (Option A)) (k : A → Option (Option B)) : Option (Option B) :=
  x.bind fun x' => x'.elim (some none) k

/-- Binding `none` gives `none`. -/
@[simp] theorem obind_none (k : A → Option (Option B)) : obind none k = none := rfl
/-- Binding `some none` gives `some none`. -/
@[simp] theorem obind_zero (k : A → Option (Option B)) : obind (some none) k = some none := rfl
/-- Binding `some (some a)` applies the continuation to `a`. -/
@[simp] theorem obind_some (a : A) (k : A → Option (Option B)) : obind (some (some a)) k = k a := rfl

variable {I : Type} {eI : BitEncoding I} {eA : BitEncoding A} {eB : BitEncoding B}

open Classical in
/-- **The bind of an entry as a program**, the continuation reading the value with the input. -/
def obindProgram (x : Program I (Option (Option A)) eI (optionBitEncoding (optionBitEncoding eA)))
    (k : Program (A × I) (Option (Option B)) (prodBitEncoding eA eI) (optionBitEncoding (optionBitEncoding eB))) :
    Program I (Option (Option B)) eI (optionBitEncoding (optionBitEncoding eB)) :=
  if h : Nonempty A then
    optCase x none
      (optCase (projectFirst (optionBitEncoding eA) eI) (Classical.choice h)
        (k.comp ((projectFirst eA _).fanout ((projectSecond (optionBitEncoding eA) eI).comp
          (projectSecond eA (prodBitEncoding (optionBitEncoding eA) eI)))))
        (constant _ _ (some none)))
      (constant _ _ none)
  else
    optCase x none (constant _ _ (some none)) (constant _ _ none)

/-- The bind program computes the bind of its two programs. -/
theorem obindProgram_run (x : Program I (Option (Option A)) eI (optionBitEncoding (optionBitEncoding eA)))
    (k : Program (A × I) (Option (Option B)) (prodBitEncoding eA eI) (optionBitEncoding (optionBitEncoding eB)))
    (i : I) : (obindProgram x k).run i = obind (x.run i) fun a => k.run (a, i) := by
  unfold obindProgram
  split_ifs with h
  · rw [optCase_run]
    rcases x.run i with _ | _ | a
    · rfl
    · simp only [optCase_run, projectFirst_run, constant_run, obind_zero]
    · simp only [optCase_run, projectFirst_run, Program.comp_run, Program.fanout_run, projectSecond_run,
        obind_some]
  · rw [optCase_run]
    rcases x.run i with _ | _ | a
    · rfl
    · rfl
    · exact absurd ⟨a⟩ h

end OBind

/-! ## Columns -/

section Columns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The encoding of the entries of the tables `T`. -/
abbrev eBits : BitEncoding T.Entry :=
  optionBitEncoding (optionBitEncoding (prodBitEncoding LB.bits (finBitEncoding T.n)))

/-- The encoding of a column: one entry for every block. -/
abbrev colBits : BitEncoding (Fin M.blocks → T.Entry) := finitePiBitEncoding fun _ => eBits T LB

variable {I : Type} {eI : BitEncoding I}

/-- **A column computed one program per block.** -/
def colTableProgram (f : Fin M.blocks → Program I T.Entry eI (eBits T LB)) : Program I (Fin M.blocks → T.Entry) eI (colBits T LB) :=
  tableFixedPrograms eI (eBits T LB) f

/-- The column table program returns the column of entries computed by the programs. -/
@[simp] theorem colTableProgram_run (f : Fin M.blocks → Program I T.Entry eI (eBits T LB)) (i : I) :
    (colTableProgram T LB f).run i = fun c => (f c).run i := rfl

/-- **A column read at a block.** -/
def colGetProgram : Program (Fin M.blocks × (Fin M.blocks → T.Entry)) T.Entry
    (prodBitEncoding (finBitEncoding M.blocks) (colBits T LB)) (eBits T LB) :=
  selectFiniteProgram (finBitEncoding M.blocks) (colBits T LB) (eBits T LB)
    (fun c => finitePiGet (fun _ => eBits T LB) c) none

/-- The column lookup program returns the entry of a column at `c`. -/
@[simp] theorem colGetProgram_run (c : Fin M.blocks) (y : Fin M.blocks → T.Entry) : (colGetProgram T LB).run (c, y) = y c := by
  simp [colGetProgram]

end Columns

/-! ## The composite, tensor and root steps -/

section Steps

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The encoding of a ledger with a representative. -/
abbrev lrBits : BitEncoding (Λ × Fin T.n) := prodBitEncoding LB.bits (finBitEncoding T.n)

/-- The composite entry as a bind through the output column. -/
theorem compE_eq (x : T.Entry) (y : Fin M.blocks → T.Entry) :
    T.compE x y = obind x fun a => obind (y (T.outCol a.2)) fun b => obind (T.comp a.2 b.2) fun c =>
      some (some (a.1 * b.1 * c.1, c.2)) := by
  rcases x with _ | _ | ⟨g₁, r⟩
  · rfl
  · rfl
  · simp only [EvenTables.compE, obind_some]
    rcases y (T.outCol r) with _ | _ | ⟨g₂, r'⟩
    · rfl
    · rfl
    · simp only [obind_some]
      rcases T.comp r r' with _ | _ | ⟨g₃, r''⟩ <;> rfl

/-- The tensor entry is the bind of the right entry, the left entry at its input block and the
    tensor table. -/
theorem tensE_eq (x : Fin M.blocks → T.Entry) (y : T.Entry) :
    T.tensE x y = obind y fun b => obind (x (T.inBlock b.2)) fun a => obind (T.tens (T.inBlock b.2) a.2 b.2) fun c =>
      some (some (a.1 * b.1 * c.1, c.2)) := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · rfl
  · rfl
  · simp only [EvenTables.tensE, obind_some]
    rcases x (T.inBlock r') with _ | _ | ⟨g₁, r⟩
    · rfl
    · rfl
    · simp only [obind_some]
      rcases T.tens (T.inBlock r') r r' with _ | _ | ⟨g₃, r''⟩ <;> rfl

/-- The root entry is the bind of the entry with the root table, multiplying the twists. -/
theorem rootE_eq (c : Fin M.blocks) (x : T.Entry) :
    T.rootE c x = obind x fun a => obind (T.root c a.2) fun g => some (some (a.1 * g)) := by
  rcases x with _ | _ | ⟨g, r⟩
  · rfl
  · rfl
  · simp only [EvenTables.rootE, obind_some]
    rcases T.root c r with _ | _ | g' <;> rfl

/-- The product of three ledgers with a representative, as a program. -/
def mul3Program {I : Type} {eI : BitEncoding I} (a b c : Program I Λ eI LB.bits) : Program I Λ eI LB.bits :=
  LB.mulP.comp ((LB.mulP.comp (a.fanout b)).fanout c)

/-- The triple product program computes `a b c`. -/
@[simp] theorem mul3Program_run {I : Type} {eI : BitEncoding I} (a b c : Program I Λ eI LB.bits) (i : I) :
    (mul3Program LB a b c).run i = a.run i * b.run i * c.run i := by
  simp [mul3Program, LB.mul_run]

/-- The value `some (some (g, r))` of an entry as a program. -/
def someSomeProgram {I : Type} {eI : BitEncoding I} (g : Program I Λ eI LB.bits) (r : Program I (Fin T.n) eI (finBitEncoding T.n)) :
    Program I T.Entry eI (eBits T LB) :=
  (optionSome (optionBitEncoding (lrBits T LB))).comp ((optionSome (lrBits T LB)).comp (g.fanout r))

/-- The program `someSomeProgram` returns `some (some (g, r))` from the runs of `g` and `r`. -/
@[simp] theorem someSomeProgram_run {I : Type} {eI : BitEncoding I} (g : Program I Λ eI LB.bits)
    (r : Program I (Fin T.n) eI (finBitEncoding T.n)) (i : I) :
    (someSomeProgram T LB g r).run i = some (some (g.run i, r.run i)) := by
  simp [someSomeProgram]

/-- **The composite step as a program**, the column of the second argument as a finite table. -/
def compEP : Program (T.Entry × (Fin M.blocks → T.Entry)) T.Entry
    (prodBitEncoding (eBits T LB) (colBits T LB)) (eBits T LB) :=
  let lr := lrBits T LB
  let I0 := prodBitEncoding (eBits T LB) (colBits T LB)
  let I1 := prodBitEncoding lr I0
  let I2 := prodBitEncoding lr I1
  let I3 := prodBitEncoding lr I2
  -- the second entry, at the output block of the first representative
  let yAt : Program ((Λ × Fin T.n) × (T.Entry × (Fin M.blocks → T.Entry))) T.Entry I1 (eBits T LB) :=
    (colGetProgram T LB).comp (((ofFiniteDomain (finBitEncoding T.n) (finBitEncoding M.blocks) T.outCol).comp
      ((projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I0))).fanout
      ((projectSecond (eBits T LB) (colBits T LB)).comp (projectSecond lr I0)))
  -- the composite table at the two representatives
  let compAt : Program ((Λ × Fin T.n) × ((Λ × Fin T.n) × (T.Entry × (Fin M.blocks → T.Entry)))) T.Entry I2
      (eBits T LB) :=
    (ofFiniteDomain (prodBitEncoding (finBitEncoding T.n) (finBitEncoding T.n)) (eBits T LB)
      (fun p => T.comp p.1 p.2)).comp
      (((projectSecond LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I0).comp (projectSecond lr I1))).fanout
        ((projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I1)))
  let g1 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I0).comp ((projectSecond lr I1).comp
      (projectSecond lr I2)))
  let g2 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I1).comp (projectSecond lr I2))
  let g3 : Program _ Λ I3 LB.bits := (projectFirst LB.bits (finBitEncoding T.n)).comp (projectFirst lr I2)
  let r3 : Program _ (Fin T.n) I3 (finBitEncoding T.n) :=
    (projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I2)
  obindProgram (projectFirst (eBits T LB) (colBits T LB))
    (obindProgram yAt (obindProgram compAt (someSomeProgram T LB (mul3Program LB g1 g2 g3) r3)))

/-- The composite entry program computes the composite entry. -/
@[simp] theorem compEP_run (x : T.Entry) (y : Fin M.blocks → T.Entry) : (compEP T LB).run (x, y) = T.compE x y := by
  rw [compE_eq]
  simp only [compEP, obindProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, colGetProgram_run, someSomeProgram_run, mul3Program_run]

/-- **The tensor step as a program**, the column of the first argument as a finite table. -/
def tensEP : Program ((Fin M.blocks → T.Entry) × T.Entry) T.Entry
    (prodBitEncoding (colBits T LB) (eBits T LB)) (eBits T LB) :=
  let lr := lrBits T LB
  let I0 := prodBitEncoding (colBits T LB) (eBits T LB)
  let I1 := prodBitEncoding lr I0
  let I2 := prodBitEncoding lr I1
  let I3 := prodBitEncoding lr I2
  let blk : Program ((Λ × Fin T.n) × ((Fin M.blocks → T.Entry) × T.Entry)) (Fin M.blocks) I1
      (finBitEncoding M.blocks) :=
    (ofFiniteDomain (finBitEncoding T.n) (finBitEncoding M.blocks) T.inBlock).comp
      ((projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I0))
  let xAt : Program ((Λ × Fin T.n) × ((Fin M.blocks → T.Entry) × T.Entry)) T.Entry I1 (eBits T LB) :=
    (colGetProgram T LB).comp (blk.fanout ((projectFirst (colBits T LB) (eBits T LB)).comp (projectSecond lr I0)))
  let tensAt : Program ((Λ × Fin T.n) × ((Λ × Fin T.n) × ((Fin M.blocks → T.Entry) × T.Entry))) T.Entry I2
      (eBits T LB) :=
    (ofFiniteDomain (prodBitEncoding (finBitEncoding M.blocks) (prodBitEncoding (finBitEncoding T.n)
      (finBitEncoding T.n))) (eBits T LB) (fun p => T.tens p.1 p.2.1 p.2.2)).comp
      ((blk.comp (projectSecond lr I1)).fanout
        (((projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I1)).fanout
          ((projectSecond LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I0).comp (projectSecond lr I1)))))
  let g2 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I0).comp ((projectSecond lr I1).comp
      (projectSecond lr I2)))
  let g1 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding T.n)).comp ((projectFirst lr I1).comp (projectSecond lr I2))
  let g3 : Program _ Λ I3 LB.bits := (projectFirst LB.bits (finBitEncoding T.n)).comp (projectFirst lr I2)
  let r3 : Program _ (Fin T.n) I3 (finBitEncoding T.n) :=
    (projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr I2)
  obindProgram (projectSecond (colBits T LB) (eBits T LB))
    (obindProgram xAt (obindProgram tensAt (someSomeProgram T LB (mul3Program LB g1 g2 g3) r3)))

/-- The tensor entry program computes the tensor entry. -/
@[simp] theorem tensEP_run (x : Fin M.blocks → T.Entry) (y : T.Entry) : (tensEP T LB).run (x, y) = T.tensE x y := by
  rw [tensE_eq]
  simp only [tensEP, obindProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, colGetProgram_run, someSomeProgram_run, mul3Program_run]

/-- **The root step at a block as a program.** -/
def rootEP (c : Fin M.blocks) : Program T.Entry (Option (Option Λ)) (eBits T LB)
    (optionBitEncoding (optionBitEncoding LB.bits)) :=
  let lr := lrBits T LB
  let I1 := prodBitEncoding lr (eBits T LB)
  let I2 := prodBitEncoding LB.bits I1
  let rootAt : Program ((Λ × Fin T.n) × T.Entry) (Option (Option Λ)) I1
      (optionBitEncoding (optionBitEncoding LB.bits)) :=
    (ofFiniteDomain (finBitEncoding T.n) (optionBitEncoding (optionBitEncoding LB.bits)) (T.root c)).comp
      ((projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lr (eBits T LB)))
  let prod : Program (Λ × ((Λ × Fin T.n) × T.Entry)) Λ I2 LB.bits :=
    LB.mulP.comp (((projectFirst LB.bits (finBitEncoding T.n)).comp ((projectFirst lr (eBits T LB)).comp
      (projectSecond LB.bits I1))).fanout (projectFirst LB.bits I1))
  obindProgram (Program.identity (eBits T LB))
    (obindProgram rootAt ((optionSome (optionBitEncoding LB.bits)).comp ((optionSome LB.bits).comp prod)))

/-- The root entry program computes the root entry. -/
@[simp] theorem rootEP_run (c : Fin M.blocks) (x : T.Entry) : (rootEP T LB c).run x = T.rootE c x := by
  rw [rootE_eq]
  simp only [rootEP, obindProgram_run, Program.identity_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, ofFiniteDomain_run, optionSome_run, LB.mul_run]

end Steps

/-! ## Weights and sizes of entries -/

section Weights

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The weight of an entry: the weight of its ledger. -/
def ew : T.Entry → ℕ
  | some (some a) => LB.wt a.1
  | _ => 0

/-- The weight of a column: the largest weight of its entries. -/
def cw (y : Fin M.blocks → T.Entry) : ℕ := Finset.univ.sup fun c => ew T LB (y c)

/-- The weight of an entry of a column is at most the weight of the column. -/
theorem ew_le_cw (y : Fin M.blocks → T.Entry) (c : Fin M.blocks) : ew T LB (y c) ≤ cw T LB y :=
  Finset.le_sup (f := fun c => ew T LB (y c)) (Finset.mem_univ c)

/-- A column whose entries have weight at most `w` has weight at most `w`. -/
theorem cw_le {y : Fin M.blocks → T.Entry} {w : ℕ} (h : ∀ c, ew T LB (y c) ≤ w) : cw T LB y ≤ w :=
  Finset.sup_le fun c _ => h c

/-- The largest weight of the tensor table. -/
def tensW : ℕ := Finset.univ.sup fun p : Fin M.blocks × Fin T.n × Fin T.n => ew T LB (T.tens p.1 p.2.1 p.2.2)

/-- The largest weight of the composite table. -/
def compW : ℕ := Finset.univ.sup fun p : Fin T.n × Fin T.n => ew T LB (T.comp p.1 p.2)

/-- The weight of a triple product is at most the maximal weight plus `2`. -/
theorem wt_mul3 (a b c : Λ) : LB.wt (a * b * c) ≤ max (LB.wt a) (max (LB.wt b) (LB.wt c)) + 2 := by
  have h1 := LB.wt_mul (a * b) c
  have h2 := LB.wt_mul a b
  omega

/-- **The tensor step adds at most two to the largest weight.** -/
theorem ew_tensE (x : Fin M.blocks → T.Entry) (y : T.Entry) :
    ew T LB (T.tensE x y) ≤ max (cw T LB x) (max (ew T LB y) (tensW T LB)) + 2 := by
  rw [tensE_eq]
  rcases y with _ | _ | ⟨g₂, r'⟩
  · simp [ew]
  · simp [ew]
  · simp only [obind_some]
    have hx := ew_le_cw T LB x (T.inBlock r')
    rcases hxc : x (T.inBlock r') with _ | _ | ⟨g₁, r⟩
    · simp [ew]
    · simp [ew]
    · simp only [obind_some]
      rw [hxc] at hx
      have ht : ew T LB (T.tens (T.inBlock r') r r') ≤ tensW T LB :=
        Finset.le_sup (f := fun p : Fin M.blocks × Fin T.n × Fin T.n => ew T LB (T.tens p.1 p.2.1 p.2.2))
          (Finset.mem_univ (T.inBlock r', r, r'))
      rcases htc : T.tens (T.inBlock r') r r' with _ | _ | ⟨g₃, r''⟩
      · simp [ew]
      · simp [ew]
      · rw [htc] at ht
        simp only [obind_some, ew] at hx ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- **The composite step adds at most two to the largest weight.** -/
theorem ew_compE (x : T.Entry) (y : Fin M.blocks → T.Entry) :
    ew T LB (T.compE x y) ≤ max (ew T LB x) (max (cw T LB y) (compW T LB)) + 2 := by
  rw [compE_eq]
  rcases x with _ | _ | ⟨g₁, r⟩
  · simp [ew]
  · simp [ew]
  · simp only [obind_some]
    have hy := ew_le_cw T LB y (T.outCol r)
    rcases hyc : y (T.outCol r) with _ | _ | ⟨g₂, r'⟩
    · simp [ew]
    · simp [ew]
    · simp only [obind_some]
      rw [hyc] at hy
      have ht : ew T LB (T.comp r r') ≤ compW T LB :=
        Finset.le_sup (f := fun p : Fin T.n × Fin T.n => ew T LB (T.comp p.1 p.2)) (Finset.mem_univ (r, r'))
      rcases htc : T.comp r r' with _ | _ | ⟨g₃, r''⟩
      · simp [ew]
      · simp [ew]
      · rw [htc] at ht
        simp only [obind_some, ew] at hy ht ⊢
        have := wt_mul3 LB g₁ g₂ g₃
        omega

/-- The largest size of a representative. -/
def finK : ℕ := Finset.univ.sup fun r : Fin T.n => (finBitEncoding T.n).size r

/-- **The size of an entry is linear in its weight.** -/
theorem entry_size_le (x : T.Entry) : (eBits T LB).size x ≤ 2 * (LB.sizeK * (ew T LB x + 1)) + finK T + 3 := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp
  · simp
  · have hr : (finBitEncoding T.n).size r ≤ finK T :=
      Finset.le_sup (f := fun r : Fin T.n => (finBitEncoding T.n).size r) (Finset.mem_univ r)
    have hg := LB.size_le g
    simp only [eBits, optionBitEncoding_size_some, prodBitEncoding_size, ew]
    omega

/-- The weight of an entry is at most its size. -/
theorem ew_le_size (x : T.Entry) : ew T LB x ≤ (eBits T LB).size x := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp [ew]
  · simp [ew]
  · have := LB.wt_le g
    simp only [eBits, optionBitEncoding_size_some, prodBitEncoding_size, ew]
    omega

/-- **The size of a column is linear in its weight.** -/
theorem col_size_le (y : Fin M.blocks → T.Entry) :
    (colBits T LB).size y ≤ 2 * (M.blocks * (2 * (LB.sizeK * (cw T LB y + 1)) + finK T + 4) + 1) := by
  have := finitePiBitEncoding_size_le (fun _ : Fin M.blocks => eBits T LB) y
    (2 * (LB.sizeK * (cw T LB y + 1)) + finK T + 3) fun c => by
      have h1 := entry_size_le T LB (y c)
      have h2 : LB.sizeK * (ew T LB (y c) + 1) ≤ LB.sizeK * (cw T LB y + 1) :=
        Nat.mul_le_mul_left _ (by have := ew_le_cw T LB y c; omega)
      omega
  simpa [colBits] using this

/-- The weight of a column is at most its size. -/
theorem cw_le_size (y : Fin M.blocks → T.Entry) : cw T LB y ≤ (colBits T LB).size y :=
  cw_le T LB fun c => (ew_le_size T LB (y c)).trans
    (finitePiBitEncoding_entry_size_le (fun _ : Fin M.blocks => eBits T LB) y c)

end Weights

end SymPlGH.Evaluation.Odd.Record.EvenProg
