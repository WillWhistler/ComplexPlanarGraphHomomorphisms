module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeWalk
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripMemo
public import SymPlGH.Evaluation.Odd.Record.Even.EvenNodeSlots

/-!
# The columns of the probe walk as programs

Lemma 14.37
(Lemma 14.37). An entry of the probe tables is a ledger and a representative, and the steps of the probe
evaluator read the finite tables of the probe constructor and multiply ledgers, so they are programs: the composite and
tensor steps (`pCompEP`, `pTensEP`), the map of a stored value of a word subdivision (`applyEP`, `applyValProgram`) and the
read-off into the row evaluator (`readEP`). A column of the probe walk is encoded by its fields, a tag, a column of
entries, a local entry and a column of stored values (`pcBits`); the composite and tensor steps of the probe walk are
programs on these fields (`pCompCP`, `pTensCP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Encodings -/

section Bits

variable (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- The encoding of a probe entry. -/
abbrev peBits : BitEncoding P.Entry :=
  optionBitEncoding (optionBitEncoding (prodBitEncoding LB.bits (finBitEncoding P.n)))

/-- The encoding of an entry of a local matrix. -/
abbrev plBits : BitEncoding P.LEntry :=
  optionBitEncoding (optionBitEncoding (prodBitEncoding LB.bits (finBitEncoding P.nL)))

/-- The encoding of a column of probe entries. -/
abbrev pcolBits : BitEncoding (Fin M.blocks → P.Entry) := finitePiBitEncoding fun _ => peBits P LB

/-- The encoding of the entries of a stored value at the representatives. -/
abbrev stabBits : BitEncoding (Fin P.n → P.Entry) := finitePiBitEncoding fun _ => peBits P LB

/-- The encoding of a stored value: its column, its values at the undefined and the zero entry, and its values at
the representatives. -/
abbrev svBits : BitEncoding (StripVal P) :=
  prodBitEncoding (finBitEncoding M.blocks) (prodBitEncoding (peBits P LB) (prodBitEncoding (peBits P LB)
    (stabBits P LB)))

/-- The encoding of a column of stored values. -/
abbrev svColBits : BitEncoding (Fin M.blocks → StripVal P) := finitePiBitEncoding fun _ => svBits P LB

end Bits

/-! ## The steps of the probe evaluator -/

section Entries

variable (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {I : Type} {eI : BitEncoding I}

/-- **A column of probe entries computed one program per block.** -/
def pColTableProgram (f : Fin M.blocks → Program I P.Entry eI (peBits P LB)) :
    Program I (Fin M.blocks → P.Entry) eI (pcolBits P LB) :=
  tableFixedPrograms eI (peBits P LB) f

/-- The probe column table program returns the column computed by the programs. -/
@[simp] theorem pColTableProgram_run (f : Fin M.blocks → Program I P.Entry eI (peBits P LB)) (i : I) :
    (pColTableProgram P LB f).run i = fun c => (f c).run i := rfl

/-- **A column of probe entries read at a block.** -/
def pColGetProgram : Program (Fin M.blocks × (Fin M.blocks → P.Entry)) P.Entry
    (prodBitEncoding (finBitEncoding M.blocks) (pcolBits P LB)) (peBits P LB) :=
  selectFiniteProgram (finBitEncoding M.blocks) (pcolBits P LB) (peBits P LB)
    (fun c => finitePiGet (fun _ => peBits P LB) c) none

/-- The probe column lookup program returns the entry at `c`. -/
@[simp] theorem pColGetProgram_run (c : Fin M.blocks) (y : Fin M.blocks → P.Entry) : (pColGetProgram P LB).run (c, y) = y c := by
  simp [pColGetProgram]

/-- The entries of a stored value at a representative. -/
def sTabGetProgram : Program (Fin P.n × (Fin P.n → P.Entry)) P.Entry
    (prodBitEncoding (finBitEncoding P.n) (stabBits P LB)) (peBits P LB) :=
  selectFiniteProgram (finBitEncoding P.n) (stabBits P LB) (peBits P LB)
    (fun r => finitePiGet (fun _ => peBits P LB) r) none

/-- The strip table lookup program returns the entry at `r`. -/
@[simp] theorem sTabGetProgram_run (r : Fin P.n) (y : Fin P.n → P.Entry) : (sTabGetProgram P LB).run (r, y) = y r := by
  simp [sTabGetProgram]

omit P in
/-- The value `some (some (g, r))` as a program. -/
def pSomeProgram {n : ℕ} (g : Program I Λ eI LB.bits) (r : Program I (Fin n) eI (finBitEncoding n)) :
    Program I (Option (Option (Λ × Fin n))) eI
      (optionBitEncoding (optionBitEncoding (prodBitEncoding LB.bits (finBitEncoding n)))) :=
  (optionSome (optionBitEncoding (prodBitEncoding LB.bits (finBitEncoding n)))).comp
    ((optionSome (prodBitEncoding LB.bits (finBitEncoding n))).comp (g.fanout r))

omit P in
/-- The program `some (some (g, r))`. -/
@[simp] theorem pSomeProgram_run {n : ℕ} (g : Program I Λ eI LB.bits) (r : Program I (Fin n) eI (finBitEncoding n))
    (i : I) : (pSomeProgram LB g r).run i = some (some (g.run i, r.run i)) := by
  simp [pSomeProgram]

/-- The probe composite entry is the bind of the two entries with the composite table, multiplying
    the twists. -/
theorem pcompE_eq (x : P.LEntry) (y : P.Entry) :
    P.compE x y = obind x fun a => obind y fun b => obind (P.comp a.2 b.2) fun c =>
      some (some (a.1 * b.1 * c.1, c.2)) := by
  rcases x with _ | _ | ⟨g₁, a⟩ <;> rcases y with _ | _ | ⟨g₂, r⟩
  all_goals try rfl
  simp only [ProbeTables.compE, obind_some]
  rcases P.comp a r with _ | _ | ⟨g₃, r'⟩ <;> rfl

/-- The probe tensor entry is the bind of the right entry, the left entry at its output block and
    the tensor table, multiplying the twists. -/
theorem ptensE_eq (x : Fin M.blocks → P.Entry) (y : P.Entry) :
    P.tensE x y = obind y fun b => obind (x (P.outLeft b.2)) fun a => obind (P.tens a.2 b.2) fun c =>
      some (some (a.1 * b.1 * c.1, c.2)) := by
  rcases y with _ | _ | ⟨g₂, r'⟩
  · rfl
  · rfl
  · simp only [ProbeTables.tensE, obind_some]
    rcases x (P.outLeft r') with _ | _ | ⟨g₁, r⟩
    · rfl
    · rfl
    · simp only [obind_some]
      rcases P.tens r r' with _ | _ | ⟨g₃, r''⟩ <;> rfl

/-- **The composite step of the probe evaluator as a program.** -/
def pCompEP : Program (P.LEntry × P.Entry) P.Entry (prodBitEncoding (plBits P LB) (peBits P LB)) (peBits P LB) :=
  let la := prodBitEncoding LB.bits (finBitEncoding P.nL)
  let lr := prodBitEncoding LB.bits (finBitEncoding P.n)
  let I0 := prodBitEncoding (plBits P LB) (peBits P LB)
  let I1 := prodBitEncoding la I0
  let I2 := prodBitEncoding lr I1
  let I3 := prodBitEncoding lr I2
  let yP : Program ((Λ × Fin P.nL) × (P.LEntry × P.Entry)) P.Entry I1 (peBits P LB) :=
    (projectSecond (plBits P LB) (peBits P LB)).comp (projectSecond la I0)
  let compAt : Program ((Λ × Fin P.n) × ((Λ × Fin P.nL) × (P.LEntry × P.Entry))) P.Entry I2 (peBits P LB) :=
    (ofFiniteDomain (prodBitEncoding (finBitEncoding P.nL) (finBitEncoding P.n)) (peBits P LB)
      (fun p => P.comp p.1 p.2)).comp
      (((projectSecond LB.bits (finBitEncoding P.nL)).comp ((projectFirst la I0).comp (projectSecond lr I1))).fanout
        ((projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I1)))
  let g1 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.nL)).comp ((projectFirst la I0).comp ((projectSecond lr I1).comp
      (projectSecond lr I2)))
  let g2 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I1).comp (projectSecond lr I2))
  let g3 : Program _ Λ I3 LB.bits := (projectFirst LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  let r3 : Program _ (Fin P.n) I3 (finBitEncoding P.n) :=
    (projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  obindProgram (projectFirst (plBits P LB) (peBits P LB))
    (obindProgram yP (obindProgram compAt (pSomeProgram LB (mul3Program LB g1 g2 g3) r3)))

/-- The probe composite entry program computes the composite entry. -/
@[simp] theorem pCompEP_run (x : P.LEntry) (y : P.Entry) : (pCompEP P LB).run (x, y) = P.compE x y := by
  rw [pcompE_eq]
  simp only [pCompEP, obindProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, pSomeProgram_run, mul3Program_run]

/-- **The tensor step of the probe evaluator as a program**, the column of the first argument as a finite table. -/
def pTensEP : Program ((Fin M.blocks → P.Entry) × P.Entry) P.Entry
    (prodBitEncoding (pcolBits P LB) (peBits P LB)) (peBits P LB) :=
  let lr := prodBitEncoding LB.bits (finBitEncoding P.n)
  let I0 := prodBitEncoding (pcolBits P LB) (peBits P LB)
  let I1 := prodBitEncoding lr I0
  let I2 := prodBitEncoding lr I1
  let I3 := prodBitEncoding lr I2
  let xAt : Program ((Λ × Fin P.n) × ((Fin M.blocks → P.Entry) × P.Entry)) P.Entry I1 (peBits P LB) :=
    (pColGetProgram P LB).comp (((ofFiniteDomain (finBitEncoding P.n) (finBitEncoding M.blocks) P.outLeft).comp
      ((projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I0))).fanout
      ((projectFirst (pcolBits P LB) (peBits P LB)).comp (projectSecond lr I0)))
  let tensAt : Program ((Λ × Fin P.n) × ((Λ × Fin P.n) × ((Fin M.blocks → P.Entry) × P.Entry))) P.Entry I2
      (peBits P LB) :=
    (ofFiniteDomain (prodBitEncoding (finBitEncoding P.n) (finBitEncoding P.n)) (peBits P LB)
      (fun p => P.tens p.1 p.2)).comp
      (((projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I1)).fanout
        ((projectSecond LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I0).comp (projectSecond lr I1))))
  let g1 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I1).comp (projectSecond lr I2))
  let g2 : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I0).comp ((projectSecond lr I1).comp
      (projectSecond lr I2)))
  let g3 : Program _ Λ I3 LB.bits := (projectFirst LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  let r3 : Program _ (Fin P.n) I3 (finBitEncoding P.n) :=
    (projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  obindProgram (projectSecond (pcolBits P LB) (peBits P LB))
    (obindProgram xAt (obindProgram tensAt (pSomeProgram LB (mul3Program LB g1 g2 g3) r3)))

/-- The probe tensor entry program computes the tensor entry. -/
@[simp] theorem pTensEP_run (x : Fin M.blocks → P.Entry) (y : P.Entry) : (pTensEP P LB).run (x, y) = P.tensE x y := by
  rw [ptensE_eq]
  simp only [pTensEP, obindProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, pColGetProgram_run, pSomeProgram_run, mul3Program_run]

/-- Scaling an entry by `g` multiplies its coefficient by `g`. -/
theorem scaleE_eq (g : Λ) (x : P.Entry) : P.scaleE g x = obind x fun a => some (some (g * a.1, a.2)) := by
  rcases x with _ | _ | ⟨g', r⟩ <;> rfl

/-- **The map of a stored value as a program**: its value at the undefined entry, at the zero entry, or at the
representative of the entry with the ledger of the entry multiplied in. -/
def applyEP : Program (StripVal P × P.Entry) P.Entry (prodBitEncoding (svBits P LB) (peBits P LB)) (peBits P LB) :=
  let lr := prodBitEncoding LB.bits (finBitEncoding P.n)
  let I0 := prodBitEncoding (svBits P LB) (peBits P LB)
  let I1 := prodBitEncoding (optionBitEncoding lr) I0
  let I2 := prodBitEncoding lr I1
  let I3 := prodBitEncoding lr I2
  let rest := prodBitEncoding (peBits P LB) (prodBitEncoding (peBits P LB) (stabBits P LB))
  let v0 : Program (StripVal P × P.Entry) _ I0 rest :=
    (projectSecond (finBitEncoding M.blocks) rest).comp (projectFirst (svBits P LB) (peBits P LB))
  let undefP : Program (StripVal P × P.Entry) P.Entry I0 (peBits P LB) := (projectFirst _ _).comp v0
  let zeroP : Program (StripVal P × P.Entry) P.Entry I0 (peBits P LB) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp v0)
  let tabP : Program (StripVal P × P.Entry) (Fin P.n → P.Entry) I0 (stabBits P LB) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp v0)
  -- the inputs `(x', (v, x))` and `((g, r), (x', (v, x)))`
  let atR : Program ((Λ × Fin P.n) × (Option (Λ × Fin P.n) × (StripVal P × P.Entry))) P.Entry I2 (peBits P LB) :=
    (sTabGetProgram P LB).comp (((projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I1)).fanout
      (tabP.comp ((projectSecond (optionBitEncoding lr) I0).comp (projectSecond lr I1))))
  let gP : Program _ Λ I3 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I1).comp (projectSecond lr I2))
  let a1 : Program _ Λ I3 LB.bits := (projectFirst LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  let a2 : Program _ (Fin P.n) I3 (finBitEncoding P.n) :=
    (projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I2)
  let scaled : Program ((Λ × Fin P.n) × (Option (Λ × Fin P.n) × (StripVal P × P.Entry))) P.Entry I2 (peBits P LB) :=
    obindProgram atR (pSomeProgram LB (LB.mulP.comp (gP.fanout a1)) a2)
  optCaseE (projectSecond (svBits P LB) (peBits P LB))
    (optCaseE (projectFirst (optionBitEncoding lr) I0) scaled (zeroP.comp (projectSecond (optionBitEncoding lr) I0)))
    undefP

/-- The apply program applies a strip value to an entry. -/
@[simp] theorem applyEP_run (v : StripVal P) (x : P.Entry) : (applyEP P LB).run (v, x) = applyE P v x := by
  rcases x with _ | _ | ⟨g, r⟩
  · simp [applyEP, optCaseE_run, applyE]
  · simp [applyEP, optCaseE_run, applyE]
  · simp [applyEP, optCaseE_run, applyE, obindProgram_run, scaleE_eq, LB.mul_run]

/-- **The value of a stored value at the entries of the child as a program**, read at its column. -/
def applyValProgram : Program (StripVal P × (Fin M.blocks → P.Entry)) P.Entry
    (prodBitEncoding (svBits P LB) (pcolBits P LB)) (peBits P LB) :=
  (applyEP P LB).comp ((projectFirst _ _).fanout ((pColGetProgram P LB).comp
    (((projectFirst (finBitEncoding M.blocks) _).comp (projectFirst (svBits P LB) (pcolBits P LB))).fanout
      (projectSecond (svBits P LB) (pcolBits P LB)))))

/-- The apply-value program applies a strip value to a column. -/
@[simp] theorem applyValProgram_run (v : StripVal P) (xC : Fin M.blocks → P.Entry) :
    (applyValProgram P LB).run (v, xC) = applyVal P v xC := by
  simp [applyValProgram, applyVal]

variable {T : EvenTables M hsize Λ val} (Rd : ReadTables P T)

/-- The reading of an entry at a reader and a column is the bind of the entry with the reading
    table, multiplying the twists. -/
theorem readE_eq (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (x : P.Entry) :
    Rd.readE s c x = obind x fun a => obind (Rd.rd s c a.2) fun b => some (some (a.1 * b.1, b.2)) := by
  rcases x with _ | _ | ⟨g, r⟩
  · rfl
  · rfl
  · simp only [ReadTables.readE, obind_some]
    rcases Rd.rd s c r with _ | _ | ⟨g', r'⟩ <;> rfl

/-- **The read-off step as a program**: the entry of the row evaluator read off a probe entry at a selected letter
and a column. -/
def readEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × (Fin M.blocks × P.Entry)) T.Entry
    (prodBitEncoding slotBits (prodBitEncoding (finBitEncoding M.blocks) (peBits P LB))) (eBits T LB) :=
  let lr := prodBitEncoding LB.bits (finBitEncoding P.n)
  let lt := prodBitEncoding LB.bits (finBitEncoding T.n)
  let I0 := prodBitEncoding slotBits (prodBitEncoding (finBitEncoding M.blocks) (peBits P LB))
  let I1 := prodBitEncoding lr I0
  let I2 := prodBitEncoding lt I1
  let xP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × (Fin M.blocks × P.Entry)) P.Entry I0
      (peBits P LB) :=
    (projectSecond _ _).comp (projectSecond slotBits (prodBitEncoding (finBitEncoding M.blocks) (peBits P LB)))
  let rdAt : Program ((Λ × Fin P.n) × ((Σ a : Fin R.letters, Fin (R.readerCount a)) × (Fin M.blocks × P.Entry)))
      T.Entry I1 (eBits T LB) :=
    (ofFiniteDomain (prodBitEncoding slotBits (prodBitEncoding (finBitEncoding M.blocks) (finBitEncoding P.n)))
      (eBits T LB) (fun q => Rd.rd q.1 q.2.1 q.2.2)).comp
      (((projectFirst slotBits _).comp (projectSecond lr I0)).fanout
        (((projectFirst (finBitEncoding M.blocks) (peBits P LB)).comp ((projectSecond slotBits _).comp
          (projectSecond lr I0))).fanout ((projectSecond LB.bits (finBitEncoding P.n)).comp (projectFirst lr I0))))
  let g1 : Program _ Λ I2 LB.bits :=
    (projectFirst LB.bits (finBitEncoding P.n)).comp ((projectFirst lr I0).comp (projectSecond lt I1))
  let g2 : Program _ Λ I2 LB.bits := (projectFirst LB.bits (finBitEncoding T.n)).comp (projectFirst lt I1)
  let r2 : Program _ (Fin T.n) I2 (finBitEncoding T.n) :=
    (projectSecond LB.bits (finBitEncoding T.n)).comp (projectFirst lt I1)
  obindProgram xP (obindProgram rdAt (pSomeProgram LB (LB.mulP.comp (g1.fanout g2)) r2))

/-- The read program computes the reading of an entry. -/
@[simp] theorem readEP_run (s : Σ a : Fin R.letters, Fin (R.readerCount a)) (c : Fin M.blocks) (x : P.Entry) :
    (readEP P LB Rd).run (s, (c, x)) = Rd.readE s c x := by
  rw [readE_eq]
  simp only [readEP, obindProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, pSomeProgram_run, LB.mul_run]

end Entries

/-! ## The columns of the probe walk -/

section Columns

variable (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)

/-- **A column of the probe walk** on the entries, local entries and stored values of the probe tables. -/
abbrev PC := PCol M.blocks P.Entry P.LEntry (StripVal P)

/-- **The fields of a column of the probe walk**: a tag, a column of entries, a local entry and a column of stored
values. -/
abbrev PCT := ℕ × (Fin M.blocks → P.Entry) × P.LEntry × (Fin M.blocks → StripVal P)

/-- **The undefined stored value** at a column: undefined at every entry of the child. -/
def undefVal (c : Fin M.blocks) : StripVal P := (c, none, none, fun _ => none)

/-- The fields of a column of the probe walk, the absent fields undefined. -/
def pcFields : PC P → PCT P
  | .col x => (0, x, none, undefVal P)
  | .loc a => (1, fun _ => none, a, undefVal P)
  | .strip v => (2, fun _ => none, none, v)
  | .pass => (3, fun _ => none, none, undefVal P)

/-- The column of the probe walk with given fields. -/
def pcOfFields (t : PCT P) : Option (PC P) :=
  if t.1 = 0 then some (.col t.2.1) else if t.1 = 1 then some (.loc t.2.2.1)
  else if t.1 = 2 then some (.strip t.2.2.2) else if t.1 = 3 then some .pass else none

/-- Rebuilding a probe column from its fields gives it back. -/
theorem pcOfFields_fields (x : PC P) : pcOfFields P (pcFields P x) = some x := by
  cases x <;> rfl

/-- The encoding of the fields of a column of the probe walk. -/
abbrev pctBits : BitEncoding (PCT P) :=
  prodBitEncoding NB (prodBitEncoding (pcolBits P LB) (prodBitEncoding (plBits P LB) (svColBits P LB)))

/-- **The encoding of a column of the probe walk**, by its fields. -/
def pcBits : BitEncoding (PC P) :=
  BitEncoding.ofPartialInverse (pctBits P LB) (pcFields P) (pcOfFields P) (pcOfFields_fields P)

/-- The encoding size of a probe column is that of its fields. -/
theorem pcBits_size (x : PC P) : (pcBits P LB).size x = (pctBits P LB).size (pcFields P x) := rfl

/-- The fields of a column of the probe walk, read off its code. -/
def pcFieldsProgram : Program (PC P) (PCT P) (pcBits P LB) (pctBits P LB) :=
  Program.ofEncodedWord (pctBits P LB) (encodeAsBits (pcBits P LB)) (pcFields P) fun _ => rfl

/-- The fields program computes the fields of a probe column. -/
@[simp] theorem pcFieldsProgram_run (x : PC P) : (pcFieldsProgram P LB).run x = pcFields P x := rfl

/-- **A column of the probe walk from a program of its fields.** -/
def pcOfProgram {I : Type} {eI : BitEncoding I} (g : Program I (PCT P) eI (pctBits P LB)) (f : I → PC P)
    (hg : ∀ i, g.run i = pcFields P (f i)) : Program I (PC P) eI (pcBits P LB) :=
  Program.ofEncodedWord (pcBits P LB) ((encodeAsBits (pctBits P LB)).comp g) f fun i => by
    simp only [Program.comp_run, hg]
    rfl

/-- The rebuild program computes the probe column from its fields. -/
@[simp] theorem pcOfProgram_run {I : Type} {eI : BitEncoding I} (g : Program I (PCT P) eI (pctBits P LB)) (f : I → PC P)
    (hg : ∀ i, g.run i = pcFields P (f i)) (i : I) : (pcOfProgram P LB g f hg).run i = f i := rfl

/-- The conjunction of two tests. -/
def andTP {I : Type} {eI : BitEncoding I} (a b : Program I Bool eI BB) : Program I Bool eI BB :=
  ifProgram a b (constant _ BB false)

/-- The conjunction program computes the conjunction. -/
@[simp] theorem andTP_run {I : Type} {eI : BitEncoding I} (a b : Program I Bool eI BB) (i : I) :
    (andTP a b).run i = (a.run i && b.run i) := by
  simp only [andTP, ifProgram_run, constant_run]
  cases a.run i <;> rfl

section Pair

local notation "IB" => prodBitEncoding (pcBits P LB) (pcBits P LB)

/-- The fields of the first column of a pair. -/
def pcA : Program (PC P × PC P) (PCT P) IB (pctBits P LB) := (pcFieldsProgram P LB).comp (projectFirst _ _)
/-- The fields of the second column of a pair. -/
def pcB : Program (PC P × PC P) (PCT P) IB (pctBits P LB) := (pcFieldsProgram P LB).comp (projectSecond _ _)
/-- The tag of a column. -/
def pcTag (x : Program (PC P × PC P) (PCT P) IB (pctBits P LB)) : Program (PC P × PC P) ℕ IB NB :=
  (projectFirst _ _).comp x
/-- The column of entries of a column. -/
def pcCol (x : Program (PC P × PC P) (PCT P) IB (pctBits P LB)) :
    Program (PC P × PC P) (Fin M.blocks → P.Entry) IB (pcolBits P LB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp x)
/-- The local entry of a column. -/
def pcLoc (x : Program (PC P × PC P) (PCT P) IB (pctBits P LB)) : Program (PC P × PC P) P.LEntry IB (plBits P LB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x))
/-- The column of stored values of a column. -/
def pcSv (x : Program (PC P × PC P) (PCT P) IB (pctBits P LB)) :
    Program (PC P × PC P) (Fin M.blocks → StripVal P) IB (svColBits P LB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp x))

/-- The fields of a column of entries, from a program of the column. -/
def pcColFields (y : Program (PC P × PC P) (Fin M.blocks → P.Entry) IB (pcolBits P LB)) :
    Program (PC P × PC P) (PCT P) IB (pctBits P LB) :=
  (constant _ NB 0).fanout (y.fanout ((constant _ (plBits P LB) none).fanout
    (constant _ (svColBits P LB) (undefVal P))))

/-- The program `pcA` returns the fields of the first column. -/
@[simp] theorem pcA_run (x : PC P × PC P) : (pcA P LB).run x = pcFields P x.1 := rfl
/-- The program `pcB` returns the fields of the second column. -/
@[simp] theorem pcB_run (x : PC P × PC P) : (pcB P LB).run x = pcFields P x.2 := rfl

/-- The column of entries of the composite step of the probe walk. -/
def pCompColProgram : Program (PC P × PC P) (Fin M.blocks → P.Entry) IB (pcolBits P LB) :=
  pColTableProgram P LB fun c =>
    ifProgram (andTP (isNatProgram (pcTag P LB (pcA P LB)) 1) (isNatProgram (pcTag P LB (pcB P LB)) 0))
      ((pCompEP P LB).comp ((pcLoc P LB (pcA P LB)).fanout ((pColGetProgram P LB).comp ((constant _ _ c).fanout
        (pcCol P LB (pcB P LB))))))
      (ifProgram (andTP (isNatProgram (pcTag P LB (pcA P LB)) 2) (isNatProgram (pcTag P LB (pcB P LB)) 0))
        ((applyValProgram P LB).comp (((finitePiGet (fun _ => svBits P LB) c).comp (pcSv P LB (pcA P LB))).fanout
          (pcCol P LB (pcB P LB))))
        (constant _ _ none))

/-- The composite column program computes the composite column. -/
theorem pCompColProgram_run (a b : PC P) : (pCompColProgram P LB).run (a, b) = fun c =>
    if (decide ((pcFields P a).1 = 1) && decide ((pcFields P b).1 = 0)) = true then
      P.compE (pcFields P a).2.2.1 ((pcFields P b).2.1 c)
    else if (decide ((pcFields P a).1 = 2) && decide ((pcFields P b).1 = 0)) = true then
      applyVal P ((pcFields P a).2.2.2 c) (pcFields P b).2.1
    else none := by
  funext c
  simp only [pCompColProgram, pColTableProgram_run, ifProgram_run, andTP_run, isNatProgram_run, pcTag, pcLoc, pcCol, pcSv, Program.comp_run,
    Program.fanout_run, constant_run, projectFirst_run, projectSecond_run, pcA_run, pcB_run, pCompEP_run,
    pColGetProgram_run, applyValProgram_run, finitePiGet_run]
  rfl

/-- **The composite step of the probe walk as a program.** -/
def pCompCP : Program (PC P × PC P) (PC P) IB (pcBits P LB) :=
  pcOfProgram P LB (pcColFields P LB (pCompColProgram P LB)) (fun x => pComp none P.compE (applyVal P) x.1 x.2) fun x => by
    obtain ⟨a, b⟩ := x
    simp only [pcColFields, Program.fanout_run, constant_run, pCompColProgram_run]
    cases a <;> cases b <;> simp [pcFields, pComp]

/-- The composite program computes the composite of two probe columns. -/
@[simp] theorem pCompCP_run (a b : PC P) : (pCompCP P LB).run (a, b) = pComp none P.compE (applyVal P) a b := rfl

/-- The column of entries of the tensor step of the probe walk. -/
def pTensColProgram : Program (PC P × PC P) (Fin M.blocks → P.Entry) IB (pcolBits P LB) :=
  pColTableProgram P LB fun c =>
    ifProgram (andTP (isNatProgram (pcTag P LB (pcA P LB)) 0) (isNatProgram (pcTag P LB (pcB P LB)) 0))
      ((pTensEP P LB).comp ((pcCol P LB (pcA P LB)).fanout ((pColGetProgram P LB).comp ((constant _ _ c).fanout
        (pcCol P LB (pcB P LB))))))
      (constant _ _ none)

/-- The tensor column program computes the tensor column. -/
theorem pTensColProgram_run (a b : PC P) : (pTensColProgram P LB).run (a, b) = fun c =>
    if (decide ((pcFields P a).1 = 0) && decide ((pcFields P b).1 = 0)) = true then
      P.tensE (pcFields P a).2.1 ((pcFields P b).2.1 c)
    else none := by
  funext c
  simp only [pTensColProgram, pColTableProgram_run, ifProgram_run, andTP_run, isNatProgram_run, pcTag, pcCol, Program.comp_run,
    Program.fanout_run, constant_run, projectFirst_run, projectSecond_run, pcA_run, pcB_run, pTensEP_run,
    pColGetProgram_run]
  rfl

/-- **The tensor step of the probe walk as a program.** -/
def pTensCP : Program (PC P × PC P) (PC P) IB (pcBits P LB) :=
  pcOfProgram P LB (ifProgram (isNatProgram (pcTag P LB (pcA P LB)) 3) (pcB P LB)
      (ifProgram (andTP (isNatProgram (pcTag P LB (pcA P LB)) 0) (isNatProgram (pcTag P LB (pcB P LB)) 3)) (pcA P LB)
        (pcColFields P LB (pTensColProgram P LB))))
    (fun x => pTens none P.tensE x.1 x.2) fun x => by
    obtain ⟨a, b⟩ := x
    simp only [pcColFields, ifProgram_run, isNatProgram_run, andTP_run, pcTag, Program.comp_run, Program.fanout_run,
      constant_run, projectFirst_run, pcA_run, pcB_run, pTensColProgram_run]
    cases a <;> cases b <;> simp [pcFields, pTens]

/-- The tensor program computes the tensor of two probe columns. -/
@[simp] theorem pTensCP_run (a b : PC P) : (pTensCP P LB).run (a, b) = pTens none P.tensE a b := rfl

end Pair

end Columns

end SymPlGH.Evaluation.Odd.Record.EvenProg
