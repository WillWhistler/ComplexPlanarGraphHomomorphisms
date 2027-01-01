module

public import SymPlGH.Even.Direct.FnProgramBits
public import SymPlGH.Even.Direct.RReduceProgram

/-!
# Products and powers of addresses as programs

See Lemma 14.34. A power or a whole block of a
function program has one address. The products of a list of entries on a function program in closed form (`fpMulLs_eq`,
`fpMulRs_eq`: the composite nodes written in order, an entry's address the length of the program plus the number of
written entries before it) and as programs without a fold (`fpMulLsProgram`, `fpMulRsProgram`); the power of an address
by squaring as a capped fold over the bits of the exponent (`fpPowProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-! ## Closed forms of the products -/

/-- The number of entries with a present factor. -/
def presentCount {α : Type} (f : α → Option ℕ) (xs : List α) : ℕ := (xs.filter fun x => (f x).isSome).length

/-- The present count of a list headed by `x` counts whether `f x` is present. -/
theorem presentCount_cons {α : Type} (f : α → Option ℕ) (x : α) (xs : List α) :
    presentCount f (x :: xs) = (if (f x).isSome then 1 else 0) + presentCount f xs := by
  unfold presentCount
  rw [List.filter_cons]
  split_ifs <;> simp [Nat.add_comm]

/-- **The products on the left in closed form**: the composite nodes of the present factors in order, and the address
of an entry with a present factor the length of the program plus the number of present factors before it. -/
theorem fpMulLs_eq : ∀ (fp : List (FnNode B)) (xs : List (Option ℕ × ℕ)),
    fpMulLs fp xs = (fp ++ xs.flatMap (fun x => (x.1.map fun p => FnNode.comp p x.2).toList),
      xs.mapIdx fun j x => if x.1.isSome then fp.length + presentCount Prod.fst (xs.take j) else x.2)
  | fp, [] => by simp [fpMulLs]
  | fp, x :: xs => by
      obtain ⟨p, y⟩ := x
      cases p with
      | none =>
          have ih := fpMulLs_eq fp xs
          simp only [fpMulLs, fpMulL] at ih ⊢
          rw [ih]
          simp only [List.flatMap_cons, Option.map_none, Option.toList_none, List.nil_append, List.mapIdx_cons,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, presentCount_cons,
            Nat.zero_add]
      | some p =>
          have ih := fpMulLs_eq (fp ++ [FnNode.comp p y]) xs
          simp only [fpMulLs, fpMulL] at ih ⊢
          rw [ih]
          refine Prod.ext (by simp) ?_
          simp only [List.mapIdx_cons, Option.isSome_some, ↓reduceIte, List.take_zero, List.length_append,
            List.length_singleton]
          congr 1
          congr 1
          funext j z
          simp only [List.take_succ_cons, presentCount_cons, Option.isSome_some, ↓reduceIte, Nat.add_assoc]

/-- **The products on the right in closed form.** -/
theorem fpMulRs_eq : ∀ (fp : List (FnNode B)) (xs : List (ℕ × Option ℕ)),
    fpMulRs fp xs = (fp ++ xs.flatMap (fun x => (x.2.map fun p => FnNode.comp x.1 p).toList),
      xs.mapIdx fun j x => if x.2.isSome then fp.length + presentCount Prod.snd (xs.take j) else x.1)
  | fp, [] => by simp [fpMulRs]
  | fp, x :: xs => by
      obtain ⟨y, p⟩ := x
      cases p with
      | none =>
          have ih := fpMulRs_eq fp xs
          simp only [fpMulRs, fpMulR] at ih ⊢
          rw [ih]
          simp only [List.flatMap_cons, Option.map_none, Option.toList_none, List.nil_append, List.mapIdx_cons,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons, presentCount_cons,
            Nat.zero_add]
      | some p =>
          have ih := fpMulRs_eq (fp ++ [FnNode.comp y p]) xs
          simp only [fpMulRs, fpMulR] at ih ⊢
          rw [ih]
          refine Prod.ext (by simp) ?_
          simp only [List.mapIdx_cons, Option.isSome_some, ↓reduceIte, List.take_zero, List.length_append,
            List.length_singleton]
          congr 1
          congr 1
          funext j z
          simp only [List.take_succ_cons, presentCount_cons, Option.isSome_some, ↓reduceIte, Nat.add_assoc]

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Algorithm.Bands

section Programs

variable {B : Type} (eB : BitEncoding B)

/-- The encoding of a function program. -/
abbrev fPB : BitEncoding (List (FnNode B)) := listBitEncoding (fnNodeBits eB)

/-- The encoding of an entry of a product on the left. -/
abbrev optLB : BitEncoding (Option ℕ × ℕ) := prodBitEncoding (optionBitEncoding NB) NB

/-- The encoding of an entry of a product on the right. -/
abbrev optRB : BitEncoding (ℕ × Option ℕ) := prodBitEncoding NB (optionBitEncoding NB)

/-- The node written for an entry `(p, y)` of a product on the left: `p * y` when `p` is present. -/
def mulLNodesProgram : Program (Option ℕ × ℕ) (List (FnNode B)) optLB (fPB eB) :=
  let I := optLB
  let p : Program _ (Option ℕ) I (optionBitEncoding NB) := projectFirst _ _
  let y : Program _ ℕ I NB := projectSecond _ _
  let pv : Program _ ℕ I NB := (optionGetD NB 0).comp p
  ifProgram ((optionIsSome NB).comp p) ((singletonFramedList (fnNodeBits eB)).comp ((compNodeProgram eB).comp (pv.fanout y)))
    (constant I (fPB eB) [])

/-- Running the program `mulLNodesProgram eB` on `x` returns `(x.1.map fun p => FnNode.comp p
x.2).toList`. -/
theorem mulLNodesProgram_run (x : Option ℕ × ℕ) :
    (mulLNodesProgram eB).run x = (x.1.map fun p => FnNode.comp p x.2).toList := by
  obtain ⟨p, y⟩ := x
  cases p <;> simp [mulLNodesProgram, Program.comp_run, Program.fanout_run, ifProgram_run]

/-- The node written for an entry `(y, p)` of a product on the right: `y * p` when `p` is present. -/
def mulRNodesProgram : Program (ℕ × Option ℕ) (List (FnNode B)) optRB (fPB eB) :=
  let I := optRB
  let y : Program _ ℕ I NB := projectFirst _ _
  let p : Program _ (Option ℕ) I (optionBitEncoding NB) := projectSecond _ _
  let pv : Program _ ℕ I NB := (optionGetD NB 0).comp p
  ifProgram ((optionIsSome NB).comp p) ((singletonFramedList (fnNodeBits eB)).comp ((compNodeProgram eB).comp (y.fanout pv)))
    (constant I (fPB eB) [])

/-- Running the program `mulRNodesProgram eB` on `x` returns `(x.2.map fun p => FnNode.comp x.1
p).toList`. -/
theorem mulRNodesProgram_run (x : ℕ × Option ℕ) :
    (mulRNodesProgram eB).run x = (x.2.map fun p => FnNode.comp x.1 p).toList := by
  obtain ⟨y, p⟩ := x
  cases p <;> simp [mulRNodesProgram, Program.comp_run, Program.fanout_run, ifProgram_run]

/-- The address of an entry of a product on the left, input `((j, (p, y)), (xs, n))`. -/
def mulLAddrProgram : Program ((ℕ × (Option ℕ × ℕ)) × (List (Option ℕ × ℕ) × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding NB optLB) (prodBitEncoding (listBitEncoding optLB) NB)) NB :=
  let I := prodBitEncoding (prodBitEncoding NB optLB) (prodBitEncoding (listBitEncoding optLB) NB)
  let j : Program _ ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ (Option ℕ × ℕ) I optLB := (projectSecond _ _).comp (projectFirst _ _)
  let xs : Program _ (List (Option ℕ × ℕ)) I (listBitEncoding optLB) := (projectFirst _ _).comp (projectSecond _ _)
  let n : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let cnt : Program _ ℕ I NB := (lengthFramedList optLB).comp ((filterFramedList ((optionIsSome NB).comp
    (projectFirst _ NB))).comp ((takeFramedList optLB).comp (j.fanout xs)))
  ifProgram ((optionIsSome NB).comp ((projectFirst _ NB).comp x)) (add.comp (n.fanout cnt)) ((projectSecond _ NB).comp x)

/-- Running the program `mulLAddrProgram` on `((j, x), (xs, n))` returns `if x.1.isSome then n +
presentCount Prod.fst (xs.take j) else x.2`. -/
theorem mulLAddrProgram_run (j : ℕ) (x : Option ℕ × ℕ) (xs : List (Option ℕ × ℕ)) (n : ℕ) :
    mulLAddrProgram.run ((j, x), (xs, n)) = if x.1.isSome then n + presentCount Prod.fst (xs.take j) else x.2 := by
  simp only [mulLAddrProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, add_run, lengthFramedList_run, filterFramedList_run, takeFramedList_run, presentCount]
  rfl

/-- The address of an entry of a product on the right, input `((j, (y, p)), (xs, n))`. -/
def mulRAddrProgram : Program ((ℕ × (ℕ × Option ℕ)) × (List (ℕ × Option ℕ) × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding NB optRB) (prodBitEncoding (listBitEncoding optRB) NB)) NB :=
  let I := prodBitEncoding (prodBitEncoding NB optRB) (prodBitEncoding (listBitEncoding optRB) NB)
  let j : Program _ ℕ I NB := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ (ℕ × Option ℕ) I optRB := (projectSecond _ _).comp (projectFirst _ _)
  let xs : Program _ (List (ℕ × Option ℕ)) I (listBitEncoding optRB) := (projectFirst _ _).comp (projectSecond _ _)
  let n : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let cnt : Program _ ℕ I NB := (lengthFramedList optRB).comp ((filterFramedList ((optionIsSome NB).comp
    (projectSecond NB _))).comp ((takeFramedList optRB).comp (j.fanout xs)))
  ifProgram ((optionIsSome NB).comp ((projectSecond NB _).comp x)) (add.comp (n.fanout cnt)) ((projectFirst NB _).comp x)

/-- Running the program `mulRAddrProgram` on `((j, x), (xs, n))` returns `if x.2.isSome then n +
presentCount Prod.snd (xs.take j) else x.1`. -/
theorem mulRAddrProgram_run (j : ℕ) (x : ℕ × Option ℕ) (xs : List (ℕ × Option ℕ)) (n : ℕ) :
    mulRAddrProgram.run ((j, x), (xs, n)) = if x.2.isSome then n + presentCount Prod.snd (xs.take j) else x.1 := by
  simp only [mulRAddrProgram, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    optionIsSome_run, add_run, lengthFramedList_run, filterFramedList_run, takeFramedList_run, presentCount]
  rfl

/-- **Products on the left of a list**, input `(fp, xs)`. -/
def fpMulLsProgram : Program (List (FnNode B) × List (Option ℕ × ℕ)) (List (FnNode B) × List ℕ)
    (prodBitEncoding (fPB eB) (listBitEncoding optLB)) (prodBitEncoding (fPB eB) LNB) :=
  let I := prodBitEncoding (fPB eB) (listBitEncoding optLB)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := projectFirst _ _
  let xs : Program _ (List (Option ℕ × ℕ)) I (listBitEncoding optLB) := projectSecond _ _
  let n : Program _ ℕ I NB := (lengthFramedList (fnNodeBits eB)).comp fp
  let nodes : Program _ (List (FnNode B)) I (fPB eB) :=
    (flattenFramedList (fnNodeBits eB)).comp ((mapFramedList (mulLNodesProgram eB)).comp xs)
  let addrs : Program _ (List ℕ) I LNB := (mapFramedList mulLAddrProgram).comp
    ((attachRetainedToFramedList _ _).comp (((enumerateFramedList optLB).comp xs).fanout (xs.fanout n)))
  ((appendFramedList (fnNodeBits eB)).comp (fp.fanout nodes)).fanout addrs

/-- Running the program `fpMulLsProgram eB` on `(fp, xs)` returns `fpMulLs fp xs`. -/
theorem fpMulLsProgram_run (fp : List (FnNode B)) (xs : List (Option ℕ × ℕ)) :
    (fpMulLsProgram eB).run (fp, xs) = fpMulLs fp xs := by
  rw [fpMulLs_eq]
  simp only [fpMulLsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, flattenFramedList_run, mapFramedList_run, appendFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [show List.map (mulLNodesProgram eB).run xs = xs.map (fun x => (x.1.map fun p => FnNode.comp p x.2).toList) from
      List.map_congr_left fun x _ => mulLNodesProgram_run eB x]
    rfl
  · dsimp only
    rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
    simp only [List.map_map]
    refine List.map_congr_left fun z _ => ?_
    obtain ⟨a, i⟩ := z
    simp only [Function.comp_apply, mulLAddrProgram_run]

/-- **Products on the right of a list**, input `(fp, xs)`. -/
def fpMulRsProgram : Program (List (FnNode B) × List (ℕ × Option ℕ)) (List (FnNode B) × List ℕ)
    (prodBitEncoding (fPB eB) (listBitEncoding optRB)) (prodBitEncoding (fPB eB) LNB) :=
  let I := prodBitEncoding (fPB eB) (listBitEncoding optRB)
  let fp : Program _ (List (FnNode B)) I (fPB eB) := projectFirst _ _
  let xs : Program _ (List (ℕ × Option ℕ)) I (listBitEncoding optRB) := projectSecond _ _
  let n : Program _ ℕ I NB := (lengthFramedList (fnNodeBits eB)).comp fp
  let nodes : Program _ (List (FnNode B)) I (fPB eB) :=
    (flattenFramedList (fnNodeBits eB)).comp ((mapFramedList (mulRNodesProgram eB)).comp xs)
  let addrs : Program _ (List ℕ) I LNB := (mapFramedList mulRAddrProgram).comp
    ((attachRetainedToFramedList _ _).comp (((enumerateFramedList optRB).comp xs).fanout (xs.fanout n)))
  ((appendFramedList (fnNodeBits eB)).comp (fp.fanout nodes)).fanout addrs

/-- Running the program `fpMulRsProgram eB` on `(fp, xs)` returns `fpMulRs fp xs`. -/
theorem fpMulRsProgram_run (fp : List (FnNode B)) (xs : List (ℕ × Option ℕ)) :
    (fpMulRsProgram eB).run (fp, xs) = fpMulRs fp xs := by
  rw [fpMulRs_eq]
  simp only [fpMulRsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    lengthFramedList_run, flattenFramedList_run, mapFramedList_run, appendFramedList_run,
    attachRetainedToFramedList_run, enumerateFramedList_run]
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [show List.map (mulRNodesProgram eB).run xs = xs.map (fun x => (x.2.map fun p => FnNode.comp x.1 p).toList) from
      List.map_congr_left fun x _ => mulRNodesProgram_run eB x]
    rfl
  · dsimp only
    rw [List.mapIdx_eq_zipIdx_map, List.mapIdx_eq_zipIdx_map]
    simp only [List.map_map]
    refine List.map_congr_left fun z _ => ?_
    obtain ⟨a, i⟩ := z
    simp only [Function.comp_apply, mulRAddrProgram_run]

/-! ## Powers -/

/-- The encoding of the state of a power: the program, the power so far, and the address of the base. -/
abbrev powSB : BitEncoding ((List (FnNode B) × Option ℕ) × ℕ) :=
  prodBitEncoding (prodBitEncoding (fPB eB) (optionBitEncoding NB)) NB

/-- The step of a power, the base carried. -/
def powStepS (x : ((List (FnNode B) × Option ℕ) × ℕ) × Bool) : (List (FnNode B) × Option ℕ) × ℕ :=
  (fpPowBit x.1.2 x.1.1 x.2, x.1.2)

/-- One bit of a power, as a program. -/
def powClient0 : Program (((List (FnNode B) × Option ℕ) × ℕ) × Bool) ((List (FnNode B) × Option ℕ) × ℕ)
    (prodBitEncoding (powSB eB) BB) (powSB eB) :=
  let I := prodBitEncoding (powSB eB) BB
  let fp : Program _ (List (FnNode B)) I (fPB eB) :=
    (projectFirst _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let o : Program _ (Option ℕ) I (optionBitEncoding NB) :=
    (projectSecond _ _).comp ((projectFirst _ _).comp (projectFirst _ _))
  let x : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let bit : Program _ Bool I BB := projectSecond _ _
  let pv : Program _ ℕ I NB := (optionGetD NB 0).comp o
  let sqfp : Program _ (List (FnNode B)) I (fPB eB) := ifProgram ((optionIsSome NB).comp o)
    ((appendFramedList (fnNodeBits eB)).comp (fp.fanout ((singletonFramedList (fnNodeBits eB)).comp
      ((compNodeProgram eB).comp (pv.fanout pv))))) fp
  let sqo : Program _ (Option ℕ) I (optionBitEncoding NB) := ifProgram ((optionIsSome NB).comp o)
    ((optionSome NB).comp ((lengthFramedList (fnNodeBits eB)).comp fp)) (constant I (optionBitEncoding NB) none)
  let sv : Program _ ℕ I NB := (optionGetD NB 0).comp sqo
  let mfp : Program _ (List (FnNode B)) I (fPB eB) := ifProgram ((optionIsSome NB).comp sqo)
    ((appendFramedList (fnNodeBits eB)).comp (sqfp.fanout ((singletonFramedList (fnNodeBits eB)).comp
      ((compNodeProgram eB).comp (x.fanout sv))))) sqfp
  let mo : Program _ (Option ℕ) I (optionBitEncoding NB) := (optionSome NB).comp
    (ifProgram ((optionIsSome NB).comp sqo) ((lengthFramedList (fnNodeBits eB)).comp sqfp) x)
  (ifProgram bit (mfp.fanout mo) (sqfp.fanout sqo)).fanout x

/-- Running the program `powClient0 eB` on `x` returns `powStepS x`. -/
theorem powClient0_run (x : ((List (FnNode B) × Option ℕ) × ℕ) × Bool) : (powClient0 eB).run x = powStepS x := by
  obtain ⟨⟨⟨l, o⟩, y⟩, bit⟩ := x
  cases o <;> cases bit <;>
    simp [powClient0, powStepS, fpPowBit, fpMulR, Program.comp_run, Program.fanout_run, ifProgram_run]

/-- **One bit of a power**, its run the step. -/
def powClient : Program (((List (FnNode B) × Option ℕ) × ℕ) × Bool) ((List (FnNode B) × Option ℕ) × ℕ)
    (prodBitEncoding (powSB eB) BB) (powSB eB) :=
  (powClient0 eB).transport powStepS (powClient0_run eB)

/-- Folding the power step program is folding the power bit. -/
theorem foldl_powStepS (y : ℕ) : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ),
    bs.foldl (fun st e => powStepS (st, e)) (q, y) = (bs.foldl (fpPowBit y) q, y)
  | [], _ => rfl
  | b :: bs, q => by
      rw [List.foldl_cons, List.foldl_cons, ← foldl_powStepS y bs]
      rfl

/-- The input encoding of a power: the program and the base, and the exponent. -/
abbrev powInB : BitEncoding ((List (FnNode B) × ℕ) × ℕ) := prodBitEncoding (prodBitEncoding (fPB eB) NB) NB

/-- The input of the fold of a power: the cap `200 (n + 1)²`, the program with no power and the base, and the bits
of the exponent from the leading one. -/
def powInputProgram : Program ((List (FnNode B) × ℕ) × ℕ) ((ℕ × ((List (FnNode B) × Option ℕ) × ℕ)) × List Bool)
    (powInB eB) (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (powSB eB)) BB) :=
  let I := powInB eB
  let fp : Program _ (List (FnNode B)) I (fPB eB) := (projectFirst _ _).comp (projectFirst _ _)
  let x : Program _ ℕ I NB := (projectSecond _ _).comp (projectFirst _ _)
  let k : Program _ ℕ I NB := projectSecond _ _
  let bits : Program _ (List Bool) I (listBitEncoding BB) := (reverseFramedList BB).comp (naturalBitsProgram.comp k)
  let init : Program _ ((List (FnNode B) × Option ℕ) × ℕ) I (powSB eB) :=
    (fp.fanout (constant I (optionBitEncoding NB) none)).fanout x
  let cap : Program _ ℕ I unaryNatBitEncoding := physicalMonomialBudget I 200 2
  (cap.fanout init).fanout bits

/-- Running the power input program returns the fuel bound, the initial state and the reversed bits. -/
theorem powInputProgram_run (fp : List (FnNode B)) (x k : ℕ) :
    (powInputProgram eB).run ((fp, x), k) =
      ((200 * ((powInB eB).size ((fp, x), k) + 1) ^ 2, ((fp, none), x)), k.bits.reverse) := by
  simp only [powInputProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, naturalBitsProgram_run, reverseFramedList_run, physicalMonomialBudget_run]
  rw [natBitEncoding_encode, TM2NatShift.encodeNat_eq_bits]

/-- The state of the capped fold of a power without its cap. -/
def powCapStateProgram : Program (ℕ × ((List (FnNode B) × Option ℕ) × ℕ)) ((List (FnNode B) × Option ℕ) × ℕ)
    (cappedThreadStateEncoding (powSB eB)) (powSB eB) :=
  projectSecond unaryNatBitEncoding (powSB eB)

/-- Running the program `powCapStateProgram eB` on `x` returns `x.2`. -/
@[simp] theorem powCapStateProgram_run (x : ℕ × ((List (FnNode B) × Option ℕ) × ℕ)) :
    (powCapStateProgram eB).run x = x.2 := rfl

/-- **A power by squaring**, input `((fp, x), k)`: a capped fold of its bits from the leading one, with the cap
`200 (n + 1)²` for the input of `n` bits. -/
def fpPowProgram : Program ((List (FnNode B) × ℕ) × ℕ) (List (FnNode B) × Option ℕ) (powInB eB)
    (prodBitEncoding (fPB eB) (optionBitEncoding NB)) :=
  (projectFirst _ _).comp ((powCapStateProgram eB).comp
    ((cappedThreadFold (powSB eB) BB (powClient eB) (([], none), 0)).comp (powInputProgram eB)))

/-- The facts of the state of a power after `j` bits from the program `fp0` and the base `x`: composite nodes with
addresses at most `fp0.length + x + 2 j`, at most two per bit, and the power at most that address. -/
def PowInv (fp0 : List (FnNode B)) (x j : ℕ) (q : List (FnNode B) × Option ℕ) : Prop :=
  ∃ e, q.1 = fp0 ++ e ∧ e.length ≤ 2 * j ∧
    (∀ y ∈ e, ∃ a c, y = .comp a c ∧ a ≤ fp0.length + x + 2 * j ∧ c ≤ fp0.length + x + 2 * j) ∧
    ∀ p ∈ q.2, p ≤ fp0.length + x + 2 * j

/-- One power bit keeps the power invariant with the next exponent. -/
theorem powInv_step {fp0 : List (FnNode B)} {x j : ℕ} {q : List (FnNode B) × Option ℕ} (h : PowInv fp0 x j q)
    (bit : Bool) : PowInv fp0 x (j + 1) (fpPowBit x q bit) := by
  obtain ⟨l, o⟩ := q
  obtain ⟨e, he, hel, hnodes, ho⟩ := h
  simp only at he ho
  subst he
  have hmono : ∀ y ∈ e, ∃ a c, y = FnNode.comp a c ∧ a ≤ fp0.length + x + 2 * (j + 1) ∧
      c ≤ fp0.length + x + 2 * (j + 1) := fun y hy => by
    obtain ⟨a, c, rfl, ha, hc⟩ := hnodes y hy
    exact ⟨a, c, rfl, by omega, by omega⟩
  cases o with
  | none =>
      cases bit
      · exact ⟨e, rfl, by omega, hmono, fun p hp => by simp [fpPowBit] at hp⟩
      · refine ⟨e, rfl, by omega, hmono, fun p hp => ?_⟩
        simp only [fpPowBit, ↓reduceIte, fpMulR, Option.mem_def, Option.some.injEq] at hp
        omega
  | some p =>
      have hp := ho p rfl
      cases bit
      · refine ⟨e ++ [.comp p p], by simp [fpPowBit], by simp; omega, fun y hy => ?_, fun p' hp' => ?_⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact hmono y hy
          · rw [List.mem_singleton] at hy
            exact ⟨p, p, hy, by omega, by omega⟩
        · simp only [fpPowBit, Bool.false_eq_true, ↓reduceIte, Option.mem_def, Option.some.injEq] at hp'
          simp only [List.length_append] at hp'
          omega
      · refine ⟨e ++ [.comp p p, .comp x (fp0 ++ e).length], by simp [fpPowBit, fpMulR], by simp; omega,
          fun y hy => ?_, fun p' hp' => ?_⟩
        · rcases List.mem_append.mp hy with hy | hy
          · exact hmono y hy
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact ⟨p, p, rfl, by omega, by omega⟩
            · exact ⟨x, (fp0 ++ e).length, rfl, by omega, by simp; omega⟩
        · simp only [fpPowBit, ↓reduceIte, fpMulR, Option.mem_def, Option.some.injEq] at hp'
          simp only [List.length_append, List.length_singleton] at hp'
          omega

/-- Folding the power bit keeps the power invariant. -/
theorem foldl_powInv {fp0 : List (FnNode B)} {x : ℕ} : ∀ (bs : List Bool) (j : ℕ) (q : List (FnNode B) × Option ℕ),
    PowInv fp0 x j q → PowInv fp0 x (j + bs.length) (bs.foldl (fpPowBit x) q)
  | [], j, q, h => by simpa using h
  | b :: bs, j, q, h => by
      rw [List.foldl_cons, List.length_cons, show j + (bs.length + 1) = (j + 1) + bs.length by omega]
      exact foldl_powInv bs (j + 1) _ (powInv_step h b)

/-- The bit size of a composition node is twice the size of `a`, plus the size of `c`, plus 4. -/
theorem fnNodeBits_comp_size (a c : ℕ) :
    (fnNodeBits eB).size (FnNode.comp a c) = 2 * natBitEncoding.size a + natBitEncoding.size c + 4 := by
  rw [fnNodeBits_size]
  simp only [fnNodeCode, prodBitEncoding_size, optionBitEncoding_size_none, NB]
  omega

/-- **The states of a power stay below its cap.** -/
theorem pow_prefixBound (fp0 : List (FnNode B)) (x k : ℕ) (consumed remaining : List Bool)
    (hsplit : k.bits.reverse = consumed ++ remaining) :
    (powSB eB).size (consumed.foldl (fpPowBit x) (fp0, none), x) ≤ 200 * ((powInB eB).size ((fp0, x), k) + 1) ^ 2 := by
  obtain ⟨e, he, hel, hnodes, ho⟩ := foldl_powInv (fp0 := fp0) (x := x) consumed 0 (fp0, none)
    ⟨[], by simp, by simp, by simp, fun p hp => absurd hp (by simp)⟩
  generalize consumed.foldl (fpPowBit x) (fp0, none) = fin at he ho ⊢
  obtain ⟨l, o⟩ := fin
  simp only at he ho
  subst he
  rw [Nat.zero_add] at hel hnodes ho
  generalize hn : (powInB eB).size ((fp0, x), k) = n
  have hin : (powInB eB).size ((fp0, x), k) = 2 * (2 * (fPB eB).size fp0 + 1 + natBitEncoding.size x) + 1 +
      natBitEncoding.size k := by simp [prodBitEncoding_size]
  have hc : consumed.length ≤ natBitEncoding.size k := by
    have := congrArg List.length hsplit
    rw [List.length_reverse, Nat.size_eq_bits_len, List.length_append] at this
    rw [natBitEncoding_size_eq_natSize]
    omega
  have hl0 : fp0.length ≤ (fPB eB).size fp0 := length_le_listBitEncodingSize _ _
  have hA : natBitEncoding.size (fp0.length + x + 2 * consumed.length) ≤ 4 * n + 1 := by
    have h1 := natBitEncoding_size_add_le (fp0.length + 2 * consumed.length) x
    have h2 := nsz_le_self (fp0.length + 2 * consumed.length)
    rw [show fp0.length + x + 2 * consumed.length = fp0.length + 2 * consumed.length + x by omega]
    omega
  have hK : ∀ y ∈ e, (fnNodeBits eB).size y ≤ 12 * n + 7 := by
    intro y hy
    obtain ⟨a, c, rfl, ha, hcc⟩ := hnodes y hy
    rw [fnNodeBits_comp_size]
    have := natBitEncoding_size_mono ha
    have := natBitEncoding_size_mono hcc
    omega
  have he1 := listBitEncoding_size_le (fnNodeBits eB) e (12 * n + 7) hK
  have happ := listBitEncoding_size_append (fnNodeBits eB) fp0 e
  have hoz : (optionBitEncoding NB).size o ≤ 4 * n + 2 := by
    cases o with
    | none => simp
    | some p =>
        have := natBitEncoding_size_mono (ho p rfl)
        simp only [optionBitEncoding_size_some, NB]
        omega
  have hel' : e.length * (12 * n + 7 + 1) ≤ 2 * n * (12 * n + 8) := Nat.mul_le_mul (by omega) le_rfl
  simp only [prodBitEncoding_size]
  have hfin : 200 * (n + 1) ^ 2 = 200 * n * n + 400 * n + 200 := by ring
  rw [hfin]
  have hq : 2 * n * (12 * n + 8) = 24 * (n * n) + 16 * n := by ring
  have hnn : n * n = n * n := rfl
  nlinarith

/-- **The power by squaring as a program.** -/
theorem fpPowProgram_run (fp : List (FnNode B)) (x k : ℕ) : (fpPowProgram eB).run ((fp, x), k) = fpPow fp x k := by
  simp only [fpPowProgram, Program.comp_run, powInputProgram_run]
  rw [cappedThreadFold_run_of_prefixBound (powSB eB) BB (powClient eB) _ ((fp, none), x) _ _
    (fun consumed remaining h => by
      show (powSB eB).size (consumed.foldl (fun s e => powStepS (s, e)) ((fp, none), x)) ≤ _
      rw [foldl_powStepS]
      exact pow_prefixBound eB fp x k consumed remaining h)]
  simp only [powCapStateProgram_run, projectFirst_run]
  show (List.foldl (fun s e => powStepS (s, e)) ((fp, none), x) k.bits.reverse).1 = _
  rw [foldl_powStepS]
  rfl

end Programs

end SymPlGH.Record.Direct.CompileProg
