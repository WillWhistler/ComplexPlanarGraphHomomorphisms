module

public import SymPlGH.Paper.Section14PlusValueFold
public import SymPlGH.Paper.Section14PlusColourDrop
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Even.Direct.Core.CoreListOps

/-! Removing marked readings from a prefix list. The two letters of a reader consult the
same bit, at the original position of its slot. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct.CoreProg (flatMapWithProgram flatMapWithProgram_run enumProgram enumProgram_run
  entProgram entProgram_run inProgram inProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run)

variable {n : ℕ} (N : ℕ) (S : CouponSignature n)

theorem narrow_dropReads {S : CouponSignature n} {u v : List (Fin n)}
    (e : Expr S u v) (Q : ℕ → Bool) (hn : Narrow N e) : Narrow N (dropReads Q e) := by
  induction e generalizing Q with
  | coupon => exact hn
  | id => exact hn
  | read a =>
    rw [dropReads]
    cases Q 1 <;> exact hn
  | comp f g ihf ihg =>
    rw [dropReads_comp, Narrow]
    exact ⟨hn.1, hn.2.1, ihf _ hn.2.2.1, ihg _ hn.2.2.2⟩
  | tensor f g ihf ihg =>
    rw [dropReads_tensor, Narrow]
    exact ⟨hn.1, hn.2.1, ihf _ hn.2.2.1, ihg _ hn.2.2.2⟩

def dropPreToken : NTok n S.coupons N × Bool × Bool → List (NTok n S.coupons N)
  | (.read a, _, true) => [idTok (S₀ := S) N [a]]
  | (.rslot, true, _) => []
  | (t, _, _) => [t]

private theorem dropPre_mapIdx {u v : List (Fin n)} (e : Expr S u v) (Q : ℕ → Bool) :
    ((preN N e).mapIdx fun j t => dropPreToken N S (t, Q j, Q (j+1))).flatten =
      preN N (dropReads Q e) := by
  induction e generalizing Q with
  | coupon => rfl
  | id w =>
    simp only [preN, dropReads, idTok]
    split <;> rfl
  | read a =>
    simp only [preN, dropReads, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons,
      List.flatten_nil, Nat.zero_add]
    cases Q 1 <;> rfl
  | comp f g ihf ihg =>
    rw [dropReads_comp, preN, preN, List.mapIdx_cons, List.mapIdx_append, List.flatten_cons,
      List.flatten_append, ← ihf, ← ihg, length_preN]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rfl
  | tensor f g ihf ihg =>
    rw [dropReads_tensor, preN, preN, List.mapIdx_cons, List.mapIdx_append, List.flatten_cons,
      List.flatten_append, ← ihf, ← ihg, length_preN]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rfl

/-- Process the original coordinates, deleting a marked slot only after indexing the tokens. -/
def dropPreP : Program (List (NTok n S.coupons N) × List Bool) (List (NTok n S.coupons N))
    (prodBitEncoding (listBitEncoding (ntokBits N (S₀ := S))) (listBitEncoding BB))
    (listBitEncoding (ntokBits N (S₀ := S))) :=
  let E := ntokBits N (S₀ := S)
  let I := prodBitEncoding (listBitEncoding E) (listBitEncoding BB)
  let a := entProgram (eI := I) (prodBitEncoding NB E)
  let j := (projectFirst NB E).comp a
  let t := (projectSecond NB E).comp a
  let qs := inProgram (eA := prodBitEncoding NB E) (projectSecond (listBitEncoding E) (listBitEncoding BB))
  let now := getDP j qs false
  let next := getDP (addP j (constant _ NB 1)) qs false
  flatMapWithProgram (enumProgram (projectFirst (listBitEncoding E) (listBitEncoding BB)))
    ((ofFiniteDomain _ (listBitEncoding E) (dropPreToken N S)).comp (t.fanout (now.fanout next)))

theorem dropPreP_run {u v : List (Fin n)} (e : Expr S u v) (qs : List Bool) :
    (dropPreP N S).run (preN N e, qs) = preN N (dropReads (fun j => qs.getD j false) e) := by
  rw [dropPreP, flatMapWithProgram_run, enumProgram_run, ← dropPre_mapIdx]
  simp only [List.flatMap_def, List.mapIdx_eq_zipIdx_map, List.map_map, Function.comp_def,
    Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run,
    getDP_run, addP_run, constant_run, entProgram_run, inProgram_run]


end SymPlGH.Paper.Section14Record
