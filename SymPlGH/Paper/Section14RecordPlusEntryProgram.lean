module

public import SymPlGH.Paper.Section14RecordTableInterface
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvProgram

/-!
# The entries of the table on the numbers (Lemma 14.37)

The table `F` of an expansion (`PlusData.F`) is read on the numbers at the positions: a block of `numbers` numbers at
a leaf, one number at the start of a run. An entry program on the labels of the variables, with the marginal of the
record of the expansion as its value, is read on the numbers by splitting the tuple into the blocks of the kinds of
the variables and looking every block up as a label (`blockGuardedProgram`); the kinds are read off the tokens of the
expansion (`varKindsProgram`). Its value at every tuple of numbers is then `F` (`plusEntryP_value`).

* `PlusData.kindWidth`, `PlusData.kindDecode`: the width and the decoder of a kind (`0` a leaf, `a + 1` the start of a
  run on the letter `a`), injective (`kindDecode_injective`);
* `PlusData.F_eq_blockRecord`: `F` is the block record of the marginal at the kinds of the variables;
* `plusKindsP`: the kinds of the variables of the expansion of an input as a program;
* `plusEntryP`, `plusEntryP_value`: the entry program on the numbers and its value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

namespace PlusData

variable (P : PlusData)

/-- The width of a variable of kind `o` (`none` a leaf, `some a` the start of a run on `a`). -/
def widthO (o : Option (Fin P.R.letters)) : ℕ := if o.isSome then 1 else P.numbers

/-- The decoder of the labels of a variable of kind `o` into the numbers at its positions. -/
def decodeO (o : Option (Fin P.R.letters)) : Fin P.labels → Option (Fin (P.widthO o) → Fin P.numbers) :=
  fun a => if h : o.isSome then (P.decodeStart (o.get h) a).map fun t _ => t
    else (P.decodeLeaf a).map fun t i => t (Fin.cast (by simp [widthO, h]) i)

theorem width_eq (c : CExpr P.R.signature) (j : ℕ) : P.width c j = P.widthO (P.kindAt c j) := rfl

theorem decode_eq (c : CExpr P.R.signature) (j : ℕ) : P.decode c j = P.decodeO (P.kindAt c j) := rfl

theorem decodeO_injective (o : Option (Fin P.R.letters)) (a a' : Fin P.labels) (x : Fin (P.widthO o) → Fin P.numbers)
    (h : P.decodeO o a = some x) (h' : P.decodeO o a' = some x) : a = a' := by
  cases o with
  | none =>
    simp only [decodeO, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, Option.map_eq_some_iff] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', e⟩ := h'
    have htt : t' = t := by
      funext i
      have := congrFun e (Fin.cast (by simp [widthO]) i)
      simpa using this
    rw [htt] at ht'
    exact P.decodeLeaf_injective a a' t ht ht'
  | some b =>
    simp only [decodeO, Option.isSome_some, ↓reduceDIte, Option.get_some, Option.map_eq_some_iff] at h h'
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', e⟩ := h'
    have htt : t' = t := congrFun e ⟨0, by simp [widthO]⟩
    rw [htt] at ht'
    exact P.decodeStart_injective b a a' t ht ht'

/-- The kind of a kind index: `0` a leaf, `a + 1` the start of a run on the letter `a`. -/
def kindOfCode (κ : Fin (P.R.letters + 1)) : Option (Fin P.R.letters) :=
  if h : κ.val = 0 then none else some ⟨κ.val - 1, by omega⟩

theorem kindOfCode_kindCode (o : Option (Fin P.R.letters)) : P.kindOfCode (kindCode o) = o := by
  cases o with
  | none => rfl
  | some a =>
    simp only [kindOfCode, kindCode, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

/-- **The width of a kind**: the number of numbers at a leaf, one at the start of a run. -/
def kindWidth (κ : Fin (P.R.letters + 1)) : ℕ := P.widthO (P.kindOfCode κ)

/-- **The decoder of a kind.** -/
def kindDecode (κ : Fin (P.R.letters + 1)) : Fin P.labels → Option (Fin (P.kindWidth κ) → Fin P.numbers) :=
  P.decodeO (P.kindOfCode κ)

theorem kindDecode_injective (κ : Fin (P.R.letters + 1)) (a a' : Fin P.labels)
    (x : Fin (P.kindWidth κ) → Fin P.numbers) (h : P.kindDecode κ a = some x) (h' : P.kindDecode κ a' = some x) :
    a = a' :=
  P.decodeO_injective _ a a' x h h'

/-- The block records at two equal assignments of kinds agree, the tuple read through the equality of the widths. -/
theorem blockRecord_kinds_congr {m : ℕ} {K : Type} [Zero K] (f g : Fin m → Option (Fin P.R.letters)) (h : f = g)
    (r : (Fin m → Fin P.labels) → K) (t : Fin (∑ j, P.widthO (g j)) → Fin P.numbers) :
    blockRecord (fun j => P.widthO (g j)) (fun j => P.decodeO (g j)) r t =
      blockRecord (fun j => P.widthO (f j)) (fun j => P.decodeO (f j)) r (fun i => t (Fin.cast (by rw [h]) i)) := by
  subst h
  rfl

/-- **`F` is the block record of the marginal of the record** at the kinds of the variables, read through the field
embedding. -/
theorem F_eq_blockRecord (ws : WordProgram) (c : CExpr P.R.signature)
    {E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []} {ps : List ℕ}
    (h : CExpr.expandVars P.X ws c = some (⟨[], [], E⟩, ps)) (t : Fin (∑ j : Fin ps.length, P.width c j) → Fin P.numbers) :
    P.F ws c h t = blockRecord (fun j : Fin ps.length => P.width c j) (fun j => P.decode c j)
      (fun z => P.ι (marginal (CExpr.selectOf P.X ws h)
        (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E)) z)) t := by
  unfold F blockRecord
  split_ifs <;> simp

end PlusData

/-! ## The kinds of the variables as a program -/

section Kinds

variable (P : PlusData) {Ctx : Type} (cb : BitEncoding Ctx)

/-- **The kinds of the variables of the expansion of an input** as a program, from a program of the expression:
its tokens, read token by token. -/
def plusKindsP (exprP : Program Ctx (CExpr P.R.signature) cb compressBits) :
    Program Ctx (List (Fin (P.R.letters + 1))) cb (listBitEncoding (finBitEncoding (P.R.letters + 1))) :=
  (varKindsProgram P.R.letters).comp ((SymPlGH.Evaluation.Odd.Record.EvenProg.tokensP (R := P.R)).comp exprP)

theorem ofFn_getD_map {α β : Type} (l : List α) (d : α) (f : α → β) {m : ℕ} (hm : l.length = m) :
    List.ofFn (fun j : Fin m => f (l.getD j d)) = l.map f := by
  subst hm
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem plusKindsP_run (exprP : Program Ctx (CExpr P.R.signature) cb compressBits) (ws : WordProgram) (x : Ctx)
    {E : Σ u v, SymPlGH.Evaluation.Odd.Record.Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars P.X ws (exprP.run x) = some (E, ps)) :
    (plusKindsP P cb exprP).run x =
      List.ofFn fun j : Fin ps.length => kindCode (P.kindAt (exprP.run x) j) := by
  simp only [plusKindsP, Program.comp_run, SymPlGH.Evaluation.Odd.Record.EvenProg.tokensP_run,
    varKindsProgram_tokens]
  exact (ofFn_getD_map _ none _ (CExpr.length_varKinds P.X ws _ h)).symm

end Kinds

/-! ## The entry program on the numbers -/

section Entry

variable (P : PlusData) {Ctx : Type} (cb : BitEncoding Ctx) {Γ : Type} [CommGroup Γ] [Fintype (CommGroup.torsion Γ)]
  {k : ℕ}

/-- **The entry program on the numbers**: the tuple of numbers split into the blocks of the kinds of the variables of
the expansion, every block looked up as a label, and the entry on the labels read at them; no entry when some block
is no label or the blocks do not make up the tuple. -/
def plusEntryP (exprP : Program Ctx (CExpr P.R.signature) cb compressBits)
    (entryL : Program (RecordEntryQuery Ctx P.labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k))) (default : Fin P.labels) :
    Program (RecordEntryQuery Ctx P.numbers) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k)) :=
  blockGuardedProgram cb P.kindWidth P.kindDecode (plusKindsP P cb exprP) entryL none default

theorem ofFn_cast {α : Type} {m n : ℕ} (h : n = m) (t : Fin m → α) :
    List.ofFn (fun i : Fin n => t (Fin.cast h i)) = List.ofFn t := by
  subst h
  rfl

/-- **The entry program on the numbers has the table as its value** (Lemma 14.37): at an input whose expression has
a closed expansion at which the entry on the labels has the marginal of the record as its value, the value of the
entry at every tuple of numbers at the positions is `F`. -/
theorem plusEntryP_value (exprP : Program Ctx (CExpr P.R.signature) cb compressBits)
    (entryL : Program (RecordEntryQuery Ctx P.labels) (Option (ScalarLedger Γ k)) (recordEntryQueryBits cb)
      (optionBitEncoding (scalarLedgerBits Γ k))) (default : Fin P.labels) (val : ScalarLedger Γ k →* P.L.Kˣ)
    (ws : WordProgram) (x : Ctx) {E : SymPlGH.Evaluation.Odd.Record.Expr P.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars P.X ws (exprP.run x) = some (⟨[], [], E⟩, ps))
    (hL : ∀ z' : Fin ps.length → Fin P.labels,
      (entryL.run (x, List.ofFn z')).elim 0 (fun g => ((val g : P.L.Kˣ) : P.L.K)) =
        marginal (CExpr.selectOf P.X ws hE)
          (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E)) z')
    (z : Fin (∑ j : Fin ps.length, P.width (exprP.run x) j) → Fin P.numbers) :
    P.ι (probeCoordinateValue val ((plusEntryP P cb exprP entryL default).run (x, List.ofFn z))) =
      P.F ws (exprP.run x) hE z := by
  let g : Fin ps.length → Option (Fin P.R.letters) := fun j => P.kindAt (exprP.run x) j
  let κ : Fin ps.length → Fin (P.R.letters + 1) := fun j => kindCode (g j)
  have hk : (plusKindsP P cb exprP).run x = List.ofFn κ := plusKindsP_run P cb exprP ws x hE
  have hfg : (fun j => P.kindOfCode (κ j)) = g := funext fun j => P.kindOfCode_kindCode (g j)
  have hsum : (∑ j, P.kindWidth (κ j)) = ∑ j : Fin ps.length, P.width (exprP.run x) j :=
    congrArg (fun f : Fin ps.length → Option (Fin P.R.letters) => ∑ j, P.widthO (f j)) hfg
  have hval := blockGuardedProgram_ofFn cb P.kindWidth P.kindDecode κ (none : Option (ScalarLedger Γ k))
    (fun o => P.ι (probeCoordinateValue val o)) (by simp [probeCoordinateValue]) P.kindDecode_injective
    (plusKindsP P cb exprP) x hk entryL
    (fun z' => P.ι (marginal (CExpr.selectOf P.X ws hE)
      (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E)) z'))
    (fun z' => by rw [← hL z']; rfl) default
    (fun i => z (Fin.cast hsum i))
  rw [PlusData.F_eq_blockRecord]
  have hc := P.blockRecord_kinds_congr (fun j => P.kindOfCode (κ j)) g hfg
    (fun z' => P.ι (marginal (CExpr.selectOf P.X ws hE)
      (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord P.code (P.recOf E)) z')) z
  refine Eq.trans ?_ hc.symm
  refine Eq.trans ?_ hval
  unfold plusEntryP
  rw [ofFn_cast]

end Entry

end SymPlGH.Paper.Section14Record
