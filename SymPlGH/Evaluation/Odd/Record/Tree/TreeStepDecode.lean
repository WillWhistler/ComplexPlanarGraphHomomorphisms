module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeStepRoot
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepProgram
public import SymPlGH.Evaluation.Odd.Record.LabelDecode
public import SymPlGH.Evaluation.Odd.Record.PostfixLabelsProgram
public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintTables

/-!
# The labels of the tree steps read from the legs

Lemmas 12.7, 12.8, 15.18 and 15.23.

The codes read from the legs (`legCodes`) are the code of the block at every position where the legs are the block
of a code and a default code of the kind elsewhere; when the expression has labels they are the codes of labels which
agree with the legs wherever the legs decode (`exists_labels_legCodes`). At these labels the printing stack of the
items complete before a step gives the coded complete parts of the partial tree (`partsAt`, `partsAt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Summation (blocksOf)

/-- Collecting mapped options is mapping the collected list. -/
theorem optAll_map {α β : Type} (f : α → β) : ∀ os : List (Option α),
    optAll (os.map (Option.map f)) = (optAll os).map (List.map f)
  | [] => rfl
  | none :: os => rfl
  | some a :: os => by
    simp only [List.map_cons, Option.map_some, optAll]
    rw [optAll_map f os]
    cases optAll os <;> rfl

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {laws : R.Laws}
variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)

/-- **The default code of a kind**: the code of `1` for a slot permutation, `0` for a reader slot. -/
def dfltCode (hd : 0 < d) (κ : Fin (R.letters + 1)) : Fin d := if κ.val = 0 then code 1 else ⟨0, hd⟩

/-- **The codes read from the legs**: the code of the block of the legs at every position where it is the block of a
code, the default code of the kind elsewhere. -/
def legCodes (hd : 0 < d) (ks : List (Fin (R.letters + 1))) (legs : List (Fin q)) : List (Fin d) :=
  ((Summation.foundCodes CL.kindWidth (CL.kindBlocks code) ks legs).zip ks).map fun p =>
    p.1.getD (R.dfltCode code hd p.2)

/-- The lookup of the block of the legs at a position of a closed expression. -/
def lookupAt (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q) (i : Fin (Expr.arity e)) :
    Option (Fin d) :=
  (Summation.blockLookupProgram CL.kindWidth (CL.kindBlocks code)).run
    (Expr.kindAt e i, List.ofFn (blocksOf (CL.termWidth e) a i))

/-- The leg codes of an expression are its legs with default codes. -/
theorem legCodes_legs (hd : 0 < d) (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q) :
    R.legCodes code CL hd (List.ofFn (Expr.kindAt e)) (List.ofFn a) =
      List.ofFn fun i => (R.lookupAt code CL e a i).getD (R.dfltCode code hd (Expr.kindAt e i)) := by
  unfold legCodes
  rw [R.foundCodes_legs code CL]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [lookupAt]

/-- A position whose legs are the block of no code is looked up to nothing. -/
theorem lookupAt_eq_none_iff (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q)
    (i : Fin (Expr.arity e)) :
    R.lookupAt code CL e a i = none ↔ ∀ c : Fin d, CL.termBlocks code e i c ≠ some (blocksOf (CL.termWidth e) a i) := by
  constructor
  · intro h c hc
    have := R.lookup_of_decode code CL (Expr.kindAt e i) hc
    unfold lookupAt at h
    have h2 : (some c : Option (Fin d)) = none := this.symm.trans h
    simp at h2
  · intro h
    cases hl : R.lookupAt code CL e a i with
    | none => rfl
    | some c =>
      exact absurd (R.decode_of_lookup code CL (Expr.kindAt e i) hl) (h c)

/-- **Labels read from the legs** (Section 12): when an expression has labels, the codes read from the legs are the
codes of labels agreeing with the legs at every position where the legs are the block of a code. -/
theorem exists_labels_legCodes (hd : 0 < d) (e : Expr R.signature [] []) (a : Fin (R.legArity laws CL e) → Fin q)
    (hn : Nonempty (Expr.Labels R.Perms R.readerCount e)) :
    ∃ ℓ : Expr.Labels R.Perms R.readerCount e,
      Expr.encode code hr e ℓ = R.legCodes code CL hd (List.ofFn (Expr.kindAt e)) (List.ofFn a) ∧
      ∀ i : Fin (Expr.arity e), (∃ c : Fin d, CL.termBlocks code e i c = some (blocksOf (CL.termWidth e) a i)) →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ i) = some (blocksOf (CL.termWidth e) a i) := by
  classical
  let valid : List ℕ := R.validCodes code
  let rc : ℕ → ℕ := fun x => if hx : x < R.letters then R.readerCount ⟨x, hx⟩ else 0
  have hvalid : ∀ x : ℕ, x ∈ valid ↔ ∃ g : R.Perms, (code g).val = x := R.mem_validCodes code
  have hrc : ∀ x : Fin R.letters, rc x.val = R.readerCount x := fun x => by simp [rc, x.isLt]
  -- every kind of a position of an expression with labels has a code
  obtain ⟨ℓ'⟩ := hn
  have henc := checkK_encode code hr valid rc hvalid hrc e ℓ'
  rw [← Expr.ofFn_kindAt e, checkK_iff] at henc
  obtain ⟨hlen', hall'⟩ := henc
  set cs := R.legCodes code CL hd (List.ofFn (Expr.kindAt e)) (List.ofFn a) with hcs
  rw [R.legCodes_legs code CL hd e a] at hcs
  have hck' : checkK valid rc ((List.ofFn (Expr.kindAt e)).map Fin.val) (cs.map Fin.val) = true := by
    rw [checkK_iff]
    refine ⟨by simp [hcs], fun i hi => ?_⟩
    have hi' : i < Expr.arity e := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, hcs]
    cases hl : R.lookupAt code CL e a ⟨i, hi'⟩ with
    | some c =>
      exact R.okKind_of_kindBlocks code CL valid rc hvalid hrc _ (R.decode_of_lookup code CL _ hl)
    | none =>
      simp only [Option.getD_none]
      have h' := hall' i hi
      simp only [List.getElem_map, List.getElem_ofFn] at h'
      unfold okKind at h' ⊢
      unfold dfltCode
      split_ifs at h' ⊢ with hk
      · simpa using (hvalid _).mpr ⟨1, rfl⟩
      · simp only [decide_eq_true_eq] at h' ⊢
        omega
  have hck : checkK valid rc ((Expr.kindIdx e).map Fin.val) (cs.map Fin.val) = true := by
    rwa [← Expr.ofFn_kindAt e]
  obtain ⟨ℓ, hℓ⟩ := eq_encode_of_checkK code hr valid rc hvalid hrc e cs hck
  refine ⟨ℓ, hℓ.symm, fun i ⟨c, hc⟩ => ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c', R.lookupAt code CL e a i = some c' :=
    Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr fun h0 =>
      ((R.lookupAt_eq_none_iff code CL e a i).mp h0) c hc)
  have hcode : Expr.codeTuple code hr e ℓ i = c' := by
    have h1 := congrArg (fun l : List (Fin d) => l[i.val]?) hℓ
    simp only [hcs, List.getElem?_ofFn, hc'] at h1
    rw [← R.getD_encode_eq_codeTuple code hr e ℓ i, List.getD_eq_getElem?_getD, ← h1]
    simp
  rw [hcode]
  exact R.decode_of_lookup code CL _ hc'

end RecordDatum

/-- **The coded complete parts before a step** from the token word, the completion steps of its tokens and a word of
codes: the coded trees of the entries pushed by the printing stack on the items complete after `J` steps. -/
def partsAt (T : PTables) (toks : List ExprToken) (fins codes : List ℕ) (J : ℕ) :
    Option (List (List ℕ × List ℕ)) :=
  optAll ((((doneItems J (toks.zip (PostfixProgram.postLabelsProgram.run (toks, codes))) fins).foldl
    (printStep T) []).reverse).map fun E => E.2.2.2.1)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
variable {w : List (Fin R.letters)} (m : Expr R.signature [] w) (c : Expr R.signature w [])

open Bend in
/-- **The coded complete parts before a step at labels** are the codes of the complete parts of the partial tree
(Lemmas 12.7 and 12.8 and Theorem 15.20). -/
theorem partsAt_eq {T : PTables} (hS : R.PSpec code T) (hm : IsFlatTreeState m) {J : ℕ}
    (hJ : J ≤ R.treeStepCount m) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    partsAt T (Expr.comp m c).tokens (seFins (seOf (Expr.comp m c)))
        ((Expr.encode code hr (Expr.comp m c) ℓ).map Fin.val) J =
      (optAll (R.piecesT laws m ℓ.2.1 J)).map (List.map (R.codeA code)) := by
  unfold partsAt
  rw [PostfixProgram.postLabelsProgram_run code hr, R.doneItems_root code hr m c hJ ℓ]
  obtain ⟨P, h1, h2⟩ := R.foldl_doneItems laws code hr hS hm J hJ ℓ.2.1 []
  rw [h1, List.append_nil, List.reverse_reverse, h2, optAll_map]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
