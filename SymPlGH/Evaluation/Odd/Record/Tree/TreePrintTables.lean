module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintAssembly
public import SymPlGH.Evaluation.Odd.Record.OverlapTokensProgram

/-!
# The tables of the tree printer exist

Theorem 15.20 (fixed finite data of the record datum).

For a record datum and an injective label code there are tables of the tree printer: the vertex
tables, a multiplication and an inverse on label codes, the code of the unit, the numbers of letters
and coupons and the reader counts, with their bounds (`exists_printTables`). The list of the valid
label codes is `validCodes`, and the printed node codes are never empty (`physCodes_nodes_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open TreePrint TreeFold

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {d : ℕ}
  (code : R.Perms ↪ Fin d)

/-- The slot action fixes indices at or beyond the reader bound. -/
theorem slotAct_large (g : R.Perms) (a : Fin R.letters) (i : ℕ) (h : R.readerBound ≤ i) :
    R.slotAct g a i = i := by
  unfold RecordDatum.slotAct
  rw [dite_eq_right_iff]
  intro hi
  exact absurd (lt_of_lt_of_le hi (R.readerCount_le a)) (by omega)

/-- The physical codes have a positive number of nodes. -/
theorem physCodes_nodes_pos : 0 < (R.physCodes code code.injective).nodes := by
  simp only [physCodes, ppayBound]
  omega

/-- The list of the valid label codes. -/
def validCodes : List ℕ := (Finset.univ : Finset R.Perms).toList.map fun g => (code g).val

/-- A code is valid exactly when it is the code of some permutation. -/
theorem mem_validCodes (c : ℕ) : c ∈ R.validCodes code ↔ ∃ g : R.Perms, (code g).val = c := by
  simp [validCodes]

/-- A natural below `b` is below `2 ^ b`. -/
theorem lt_two_pow_of_lt {x b : ℕ} (h : x < b) : x < 2 ^ b := lt_trans h Nat.lt_two_pow_self

/-- **The tables of the tree printer exist.** -/
theorem exists_printTables :
    ∃ (T : PTables) (M₀ B M tb : ℕ), R.PSpec code T ∧ PTBound T M₀ B ∧ TableBound T.toFoldTables M tb ∧
      (∀ (g : R.Perms) (a : Fin R.letters) (i : ℕ), T.actNat (code g).val a.val i = R.slotAct g a i) ∧
      (∀ k : Fin R.signature.coupons, k.val ∈ T.emptyIn ↔ R.signature.input k = []) := by
  classical
  obtain ⟨X, M, tb, hout, hact, hin, hX⟩ :=
    exists_xtables (S := R.signature) code R.slotAct R.readerBound R.slotAct_large
  let C := R.signature.coupons
  let outT : List (List ℕ) := (List.finRange C).map fun k => (R.signature.output k).map Fin.val
  let inT : List (List ℕ) := (List.finRange C).map fun k => (R.signature.input k).map Fin.val
  let X' : XTables := ⟨⟨outT, X.actKeys, X.actVal⟩, X.emptyIn⟩
  let mkeys : List (ℕ × ℕ) := (Finset.univ : Finset R.Perms).toList.flatMap fun x =>
    (Finset.univ : Finset R.Perms).toList.map fun y => ((code x).val, (code y).val)
  let mval : ℕ × ℕ → ℕ := fun key =>
    if h : (∃ x : R.Perms, (code x).val = key.1) ∧ (∃ y : R.Perms, (code y).val = key.2) then
      (code (h.1.choose * h.2.choose)).val else 0
  let ikeys : List ℕ := (Finset.univ : Finset R.Perms).toList.map fun x => (code x).val
  let ival : ℕ → ℕ := fun c => if h : ∃ x : R.Perms, (code x).val = c then (code h.choose⁻¹).val else 0
  let T : PTables := ⟨X', inT, mkeys, mval, ikeys, ival, (code 1).val, R.letters, C,
    List.ofFn fun a : Fin R.letters => R.readerCount a⟩
  have hgetD : ∀ (l : List (List ℕ)) (k : ℕ) (P : List ℕ → Prop), P [] → (∀ x ∈ l, P x) →
      P (l.getD k []) := by
    intro l k P h0 h1
    rw [List.getD_eq_getElem?_getD]
    cases h : l[k]? with
    | none => exact h0
    | some x => exact h1 x (List.mem_of_getElem? h)
  have houtX : ∀ k, T.outLetters k = if k < C then X.outLetters k else [] := by
    intro k
    show outT.getD k [] = _
    split_ifs with h
    · rw [hout ⟨k, h⟩]; simp [outT, List.getD_eq_getElem?_getD, h]
    · simp [outT, List.getD_eq_getElem?_getD, h]
  have hT_out : ∀ k, (T.outLetters k).length ≤ M := by
    intro k
    rw [houtX]
    split_ifs
    · exact hX.out_len k
    · simp
  have hlet : ∀ l ∈ outT ++ inT, ∀ x ∈ l, x < R.letters := by
    intro l hl x hx
    simp only [List.mem_append, outT, inT, List.mem_map, List.mem_finRange, true_and] at hl
    rcases hl with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      exact a.2
  let M₀ := M + (inT.map List.length).sum
  let Bd := R.letters + d + C + 1
  have hd : ∀ g : R.Perms, (code g).val < 2 ^ Bd := fun g =>
    lt_two_pow_of_lt (by have := (code g).2; omega)
  refine ⟨T, M₀, Bd, M, tb, ⟨fun k => ?_, fun k => ?_, fun x y => ?_, fun x => ?_, rfl, rfl, rfl, fun a => ?_⟩,
    ⟨fun k => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, fun a b => ?_, fun a => ?_, hd 1, ?_, ?_⟩,
    ⟨hT_out, hX.M_lt, hX.act_lt⟩, hact, hin⟩
  · show outT.getD k.val [] = _
    simp [outT, C, List.getD_eq_getElem?_getD]
  · show inT.getD k.val [] = _
    simp [inT, C, List.getD_eq_getElem?_getD]
  · have hmem : ((code x).val, (code y).val) ∈ mkeys := by
      simp only [mkeys, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨x, y, rfl⟩
    have hex : (∃ x' : R.Perms, (code x').val = (code x).val) ∧
        (∃ y' : R.Perms, (code y').val = (code y).val) := ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    have h1 : hex.1.choose = x := code.injective (Fin.val_injective hex.1.choose_spec)
    have h2 : hex.2.choose = y := code.injective (Fin.val_injective hex.2.choose_spec)
    show (if _ ∈ mkeys then mval _ else 0) = _
    simp only [hmem, ↓reduceIte, mval]
    rw [dite_eq_left_of_eq_true (eq_true hex), h1, h2]
  · have hmem : (code x).val ∈ ikeys := by
      simp only [ikeys, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨x, rfl⟩
    have hex : ∃ x' : R.Perms, (code x').val = (code x).val := ⟨x, rfl⟩
    have h1 : hex.choose = x := code.injective (Fin.val_injective hex.choose_spec)
    show (if _ ∈ ikeys then ival _ else 0) = _
    simp only [hmem, ↓reduceIte, ival]
    rw [dite_eq_left_of_eq_true (eq_true hex), h1]
  · show (List.ofFn fun a : Fin R.letters => R.readerCount a).getD a.val 0 = _
    simp [List.getD_eq_getElem?_getD]
  · exact le_trans (hT_out k) (by omega)
  · show ∀ x ∈ outT.getD k [], x < 2 ^ Bd
    refine hgetD outT k (fun l => ∀ x ∈ l, x < 2 ^ Bd) (by simp) fun l hl x hx => lt_two_pow_of_lt ?_
    have := hlet l (List.mem_append_left _ hl) x hx
    omega
  · show (inT.getD k []).length ≤ M₀
    refine hgetD inT k (fun l => l.length ≤ M₀) (by simp) fun l hl => ?_
    have := List.le_sum_of_mem (List.mem_map.mpr ⟨l, hl, rfl⟩ : l.length ∈ inT.map List.length)
    omega
  · show ∀ x ∈ inT.getD k [], x < 2 ^ Bd
    refine hgetD inT k (fun l => ∀ x ∈ l, x < 2 ^ Bd) (by simp) fun l hl x hx => lt_two_pow_of_lt ?_
    have := hlet l (List.mem_append_right _ hl) x hx
    omega
  · show (if _ ∈ mkeys then mval _ else 0) < 2 ^ Bd
    split_ifs
    · simp only [mval]
      split_ifs
      · exact hd _
      · exact Nat.two_pow_pos _
    · exact Nat.two_pow_pos _
  · show (if _ ∈ ikeys then ival _ else 0) < 2 ^ Bd
    split_ifs
    · simp only [ival]
      split_ifs
      · exact hd _
      · exact Nat.two_pow_pos _
    · exact Nat.two_pow_pos _
  · exact lt_two_pow_of_lt (show R.letters < Bd by omega)
  · exact lt_two_pow_of_lt (show C < Bd by omega)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
