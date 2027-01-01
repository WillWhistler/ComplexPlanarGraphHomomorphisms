module

public import SymPlGH.Paper.Section14PlusDiscFamilyFoldCost
public import SymPlGH.Paper.Section14PlusDiscFamilyTableCash

/-! Charging marked references once in the table of symbolic discs (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB RB)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)


open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P)
    (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (sstep : SStep P) (own : SDiscCtx → ℕ → ENode → ℕ)

/-- Coefficient and exponent of the cap at a polynomial bound `C * (s + 1)^d`
for the contribution of any individual node. -/
def discTableC (C : ℕ) := 1000 * (2 * C + 2)^2
def discTableD (d : ℕ) := 2 * d + 5

private theorem fold_final_poly (C d N L : ℕ) (hL : L ≤ N) :
    1000 * (L + 1) * (((2 * C + 1) * (N + 1) ^ (d + 2)) + 1)^2 ≤
      discTableC C * (N + 1) ^ discTableD d := by
  have he : (2 * C + 1) * (N + 1) ^ (d + 2) + 1 ≤
      (2 * C + 2) * (N + 1) ^ (d + 2) := by
    have ht : 0 < (N + 1) ^ (d + 2) := Nat.pow_pos (Nat.succ_pos _)
    rw [Nat.succ_mul (2 * C + 1) ((N + 1) ^ (d + 2))]
    omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left 1000 (Nat.add_le_add_right hL 1)) (Nat.pow_le_pow_left he 2)).trans ?_
  unfold discTableC discTableD
  rw [Nat.mul_pow, ← pow_mul, show 2 * d + 5 = (d + 2) * 2 + 1 by omega, pow_succ]
  exact le_of_eq (by ring)

private theorem fold_row_poly (C d N L : ℕ) (hL : L ≤ N) :
    L * ((L + 2) * (C * (N + 1)^d)) ≤ (2 * C + 1) * (N + 1) ^ (d + 2) := by
  have h₁ : L ≤ N + 1 := by omega
  have h₂ : L + 2 ≤ 2 * (N + 1) := by omega
  refine (Nat.mul_le_mul h₁ (Nat.mul_le_mul_right _ h₂)).trans ?_
  rw [pow_add, Nat.succ_mul (2 * C) ((N + 1) ^ d * (N + 1) ^ 2)]
  refine le_trans ?_ (Nat.le_add_right _ _)
  exact le_of_eq (by ring)

private theorem fold_input_bounds (c : SDiscCtx) (xs : List (Bool × (ℕ × ENode))) :
    let N := (prodBitEncoding (LTB P) (listBitEncoding selemBits)).size ([], xs.map fun x => (x,c))
    xs.length ≤ N ∧ (xs ≠ [] → sctxBits.size c ≤ N) := by
  have hl := length_le_listBitEncodingSize selemBits (xs.map fun x => (x,c))
  simp only [List.length_map] at hl
  simp only [prodBitEncoding_size]
  constructor
  · omega
  · intro h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.map_cons, listBitEncoding_size_cons', selemBits, prodBitEncoding_size]
      omega

theorem sFoldM_hbound (hspec : ∀ e, StepCountSpec Cat legOf sstep own e)
    (C d : ℕ) (c : SDiscCtx) (hc : c.Sound Cat) (xs : List (Bool × (ℕ × ENode)))
    (hd : (xs.flatMap discUsedRefs).Nodup)
    (hown : ∀ x ∈ xs, x.1 = true → own c x.2.1 x.2.2 ≤ C * (sctxBits.size c + 1)^d)
    (k : ℕ) (hk : k ≤ xs.length) :
    (LTB P).size ((sFoldM legOf sstep c (xs.take k)).map (SNodeParts.toks Cat c.1.program)) ≤
      discTableC C * ((prodBitEncoding (LTB P) (listBitEncoding selemBits)).size
        ([], xs.map fun x => (x, c)) + 1) ^ discTableD d := by
  let N := (prodBitEncoding (LTB P) (listBitEncoding selemBits)).size ([], xs.map fun x => (x,c))
  have hin := fold_input_bounds (P := P) c xs
  have ht : (xs.take k).length ≤ N := (List.length_take_le _ _).trans (hk.trans hin.1)
  let B := (2 * C + 1) * (N + 1) ^ (d + 2)
  let ss := sFoldM legOf sstep c (xs.take k)
  have hs : ss.length = (xs.take k).length := by
    simp only [ss, sFoldM, length_snocFold, List.length_nil, Nat.zero_add]
  change (LTB P).size (ss.map (SNodeParts.toks Cat c.1.program)) ≤ discTableC C * (N + 1)^discTableD d
  apply le_trans _ (fold_final_poly C d N ss.length (hs.le.trans ht))
  by_cases hx : xs = []
  · have he : ss = [] := by simp [ss, sFoldM, snocFold, hx]
    rw [he, List.map_nil, LTB, lsize_nil, List.length_nil]
    have hpow : 0 < (B + 1)^2 := by positivity
    change 2 ≤ 1000 * (0 + 1) * (B + 1)^2
    omega
  have hctx : sctxBits.size c ≤ N := hin.2 hx
  have hl : LNB.size (wordLens (Cat.plusProgram c.1.program)) ≤ B := by
    have hm : N + 1 ≤ (N + 1) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have hb : (N + 1) ^ (d + 2) ≤ B := Nat.le_mul_of_pos_left _ (by omega)
    rw [← hc]
    simp only [sctxBits, prodBitEncoding_size] at hctx
    omega
  have ht' : ((xs.take k).flatMap discUsedRefs).Nodup := by
    have he := congrArg (List.flatMap discUsedRefs) (List.take_append_drop k xs)
    rw [List.flatMap_append] at he
    rw [← he] at hd
    exact hd.of_append_left
  have hcost : ∀ s ∈ ss, partsCount Cat c.1.program s + partsPay Cat c.1.program s ≤ B := by
    have howns : ∀ x ∈ xs.take k, x.1 = true → own c x.2.1 x.2.2 ≤ C * (N + 1)^d := by
      intro x hxm hmark
      exact (hown _ (List.mem_of_mem_take hxm) hmark).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hctx _) _))
    intro s h
    exact (sFoldM_cost Cat legOf sstep own hspec c hc _ ht' _ howns s h).trans
      (fold_row_poly C d N _ ht)
  exact sPartsTable_size Cat c.1.program ss B hl
    (fun s h => (Nat.le_add_right _ _).trans (hcost s h))
    (fun s h => (Nat.le_add_left _ _).trans (hcost s h))


end SymPlGH.Paper.Section14Record
