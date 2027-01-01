module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapToks
public import SymPlGH.Paper.Section14PlusDiscFamilyCtx
public import SymPlGH.Paper.Section14PlusDiscFamilyExtractProgram

/-!
# The own parts of the nodes from their programs (Lemma 14.36)

The own part of a node (`ownD`): the number of tokens, the size of the local tensor in the port and the largest token
of its symbolic parts, the earlier nodes of the context all read as a dummy disc (`senvL`). At the nodes of a record it
is polynomial in the size of the context (`ownOfStepP`): the parts are printed by the program of the node on an input
polynomial in the size of the context, and the measures of parts are at most the size of their tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner

variable {P : PlusData}

/-! ## Measures of tokens and their sizes -/

theorem zeroLen_size (x : DTok P) : (dtokBits P).size (zeroLen x) ≤ (dtokBits P).size x := by
  obtain ⟨a, b, c, d, f⟩ := x
  simp only [zeroLen, dtokBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, Nat.size_zero]
  omega

theorem lsize_cons_ge {α : Type} (e : BitEncoding α) (x : α) (l : List α) :
    e.size x + (listBitEncoding e).size l ≤ (listBitEncoding e).size (x :: l) := by
  rw [listBitEncoding_size_cons']; omega

theorem sum_size_le_lsize {α : Type} (e : BitEncoding α) : ∀ l : List α,
    (l.map e.size).sum ≤ (listBitEncoding e).size l
  | [] => Nat.zero_le _
  | x :: l => by
      have := sum_size_le_lsize e l
      have := lsize_cons_ge e x l
      simp only [List.map_cons, List.sum_cons]; omega

theorem tokCount_le_size (t : Option (List (DTok P))) : tokCount t ≤ (optionBitEncoding (dtoksBits P)).size t := by
  cases t with
  | none => simp [tokCount]
  | some l =>
      have := lsize_ge_length (dtokBits P) l
      simp only [tokCount, Option.map_some, Option.getD_some, optionBitEncoding_size_some, dtoksBits]; omega

theorem foldr_max_le_sum (l : List ℕ) : l.foldr max 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, List.sum_cons]; omega

theorem paySum_le_size (t : Option (List (DTok P))) : paySum t ≤ (optionBitEncoding (dtoksBits P)).size t := by
  cases t with
  | none => simp [paySum]
  | some l =>
      simp only [paySum, Option.getD_some, optionBitEncoding_size_some, dtoksBits]
      have h1 : (l.map fun x => (dtokBits P).size (zeroLen x)).sum ≤ (l.map (dtokBits P).size).sum :=
        List.sum_le_sum (fun x _ => zeroLen_size x)
      have h2 := sum_size_le_lsize (dtokBits P) l
      omega

theorem payMax_le_size (t : Option (List (DTok P))) : payMax t ≤ (optionBitEncoding (dtoksBits P)).size t := by
  have h := paySum_le_size t
  simp only [payMax, paySum] at h ⊢
  exact le_trans (foldr_max_le_sum _) h

variable (Cat : PlusCatalogue P) (ws : WordProgram)

theorem parts_le_toks (s : SNodeParts P) :
    max (partsCount Cat ws s) (max (partsPort s) (partsPay Cat ws s)) ≤ (tokPartsBits P).size (s.toks Cat ws) := by
  simp only [partsCount, partsPort, partsPay, SNodeParts.toks, tokPartsBits, prodBitEncoding_size]
  have a1 := tokCount_le_size (s.disc.map (Disc.stoks Cat ws))
  have a2 := tokCount_le_size (s.body.map (Body.stoks Cat ws))
  have a3 := tokCount_le_size (s.port.map (Term.stoks (P := P)))
  have b1 := payMax_le_size (s.disc.map (Disc.stoks Cat ws))
  have b2 := payMax_le_size (s.body.map (Body.stoks Cat ws))
  have b3 := payMax_le_size (s.port.map (Term.stoks (P := P)))
  have c3 := paySum_le_size (s.port.map (Term.stoks (P := P)))
  simp only [max_def]
  split_ifs <;> omega

/-! ## Sizes at the nodes of a record -/

theorem exprs_size_le (r : Record) : (listBitEncoding enodeBits).size r.exprs ≤ recordData.size r := by
  change _ ≤ recordFieldsBits.size r.fields
  simp only [recordFieldsBits, prodBitEncoding_size, Record.fields]
  omega

theorem node_size_le (r : Record) (i : ℕ) (e : ENode) (h : r.exprs[i]? = some e) :
    enodeBits.size e ≤ recordData.size r :=
  le_trans (size_le_lsize_of_mem enodeBits r.exprs e (List.mem_of_getElem? h)) (exprs_size_le r)

theorem addr_size_le (r : Record) (i : ℕ) (e : ENode) (h : r.exprs[i]? = some e) : NB.size i ≤ recordData.size r := by
  have hi : i < r.exprs.length := (List.getElem?_eq_some_iff.mp h).1
  have h1 := lsize_ge_length enodeBits r.exprs
  have h2 := exprs_size_le r
  have h3 : NB.size i ≤ i := by rw [natBitEncoding_size_eq_natSize]; exact Nat.size_le.mpr (Nat.lt_two_pow_self)
  omega

theorem ctx_size_ge (c : SDiscCtx) :
    recordData.size c.1 + 2 * (c.2.1.length + 1) ≤ 2 * sctxBits.size c + 2 := by
  have := lsize_ge_length OLegsB c.2.1
  simp only [sctxBits, prodBitEncoding_size, LAccB] at *
  omega

/-! ## The own part -/

/-- **The earlier nodes of a context read as a dummy disc**, those off the items of the context as no part. -/
def senvL (c : SDiscCtx) : ℕ → SNodeParts P := fun j => if j < c.2.1.length then dummyParts else sNone

/-- **The own part of a node**: the measures of its symbolic parts, the earlier nodes read as a dummy disc. -/
def ownD (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P) (c : SDiscCtx) (i : ℕ)
    (e : ENode) : ℕ :=
  let s := sstep c.1.program (legOf c.1) c.legs c.2.2.1 (senvL c) i e
  max (partsCount Cat c.1.program s) (max (partsPort s) (partsPay Cat c.1.program s))

theorem getD_replicate_dummy (c : SDiscCtx) (j : ℕ) :
    (List.replicate c.2.1.length (dummyParts (P := P))).getD j sNone = senvL c j := by
  unfold senvL
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default]
    simp only [List.length_replicate]; omega

/-- **The own part of a node is polynomial in the size of the context at the nodes of a record**, where a program
prints the parts of the nodes. -/
theorem ownOfStepP (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (sstep : SStep P)
    (stepP : Program (SIn P) (TokParts P) (sinBits P) (tokPartsBits P)) (Q : ENode → Prop)
    (hspec : ∀ e, Q e → StepProgSpec Cat legOf sstep stepP e) :
    ∃ A B : ℕ, ∀ (c : SDiscCtx) (i : ℕ) (e : ENode), Q e → c.Sound Cat → c.1.exprs[i]? = some e →
      ownD Cat legOf sstep c i e ≤ A * (sctxBits.size c + 1) ^ B := by
  obtain ⟨C, d, hb⟩ := stepP.outputSize
  set s0 := (tokPartsBits P).size ((dummyParts (P := P)).toks Cat []) with hs0d
  refine ⟨C * (16 * (s0 + 6)) ^ d, d, ?_⟩
  intro c i e hQ hc he
  set sl := List.replicate c.2.1.length (dummyParts (P := P)) with hsld
  have hrun := hspec e hQ c sl i hc
  have hsenv : (fun j => sl.getD j sNone) = senvL c := funext (getD_replicate_dummy c)
  rw [hsenv] at hrun
  have h1 : ownD Cat legOf sstep c i e ≤ (tokPartsBits P).size (stepP.run (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c)) := by
    rw [hrun]; exact parts_le_toks Cat c.1.program _
  refine le_trans h1 (le_trans (hb _) ?_)
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have hs0 : ∀ x ∈ sl.map (SNodeParts.toks Cat c.1.program), (tokPartsBits P).size x ≤ s0 := by
    intro x hx
    simp only [hsld, List.map_replicate, List.mem_replicate] at hx
    rw [hx.2]; rfl
  have hsl := lsize_le_of_forall (tokPartsBits P) s0 _ hs0
  have hlen : (sl.map (SNodeParts.toks Cat c.1.program)).length = c.2.1.length := by simp [hsld]
  rw [hlen] at hsl
  have hi := addr_size_le c.1 i e he
  have hE := node_size_le c.1 i e he
  have hC := ctx_size_ge c
  have hx : (sinBits P).size (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) + 1 ≤
      16 * (s0 + 6) * (sctxBits.size c + 1) := by
    simp only [sinBits]
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
    dsimp only
    have hL : c.2.1.length ≤ sctxBits.size c := by omega
    have hmul : c.2.1.length * (s0 + 1) ≤ sctxBits.size c * (s0 + 1) := Nat.mul_le_mul_right _ hL
    have hexp : 16 * (s0 + 6) * (sctxBits.size c + 1) =
        16 * (sctxBits.size c * (s0 + 1)) + 80 * sctxBits.size c + 16 * s0 + 96 := by ring
    refine le_trans ?_ hexp.symm.le
    generalize c.2.1.length * (s0 + 1) = p at hsl hmul
    generalize sctxBits.size c * (s0 + 1) = q at hmul ⊢
    omega
  calc ((sinBits P).size (((i, e), sl.map (SNodeParts.toks Cat c.1.program)), c) + 1) ^ d
      ≤ (16 * (s0 + 6) * (sctxBits.size c + 1)) ^ d := Nat.pow_le_pow_left hx d
    _ = (16 * (s0 + 6)) ^ d * (sctxBits.size c + 1) ^ d := by rw [Nat.mul_pow]

end SymPlGH.Paper.Section14Record
