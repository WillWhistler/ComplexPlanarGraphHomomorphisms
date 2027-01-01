module

public import SymPlGH.Paper.Section14PlusDiscFamilyOffPorts
public import SymPlGH.Paper.Section14CompositeDetachedDisc

/-!
# Expansion arities of crossings of a list of ports

At each crossing the identity along all the remaining ports contributes the
arity of that suffix. The sum of these contributions depends only on the
number of ports. The other contributions depend on the length of their word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

/-- The arities of the identities on all proper suffixes of a list of ports. -/
def coIdSum (n : ℕ) : ℕ := if n = 0 then 0 else 1 + (n - 1) * (n - 1)

def coLeftAr (n m : ℕ) : ℕ := 1 + 12 * n + 6 * m + coIdSum n

def coRightAr (n m : ℕ) : ℕ := 1 + 32 * n + 30 * m + coIdSum n

/-- Bending the two colour legs adds two identity strings, four single identities,
two colour bends and eight composition or tensor nodes. -/
def coDualAr (n m : ℕ) : ℕ := coLeftAr n m + 2 * coIdAr n + 42

theorem coIdSum_succ (n : ℕ) : coIdSum (n + 1) = coIdSum n + coIdAr n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [coIdSum, coIdAr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

private theorem coCross_id {n : ℕ} {S : CouponSignature n} (lw : CToken → ℕ) (p : ℕ × Bool) :
    ecAr lw (.identity p : CExpr S) = 1 := by
  simp [ecAr, ecArT, CExpr.tokens, ecW]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lw : CToken → ℕ)

theorem coAr_crossLeftRev (s c : Bool) (ps : List (ℕ × Bool))
    (hL : ∀ p ∈ ps, ecAr lw (Cat.crossLeft1 ws s c p) =
      6 * (portWordAt (Cat.plusProgram ws) p).length + 8) :
    ecAr lw (Cat.crossLeftRev ws s c ps) = coLeftAr ps.length (Cat.pws ws ps).length := by
  induction ps with
  | nil => exact coCross_id lw _
  | cons p ps ih =>
    have ht := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    rw [PlusCatalogue.crossLeftRev, ecAr_comp, ecAr_tensor, ecAr_tensor, coAr_idPorts, List.length_reverse,
      hL p List.mem_cons_self, ht, coCross_id, pws_cons, List.length_append, List.length_cons]
    unfold coLeftAr
    rw [coIdSum_succ]
    omega

theorem coAr_crossLeft (s c : Bool) (ps : List (ℕ × Bool))
    (hL : ∀ p ∈ ps, ecAr lw (Cat.crossLeft1 ws s c p) =
      6 * (portWordAt (Cat.plusProgram ws) p).length + 8) :
    ecAr lw (Cat.crossLeft ws s c ps) = coLeftAr ps.length (Cat.pws ws ps).length := by
  rw [PlusCatalogue.crossLeft, coAr_crossLeftRev Cat ws lw s c ps.reverse
    (fun p hp => hL p (List.mem_reverse.mp hp)), List.length_reverse]
  simp only [PlusCatalogue.pws, List.length_flatMap, List.map_reverse, List.sum_reverse]

theorem coAr_crossRight (s c : Bool) (ps : List (ℕ × Bool))
    (hR : ∀ p ∈ ps, ecAr lw (Cat.crossRight1 ws s c p) =
      30 * (portWordAt (Cat.plusProgram ws) p).length + 28) :
    ecAr lw (Cat.crossRight ws s c ps) = coRightAr ps.length (Cat.pws ws ps).length := by
  induction ps with
  | nil => exact coCross_id lw _
  | cons p ps ih =>
    have ht := ih fun q hq => hR q (List.mem_cons_of_mem _ hq)
    rw [PlusCatalogue.crossRight, ecAr_comp, ecAr_tensor, ecAr_tensor, coAr_idPorts,
      hR p List.mem_cons_self, ht, coCross_id, pws_cons, List.length_append, List.length_cons]
    unfold coRightAr
    rw [coIdSum_succ]
    omega

theorem coAr_crossDualExpr (s : Bool) (ps : List (ℕ × Bool))
    (hL : ∀ p ∈ ps, ecAr lw (Cat.crossLeft1 ws s false p) =
      6 * (portWordAt (Cat.plusProgram ws) p).length + 8)
    (hc : lw (capTok (Cat.colourPort ws s false)) = 15)
    (hu : lw (cupTok (Cat.colourPort ws s false)) = 15) :
    ecAr lw (crossDualExpr Cat ws s ps) = coDualAr ps.length (Cat.pws ws ps).length := by
  have hcap : ecAr lw (.cap (Cat.colourPort ws s false) : CExpr P.R.signature) = 15 := by
    simp [ecAr, ecArT, CExpr.tokens, ecW, hc]
  have hcup : ecAr lw (.cup (Cat.colourPort ws s false) : CExpr P.R.signature) = 15 := by
    simp [ecAr, ecArT, CExpr.tokens, ecW, hu]
  simp only [crossDualExpr, ecAr_comp, ecAr_tensor, coAr_idPorts, coCross_id,
    coAr_crossLeft Cat ws lw s false ps hL, hcap, hcup, coDualAr]
  omega


end SymPlGH.Paper.Section14Composite
