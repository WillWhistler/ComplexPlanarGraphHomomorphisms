module

public import SymPlGH.Paper.Section14PlusExpCoords
public import SymPlGH.Paper.Section14CompositeExpansion

/-!
# Expansion arities of port strings (Lemma 14.36)

The identity is a tensor of single identities. A nontrivial cup adds a
pair of single identities around its inner cup. Each additional cap instead
has the whole remaining string and its dual beside the cap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

def coIdAr (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n - 1

def coCupAr (n : ℕ) : ℕ := if n = 0 then 1 else 20 * n - 5

def coCapAr (n : ℕ) : ℕ := if n = 0 then 1 else 2 * n * n + 14 * n - 1

section Leaf

variable {n : ℕ} {S : CouponSignature n} (lw : CToken → ℕ)

private theorem coAr_identity (p : ℕ × Bool) : ecAr lw (.identity p : CExpr S) = 1 := by
  simp [ecAr, ecArT, CExpr.tokens, ecW]

private theorem coAr_cup (p : ℕ × Bool) : ecAr lw (.cup p : CExpr S) = lw (cupTok p) := by
  simp [ecAr, ecArT, CExpr.tokens, ecW]

private theorem coAr_cap (p : ℕ × Bool) : ecAr lw (.cap p : CExpr S) = lw (capTok p) := by
  simp [ecAr, ecArT, CExpr.tokens, ecW]

end Leaf

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lw : CToken → ℕ)

theorem coAr_idPorts (ps : List (ℕ × Bool)) :
    ecAr lw (Cat.idPorts ws ps) = coIdAr ps.length := by
  induction ps with
  | nil => exact coAr_identity lw _
  | cons p ps ih =>
      cases ps with
      | nil => exact coAr_identity lw _
      | cons q qs =>
          rw [PlusCatalogue.idPorts, ecAr_tensor, coAr_identity, ih]
          simp only [coIdAr, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
          omega
          exact List.cons_ne_nil _ _

theorem coAr_cupPorts (ps : List (ℕ × Bool)) (hw : ∀ p ∈ ps, lw (cupTok p) = 15) :
    ecAr lw (Cat.cupPorts ws ps) = coCupAr ps.length := by
  induction ps with
  | nil => exact coAr_identity lw _
  | cons p ps ih =>
      have hp := hw p List.mem_cons_self
      have htail := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      cases ps with
      | nil => exact (coAr_cup lw p).trans hp
      | cons q qs =>
          rw [PlusCatalogue.cupPorts, ecAr_comp, coAr_cup, hp, ecAr_tensor, coAr_identity,
            ecAr_tensor, htail, coAr_identity]
          simp only [coCupAr, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
          omega
          exact List.cons_ne_nil _ _

theorem coAr_capPorts (ps : List (ℕ × Bool)) (hw : ∀ p ∈ ps, lw (capTok p) = 15) :
    ecAr lw (Cat.capPorts ws ps) = coCapAr ps.length := by
  induction ps with
  | nil => exact coAr_identity lw _
  | cons p ps ih =>
      have hp := hw p List.mem_cons_self
      have htail := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      cases ps with
      | nil => exact (coAr_cap lw p).trans hp
      | cons q qs =>
          rw [PlusCatalogue.capPorts, ecAr_comp, ecAr_tensor, ecAr_tensor, coAr_cap, hp,
            coAr_idPorts, coAr_idPorts, htail]
          simp only [dualPorts, List.length_map, List.length_reverse, List.length_cons, coIdAr, coCapAr,
            Nat.succ_ne_zero, ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
          exact List.cons_ne_nil _ _


end SymPlGH.Paper.Section14Composite
