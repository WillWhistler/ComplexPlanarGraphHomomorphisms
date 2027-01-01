module

public import SymPlGH.Paper.Section14PlusWrapClassSet
public import SymPlGH.Paper.Section14PlusStringWords
public import SymPlGH.Paper.Section14PlusStringNames
public import SymPlGH.Paper.Section14WrapRule

/-!
# The matching at the right end of a one-letter wrap (Lemma 14.36)

At a wrap by a line letter, the block reached by the dual letter is
the block obtained by applying the inverse of the matching of the
letter at the same slot. The lift moves by the permutation of the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Decorations SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} (M : MoritaLines R laws) {dual : Fin n → Fin n} (hL : T.TotalLines M dual)

/-- The inverse matching has the block selected by a typed dual at the same number. -/
theorem letterPerm_symm_dual (hDL : M.DualLines) (a : Fin n) (hx : ∀ l, M.isLine (T.lo l a))
    (slot : ∀ l, Fin (R.readerCount (T.lo l a))) (ρ : H) (c : Fin M.blocks)
    (s : Σ b : Fin R.letters, Fin (R.readerCount b)) (hs : s.1 = R.dual (T.lo ρ a))
    (hl : M.isLine s.1) (hi : (slot ρ).val = s.2.val) :
    ∃ c₂, M.leftOf [s] c = some c₂ ∧
      (letterPerm M hL a hx slot).symm (ρ, c) = (T.σ a * ρ, c₂) := by
  rcases s with ⟨b, j⟩
  change b = R.dual (T.lo ρ a) at hs
  subst b
  let e := letterEquiv M hL a ρ (hx ρ) (slot ρ)
  exact ⟨e⁻¹ c, dual_matching_of_dualLines M hDL _ (slot ρ) j hi (hx ρ) hl e
    (letterEquiv_spec M hL a ρ (hx ρ) (slot ρ)) c, rfl⟩

/-- At a leaf, the inverse of any string matching is the inverse of the corresponding letter matching. -/
theorem StringReach.stringMatch_symm_leaf {D : RibbonDiagram} {Z Ω K G Nm Off : Type*}
    [Group G] [SMul G Nm] {F : StringReach D Z Ω K G Nm Off}
    (S : F.StringMatch) {Y : ℕ} (hY : D.progNode Y = .leaf) (a : G) (z : Z) (ς : Off)
    (p : Equiv.Perm Ω) (hlm : ∀ ω, F.lm Y (a • F.nu Y z) ς ω = p ω) :
    (S.m Y a z ς).symm = p.symm := by
  exact congrArg Equiv.symm (Equiv.ext fun ω => (S.leaf Y a z ς hY ω).trans (hlm ω))

end Generic


end SymPlGH.Paper.Section14Record
