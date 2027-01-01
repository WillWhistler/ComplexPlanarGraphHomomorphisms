module

public import SymPlGH.Paper.Section14RecordPlusEvalSites

/-!
# The sites of a local tensor are its variables (Section 14.10; Lemma 14.23)

At the legs of the expansion (`PlusCatalogue.stdLegS`: a reader layer at a selected leg, a reader at a start, the
identity elsewhere) a leg carries one variable exactly where it is selected or starts a run. The legs of a word then
carry as many variables as the legs listed by `wrapSites` (`length_varKinds_readsAt`), and a local tensor with its legs
as many as its sites (`length_varKinds_wrapOcc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (sel starts : ℕ → ℕ → ℕ → Bool)

/-- A standard leg carries one variable exactly where it is selected or starts a run. -/
theorem length_varKinds_stdLegS (i j o : ℕ) (a : Letter) :
    (CExpr.varKinds (Cat.stdLegS ws sel starts i j o a)).length = if (sel i j o || starts i j o) then 1 else 0 := by
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  by_cases h1 : sel i j o = true
  · simp [h1, CExpr.varKinds]
  · by_cases h2 : starts i j o = true
    · simp [h1, h2, CExpr.varKinds]
    · simp [h1, h2, CExpr.varKinds]

/-- **The legs of a word carry the variables of the legs listed by `wrapSites`.** -/
theorem length_varKinds_readsAt (i j : ℕ) : ∀ (off : ℕ) (w : Word),
    (CExpr.varKinds (Cat.readsAt ws (Cat.stdLegS ws sel starts i j) off w)).length =
      ((List.range w.length).filter fun o => (sel i j (off + o) || starts i j (off + o))).length
  | _, [] => by simp [PlusCatalogue.readsAt, CExpr.varKinds]
  | off, a :: w => by
      have ih := length_varKinds_readsAt i j (off + 1) w
      have e : (fun o => sel i j (off + 1 + o) || starts i j (off + 1 + o)) =
          (fun o => sel i j (off + o) || starts i j (off + o)) ∘ (· + 1) := by
        funext o; simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 o]
      simp only [PlusCatalogue.readsAt, CExpr.varKinds, List.length_append, length_varKinds_stdLegS, ih,
        List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.length_map, e,
        Nat.add_zero]
      split_ifs with h <;> simp [h, Nat.add_comm]

/-- **A local tensor with its legs carries the variables of its sites.** -/
theorem length_varKinds_wrapOcc (i j : ℕ) (k : Fin P.R.signature.coupons) (u v : Word) (forced : Bool) :
    (CExpr.varKinds (Cat.wrapOcc ws (Cat.stdLegS ws sel starts i j) k u v)).length =
      (wrapSites (fun i j o => sel i j o || starts i j o) i j u v forced).length := by
  simp only [PlusCatalogue.wrapOcc, CExpr.varKinds, List.length_append, length_varKinds_readsAt, wrapSites,
    List.length_map, List.length_singleton, Nat.zero_add]
  omega

end SymPlGH.Paper.Section14Record
