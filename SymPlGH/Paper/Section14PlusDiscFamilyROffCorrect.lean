module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffPath

/-! ## The front permutation and the offsets at retained positions (Lemma 14.36) -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB PB)

variable {W A H : Type} [Group H] (K : Kinds W A) {n : ℕ} (σ : Fin n → H) (idx : W → Fin n)
  (leaf : Disc W A → Bool)

mutual
/-- The front permutation and the step lifts at the actual positions of the pruned family. -/
theorem rOffDisc_eq : ∀ (d : Disc W A), d.Valid K →
    rOffDisc (rOffWord σ idx) (rOffDual K σ idx) leaf d =
      (rOffWord σ idx (d.front K), (discPrunedFamily leaf d).map fun e => rOffPath K σ idx (d.term K) e.2)
  | .local p none b, h => by
    simp only [rOffDisc, rOffBody_eq b h.1, Disc.front, Disc.term, discPrunedFamily, List.map_cons, rOffPath_nil]
  | .local p (some l) b, h => by
    simp only [rOffDisc, rOffBody_eq b h.1, Disc.front, Disc.term, discPrunedFamily, List.map_cons, rOffPath_nil,
      List.map_map, Function.comp_def, rOffPath_compR]
  | .wrap p X chi d, h => by
    simp only [rOffDisc, rOffDisc_eq d h.1, Disc.front, Disc.term, discPrunedFamily, List.map_cons, rOffPath_nil,
      List.map_map, Function.comp_def, List.cons_append, List.nil_append, rOffPath_compR, rOffPath_tensorR,
      rOffPath_tensorL, Term.tgt, rOffWord_append, rOffDual, mul_assoc]
  | .bend X, _ => by
    simp only [rOffDisc, Disc.front, discPrunedFamily, List.map_cons, List.map_nil, rOffPath_nil, rOffDual,
      rOffWord_append]
  | .pairing d L Y R pp, h => by
    simp only [rOffDisc, rOffDisc_eq d h.1, Disc.front, Disc.term, discPrunedFamily, List.map_cons,
      rOffPath_nil, List.map_map, Function.comp_def, rOffPath_compL, rOffWord_append]
    split <;> simp
  | .bendFront p d X, h => by
    simp only [rOffDisc, rOffDisc_eq d h.1, Disc.front, Disc.term, discPrunedFamily, List.map_cons, rOffPath_nil,
      List.map_map, Function.comp_def, rOffPath_compR, rOffPath_tensorL, Term.tgt, rOffWord_append, rOffDual]

/-- Only the discs of the left factor are translated by the permutation of the right factor. -/
theorem rOffBody_eq : ∀ (b : Body W A), b.Valid K →
    rOffBody (rOffWord σ idx) (rOffDual K σ idx) leaf b =
      (rOffWord σ idx (b.front K), (bodyPrunedFamily leaf b).map fun e => rOffPath K σ idx (b.term K) e.2)
  | .nil, _ => by
    simp [rOffBody, Body.front, bodyPrunedFamily, rOffWord]
  | .disc d r, h => by
    simp only [rOffBody, rOffDisc_eq d h.1, rOffBody_eq r h.2, Body.front, Body.term, bodyPrunedFamily,
      List.map_append, List.map_map, Function.comp_def, rOffPath_tensorL, rOffPath_tensorR, rOffWord_append,
      (Body.term_typed K r h.2).2.2]
  | .leg w r, h => by
    simp only [rOffBody, rOffBody_eq r h, Body.front, Body.term, bodyPrunedFamily, List.map_map, Function.comp_def,
      rOffPath_tensorR, rOffWord_append]
end

end SymPlGH.Paper.Section14Record
