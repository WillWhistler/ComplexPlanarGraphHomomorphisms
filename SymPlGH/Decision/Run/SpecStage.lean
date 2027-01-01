module

public import SymPlGH.Decision.Run.SpecProg
public import SymPlGH.Decision.Run.Stage
public import SymPlGH.Algorithm.TotalSearch

/-!
# The specialization stage

Lemma 18.4 and Section 40, Stage 1 (the relation lattice of the nonzero entries is computed by the
multiplicative relations of Section 40; the free generators go to pairwise coprime integers greater than one, here the
Fermat numbers). The stage searches a certificate (`Spec.valid`) for the input code, guarded by the
admissibility test, and returns the specialized code `Spec.out`. A certificate exists for every
admissible code (`Spec.exists_valid`), so the search is total; every code of a zero-free edge is
admissible. The stage never rejects; its output denotes an inhabited, zero-free, specialized edge
with transfers both ways (`Spec.out_step`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Assembly SymPlGH.Algorithm

namespace Spec

/-- The relation searched for: on an admissible code, a valid certificate. -/
def CertRel (c : SheetCode) (cert : Cert) : Prop := adm c = true → valid c cert = true

/-- The test `CertRel` is a computable predicate. -/
theorem certRel_test : ComputablePred fun p : SheetCode × Cert => CertRel p.1 p.2 := by
  classical
  let f : SheetCode × Cert → Bool := fun p => !adm p.1 || valid p.1 p.2
  have hf : Computable f :=
    Primrec.or.to_comp.comp (Primrec.not.to_comp.comp (Prog.adm_computable.comp Computable.fst))
      Prog.valid_computable
  have hiff : ∀ p, f p = true ↔ CertRel p.1 p.2 := by
    intro p
    simp only [f, CertRel, Bool.or_eq_true, Bool.not_eq_true']
    cases adm p.1 <;> simp
  exact ⟨fun p => decidable_of_iff _ (hiff p), hf.of_eq fun p => by
    cases h : f p <;> simp [h, decide]⟩

/-- Every sheet code has a related certificate. -/
theorem certRel_complete (c : SheetCode) : ∃ cert, CertRel c cert := by
  by_cases h : adm c = true
  · obtain ⟨L, hL, hgood⟩ := (adm_iff c).1 h
    obtain ⟨cert, hv⟩ := exists_valid hL hgood
    exact ⟨cert, fun _ => hv⟩
  · exact ⟨((0, []), ([], [], [])), fun h' => absurd h' h⟩

/-- There is a total algorithm choosing a related certificate. -/
theorem exists_choice : ∃ a : TotalAlgorithm SheetCode Cert, ∀ c, CertRel c (a.run c) :=
  selectWitness CertRel certRel_test certRel_complete

/-- The certificate search. -/
noncomputable def choice : TotalAlgorithm SheetCode Cert := Classical.choose exists_choice

/-- The certificate chosen at every code satisfies the certificate relation. -/
theorem choice_spec (c : SheetCode) : CertRel c (choice.run c) :=
  Classical.choose_spec exists_choice c

end Spec

set_option maxHeartbeats 2000000 in
/-- `some` is computable as a function of the tuple of its arguments. -/
theorem Spec.run_computable :
    Computable fun c : SheetCode => some (Spec.out c (Spec.choice.run c)) := by
  have h1 : Computable fun c : SheetCode => (c, Spec.choice.run c) :=
    Computable.id.pair Spec.choice.computable
  have h2 : Computable fun c : SheetCode => Spec.out c (Spec.choice.run c) :=
    Spec.Prog.out_computable.comp h1
  exact Computable.option_some.comp h2

end SymPlGH.Decision.Run
