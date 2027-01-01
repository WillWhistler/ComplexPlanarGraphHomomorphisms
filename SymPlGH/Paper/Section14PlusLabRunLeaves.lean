module

public import SymPlGH.Paper.Section14PlusRunLetterColour
public import SymPlGH.Paper.Section14PlusDiscTotalSim
public import SymPlGH.Paper.Section14PlusDetachedReadoutBase

/-!
# The letters of the runs off the colour wires are letters of leaves (Section 14.10, Lemma 14.47)

A letter at a port of a leaf is a letter of the source or of the target of the leaf (`leafLet_of_leafPort`); the two
letters of a step of a chain of letters are letters of leaves (`leafLet_of_stepJoins`). The letter at a place of an
occurrence of a node on a path of the ribbon diagram is a letter of a leaf of `D⁺`, and the runs of the letters off the
colour wires are closed under the steps, so every letter of these runs is a letter of a leaf of `D⁺`
(`Record.labRun_leafLet`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Leaves

variable {P : PlusData} (ws : WordProgram)

/-- **A letter at a port of a leaf is a letter of the leaf.** -/
theorem leafLet_of_leafPort {c : CExpr P.R.signature} {e : ℕ × CExpr P.R.signature} (he : e ∈ leavesFrom c 0)
    {bp : ℕ × (ℕ × Bool)} (hbp : bp ∈ leafPorts ws e.2) {k : ℕ} (hk : k < (portWordAt ws bp.2).length) :
    LeafLet ws c 0 (e.1, bp.1 + k) := by
  obtain ⟨o, e⟩ := e
  cases e with
  | identity w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      exact ⟨_, he, rfl, Or.inl (by simp [runSrc, lettersAt] at hk ⊢; exact hk)⟩
  | cup w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      exact ⟨_, he, rfl, Or.inr (by simp [runTgt, lettersAt] at hk ⊢; exact hk)⟩
  | cap w =>
      simp only [leafPorts, List.mem_singleton] at hbp; subst hbp
      exact ⟨_, he, rfl, Or.inl (by simp [runSrc, lettersAt] at hk ⊢; exact hk)⟩
  | table l s t =>
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      rcases hbp with rfl | rfl
      · exact ⟨_, he, rfl, Or.inl (by simp [runSrc, lettersAt] at hk ⊢; exact hk)⟩
      · exact ⟨_, he, rfl, Or.inr (by simp [runTgt] at hk ⊢; exact hk)⟩
  | occ _ | read _ | select _ | comp _ _ | tensor _ _ => simp [leafPorts] at hbp

/-- **The two letters of a step of a chain of letters are letters of leaves.** -/
theorem leafLet_of_stepJoins {c : CExpr P.R.signature} {st : FlowStep} {a b : ℕ × ℕ}
    (hs : StepJoins ws (plusPasses ws) c st a b) : LeafLet ws c 0 a ∧ LeafLet ws c 0 b := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, ha, hb⟩ := hs
      have h := leafLet_compPairs ws c 0 (List.mem_of_getElem? hi)
      exact ⟨h.1 a (List.mem_of_getElem? ha), h.2 b (List.mem_of_getElem? hb)⟩
  | cross o j =>
      obtain ⟨l, s, t, he, hj, hpass, rfl, rfl⟩ := hs
      have hS : ((0 : ℕ), s) ∈ leafPorts ws (CExpr.table (S := P.R.signature) l s t) := by simp [leafPorts]
      have hT : ((portWordAt ws s).length, t) ∈ leafPorts ws (CExpr.table (S := P.R.signature) l s t) := by
        simp [leafPorts]
      refine ⟨?_, leafLet_of_leafPort ws he hT hj⟩
      rw [hpass.2]
      by_cases hlt : j - 1 < (portWordAt ws s).length
      · have h := leafLet_of_leafPort ws he hS hlt
        simpa using h
      · have h := leafLet_of_leafPort ws he hT (k := j - 1 - (portWordAt ws s).length) (by dsimp only; omega)
        rwa [show (portWordAt ws s).length + (j - 1 - (portWordAt ws s).length) = j - 1 by omega] at h
  | read o =>
      obtain ⟨⟨a', ha | ha⟩, rfl, rfl⟩ := hs
      · exact ⟨⟨_, ha, rfl, Or.inr (by simp [runTgt])⟩, ⟨_, ha, rfl, Or.inl (by simp [runSrc, lettersAt])⟩⟩
      · have ha' := freeSelects_sub c 0 _ ha
        exact ⟨⟨_, ha', rfl, Or.inr (by simp [runTgt])⟩, ⟨_, ha', rfl, Or.inl (by simp [runSrc, lettersAt])⟩⟩

end Leaves

section Runs

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The letter at a place of an occurrence of a node is a letter of a leaf.** -/
theorem leafLet_occ {c : CExpr P.R.signature} {Y : ℕ} {B : OccBlock} (hB : OccAt (Record.tws Cat K r) c Y B) {p : ℕ}
    (hp : p < ((Record.tws Cat K r).word Y).length) :
    LeafLet (Record.tws Cat K r) c 0 (blockLetter (Record.tws Cat K r) Y B p) := by
  obtain ⟨e, he, he1, bp, hbp, hbp1, hkd⟩ := hB
  have hfst := portOccs_fst (Record.tws Cat K r) Y bp.2 (B.off, B.rev) hkd p hp
  obtain ⟨a, ha⟩ : ∃ a, ((Record.tws Cat K r).word Y)[p]? = some a := ⟨_, List.getElem?_eq_getElem hp⟩
  rw [ha] at hfst
  simp only at hfst
  generalize hk : B.off + (if B.rev then ((Record.tws Cat K r).word Y).length - 1 - p else p) = k at hfst
  have hx : blockLetter (Record.tws Cat K r) Y B p = (e.1, bp.1 + k) := by
    rw [← hk]
    simp only [blockLetter, he1, hbp1, Prod.mk.injEq, true_and]
    split <;> omega
  rw [hx]
  refine leafLet_of_leafPort _ he hbp ?_
  cases h' : (portWordAt (Record.tws Cat K r) bp.2)[k]? with
  | none => rw [h'] at hfst; cases hfst
  | some _ => exact (List.getElem?_eq_some_iff.mp h').1

/-- **Every letter of the runs of the letters off the colour wires is a letter of a leaf of `D⁺`**, at a covered closed
record. -/
theorem Record.labRun_leafLet (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) :
    ∀ x, Record.labRun Cat K r x → LeafLet (Cat.plusProgram r.program) (Record.plusD Cat K r) 0 x := by
  intro x ⟨Y, x', hx', p, hp, _, hE⟩
  have hiff : ∀ a b, Relation.EqvGen (fun a b => ∃ st, StepJoins (Record.tws Cat K r)
      (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st a b) a b →
      (LeafLet (Record.tws Cat K r) (Record.plusD Cat K r) 0 a ↔
        LeafLet (Record.tws Cat K r) (Record.plusD Cat K r) 0 b) := by
    intro a b h
    induction h with
    | rel a b hab =>
        obtain ⟨st, hs⟩ := hab
        obtain ⟨h1, h2⟩ := leafLet_of_stepJoins _ hs
        exact ⟨fun _ => h2, fun _ => h1⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨hY, hL, C, hC, hmem⟩ := occOf_mem_pathOf hx'
  have hB := (((Record.chainOfF_spec htr hcov hc hinv hflat hY hL).1 C hC).cover _).mpr hmem
  exact (hiff _ _ hE).mpr (leafLet_occ ((occAt_plusD_iff Cat K r htr hcov hY _).mp hB) hp)

end Runs

end SymPlGH.Paper.Decorations
