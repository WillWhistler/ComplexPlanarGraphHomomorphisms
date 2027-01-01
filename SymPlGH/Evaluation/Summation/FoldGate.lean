module

public import SymPlGH.Evaluation.Summation.FrameFold

/-!
# The fold on a gated domain

See Section 12. On the domain `dom` cut by a relation `Z`, every definition of a fold whose base relations are empty is
the definition on `dom` cut by `Z` (`foldRel_gate`): the pieces of a union keep the domain, and a fibre keeps the
relation it cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

section Gate

variable {n d r : ℕ} (dom Z : (Fin n → Fin d) → Prop) (lab : ℕ → (Fin n → Fin d) → Fin r)

/-- Two lists of relations, the first the second cut by `Z`. -/
def GatedRels (acc' acc : List ((Fin n → Fin d) → Prop)) : Prop :=
  acc'.length = acc.length ∧ ∀ i z, (acc'.getD i fun _ => False) z ↔ (acc.getD i fun _ => False) z ∧ Z z

variable {dom Z lab}

/-- Gated relations extend by one gated relation. -/
theorem GatedRels.snoc {acc' acc : List ((Fin n → Fin d) → Prop)} (h : GatedRels Z acc' acc)
    {R' R : (Fin n → Fin d) → Prop} (hR : ∀ z, R' z ↔ R z ∧ Z z) : GatedRels Z (acc' ++ [R']) (acc ++ [R]) := by
  refine ⟨by simp [h.1], fun i z => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  rw [h.1]
  split_ifs with hi
  · have := h.2 i z
    simp only [List.getD_eq_getElem?_getD] at this
    rw [← h.1] at hi
    simpa [List.getElem?_append_left (by rw [h.1] at hi; omega)] using this
  · rcases Nat.lt_or_ge (i - acc.length) 1 with h1 | h1
    · have e : i - acc.length = 0 := by omega
      simp [e, hR z]
    · have e1 : ([R'] : List _)[i - acc.length]? = none := List.getElem?_eq_none (by simpa using h1)
      have e2 : ([R] : List _)[i - acc.length]? = none := List.getElem?_eq_none (by simpa using h1)
      simp [e1, e2]

/-- A definition relation on a gated domain. -/
theorem foldDefRel_gate {acc' acc : List ((Fin n → Fin d) → Prop)} (h : GatedRels Z acc' acc) (df : FoldDef r)
    (z : Fin n → Fin d) :
    FoldDefRel (fun z => dom z ∧ Z z) (fun _ _ => False) lab acc' df z ↔
      FoldDefRel dom (fun _ _ => False) lab acc df z ∧ Z z := by
  obtain ⟨pcs, ref⟩ := df
  cases ref with
  | none =>
      simp only [foldDefRel_none, DefRel, FramePieceRel]
      constructor
      · rintro ⟨pc, hpc, ⟨hd, hz⟩, hb, hj⟩
        exact ⟨⟨pc, hpc, hd, hb, fun j hj' => ((h.2 j z).1 (hj j hj')).1⟩, hz⟩
      · rintro ⟨⟨pc, hpc, hd, hb, hj⟩, hz⟩
        exact ⟨pc, hpc, ⟨hd, hz⟩, hb, fun j hj' => (h.2 j z).2 ⟨hj j hj', hz⟩⟩
  | some ref =>
      simp only [foldDefRel_some, FibreRel]
      rw [h.2 ref.1 z]
      tauto

/-- Folding the same definitions over gated accumulated relations, with the domain restricted to
    `Z`, gives gated relations. -/
theorem foldRels_gate : ∀ (defs : FoldDefs r) {acc' acc : List ((Fin n → Fin d) → Prop)}, GatedRels Z acc' acc →
    GatedRels Z (foldRels (fun z => dom z ∧ Z z) (fun _ _ => False) lab acc' defs)
      (foldRels dom (fun _ _ => False) lab acc defs)
  | [], _, _, h => h
  | df :: defs, _, _, h => foldRels_gate defs (h.snoc fun z => foldDefRel_gate h df z)

/-- **On the domain cut by `Z`, every definition of a fold is the definition on the domain cut by `Z`.** -/
theorem foldRel_gate (defs : FoldDefs r) (i : ℕ) (z : Fin n → Fin d) :
    FoldRel (fun z => dom z ∧ Z z) (fun _ _ => False) lab defs i z ↔
      FoldRel dom (fun _ _ => False) lab defs i z ∧ Z z :=
  (foldRels_gate (dom := dom) (Z := Z) (lab := lab) defs (acc' := []) (acc := []) ⟨rfl, fun _ z => by simp⟩).2 i z

end Gate

end SymPlGH.Evaluation.Summation
