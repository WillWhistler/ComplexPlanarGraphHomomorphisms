module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansFacts
public import SymPlGH.Paper.Section14RecordPlusRunsChainDegT
public import SymPlGH.Paper.Section14RecordPlusRunsInvW

/-!
# The adjacency of occurrences of `D⁺` (Lemma 14.40, (R3))

The executable adjacency `Record.occAdj` of two occurrences is symmetric on all blocks (`Record.occAdj_comm`); on the
occurrences of a flattened node of positive length every occurrence has at most two neighbours (`Record.occAdj_deg2`),
and at a closed record the occurrences of a node of the program other than a shared leaf are connected
(`Record.occAdj_conn`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Symm

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

theorem stepCross_isSome_comm (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    (stepCross ws c Q B B').isSome = (stepCross ws c Q B' B).isSome := by
  unfold stepCross
  by_cases h : B.leaf = B'.leaf
  · rw [if_pos h, if_pos h.symm, h]
    split
    · split_ifs <;> simp only [Option.isSome_some, Option.isSome_none] <;> tauto
    · rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem stepBands_isEmpty_comm (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    (stepBands ws c Q B B').isEmpty = (stepBands ws c Q B' B).isEmpty := by
  unfold stepBands
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, List.filterMap_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor <;> intro h pr hpr <;> have := h pr hpr <;>
    split at this <;> (try simp at this) <;> split <;> simp_all

theorem stepData_isSome_comm (c : CExpr S) (Q : ℕ) (B B' : OccBlock) :
    (stepData ws c Q B B').isSome = (stepData ws c Q B' B).isSome := by
  have key : ∀ B B' : OccBlock, (stepData ws c Q B B').isSome =
      ((stepCross ws c Q B B').isSome || !(stepBands ws c Q B B').isEmpty) := by
    intro B B'
    rw [stepData_eq]
    cases stepCross ws c Q B B' <;> cases stepBands ws c Q B B' <;> rfl
  rw [key, key, stepCross_isSome_comm, stepBands_isEmpty_comm]

end Symm

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **Adjacency is symmetric.** -/
theorem Record.occAdj_comm (X : ℕ) : AdjSymm (Record.occAdj Cat K r X) := fun B B' =>
  stepData_isSome_comm _ _ _ B B'

/-- **An occurrence of positive length has at most two neighbours.** -/
theorem Record.occAdj_deg2 (htr : Cat.TransColour) (hcov : r.Covered Cat K) {X : ℕ} (hL : 0 < Record.flen Cat K r X) :
    Deg2 (Record.occAdj Cat K r X) (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X) := by
  intro v w₁ w₂ w₃ hv h₁ h₂ h₃ a₁ a₂ a₃
  exact blocks_deg2 _ (allDeg_plusTagged K htr r hcov) hL hv h₁ h₂ h₃
    ((Record.occAdj_iff Cat K r hL hv h₁).mp a₁) ((Record.occAdj_iff Cat K r hL hv h₂).mp a₂)
    ((Record.occAdj_iff Cat K r hL hv h₃).mp a₃)

/-- **The occurrences of a node of the program other than a shared leaf are connected** at a closed record. -/
theorem Record.occAdj_conn {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) {q : ℕ}
    (hq : q < r.program.length) (hsh : ¬ Record.SharedLeaf K r q)
    (hL : 0 < Record.flen Cat K r (Cat.flatAddr r.program q)) :
    Conn (Record.occAdj Cat K r (Cat.flatAddr r.program q))
      (OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q)) := by
  intro v w hv hw
  have h := ribbonsChain_closed hc hinv q hq hsh hL v w hv hw
  clear hv hw
  induction h with
  | rel a b hab =>
      exact Relation.EqvGen.rel _ _ ⟨hab.1, hab.2.1, (Record.occAdj_iff Cat K r hL hab.1 hab.2.1).mpr (Or.inl hab.2.2)⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **A shared leaf has no occurrence of positive length** at a closed record. -/
theorem Record.occAt_shared {root : ℕ} (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) {q : ℕ}
    (hq : q < r.program.length) (hsh : Record.SharedLeaf K r q)
    (hL : 0 < Record.flen Cat K r (Cat.flatAddr r.program q)) (B : OccBlock) :
    ¬ OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B := fun hB =>
  legWiresC_closed hc hinv q hq hsh 0 _ ((occLetter_iff _ _ _ _ _).mpr ⟨hL, B, hB, rfl⟩)

end SymPlGH.Paper.Section14Record
