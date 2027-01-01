module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberLabels
public import SymPlGH.Evaluation.Odd.Record.Member.MemberRead

/-!
# The entry of a member read at the comb of the target word

See Section 15.

At the comb of the target word without labels (`combVal`), the readout of the coordinates of a cut member `D m D`
gives the tables of the corner family of the root at the action of the member and the identity
(`memberReadP_cutMember`, which also names the labels of the family). The folds of the comb with one label each have
the same family (`forgetV_combTreeK`), so their vector tables, concatenated, are the vector tables of that family at
all the labels (`member_out`). The entry is carried to any word equal to the target word, with its corner and its
member (`transport_entry`, `corner_heq_of_cls`, `cornerCut_heq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Transport along an equality of words -/

section Transport

variable (W : VerificationData R laws)

/-- **The entry of a member is carried along an equality of words**, with the corner and the member. -/
theorem transport_entry {w w' : List (Fin W.pieces)} (h : w = w') {D : W.NMor [] w} {D' : W.NMor [] w'}
    (hD : HEq D D') {y : R.OMap (R.jflat W.base []) (R.jflat W.base w)}
    {y' : R.OMap (R.jflat W.base []) (R.jflat W.base w')} (hy : HEq y y') {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim (w.map W.base)) (R.Reg × Unit) L.K)
    (hf : IsCornerFamily laws (W.stateMat w D) f) (labs : List (List (ℕ × ℕ))) :
    ∃ f' : Fin k → Matrix (R.Reg × WordIdx R.letterDim (w'.map W.base)) (R.Reg × Unit) L.K,
      IsCornerFamily laws (W.stateMat w' D') f' ∧
      semTab R f [atUnit (R.regAlgebra laws) (act laws W.pass w y), 1] =
        semTab R f' [atUnit (R.regAlgebra laws) (act laws W.pass w' y'), 1] ∧
      vTab R f (labs.map (ambVec laws (w.map W.base))) = vTab R f' (labs.map (ambVec laws (w'.map W.base))) := by
  subst h
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hy
  exact ⟨f, hf, rfl, rfl⟩

/-- **Two corners of equal words with equal class maps are equal.** -/
theorem corner_heq_of_cls {C : Type} [DecidableEq C] {w w' : List (Fin W.pieces)} (h : w = w')
    (cls : Fin w.length → C) (cls' : Fin w'.length → C)
    (hcls : ∀ (i : Fin w.length) (j : Fin w'.length), i.val = j.val → cls i = cls' j)
    {D : W.NMor [] w} (hD : D.ω = opCoords w (W.classAverageOp w cls)) {D' : W.NMor [] w'}
    (hD' : D'.ω = opCoords w' (W.classAverageOp w' cls')) : HEq D D' := by
  subst h
  have hc : cls = cls' := funext fun i => hcls i i rfl
  subst hc
  exact heq_of_eq (NMor.ω_injective (hD.trans hD'.symm))

/-- The cut members of equal corners and members. -/
theorem cornerCut_heq {w w' : List (Fin W.pieces)} (h : w = w') {D m : W.NMor [] w} {D' m' : W.NMor [] w'}
    (hD : HEq D D') (hm : HEq m m') : HEq (W.cornerCut D m).1 (W.cornerCut D' m').1 := by
  subst h
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hm
  rfl

end Transport

/-! ## The readout at the comb of the target word -/

variable {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

local notation "W" => V.memberOf Fam i₀

variable (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) {M : ℕ} (eι : Fam.ι ≃ Fin M)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
