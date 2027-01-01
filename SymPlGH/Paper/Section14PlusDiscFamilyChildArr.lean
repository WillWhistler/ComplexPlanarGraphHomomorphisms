module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildArm
public import SymPlGH.Paper.Section14PlusC1ArrMachine
public import SymPlGH.Paper.Section14PlusKeyInnerHoles

/-! The finite arrangement keeps exactly the paths, positions and front
of the term of the body of a C1 construction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {n : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n)

theorem childArmPaths_arr : ∀ b : Body Letter (Section14Composite.Piece P),
    childArmPaths (arrBodyItems Cat ws lo b) = (bodyDiscPaths b).map Prod.snd
  | .nil => rfl
  | .disc d r => by
    simp only [arrBodyItems, childArmPaths, bodyDiscPaths, childArmPaths_arr r, List.map_cons,
      List.map_map, Function.comp_def]
  | .leg w r => by
    simp only [arrBodyItems, childArmPaths, bodyDiscPaths, childArmPaths_arr r, List.map_map, Function.comp_def]

theorem childArr_length (S : CouponSignature n) (b : Body Letter (Section14Composite.Piece P)) :
    (decodeArr S (arrBodyItems Cat ws lo b) [[]]).2.2.holes = (bodyDiscPaths b).length := by
  rw [← childArmPaths_length, childArmPaths_arr, List.length_map]

theorem childArr_get (S : CouponSignature n) (b : Body Letter (Section14Composite.Piece P))
    (j : Fin (decodeArr S (arrBodyItems Cat ws lo b) [[]]).2.2.holes) :
    (bodyDiscPaths b)[j.val]? = some ((bodyDiscPaths b).getD j.val (.bend [], [])) ∧
    (childArmPaths (arrBodyItems Cat ws lo b))[j.val]? = some ((bodyDiscPaths b).getD j.val (.bend [], [])).2 := by
  have hj : j.val < (bodyDiscPaths b).length := by rw [← childArr_length Cat ws lo S]; exact j.isLt
  rw [childArmPaths_arr, List.getElem?_map, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  exact ⟨rfl, rfl⟩

theorem childArr_idW : ∀ w : List (Fin n), idW (leafCode w) = w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => by
    have he : ∃ w' l, leafCode (b :: w) = w' :: l := by cases w <;> exact ⟨_, _, rfl⟩
    obtain ⟨w', l, hl⟩ := he
    have h := childArr_idW (b :: w)
    rw [hl] at h
    change idW ([a] :: leafCode (b :: w)) = _
    rw [hl]
    change [a] ++ idW (w' :: l) = _
    rw [h]
    rfl

theorem childArr_front (S : CouponSignature n) : ∀ b : Body Letter (Section14Composite.Piece P),
    (decodeArr S (arrBodyItems Cat ws lo b) [[]]).2.1 = (b.front (plusKinds Cat ws)).map lo
  | .nil => rfl
  | .disc d r => by
    change _ ++ (decodeArr S (arrBodyItems Cat ws lo r) [[]]).2.1 =
      (d.front (plusKinds Cat ws) ++ r.front (plusKinds Cat ws)).map lo
    rw [List.map_append, childArr_front S r]
  | .leg w r => by
    change idW (leafCode (w.map lo)) ++ (decodeArr S (arrBodyItems Cat ws lo r) [[]]).2.1 =
      (w ++ r.front (plusKinds Cat ws)).map lo
    rw [List.map_append, childArr_idW, childArr_front S r]


end SymPlGH.Paper.Section14Record
