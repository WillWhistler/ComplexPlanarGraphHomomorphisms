module

public import SymPlGH.Paper.Section14PlusDiscFamilyChildArr
public import SymPlGH.Paper.Section14PlusDiscFamilyChildFamily

/-! The offset to an actual hole is the offset of its C1 arrangement. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs

variable {n : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  {H : Type} [Group H] (σ : Fin n → H) (lo : Letter → Fin n) (S : CouponSignature n)
  (ρ : H)

set_option hygiene false in
local notation "𝐅" b => (decodeArr S (arrBodyItems Cat ws lo b) [[]]).2.2
set_option hygiene false in
local notation "𝐊" => plusKinds Cat ws

/-- Inside the body, a hole is reached by going to the right through
its predecessors, then left past the front of its suffix. -/
theorem childArr_offset :
    ∀ (b : Body Letter (Section14Composite.Piece P)), b.Valid 𝐊 →
      ∀ j : Fin (𝐅 b).holes, ∀ e, (bodyDiscPaths b)[j.val]? = some e →
      c1FrontLifts σ ρ (𝐅 b) j =
        rOffPath 𝐊 σ lo (b.term 𝐊) e.2 * ρ
  | .nil, _, j, _, _ => Fin.elim0 j
  | .disc d r, hv, j, e, he => by
    rcases fin_add_cases (m := 1) (k := (𝐅 r).holes) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      rw [Fin.val_castAdd, hi] at he
      have h : (d, [Step.tens_l]) = e := Option.some.inj he
      subst e
      change Fin.append (fun _ : Fin 1 => leftLift σ (decodeArr S (arrBodyItems Cat ws lo r) [[]]).2.1 ρ) _ (Fin.castAdd _ i) =
        rOffPath 𝐊 σ lo (.tensor _ (r.term 𝐊)) (Step.tens_l :: []) * ρ
      rw [Fin.append_left, rOffPath_tensorL, rOffPath_nil, one_mul, (Body.term_typed 𝐊 r hv.2).2.2,
        childArr_front Cat ws lo S r]
      rfl
    · have hi : (bodyDiscPaths r)[i.val]?.map (fun y => (y.1, Step.tens_r :: y.2)) = some e := by
        rw [← he, ← List.getElem?_map, Fin.val_natAdd, Nat.add_comm]
        rfl
      obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.mp hi
      change Fin.append _ (c1FrontLifts σ ρ (𝐅 r)) (Fin.natAdd _ i) =
        rOffPath 𝐊 σ lo (.tensor _ (r.term 𝐊)) (Step.tens_r :: e'.2) * ρ
      rw [Fin.append_right, rOffPath_tensorR]
      exact childArr_offset r hv.2 i e' h'
  | .leg w r, hv, j, e, he => by
    rcases fin_add_cases (m := 0) (k := (𝐅 r).holes) j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Fin.elim0 i
    · have hi : (bodyDiscPaths r)[i.val]?.map (fun y => (y.1, Step.tens_r :: y.2)) = some e := by
        rw [← he, ← List.getElem?_map, Fin.val_natAdd, Nat.zero_add]
        rfl
      obtain ⟨e', h', rfl⟩ := Option.map_eq_some_iff.mp hi
      change Fin.append _ (c1FrontLifts σ ρ (𝐅 r)) (Fin.natAdd _ i) =
        rOffPath 𝐊 σ lo (.tensor _ (r.term 𝐊)) (Step.tens_r :: e'.2) * ρ
      rw [Fin.append_right, rOffPath_tensorR]
      exact childArr_offset r hv i e' h'


end SymPlGH.Paper.Section14Record
