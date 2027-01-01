module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyBandCup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFresh
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns

/-! Both ends of a band inside a grouped cup carry the same letter number. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

private theorem cupGroup_outer {o n m : ℕ} {ns : List ℕ} {k : ℕ} {a b : ℕ × ℕ}
    (ha : ((lettersAt o n false ++ (lettersAt o n true).reverse).map Prod.fst)[k]? = some a)
    (hb : ((lettersAt (o+1) n false ++
      lettersAt (o + 3 * (m::ns).length) n false).map Prod.fst)[k]? = some b) :
    ∃ j, cupGroupIndex (n::m::ns) o a = some j ∧ cupGroupIndex (n::m::ns) o b = some j := by
  have hk : k < n+n := by simpa [lettersAt] using (List.getElem?_eq_some_iff.mp ha).1
  simp only [List.map_append, List.map_reverse, lettersAt, List.map_map, Function.comp_def] at ha hb
  by_cases h : k < n
  · rw [List.getElem?_append_left (by simpa using h)] at ha hb
    simp only [List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at ha hb
    rw [← ha, ← hb]
    exact ⟨k, by simp [cupGroupIndex, h], by simp [cupGroupIndex, h]⟩
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt h)] at ha hb
    simp only [List.length_map, List.length_range] at ha hb
    rw [List.getElem?_reverse (by simp; omega)] at ha
    have hi : k-n < n := by omega
    have hi' : n-1-(k-n) < n := by omega
    simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range hi',
      List.getElem?_range hi, Option.map_some, Option.some.injEq] at ha hb
    have ho : ¬ (o + 3 * (m::ns).length = o ∨ o + 3 * (m::ns).length = o + 1) := by
      simp only [List.length_cons]; omega
    rw [← ha, ← hb]
    refine ⟨n-1-(k-n), by simp [cupGroupIndex, hi'], ?_⟩
    rw [cupGroupIndex, ite_eq_right ho, ite_eq_left rfl, ite_eq_left hi]

private theorem cupGroup_bounds {n : ℕ} {S : CouponSignature n} {W : WordProgram}
    {e : CExpr S} {o : ℕ} {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hi : (A,B) ∈ compPairs W e o) (ha : a ∈ A) (hb : b ∈ B) :
    o ≤ a.1 ∧ a.1 < o + leafCount e ∧ o ≤ b.1 ∧ b.1 < o + leafCount e := by
  obtain ⟨hA,hB⟩ := compPairs_bound W e o hi
  refine ⟨?_, hA _ ha, ?_, hB _ hb⟩
  all_goals
    rw [compPairs_offset] at hi
    obtain ⟨⟨A₀,B₀⟩, -, he⟩ := List.mem_map.mp hi
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    obtain ⟨a₀, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hb
    simp [shiftL]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The letter number is invariant across the internal bands of a cup of arbitrary ports. -/
theorem cupGroup_pairsW (W : WordProgram) (ps : List (ℕ × Bool)) (o : ℕ)
    {i k : ℕ} {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hi : (compPairs W (Cat.cupPorts ws ps) o)[i]? = some (A,B))
    (ha : A[k]? = some a) (hb : B[k]? = some b) :
    ∃ j, cupGroupIndex (cupGroupLens W ps) o a = some j ∧
      cupGroupIndex (cupGroupLens W ps) o b = some j := by
  induction ps generalizing o i with
  | nil => simp [PlusCatalogue.cupPorts, compPairs] at hi
  | cons p ps ih =>
    cases ps with
    | nil => simp [PlusCatalogue.cupPorts, compPairs] at hi
    | cons q qs =>
      rw [PlusCatalogue.cupPorts] at hi
      case x_1 => simp
      simp only [compPairs, leafCount, List.nil_append, List.append_nil] at hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        rcases hi with ⟨rfl,rfl⟩
        have hflip : (portWordAt W (p.1,!p.2)).length = (portWordAt W p).length := by
          rcases p with ⟨d,t⟩
          cases t <;> simp [portWordAt, WordNode.dualWord]
        have hpos : o + 1 + 1 + leafCount (Cat.cupPorts ws (q::qs)) =
            o + 3 * (cupGroupLens W (q::qs)).length := by
          rw [cupGroup_count]
          simp only [cupGroupLens, List.length_map, List.length_cons]
          omega
        simp only [runSrc, leafCount, bandCup_src_cons, List.nil_append, hflip, hpos] at hb
        exact cupGroup_outer ha hb
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        obtain ⟨j, hj, hj'⟩ := ih (o+2) hi
        obtain ⟨hla,hha,hlb,hhb⟩ := cupGroup_bounds (List.mem_of_getElem? hi)
          (List.mem_of_getElem? ha) (List.mem_of_getElem? hb)
        rw [cupGroup_inner Cat ws W p q qs o a hla hha, cupGroup_inner Cat ws W p q qs o b hlb hhb,
          hj, hj']
        exact ⟨_, rfl, rfl⟩

theorem cupGroup_pairs (ps : List (ℕ × Bool)) (o : ℕ)
    {i k : ℕ} {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hi : (compPairs (Cat.plusProgram ws) (Cat.cupPorts ws ps) o)[i]? = some (A,B))
    (ha : A[k]? = some a) (hb : B[k]? = some b) :
    ∃ j, cupGroupIndex (cupGroupLens (Cat.plusProgram ws) ps) o a = some j ∧
      cupGroupIndex (cupGroupLens (Cat.plusProgram ws) ps) o b = some j :=
  cupGroup_pairsW Cat ws (Cat.plusProgram ws) ps o hi ha hb


end SymPlGH.Paper.Section14Record
