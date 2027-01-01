module

public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupSrc
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupBounds
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree
public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts
public import SymPlGH.Paper.Section14RecordPlusEntrySlotFlowRuns

/-! The two ends of each band in a grouped cap have the same letter number. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "𝑊" => Cat.plusProgram ws

private theorem capGroup_pairs_left {n m : ℕ} {ns : List ℕ} {o j : ℕ} {x : ℕ × ℕ}
    (hl : o ≤ x.1) (hi : identsLetter (m::ns).reverse (x.1 - o) x.2 = some j) :
    capGroupIndex (n::m::ns) o x = some (n + ((m::ns).sum - 1 - j)) := by
  have h := (identsLetter_at_bounds hi).1
  rw [List.length_reverse] at h
  simp only [capGroupIndex, ite_eq_right (Nat.not_lt.mpr hl), ite_eq_left h, hi, Option.map_some]

private theorem capGroup_pairs_right {n m : ℕ} {ns : List ℕ} {o j : ℕ} {x : ℕ × ℕ}
    (hl : o + (m::ns).length + 1 ≤ x.1)
    (hi : identsLetter (m::ns) (x.1 - (o + (m::ns).length + 1)) x.2 = some j) :
    capGroupIndex (n::m::ns) o x = some (n + j) := by
  have h := (identsLetter_at_bounds hi).1
  simp only [capGroupIndex]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h, hi, Option.map_some]

private theorem capGroup_pairs_top (p q : ℕ × Bool) (qs : List (ℕ × Bool)) (o : ℕ)
    {k : ℕ} {x y : (ℕ × ℕ) × Bool}
    (hx : (runTgt (𝑊) (Cat.idPorts ws (dualPorts (q::qs))) o ++
      runTgt (𝑊) (Cat.idPorts ws (q::qs)) (o + (portLens (𝑊) (q::qs)).length + 1))[k]? = some x)
    (hy : (runSrc (𝑊) (Cat.capPorts ws (q::qs))
      (o + (portLens (𝑊) (q::qs)).length + 1 + (portLens (𝑊) (q::qs)).length))[k]? = some y) :
    ∃ j, capGroupIndex (portLens (𝑊) (p::q::qs)) o x.1 = some j ∧
      capGroupIndex (portLens (𝑊) (p::q::qs)) o y.1 = some j := by
  let n := (portWordAt (𝑊) p).length
  let m := (portWordAt (𝑊) q).length
  let ns := portLens (𝑊) qs
  obtain ⟨j, hj, hyj, hk⟩ := capGroup_src Cat ws (q::qs) _ _ y hy
  have hlen : (runTgt (𝑊) (Cat.idPorts ws (dualPorts (q::qs))) o).length =
      (portLens (𝑊) (q::qs)).sum := by
    rw [← runSrc_idPortsR, wireIdents_length, portLens_dualPorts, List.sum_reverse]
  refine ⟨n+j, ?_, ?_⟩
  · rcases hk with hk|hk
    · rw [List.getElem?_append_left (by rw [hlen]; omega)] at hx
      obtain ⟨hlo,hi⟩ := identsLetter_tgt Cat ws _ _ _ x hx
      rw [portLens_dualPorts] at hi
      have he : (portLens (𝑊) (q::qs)).sum - 1 - k = j := by omega
      rw [← he]
      exact capGroup_pairs_left (n := n) (m := m) (ns := ns) hlo hi
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, hk, Nat.add_sub_cancel_left] at hx
      obtain ⟨hlo,hi⟩ := identsLetter_tgt Cat ws _ _ _ x hx
      exact capGroup_pairs_right (n := n) (m := m) (ns := ns) (o := o) hlo hi
  · have hlo := (runSrc_range (𝑊) _ _ y (List.mem_of_getElem? hy)).1
    exact (capGroup_inner n m ns o y.1 hlo).trans (congrArg (Option.map (n + ·)) hyj)

/-- All internal bands of a nested cap preserve the port-letter index. -/
theorem capGroup_pairs (ps : List (ℕ × Bool)) (o : ℕ)
    {i k : ℕ} {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hi : (compPairs (𝑊) (Cat.capPorts ws ps) o)[i]? = some (A,B))
    (ha : A[k]? = some a) (hb : B[k]? = some b) :
    ∃ j, capGroupIndex (portLens (𝑊) ps) o a = some j ∧ capGroupIndex (portLens (𝑊) ps) o b = some j := by
  induction ps generalizing o i with
  | nil => simp [PlusCatalogue.capPorts, compPairs] at hi
  | cons p ps ih =>
    cases ps with
    | nil => simp [PlusCatalogue.capPorts, compPairs] at hi
    | cons q qs =>
      let n := (portWordAt (𝑊) p).length
      let m := (portWordAt (𝑊) q).length
      let ns := portLens (𝑊) qs
      have hd : leafCount (Cat.idPorts ws (dualPorts (q::qs))) = (portLens (𝑊) (q::qs)).length := by
        rw [capGroup_idcount Cat ws _ (by simp [dualPorts])]
        simp [dualPorts, portLens]
      have hr : leafCount (Cat.idPorts ws (q::qs)) = (portLens (𝑊) (q::qs)).length := by
        rw [capGroup_idcount Cat ws _ (by simp)]
        simp [portLens]
      rw [PlusCatalogue.capPorts] at hi
      case x_1 => simp
      simp only [compPairs, (IsIdTree.idPorts Cat ws _).compPairs_nil, List.nil_append, leafCount,
        hd, hr, ← Nat.add_assoc] at hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
        rcases hi with ⟨rfl,rfl⟩
        rw [List.getElem?_map] at ha hb
        obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp ha
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hb
        simp only [runTgt, leafCount, hd, List.nil_append] at hx
        exact capGroup_pairs_top Cat ws p q qs o hx hy
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        obtain ⟨j, haj, hbj⟩ := ih _ hi
        obtain ⟨⟨hla,-⟩,⟨hlb,-⟩⟩ := compPairs_band_range (List.mem_of_getElem? hi) ha hb
        refine ⟨n+j, ?_, ?_⟩
        · exact (capGroup_inner n m ns o a hla).trans (congrArg (Option.map (n + ·)) haj)
        · exact (capGroup_inner n m ns o b hlb).trans (congrArg (Option.map (n + ·)) hbj)


end SymPlGH.Paper.Section14Record
