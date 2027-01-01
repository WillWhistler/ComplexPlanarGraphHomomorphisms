module

public import SymPlGH.Paper.Section14PlusDiscFamilyCapGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIdent
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupWidths

/-!
# Source letters of a cap of grouped ports (Lemma 14.47)

The source of the first stage contains the dual identities of the tail, the
first cap, and the identities of the tail. Each letter index occurs first in
reverse order and then in forward order. Empty ports contribute no letters.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

theorem portLens_dualPorts (W : WordProgram) (ps : List (ℕ × Bool)) :
    portLens W (dualPorts ps) = (portLens W ps).reverse := by
  have he (p : ℕ × Bool) : (portWordAt W (p.1,!p.2)).length = (portWordAt W p).length := by
    cases p with | mk a b => cases b <;> simp [portWordAt, WordNode.dualWord]
  simp [portLens, dualPorts, List.map_map, Function.comp_def, he]

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "𝐖" => Cat.plusProgram ws

theorem capGroup_idcount : ∀ ps : List (ℕ × Bool), ps ≠ [] → leafCount (Cat.idPorts ws ps) = ps.length
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | _::q::qs, _ => by
    simp only [PlusCatalogue.idPorts, leafCount, capGroup_idcount (q::qs) (by simp)]
    simp [Nat.add_comm]

theorem capGroup_target_nil : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    runTgt (𝐖) (Cat.capPorts ws ps) o = []
  | [], o => by simp [PlusCatalogue.capPorts, runTgt, lettersAt, bandIds_empty Cat ws]
  | [_], _ => rfl
  | _::q::qs, _ => capGroup_target_nil (q::qs) _

theorem capGroup_src_cons (p q : ℕ × Bool) (qs : List (ℕ × Bool)) (o : ℕ) :
    runSrc (𝐖) (Cat.capPorts ws (p::q::qs)) o =
      runSrc (𝐖) (Cat.idPorts ws (dualPorts (q::qs))) o ++
        (runSrc (𝐖) (CExpr.cap (S := P.R.signature) p) (o + (q::qs).length) ++
          runSrc (𝐖) (Cat.idPorts ws (q::qs)) (o + (q::qs).length + 1)) := by
  have he : leafCount (Cat.idPorts ws (dualPorts (q::qs))) = (q::qs).length := by
    rw [capGroup_idcount Cat ws _ (by simp [dualPorts])]
    simp [dualPorts]
  rw [PlusCatalogue.capPorts]
  case x_1 => simp
  simp only [runSrc, leafCount, he]

theorem capGroup_src_length : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (runSrc (𝐖) (Cat.capPorts ws ps) o).length = 2 * (portLens (𝐖) ps).sum
  | [], o => by simp [PlusCatalogue.capPorts, runSrc, lettersAt, bandIds_empty Cat ws, portLens]
  | [p], o => by simp [PlusCatalogue.capPorts, runSrc, lettersAt, portLens, two_mul]
  | p::q::qs, o => by
    rw [capGroup_src_cons, List.length_append, List.length_append, wireIdents_length,
      wireIdents_length, portLens_dualPorts, List.sum_reverse]
    simp only [runSrc, lettersAt, List.length_append, List.length_reverse, List.length_map,
      List.length_range, portLens, List.map_cons, List.sum_cons]
    omega

private theorem capGroup_single_src (p : ℕ × Bool) (o k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runSrc (𝐖) (CExpr.cap (S := P.R.signature) p) o)[k]? = some x) :
    ∃ i < (portWordAt (𝐖) p).length, x.1 = (o,i) ∧
      (k = (portWordAt (𝐖) p).length - 1 - i ∨ k = (portWordAt (𝐖) p).length + i) := by
  have hk := (List.getElem?_eq_some_iff.mp hx).1
  simp only [runSrc, List.length_append, List.length_reverse, lettersAt,
    List.length_map, List.length_range] at hk
  simp only [runSrc, lettersAt] at hx
  rcases Nat.lt_or_ge k (portWordAt (𝐖) p).length with h₁|h₂
  · rw [List.getElem?_append_left (by simpa), List.getElem?_reverse (by simpa), List.length_map,
      List.length_range, List.getElem?_map, List.getElem?_range (by omega)] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨_, by omega, rfl, .inl (by omega)⟩
  · rw [List.getElem?_append_right (by simpa), List.length_reverse, List.length_map,
      List.length_range, List.getElem?_map, List.getElem?_range (by omega)] at hx
    obtain rfl := Option.some.inj hx
    exact ⟨_, by omega, rfl, .inr (by omega)⟩

theorem capGroup_src (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool)
    (hx : (runSrc (𝐖) (Cat.capPorts ws ps) o)[k]? = some x) :
    ∃ i < (portLens (𝐖) ps).sum, capGroupIndex (portLens (𝐖) ps) o x.1 = some i ∧
      (k = (portLens (𝐖) ps).sum - 1 - i ∨ k = (portLens (𝐖) ps).sum + i) := by
  rcases ps with _|⟨p,_|⟨q,qs⟩⟩
  · have hk := (List.getElem?_eq_some_iff.mp hx).1
    simp [capGroup_src_length, portLens] at hk
  · obtain ⟨i,hi,he,hk⟩ := capGroup_single_src Cat ws p o k x hx
    simp only [portLens, List.map_singleton, List.sum_singleton]
    exact ⟨i,hi,by simp [capGroupIndex, he, hi],hk⟩
  · let n := (portWordAt (𝐖) p).length
    let ls := portLens (𝐖) (q::qs)
    let b := o + (q::qs).length
    have hl : (runSrc (𝐖) (Cat.idPorts ws (dualPorts (q::qs))) o).length = ls.sum := by
      rw [wireIdents_length, portLens_dualPorts, List.sum_reverse]
    have hm : (runSrc (𝐖) (CExpr.cap (S := P.R.signature) p) b).length = 2*n := by
      simp [runSrc, lettersAt, n, two_mul]
    have hls : ls.length = (q::qs).length := List.length_map _
    have hf : portLens (𝐖) (p::q::qs) = n::ls := rfl
    rw [hf,List.sum_cons]
    rw [capGroup_src_cons] at hx
    have hi : capGroupIndex (n::ls) o x.1 =
        if x.1.1 < o then none else if x.1.1 < b then
          (identsLetter ls.reverse (x.1.1-o) x.1.2).map fun j => n + (ls.sum - 1 - j)
        else if x.1.1 = b then
          if x.1.2 < n then some x.1.2 else none
        else if x.1.1 < b+1+ls.length then
          (identsLetter ls (x.1.1-(b+1)) x.1.2).map (n + ·)
        else (capGroupIndex ls (b+1+ls.length) x.1).map (n + ·) := by
      unfold b
      rw [← hls]
      rfl
    rw [hi]

    rcases Nat.lt_or_ge k ls.sum with hk|hk
    · rw [List.getElem?_append_left (by rw [hl]; exact hk)] at hx
      obtain ⟨ho,he⟩ := identsLetter_src Cat ws _ _ _ x hx
      rw [portLens_dualPorts] at he
      have hx' := (runSrc_range (𝐖) _ _ x (List.mem_of_getElem? hx)).2
      rw [capGroup_idcount _ _ _ (by simp [dualPorts])] at hx'
      simp only [dualPorts,List.length_map,List.length_reverse] at hx'
      change x.1.1 < b at hx'
      refine ⟨n + (ls.sum-1-k), by omega, ?_, Or.inl (by omega)⟩
      rw [ite_eq_right (by omega), ite_eq_left hx']
      exact congrArg (Option.map (fun j => n + (ls.sum - 1 - j))) he
    · rw [List.getElem?_append_right (by rw [hl]; exact hk),hl] at hx
      rcases Nat.lt_or_ge (k - ls.sum) (2*n) with hk'|hk'
      · rw [List.getElem?_append_left (by rw [hm]; exact hk')] at hx
        obtain ⟨i,hh,he,hj⟩ := capGroup_single_src Cat ws p b _ x hx
        change i < n at hh
        change k - ls.sum = n - 1 - i ∨ k - ls.sum = n + i at hj
        refine ⟨i,by omega,?_,by omega⟩
        rw [he]
        have ho : ¬ b < o := by unfold b; omega
        simp [ho,hh]
      · rw [List.getElem?_append_right (by rw [hm]; exact hk'),hm] at hx
        obtain ⟨ho,he⟩ := identsLetter_src Cat ws (q::qs) (b+1) _ x hx
        have hx' := (runSrc_range (𝐖) _ _ x (List.mem_of_getElem? hx)).2
        rw [capGroup_idcount _ _ _ (by simp)] at hx'
        change x.1.1 < b + 1 + (q::qs).length at hx'
        have hlt := (List.getElem?_eq_some_iff.mp hx).1
        rw [wireIdents_length] at hlt
        change k - ls.sum - 2 * n < ls.sum at hlt
        have hbo : o ≤ b := by unfold b; omega
        refine ⟨n + (k - ls.sum - 2*n), by omega, ?_, Or.inr (by omega)⟩
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        exact congrArg (Option.map (n + ·)) he


end SymPlGH.Paper.Section14Record
