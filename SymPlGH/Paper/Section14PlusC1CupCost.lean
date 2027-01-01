module

public import SymPlGH.Paper.Section14PlusC1CupFold
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKOps
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKKBill
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionEncodingSize

/-!
# The cost of the rows of a node (Lemma 14.36)

The operations on the keys of rows add to the cost of the keys (`kCost`: their number and the largest cell) at most a
cost of the data of the node: the keys of a tag (`kCost_keyTag`), the first leaves moved (`kCost_keyLoff`), the keys of
a port as keys of a disc (`kCost_keyLam`), the keys of a port under a prefix (`kCost_keyPrefPort`) and the keys moved by
traces (`kCost_keyTr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

theorem kCost_keyTag (t : ℕ) (ks : KeyList) : kCost (keyTag t ks) ≤ kCost ks := by
  apply kCost_le.mpr
  refine ⟨(List.length_filter_le _ _).trans (kCost_length ks), fun v hv => kCost_mem (List.mem_of_mem_filter hv)⟩

theorem kCost_keyLoff (v : ℕ) (ks : KeyList) : kCost (keyLoff v ks) ≤ kCost ks + NB.size v + 2 := by
  apply kCost_le.mpr
  constructor
  · rw [keyLoff, List.length_map]; have := kCost_length ks; omega
  · intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have h := kCost_mem hw
    have hadd := natBitEncoding_size_add_le v (Nat.unpair w.2.2.2).2
    simp only [kCell, Nat.unpair_pair, NB] at h ⊢
    omega

theorem kCost_keyLam (ks : KeyList) : kCost (keyLam ks) ≤ kCost ks + 1 := by
  apply kCost_le.mpr
  constructor
  · rw [keyLam, List.length_map]; have := kCost_length ks; omega
  · intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have h := kCost_mem hw
    have hsub : NB.size (w.2.1 - 1) ≤ NB.size w.2.1 := natBitEncoding_size_mono (Nat.sub_le _ _)
    simp only [kCell, List.length_cons] at h ⊢
    omega

theorem kCost_keyPrefPort (pre : List Step) (ks : KeyList) :
    kCost (keyPrefPort pre ks) ≤ kCost ks + pre.length + NB.size (2 * pre.length) + 1 := by
  apply kCost_le.mpr
  constructor
  · rw [keyPrefPort, List.length_map]; have := kCost_length ks; omega
  · intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have h := kCost_mem hw
    have hadd := natBitEncoding_size_add_le (2 * pre.length) w.2.1
    simp only [kCell, List.length_append, NB] at h ⊢
    omega

theorem length_traceApply_le (t : List Step × ℕ) (q : List Step) : (traceApply t q).length ≤ q.length + 2 := by
  unfold traceApply
  split_ifs with h
  · obtain ⟨u, rfl⟩ := h
    simp only [List.length_append, List.drop_left]
    rcases t with ⟨t1, c⟩
    have : (actPos c u).length ≤ u.length + 2 := by
      unfold actPos
      split <;> simp
    simp only [List.length_append] at this ⊢
    omega
  · omega

theorem length_applyTs_le : ∀ (ts : List (List Step × ℕ)) (q : List Step),
    (applyTs ts q).length ≤ q.length + 2 * ts.length
  | [], q => by simp [applyTs]
  | t :: ts, q => by
      have h := length_applyTs_le ts (traceApply t q)
      have h2 := length_traceApply_le t q
      simp only [applyTs, List.foldl_cons, List.length_cons] at h ⊢
      exact h.trans (by omega)

theorem kCost_keyTr (ts : List (List Step × ℕ)) (ks : KeyList) : kCost (keyTr ts ks) ≤ kCost ks + 2 * ts.length := by
  apply kCost_le.mpr
  constructor
  · rw [keyTr, List.length_map]; have := kCost_length ks; omega
  · intro c hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    have h := kCost_mem hw
    have hl := length_applyTs_le ts w.1
    simp only [kCell] at h ⊢
    omega

theorem kCost_ps (pre : List Step) (u : ℕ) (ks : KeyList) :
    kCost (prefK pre (shiftK u ks)) ≤ kCost ks + NB.size u + 2 + pre.length :=
  (kCost_pref _ _).trans (Nat.add_le_add_right (kCost_shift u ks) _)

theorem length_tensRs (n : ℕ) : (tensRs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tensRs, List.length_cons, ih]

open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run)

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
  (offP : Program (I × (ℕ × List Step)) ℕ (prodBitEncoding eI (prodBitEncoding NB stepsBits)) NB)
  (bodyP : Program (I × (ℕ × ℕ)) (List Item) (prodBitEncoding eI (prodBitEncoding NB NB)) ItemsB)
  (tracesP : Program (I × ℕ) (Option (List (List Step × ℕ))) (prodBitEncoding eI NB)
    (optionBitEncoding (listBitEncoding traceBits)))
  (mcompP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)
  (rotItemsP : Program (I × ℕ) (Option (List Item)) (prodBitEncoding eI NB) (optionBitEncoding ItemsB))
  (rotPathP : Program (I × ℕ) (Option (List Step)) (prodBitEncoding eI NB) (optionBitEncoding stepsBits))
  (portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB)
  (placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB))
  (cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (closeP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB)

/-- **The bill of a node**: the cost of its own rows, and of the data it reads. -/
def cupBill (y : KElem I) : ℕ :=
  100 + 100 * kkCost ((cupNodeP offP bodyP tracesP mcompP rotItemsP rotPathP portLeafP placePortP cupLenP closeP).run
      ([], y)) +
    (bodyP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)).length +
    NB.size (portLeafP.run (y.2, y.1.2.1, y.1.2.2.fields.2.1.getD 0 0)) +
    10 * ((tracesP.run (y.2, y.1.2.1)).getD []).length +
    10 * ((rotItemsP.run (y.2, y.1.2.1)).getD []).length +
    ((rotPathP.run (y.2, y.1.2.1)).getD []).length +
    kOffset offP [] y + kOffset offP [Step.tens_l] y + kOffset offP [Step.tens_r] y +
    kOffset offP [Step.compL] y + kOffset offP [Step.compR] y +
    kOffset offP [Step.compR, Step.compL, Step.tens_r, Step.tens_l] y +
    kOffset offP [Step.compR, Step.compR, Step.compL, Step.tens_r, Step.tens_l] y

end SymPlGH.Paper.Section14Composite
