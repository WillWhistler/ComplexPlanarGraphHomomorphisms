module

public import SymPlGH.Paper.Section14PlusDiscRotEntries
public import SymPlGH.Paper.Section14PlusDiscFamilyRotEdges

/-!
# Locating the cup and left identity entries of a rotated form

The active windows of the dual ports determine the outer wraps, including
where zero-width ports occur between nonempty ones.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Record

theorem lensSplit_append (pre suf : List ℕ) {n j : ℕ} (hj : j < n) :
    lensSplit (pre ++ n :: suf) (pre.sum + j) = (pre.length, j) := by
  induction pre with
  | nil => simp [lensSplit, hj]
  | cons a pre ih =>
    rw [List.cons_append, List.sum_cons, Nat.add_assoc, lensSplit, ite_eq_right (by omega),
      Nat.add_sub_cancel_left, ih]
    rfl

theorem lensSplit_window {ls : List ℕ} {t k : ℕ} (hl : (ls.take t).sum ≤ k)
    (hr : k < (ls.take t).sum + ls.getD t 0) :
    lensSplit ls k = (t, k - (ls.take t).sum) := by
  have ht : t < ls.length := by
    by_contra! h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hr
    simp only [Option.getD_none, Nat.add_zero] at hr
    omega
  rw [List.getD_eq_getElem _ _ ht] at hr
  have h := lensSplit_append (ls.take t) (ls.drop (t+1)) (n := ls[t]) (j := k - (ls.take t).sum)
    (by omega)
  rw [← List.drop_eq_getElem_cons ht, List.take_append_drop, Nat.add_sub_of_le hl, List.length_take,
    Nat.min_eq_left ht.le] at h
  exact h

theorem lensSplit_active {ls : List ℕ} {k : ℕ} (hk : k < ls.sum) :
    let t := (lensSplit ls k).1
    t < ls.length ∧ (ls.take t).sum ≤ k ∧ k < (ls.take t).sum + ls.getD t 0 ∧
    (lensSplit ls k).2 = k - (ls.take t).sum := by
  induction ls generalizing k with
  | nil => simp at hk
  | cons n ns ih =>
    by_cases hn : k < n
    · simp [lensSplit, hn]
    rw [List.sum_cons] at hk
    have hi := ih (k := k - n) (by omega)
    dsimp only at hi
    simp only [lensSplit, hn, ↓reduceIte, List.length_cons, List.take_succ_cons,
      List.sum_cons, List.getD_cons_succ]
    omega

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
  (dJ : Disc Letter (Piece P)) (c₁ c₂ : List Item) (o : ℕ)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐄" => 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)
local notation "𝐃" => dualPorts (Cat.ports ws c₁)
local notation "𝐥𝐬" => cupGroupLens (𝐖) (𝐃)

/-- The disc image of a dual-port cup letter, read from the entry of that letter. -/
def rotCupImage (k : ℕ) : ℕ × ℕ :=
  let key := rotCupKey oR oL ss (𝐥𝐬) k
  (compressedBase (𝐄) key.1 o + key.2.1, key.2.2)

/-- The disc image in the left identity of the wrap selected by the window. -/
def rotLeftImage (k : ℕ) : ℕ × ℕ :=
  let ij := lensSplit (𝐥𝐬) k
  let path := rotWrapPath oR oL ss ij.1 ++ [Step.compR, Step.compR, Step.tens_l]
  (compressedBase (𝐄) path o + ij.2, 0)


variable {D pre suf : List (ℕ × Bool)} {q : ℕ × Bool} {j : ℕ}

/-- Convert a split of a list of ports to a split at the corresponding letter number. -/
theorem lensSplit_cup (hs : D = pre ++ q :: suf) (hj : j < (portWordAt (𝐖) q).length) :
    lensSplit (cupGroupLens (𝐖) D) ((Cat.pws ws pre).length + j) = (pre.length,j) := by
  rw [hs]
  have he := lensSplit_append (cupGroupLens (𝐖) pre) (cupGroupLens (𝐖) suf) hj
  rw [cupGroupLens_sum] at he
  simpa only [cupGroupLens, List.map_append, List.map_cons, List.length_map,
    PlusCatalogue.portsWord, PlusCatalogue.pws] using he

theorem lensSplit_cup_active {k : ℕ} (hk : k < (cupGroupLens (𝐖) D).sum) :
    ∃ pre q suf j, D = pre ++ q :: suf ∧ j < (portWordAt (𝐖) q).length ∧
      k = (Cat.pws ws pre).length + j ∧ lensSplit (cupGroupLens (𝐖) D) k = (pre.length,j) := by
  have hh : k < (D.flatMap (portWordAt (𝐖))).length := by
    rw [List.length_flatMap]
    exact hk
  obtain ⟨i, q, hq, j, hj, he⟩ :=
    getElem?_flatMap_some (portWordAt (𝐖)) D k _ (List.getElem?_eq_getElem hh)
  have hs : D = D.take i ++ q :: D.drop (i+1) := by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨_, _, _, _, hs, hj', he, ?_⟩
  rw [he]
  exact lensSplit_cup Cat ws hs hj'

/-- An active letter rules out the dummy wrap by the empty word. -/
theorem lensSplit_rot (hs : rotPorts Cat ws c₁ = pre ++ q :: suf)
    (hj : j < (portWordAt (𝐖) q).length) :
    lensSplit (𝐥𝐬) ((Cat.pws ws pre).length + j) = (pre.length,j) := by
  have hne : (𝐃) ≠ [] := by
    intro he
    have hh := congrArg List.length (rot_pws_rotPorts Cat ws c₁)
    rw [hs, he] at hh
    simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.length_append, List.length_nil] at hh
    omega
  exact lensSplit_cup Cat ws ((show rotPorts Cat ws c₁ = (𝐃) by
    unfold rotPorts; split <;> simp_all).symm.trans hs) hj

local notation "𝐘" => Cat.pws ws [q]
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐢₀" => Cat.idPorts ws (leafPorts Cat ws (𝐩))
local notation "𝐙" => Cat.idPorts ws (leafPorts Cat ws (dualStr (𝐊) (𝐘)))
local notation "𝐂" => CExpr.tensor (𝐢₀) (Cat.cupPorts ws (leafPorts Cat ws (𝐘)))
local notation "𝐈" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐙)
local notation "𝐨" => rotEdgeBase Cat ws oR oL ss (rotPorts Cat ws c₁) dJ pre o
local notation "𝐤" => (Cat.pws ws pre).length + j

/-- The two paths in the concrete entries reach the endpoints in rotArm_at. -/
theorem rotImages_split (hW : Cat.WordsListed ws) (hs : rotPorts Cat ws c₁ = pre ++ q :: suf)
    (j : ℕ) (hj : j < (portWordAt (𝐖) q).length) :
    rotCupImage Cat ws oR oL ss dJ c₁ c₂ o (𝐤) = ((𝐨) + leafCount (𝐢₀) + 2*j, 0) ∧
    rotLeftImage Cat ws oR oL ss dJ c₁ c₂ o (𝐤) = ((𝐨) + leafCount (𝐂) + leafCount (𝐈) + j, 0) := by
  obtain ⟨hsub, hbase⟩ := rotEdge_full Cat ws oR oL ss dJ o c₁ hW c₂ hs
  have hi := lensSplit_rot Cat ws c₁ hs hj
  simp only [rotCupImage, rotLeftImage, rotCupKey, hi, rotWrapPath]
  rw [compressedBase_append_at _ hsub o, compressedBase_append_at _ hsub o, hbase]
  let Δ := rotEdgeInside Cat ws oR oL ss pre suf dJ
  have he : (𝐅 (rotWrap Cat ws oR oL q Δ)) =
      CExpr.comp (𝐂) (.comp (𝐈)
        (.tensor (Cat.idPorts ws (leafPorts Cat ws (𝐘))) (.tensor (𝐅 Δ) (𝐙)))) := rfl
  rw [he]
  simp only [compressedBase, and_self]



end SymPlGH.Paper.Section14Composite
