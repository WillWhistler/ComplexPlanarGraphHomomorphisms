module

public import SymPlGH.Paper.Section14PlusDiscRotSidesNode
public import SymPlGH.Paper.Section14RecordPlusEntryRailValues

/-!
# The words of the sides of the map of a rotated form (Section 14.10, Lemma 14.47)

A side of the map of a rotated form that is a map `β` has single letters at the leaves of its currents and one letter
more than the port at the two words of each table of its transport (`RotSideWordsOK`), where the letters of the wires are
listed, the bank is closed under transport and its currents are listed, and the ports are addresses of nodes of the
flattened program (`rotSideOK_of_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

theorem sideTBOk_of {a : ℕ × Bool} {c : ℕ} (hq : a.1 < Cat.n1 ws) (hc : (c, false) ∈ Cat.letters)
    (hc' : (Cat.trW (portWordAt (𝑊) a) c, false) ∈ Cat.letters) : SideTBOk Cat ws a c := by
  have hp : ((𝑊).word (Cat.portNode ws a.1 a.2)).length = (portWordAt (𝑊) a).length := by
    rw [word_portNode hq]
  refine ⟨?_, ?_⟩
  · change ((𝑊).word (Cat.transAddr ws a.1 a.2 (c, false) true)).length = _
    rw [Cat.word_transAddr ws a.1 hq a.2 _ hc true]
    simp [hp]
  · change ((𝑊).word (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (𝑊) a) c, false) false)).length = _
    rw [Cat.word_transAddr ws a.1 hq a.2 _ hc' false]
    simp only [Bool.false_eq_true, if_false, List.length_cons]
    rw [hp]

/-- **The words of the tables of the transport past the ports `D`** of a bank current. -/
theorem sideTFOk_of (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hlet : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters) {M : ℕ} (hM : Cat.bank M) :
    ∀ (D : List (ℕ × Bool)), (∀ q ∈ D, q.1 < Cat.n1 ws) → SideTFOk Cat ws D M
  | [], _ => by
      show (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length = 1
      rw [portWordAt_leaf Cat ws _ (hlet M hM)]; rfl
  | [a], hq => sideTBOk_of (hq a (by simp)) (hlet M hM) (hlet _ (hbank _ M hM))
  | a :: b :: L, hq => by
      have hc : Cat.bank (Cat.trF ws (b :: L) M) := by rw [htr]; exact hbank _ M hM
      exact ⟨sideTBOk_of (hq a (by simp)) (hlet _ hc) (hlet _ (hbank _ _ hc)),
        sideTFOk_of htr hbank hlet hM (b :: L) (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))⟩

/-- **The words of a side read from its strings.** -/
theorem rotSideOK_of_spec (htr : ∀ (L : List (ℕ × Bool)) (M : ℕ), Cat.trF ws L M = Cat.trW (Cat.pws ws L) M)
    (hwl : ∀ a, ∀ x ∈ Cat.wl a, x ∈ Cat.letters)
    (hbank : ∀ (Y : Word) (M : ℕ), Cat.bank M → Cat.bank (Cat.trW Y M))
    (hlet : ∀ M, Cat.bank M → (M, false) ∈ Cat.letters)
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit} {i ji ja : ℕ} {c₁ cS cT : List Item}
    {o : Option (RotSide P)}
    (hspec : SideSpec Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁))) (itemsWord ws cS)
      (itemsWord ws cT) o)
    (hw : RotSideWires o cS cT) (hq : ∀ q ∈ dualPorts (Cat.ports ws c₁), q.1 < Cat.n1 ws) :
    RotSideWordsOK Cat ws (dualPorts (Cat.ports ws c₁)) (sideCurs o) := by
  cases o with
  | none => trivial
  | some sp =>
      obtain ⟨a, b, N, -, -, hwa, hbk, hrt, hwb, -, hc⟩ := sideSpec_some_wires Cat hspec (hw.2 sp rfl)
      rw [hc]
      have hNt : (N, true) ∈ Cat.letters := hwl a _ (by rw [hwa]; simp)
      have hMt : (Cat.trW (WordNode.dualWord (WordNode.dualWord (Cat.pws ws (Cat.ports ws c₁)))) N, true) ∈
          Cat.letters := hwl b _ (by rw [hwb]; simp)
      have hN : Cat.bank N := by rw [← hrt]; exact hbank _ _ hbk
      refine ⟨?_, ?_, ?_, ?_, sideTFOk_of htr hbank hlet hbk _ hq⟩
      · rw [portWordAt_leaf Cat ws _ hNt]; rfl
      · rw [portWordAt_leaf Cat ws _ (hlet N hN)]; rfl
      · rw [portWordAt_leaf Cat ws _ (hlet _ hbk)]; rfl
      · rw [portWordAt_leaf Cat ws _ hMt]; rfl

end SymPlGH.Paper.Section14Record
