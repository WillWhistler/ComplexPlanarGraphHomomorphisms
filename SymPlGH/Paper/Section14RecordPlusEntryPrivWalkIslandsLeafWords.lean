module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkCoreTab
public import SymPlGH.Paper.Section14RecordPlusEvalWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLocals

/-!
# The leaves of the island cores of `D⁺` lie on the words of the leaves (Section 14.10)

An island core written after a program reads at the written word of a listed readout the word `Zw d` of the readout
(`islandDecWords_of_lists`), when the written words are the words of the port lists and every letter port reads its
letter. At the kit the words of the listed readouts are the strings of the wires of their blocks, words of the leaves
of the island data of `D⁺` (`kitLeafWords_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

section Lists

variable {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)
  (m : ℕ) (g₀ : GPTree) (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons))
  (W : WordProgram) (word : ℕ → Word) (lab : ℕ → ℕ) (Zs : List Word)

/-- The word of a written word of the recursion of a subtree, at its offset in the recursion of the tree. -/
theorem islandDecWords_aux
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ → W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    (hleaf : ∀ a, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) → (∀ d ∈ t.decs, Zw d ∈ Zs) →
      islandDecWords (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec) W Zs
        (t.toG word lab Zw) k
  | .unit, _, _, _ => trivial
  | .prod a b, k, hsub, hZ => by
      refine ⟨islandDecWords_aux hW hleaf a k (fun j ξ h => ?_) (fun d hd => hZ d (List.mem_append_left _ hd)),
        ?_⟩
      · refine hsub j ξ ?_
        simp only [islandLists]
        rw [List.getElem?_append_left (by
          have := (List.getElem?_eq_some_iff.mp h).1
          exact this)]
        exact h
      · rw [GPTree.islandWords_toG]
        refine islandDecWords_aux hW hleaf b (k + a.islandWords) (fun j ξ h => ?_)
          (fun d hd => hZ d (List.mem_append_right _ hd))
        have h' := hsub (a.islandWords + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
          simpa using h)
        rwa [← Nat.add_assoc] at h'
  | .strip y c, k, hsub, hZ => by
      refine islandDecWords_aux hW hleaf c (k + 3) (fun j ξ h => ?_) hZ
      have h' := hsub (3 + j) ξ (by
        simp only [islandLists]
        rw [List.getElem?_append_right (by simp)]
        simpa using h)
      rwa [show k + (3 + j) = k + 3 + j by omega] at h'
  | .dec d, k, hsub, hZ => by
      have h0 := hsub 0 (wordPorts leafP (Zw d)) (by simp [islandLists])
      have h3 : (islandPortLists leafP A Zw g₀)[3 + k]? = some (wordPorts leafP (Zw d)) := by
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using h0
      show portWordAt W (islandAddr leafP A Zw m g₀ (3 + k), false) ∈ Zs
      rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), hW _ _ h3, crossWord_wordPorts leafP word hleaf]
      exact hZ d (by simp [GPTree.decs])

/-- **The leaves of an island core written after a program are on the words of the leaves**: at the written word of
every listed readout `d` of the tree, the word `Zw d`, when the written words are the words of the port lists, every
letter port reads its letter and every `Zw d` is a word of the leaves. -/
theorem islandDecWords_of_lists
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ → W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    (hleaf : ∀ a, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) (hZ : ∀ d ∈ g₀.decs, Zw d ∈ Zs) :
    islandDecWords (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec) W Zs
      (g₀.toG word lab Zw) 0 :=
  islandDecWords_aux leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec W word lab Zs hW hleaf g₀ 0
    (fun j ξ h => by simpa using h) hZ

end Lists

section Kit

open SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : SymPlGH.TwoSorted.Presentation q q}
  {R₀ : SymPlGH.TwoSorted.ResiduePalette P₀} {D : SymPlGH.TwoSorted.FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X)

variable {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter) (m : ℕ) (g₀ : GPTree)
  (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons)) (W : WordProgram)
  (word : ℕ → Word) (lab : ℕ → ℕ)

/-- **The leaves of a kit island core are on the words of the leaves of the island data of `D⁺`**:
the island core of a tree of the side `s` whose listed readouts are listed readouts of the side, written after a
program where the written words are the words of the port lists and every letter port reads its letter. -/
theorem kitLeafWords_mem (s : Bool)
    (hW : ∀ k ξ, (islandPortLists leafP A (fun d => B.wl (B.block s d)) g₀)[k]? = some ξ →
      W.word (islandAddr leafP A (fun d => B.wl (B.block s d)) m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    (hleaf : ∀ a, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) (hdec : ∀ d ∈ g₀.decs, d ∈ B.decs s) :
    islandDecWords (islandPortsAt leafP A (fun d => B.wl (B.block s d)) m g₀ empty labCl labCu labDp labSl labDl dec)
      W (plusIslandI_Zs X B) (g₀.toG word lab fun d => B.wl (B.block s d)) 0 :=
  islandDecWords_of_lists leafP A _ m g₀ empty labCl labCu labDp labSl labDl dec W word lab _ hW hleaf
    fun d hd => kitDecZ_mem X B s (hdec d hd)

end Kit

end SymPlGH.Paper.Section14Record
