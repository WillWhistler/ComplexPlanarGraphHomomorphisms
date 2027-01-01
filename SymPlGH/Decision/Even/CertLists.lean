module

public import SymPlGH.Decision.Even.CertAlpha

/-!
# Lists closed under the rules from flat identities

See Section 42. Only finitely many types of
the joint frame of Section 42 are reached from the tested types by the rules (`Reach`): the subtrees and
marked subtrees whose parent leg is a physical leg, and the fills whose remaining slots are a suffix of
the slots of some piece. The lists are given at the reached types as flat matrices (stored transposes,
`St`); at the other types the list is the whole space (`listsOf`). If every rule value on flat tuples
from the lists lies in the span of the receiving flat list (`FlatClosure`), the lists are closed under
the joint rules in the sense of `EvenSoundInputs.hL` (`hL_of_flatClosure`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open Matrix Finset SymPlGH.Decision.Compile SymPlGH.Decision.Even Submodule
open scoped Kronecker

variable {ι : Type} {Hc : ι → Type} [∀ i, Fintype (Hc i)] [∀ i, DecidableEq (Hc i)]
variable {A : PieceAlphabet ℂ Hc}

variable (A) in
/-- The fills reached by the rules: the empty fill and the suffixes of the slots of a piece. -/
def FillReach (s : List (A.Kind ⊕ A.Old)) : Prop := s = [] ∨ ∃ π, s <:+ A.sig π

/-- The tail of a reachable fill is reachable. -/
theorem FillReach.tail {a : A.Kind ⊕ A.Old} {s : List (A.Kind ⊕ A.Old)} (h : FillReach A (a :: s)) :
    FillReach A s := by
  rcases h with h | ⟨π, hπ⟩
  · exact absurd h (List.cons_ne_nil _ _)
  · exact Or.inr ⟨π, (List.suffix_cons a s).trans hπ⟩

/-- The signature of every piece is reachable. -/
theorem FillReach.sig (π : A.Piece) : FillReach A (A.sig π) := Or.inr ⟨π, List.suffix_refl _⟩

variable (A) in
/-- **The types reached by the rules** from the tested types. -/
def Reach : JType A → Prop
  | .inl (.inl (l, _)) => l.isSome
  | .inl (.inr (s, _)) => FillReach A s
  | .inr (.inl (l, _, _)) => l.isSome
  | .inr (.inr (s, _, _)) => FillReach A s

variable (Q : AlphaNum A) (mk : A.Kind)

/-- **The lists** of a family of flat lists: at a reached type the vectors stored by the flat list,
elsewhere the whole space. -/
def listsOf (FL : JType A → List FM) (t : JType A) : Set (JSpace (K := ℂ) A mk t) :=
  {v | Reach A t → ∃ F ∈ FL t, St Q mk t v F}

/-- The flat span of a list of flat matrices. -/
def FSpan (L : List FM) : Submodule ℂ FM := span ℂ {F | F ∈ L}

/-- If every listed value of a join type is in state relation, every vector in their span is. -/
theorem St.mem_span {t : JType A} (FL : JType A → List FM)
    (hFL : ∀ G ∈ FL t, ∃ w, St Q mk t w G) {v : JSpace (K := ℂ) A mk t} {F : FM} (hv : St Q mk t v F)
    (hF : F ∈ FSpan (FL t)) : v ∈ span ℂ (listsOf Q mk FL t) := by
  -- write `F` as a finite combination and transport it
  have key : ∀ G ∈ FSpan (FL t), ∀ w, St Q mk t w G → w ∈ span ℂ (listsOf Q mk FL t) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      intro w hw
      exact subset_span fun _ => ⟨G, hG, hw⟩
    | zero =>
      intro w hw
      rw [St.unique Q mk hw (St.zero Q mk)]
      exact zero_mem _
    | add G₁ G₂ h₁ h₂ ih₁ ih₂ =>
      intro w hw
      obtain ⟨w₁, hw₁⟩ := exists_st_of_span Q mk FL hFL h₁
      obtain ⟨w₂, hw₂⟩ := exists_st_of_span Q mk FL hFL h₂
      rw [St.unique Q mk hw (St.add Q mk hw₁ hw₂)]
      exact add_mem (ih₁ w₁ hw₁) (ih₂ w₂ hw₂)
    | smul c G h ih =>
      intro w hw
      obtain ⟨w₁, hw₁⟩ := exists_st_of_span Q mk FL hFL h
      rw [St.unique Q mk hw (St.smul Q mk c hw₁)]
      exact smul_mem _ c (ih w₁ hw₁)
  exact key F hF v hv
where
  exists_st_of_span (Q : AlphaNum A) (mk : A.Kind) (FL : JType A → List FM)
      (hFL : ∀ G ∈ FL t, ∃ w, St Q mk t w G) {G : FM} (hG : G ∈ FSpan (FL t)) :
      ∃ w : JSpace (K := ℂ) A mk t, St Q mk t w G := by
    induction hG using Submodule.span_induction with
    | mem G hG => exact hFL G hG
    | zero => exact ⟨0, St.zero Q mk⟩
    | add G₁ G₂ _ _ ih₁ ih₂ =>
      obtain ⟨w₁, h₁⟩ := ih₁
      obtain ⟨w₂, h₂⟩ := ih₂
      exact ⟨w₁ + w₂, St.add Q mk h₁ h₂⟩
    | smul c G _ ih =>
      obtain ⟨w, h⟩ := ih
      exact ⟨c • w, St.smul Q mk c h⟩

variable (T : ∀ π, Matrix (A.PO (A.parent π)) (A.SigCol (A.sig π)) ℂ) (N : NameData (K := ℂ) Hc)

/-- **The flat closure of lists under the rules** (Section 42): flat matrices `TF`, `DF`, `BF` storing
the transposed piece tensors and the rows of the decompositions of the name products and of the old
letters, the flat lists `FL` storing vectors at every reached type, and every rule value on flat
tuples from the lists, at a reached output type, in the flat span of the receiving list. -/
structure FlatClosure (FL : JType A → List FM) where
  TF : A.Piece → FM
  DF : ∀ i j, (N.dec i j).β → FM
  BF : ∀ o, (A.odec o).β → FM
  hT : ∀ π, Rep (Q.sig (A.sig π)) (Q.po (A.parent π)) (T π)ᵀ (TF π)
  hD : ∀ i j e, Rep (Q.hn ((N.dec i j).name e)) ((Q.hn i).prod (Q.hn j)) ((N.dec i j).row e) (DF i j e)
  hB : ∀ o b, Rep (Q.hn ((A.odec o).name b)) (Q.on o) ((A.odec o).row b) (BF o b)
  /-- Every list vector is stored. -/
  stored : ∀ t, Reach A t → ∀ G ∈ FL t, ∃ w, St Q mk t w G
  unit : fid 1 ∈ FSpan (FL (.inl (.inr ([], N.zero))))
  node : ∀ π i, (A.parent π).isSome → ∀ V ∈ FL (.inl (.inr (A.sig π, i))),
    fmul (Q.hn i).n (Q.sig (A.sig π)).n (Q.po (A.parent π)).n V (TF π) ∈
      FSpan (FL (.inl (.inl (A.parent π, i))))
  old : ∀ o l b j e, FillReach A (.inr o :: l) → ∀ V ∈ FL (.inl (.inr (l, j))),
    fmul (Q.hn ((N.dec ((A.odec o).name b) j).name e)).n
        ((Q.hn ((A.odec o).name b)).n * (Q.hn j).n) ((Q.on o).n * (Q.sig l).n) (DF _ j e)
        (fkron (Q.hn ((A.odec o).name b)).n (Q.on o).n (Q.hn j).n (Q.sig l).n (BF o b) V) ∈
      FSpan (FL (.inl (.inr (.inr o :: l, (N.dec ((A.odec o).name b) j).name e))))
  child : ∀ k l i j e, FillReach A (.inl k :: l) → ∀ V ∈ FL (.inl (.inl (some k, i))),
    ∀ W ∈ FL (.inl (.inr (l, j))),
    fmul (Q.hn ((N.dec i j).name e)).n ((Q.hn i).n * (Q.hn j).n) ((Q.pn k).n * (Q.sig l).n) (DF i j e)
        (fkron (Q.hn i).n (Q.pn k).n (Q.hn j).n (Q.sig l).n V W) ∈
      FSpan (FL (.inl (.inr (.inl k :: l, (N.dec i j).name e))))
  mark : ∀ l j, FillReach A (.inl mk :: l) → ∀ V ∈ FL (.inl (.inr (l, j))),
    fkron (Q.pn mk).n (Q.pn mk).n (Q.hn j).n (Q.sig l).n (fid (Q.pn mk).n) V ∈
      FSpan (FL (.inr (.inr (.inl mk :: l, N.zero, j))))
  oldM : ∀ o l b i j e, FillReach A (.inr o :: l) → ∀ V ∈ FL (.inr (.inr (l, i, j))),
    fmul ((Q.hn ((N.dec ((A.odec o).name b) i).name e)).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.hn ((A.odec o).name b)).n * (Q.hn i).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.on o).n * (Q.sig l).n)
        (fkron (Q.hn ((N.dec ((A.odec o).name b) i).name e)).n ((Q.hn ((A.odec o).name b)).n * (Q.hn i).n)
          ((Q.pn mk).prod (Q.hn j)).n ((Q.pn mk).prod (Q.hn j)).n (DF _ i e) (fid ((Q.pn mk).prod (Q.hn j)).n))
        (fkron (Q.hn ((A.odec o).name b)).n (Q.on o).n ((Q.hn i).n * ((Q.pn mk).prod (Q.hn j)).n)
          (Q.sig l).n (BF o b) V) ∈
      FSpan (FL (.inr (.inr (.inr o :: l, (N.dec ((A.odec o).name b) i).name e, j))))
  childU : ∀ k l i i' j e, FillReach A (.inl k :: l) → ∀ V ∈ FL (.inl (.inl (some k, i))),
    ∀ W ∈ FL (.inr (.inr (l, i', j))),
    fmul ((Q.hn ((N.dec i i').name e)).n * ((Q.pn mk).prod (Q.hn j)).n)
        ((Q.hn i).n * (Q.hn i').n * ((Q.pn mk).prod (Q.hn j)).n) ((Q.pn k).n * (Q.sig l).n)
        (fkron (Q.hn ((N.dec i i').name e)).n ((Q.hn i).n * (Q.hn i').n)
          ((Q.pn mk).prod (Q.hn j)).n ((Q.pn mk).prod (Q.hn j)).n (DF i i' e) (fid ((Q.pn mk).prod (Q.hn j)).n))
        (fkron (Q.hn i).n (Q.pn k).n ((Q.hn i').n * ((Q.pn mk).prod (Q.hn j)).n) (Q.sig l).n V W) ∈
      FSpan (FL (.inr (.inr (.inl k :: l, (N.dec i i').name e, j))))
  childM : ∀ k l i j j' e, FillReach A (.inl k :: l) → ∀ V ∈ FL (.inr (.inl (some k, i, j))),
    ∀ W ∈ FL (.inl (.inr (l, j'))),
    fmul ((Q.hn i).n * (Q.pn mk).n * (Q.hn ((N.dec j j').name e)).n)
        ((Q.hn i).n * (Q.pn mk).n * ((Q.hn j).n * (Q.hn j').n)) ((Q.pn k).n * (Q.sig l).n)
        (fkron ((Q.hn i).n * (Q.pn mk).n) ((Q.hn i).n * (Q.pn mk).n) (Q.hn ((N.dec j j').name e)).n
          ((Q.hn j).n * (Q.hn j').n) (fid ((Q.hn i).n * (Q.pn mk).n)) (DF j j' e))
        (fkron ((Q.hn i).n * ((Q.pn mk).n * (Q.hn j).n)) (Q.pn k).n (Q.hn j').n (Q.sig l).n V W) ∈
      FSpan (FL (.inr (.inr (.inl k :: l, i, (N.dec j j').name e))))
  mnode : ∀ π i j, (A.parent π).isSome → ∀ V ∈ FL (.inr (.inr (A.sig π, i, j))),
    fmul (Q.mcols mk i j).n (Q.sig (A.sig π)).n (Q.po (A.parent π)).n V (TF π) ∈
      FSpan (FL (.inr (.inl (A.parent π, i, j))))

variable {Q mk T N} {FL : JType A → List FM}

/-- At an unreachable type every vector lies in the span of the lists. -/
theorem span_listsOf_top_of_not {t : JType A} (ht : ¬ Reach A t) (v : JSpace (K := ℂ) A mk t) :
    v ∈ span ℂ (listsOf Q mk FL t) :=
  subset_span fun h => absurd h ht

/-- **The lists are closed under the joint rules** (for Theorem 42.1): the hypothesis `hL` of the soundness
of the even branch. -/
theorem hL_of_flatClosure (C : FlatClosure Q mk T N FL) :
    ∀ t, ∀ r ∈ jointRules mk T N t, ∀ x : ∀ i, JSpace (K := ℂ) A mk (r.input i),
      (∀ i, x i ∈ listsOf Q mk FL (r.input i)) → r.map x ∈ span ℂ (listsOf Q mk FL t) := by
  intro t r hr x hx
  by_cases ht : Reach A t
  swap
  · exact span_listsOf_top_of_not ht _
  -- the stored value of a reached input
  have inp : ∀ i, Reach A (r.input i) → ∃ F ∈ FL (r.input i), St Q mk (r.input i) (x i) F :=
    fun i hi => hx i hi
  rcases hr with ⟨t', r', hr', he⟩ | ⟨l, j, he⟩ | ⟨o, l, b, i, j, e, he⟩ | ⟨k, l, i, i', j, e, he⟩ |
    ⟨k, l, i, j, j', e, he⟩ | ⟨π, i, j, he⟩
  · cases he
    rcases hr' with he' | ⟨π, i, he'⟩ | ⟨o, l, b, j, e, he'⟩ | ⟨k, l, i, j, e, he'⟩
    · cases he'
      exact St.mem_span Q mk FL (C.stored _ ht) (st_unit Q mk N) C.unit
    · cases he'
      have hs : (A.parent π).isSome := ht
      obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.zero_lt_one⟩ (FillReach.sig π)
      exact St.mem_span Q mk FL (C.stored _ ht) (st_node Q mk T π i hv (C.hT π)) (C.node π i hs V hV)
    · cases he'
      obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.zero_lt_one⟩ (FillReach.tail ht)
      exact St.mem_span Q mk FL (C.stored _ ht) (st_old Q mk N o l b j e hv (C.hD _ j e) (C.hB o b))
        (C.old o l b j e ht V hV)
    · cases he'
      obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.two_pos⟩ rfl
      obtain ⟨W, hW, hw⟩ := inp ⟨1, Nat.one_lt_two⟩ (FillReach.tail ht)
      exact St.mem_span Q mk FL (C.stored _ ht) (st_child Q mk N k l i j e hv hw (C.hD i j e))
        (C.child k l i j e ht V hV W hW)
  · cases he
    obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.zero_lt_one⟩ (FillReach.tail ht)
    exact St.mem_span Q mk FL (C.stored _ ht) (st_mark Q mk N l j hv) (C.mark l j ht V hV)
  · cases he
    obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.zero_lt_one⟩ (FillReach.tail ht)
    exact St.mem_span Q mk FL (C.stored _ ht) (st_oldM Q mk N o l b i j e hv (C.hD _ i e) (C.hB o b))
      (C.oldM o l b i j e ht V hV)
  · cases he
    obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.two_pos⟩ rfl
    obtain ⟨W, hW, hw⟩ := inp ⟨1, Nat.one_lt_two⟩ (FillReach.tail ht)
    exact St.mem_span Q mk FL (C.stored _ ht) (st_childU Q mk N k l i i' j e hv hw (C.hD i i' e))
      (C.childU k l i i' j e ht V hV W hW)
  · cases he
    obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.two_pos⟩ rfl
    obtain ⟨W, hW, hw⟩ := inp ⟨1, Nat.one_lt_two⟩ (FillReach.tail ht)
    exact St.mem_span Q mk FL (C.stored _ ht) (st_childM Q mk N k l i j j' e hv hw (C.hD j j' e))
      (C.childM k l i j j' e ht V hV W hW)
  · cases he
    obtain ⟨V, hV, hv⟩ := inp ⟨0, Nat.zero_lt_one⟩ (FillReach.sig π)
    exact St.mem_span Q mk FL (C.stored _ ht) (st_mnode Q mk T π i j hv (C.hT π))
      (C.mnode π i j ht V hV)

end SymPlGH.Decision.Even.Cert
