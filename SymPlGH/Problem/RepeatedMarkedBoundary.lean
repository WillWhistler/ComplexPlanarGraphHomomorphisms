module

public import SymPlGH.Problem.Numbered.NumberedMarkedDisjointValue
public import SymPlGH.Problem.RepeatMarkedDiagramProgram
public import SymPlGH.Problem.Native.NativeRailTemplateExact

/-!
# Ordered repetitions of one native marked coupon

Each copy is a separate placed component. Ports are addressed
by copy and local position, and the fielded program prints these
same vertex numbers and mark lists.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH PlanarHom.MultiGraph SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical BigOperators

variable {a l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin a → Bool}
    (G : ResidueBoundaryGadget R word)

abbrev repeatWord (word : Fin a → Bool) (n : ℕ) : Fin (n*a) → Bool :=
  fun i => word (finProdFinEquiv.symm i).2

private theorem repeatIndex_left (n : ℕ) (i : Fin (n*a)) :
    Fin.cast (Nat.succ_mul n a).symm (Fin.castAdd a i) =
      finProdFinEquiv ((finProdFinEquiv.symm i).1.castSucc,(finProdFinEquiv.symm i).2) := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_castSucc,finProdFinEquiv_apply_val]

private theorem repeatIndex_right (n : ℕ) (i : Fin a) :
    Fin.cast (Nat.succ_mul n a).symm (Fin.natAdd (n*a) i) =
      finProdFinEquiv (Fin.last n,i) := by
  apply Fin.ext
  simp only [Fin.val_cast,Fin.val_natAdd,Fin.val_last,finProdFinEquiv_apply_val]
  rw [Nat.mul_comm n a,Nat.add_comm]

theorem RepeatedMarkedBoundary.joinedWord (word : Fin a → Bool) (n : ℕ) :
    (Fin.append (repeatWord word n) word) ∘ Fin.cast (Nat.succ_mul n a) = repeatWord word (n+1) := by
  funext i
  obtain ⟨j,rfl⟩ := (finCongr (Nat.succ_mul n a)).symm.surjective i
  change Fin.append (repeatWord word n) word j =
    repeatWord word (n+1) (Fin.cast (Nat.succ_mul n a).symm j)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left,repeatIndex_left]
    simp only [repeatWord,Equiv.symm_apply_apply]
  · rw [Fin.append_right,repeatIndex_right]
    simp only [repeatWord,Equiv.symm_apply_apply]
open RepeatedMarkedBoundary

def emptyRepeat : ResidueBoundaryGadget R (repeatWord word 0) where
  input := G.input.repeatDiagram 0
  ports := ⟨fun i => (by simpa using i : Fin 0).elim0,fun i => (by simpa using i : Fin 0).elim0⟩
  typed i := (by simpa using i : Fin 0).elim0
  ordered := by
    let _ : IsEmpty (Fin (G.input.repeatDiagram 0).graph.val.edges.length) := ⟨fun e => e.elim0⟩
    refine ⟨PlanarHom.MultiGraph.edgelessDrawing _,?_,?_,?_,?_⟩
    · rintro (v | v) <;> exact Fin.elim0 v
    · exact fun e => e.elim0
    · intro i
      exact (by simpa using i : Fin 0).elim0
    · intro i
      exact (by simpa using i : Fin 0).elim0
  legal := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

/-- The actual ordered boundary of the fielded repetition. -/
def repeatedBoundary : (n : ℕ) → ResidueBoundaryGadget R (repeatWord word n)
  | 0 => emptyRepeat G
  | n+1 => joinedWord word n ▸
      ((repeatedBoundary n).numberedDisjoint G).castMarkedBoundary (Nat.succ_mul n a)

/-- The input of the repeated boundary gadget is the repeated diagram of the input. -/
@[simp] theorem repeatedBoundary_input (n : ℕ) :
    (G.repeatedBoundary n).input = G.input.repeatDiagram n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold repeatedBoundary
    have inputOfCast {m : ℕ} {u v : Fin m → Bool} (same : u = v) (H : ResidueBoundaryGadget R u) :
        (same ▸ H : ResidueBoundaryGadget R v).input = H.input := by
      subst v
      rfl
    rw [inputOfCast]
    change (G.repeatedBoundary n).input.disjointUnion G.input =
      (G.input.repeatDiagram n).disjointUnion G.input
    rw [ih]

private theorem socket_of_word_cast {m : ℕ} {u v : Fin m → Bool} (same : u = v)
    (H : ResidueBoundaryGadget R u) (i : Fin m) :
    localSocketNumber ((same ▸ H : ResidueBoundaryGadget R v).ports i) =
      localSocketNumber (H.ports i) := by
  subst v
  rfl

/-- The local vertex numbers are offset by the copy number, with
no change of the shore or the names of the original ports. -/
theorem repeatedBoundary_port (n : ℕ) (i : Fin n) (j : Fin a) :
    localSocketNumber ((G.repeatedBoundary n).ports (finProdFinEquiv (i,j))) =
      let old := localSocketNumber (G.ports j)
      (old.1,i.val * (if old.1 then G.input.graph.val.rightVertices else G.input.graph.val.leftVertices) + old.2) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [repeatedBoundary,socket_of_word_cast]
    change localSocketNumber (((G.repeatedBoundary n).numberedDisjoint G).ports
      (Fin.cast (Nat.succ_mul n a) (finProdFinEquiv (i,j)))) = _
    induction i using Fin.lastCases with
    | last =>
      rw [← repeatIndex_right]
      change localSocketNumber ((G.repeatedBoundary n).numberedDisjointPorts G (Fin.natAdd (n*a) j)) = _
      rw [numberedDisjointPorts_right]
      rcases h : G.ports j with x | x
      · change (false,(G.repeatedBoundary n).input.graph.val.leftVertices + x.val) = (false,n * G.input.graph.val.leftVertices + x.val)
        rw [repeatedBoundary_input,G.input.repeatDiagram_left]
      · change (true,(G.repeatedBoundary n).input.graph.val.rightVertices + x.val) = (true,n * G.input.graph.val.rightVertices + x.val)
        rw [repeatedBoundary_input,G.input.repeatDiagram_right]
    | cast k =>
      have atIndex := repeatIndex_left n (finProdFinEquiv (k,j))
      rw [Equiv.symm_apply_apply] at atIndex
      rw [← atIndex,Fin.cast_cast,Fin.cast_eq_self]
      change localSocketNumber ((G.repeatedBoundary n).numberedDisjointPorts G (Fin.castAdd a (finProdFinEquiv (k,j)))) = _
      rw [numberedDisjointPorts_left]
      have same (p : (G.repeatedBoundary n).OldVertex) :
          localSocketNumber ((G.repeatedBoundary n).input.graph.val.disjointUnionVertexEquiv
            G.input.graph.val (.inl p)) = localSocketNumber p := by
        cases p <;> rfl
      exact (same ((G.repeatedBoundary n).ports (finProdFinEquiv (k,j)))).trans (ih k)

/-- Each exposed current comes from that copy's unchanged marked vertex. -/
theorem repeatedBoundary_current (n : ℕ) (i : Fin n) (j : Fin a) :
    (G.repeatedBoundary n).portCurrent (finProdFinEquiv (i,j)) = G.portCurrent j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [repeatedBoundary,castMarkedWord_current,castMarkedBoundary_current]
    induction i using Fin.lastCases with
    | last =>
      have read : Fin.cast (Nat.succ_mul n a) (finProdFinEquiv (Fin.last n,j)) =
          Fin.natAdd (n*a) j := by
        rw [← repeatIndex_right,Fin.cast_cast,Fin.cast_eq_self]
      rw [read,numberedDisjoint_current_right]
    | cast k =>
      have atIndex := repeatIndex_left n (finProdFinEquiv (k,j))
      rw [Equiv.symm_apply_apply] at atIndex
      rw [← atIndex,Fin.cast_cast,Fin.cast_eq_self,numberedDisjoint_current_left]
      exact ih k

private theorem emptyRepeat_tensor (pins : Fin (0*a) → Fin l ⊕ Fin r) :
    (emptyRepeat G).tensor pins = 1 := by
  have good : ∀ i : Fin (0*a), shoreSide (pins i) = repeatWord word 0 i :=
    fun i => (by simpa using i : Fin 0).elim0
  rw [ResidueBoundaryGadget.tensor,ite_eq_left good]
  let _ : Unique (Fin 0 → Fin l) := ⟨⟨Fin.elim0⟩,fun _ => funext fun i => i.elim0⟩
  let _ : Unique (Fin 0 → Fin r) := ⟨⟨Fin.elim0⟩,fun _ => funext fun i => i.elim0⟩
  change (∑ x : Fin 0 → Fin l, ∑ y : Fin 0 → Fin r,
    ((∏ _ : Fin 0, (_ : P.field.K)) * (∏ _ : Fin 0, (_ : P.field.K))) * ∏ _ : Fin 0, (_ : P.field.K)) = 1
  simp only [Fintype.sum_unique,Fintype.prod_empty,mul_one]

/-- The pinned value factors over the actual independent copies. -/
theorem repeatedBoundary_tensor (n : ℕ) (pins : Fin (n*a) → Fin l ⊕ Fin r) :
    (G.repeatedBoundary n).tensor pins = ∏ i : Fin n, G.tensor (fun j => pins (finProdFinEquiv (i,j))) := by
  induction n with
  | zero =>
    rw [repeatedBoundary,emptyRepeat_tensor,Fin.prod_univ_zero]
  | succ n ih =>
    rw [repeatedBoundary,castMarkedWord_tensor,castMarkedBoundary_tensor,numberedDisjoint_tensor,
      ih,Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply Finset.prod_congr rfl
      intro i _
      apply congrArg G.tensor
      funext j
      simp only [Function.comp_apply,repeatIndex_left,Equiv.symm_apply_apply]
    · apply congrArg G.tensor
      funext j
      simp only [Function.comp_apply,repeatIndex_right]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
