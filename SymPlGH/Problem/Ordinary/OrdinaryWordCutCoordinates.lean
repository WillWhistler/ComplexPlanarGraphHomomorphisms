module

public import SymPlGH.Problem.Marked.MarkedExactAdjacentCut
public import SymPlGH.Problem.Marked.MarkedNextReflectedCut
public import SymPlGH.Problem.Marked.MarkedMixedChannelChoi
public import SymPlGH.Problem.Ordinary.OrdinaryRosterPairedClosure
public import SymPlGH.Problem.Ordinary.OrdinaryTypedCapFactor
/-!
# The typed coordinates of an ordered word and a cut

The ambient colour indices keep the prescribed sort at each
port. Splitting an ordered word into prefix, site and tail
partitions those same coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {n a b : ℕ} {S C K : Type} {Code : S → Type}

/-- The assignments of the individual sorts at the indicated ports. -/
abbrev OrdinaryWordColours (Code : S → Type) (word : Fin n → S) :=
  (i : Fin n) → Code (word i)

/-- Insert the typed assignments into the common exact coordinate space. -/
def ordinaryWordCoordinates (coordinates : ∀ s, Code s ↪ C) (word : Fin n → S) :
    OrdinaryWordColours Code word ↪ (Fin n → C) where
  toFun pins i := coordinates (word i) (pins i)
  inj' := fun _ _ h => funext fun i => (coordinates (word i)).injective (congrFun h i)

/-- The letters of a word before the cut site. -/
abbrev ordinaryCutHead (word : Fin (a+(b+1)) → S) : Fin a → S :=
  word ∘ Fin.castAdd (b+1)

/-- The letter of a word at the cut site. -/
abbrev ordinaryCutSite (word : Fin (a+(b+1)) → S) : S :=
  word (Fin.natAdd a 0)

/-- The letters of a word after the cut site. -/
abbrev ordinaryCutTail (word : Fin (a+(b+1)) → S) : Fin b → S :=
  fun i => word (Fin.natAdd a i.succ)

/-- Separate the assignments on the literal three blocks of a cut. -/
def ordinaryWordCutEquiv (word : Fin (a+(b+1)) → S) :
    OrdinaryWordColours Code word ≃
      OrdinaryWordColours Code (ordinaryCutHead word) ×
        (Code (ordinaryCutSite word) × OrdinaryWordColours Code (ordinaryCutTail word)) :=
  let slots : Fin a ⊕ Fin (b+1) ≃ Fin (a+(b+1)) := finSumFinEquiv
  let colours := fun i => Code (word i)
  (Equiv.piCongrLeft' colours slots.symm).trans
    ((Equiv.sumPiEquivProdPi (colours ∘ slots)).trans
      ((Equiv.refl _).prodCongr
        (Fin.consEquiv (fun i : Fin (b+1) => Code (word (Fin.natAdd a i)))).symm))

/-- The cut equivalence puts the head colours at the head positions. -/
theorem ordinaryWordCutEquiv_head (word : Fin (a+(b+1)) → S)
    (z : OrdinaryWordColours Code (ordinaryCutHead word))
    (c : Code (ordinaryCutSite word)) (x : OrdinaryWordColours Code (ordinaryCutTail word)) (i : Fin a) :
    (ordinaryWordCutEquiv word).symm (z,(c,x)) (Fin.castAdd (b+1) i) = z i :=
  congrFun (congrArg Prod.fst ((ordinaryWordCutEquiv word).apply_symm_apply (z,(c,x)))) i

/-- The cut equivalence puts the cut site colour at the cut position. -/
theorem ordinaryWordCutEquiv_site (word : Fin (a+(b+1)) → S)
    (z : OrdinaryWordColours Code (ordinaryCutHead word))
    (c : Code (ordinaryCutSite word)) (x : OrdinaryWordColours Code (ordinaryCutTail word)) :
    (ordinaryWordCutEquiv word).symm (z,(c,x)) (Fin.natAdd a 0) = c :=
  congrArg (fun p => p.2.1) ((ordinaryWordCutEquiv word).apply_symm_apply (z,(c,x)))

/-- The cut equivalence puts the tail colours after the cut position. -/
theorem ordinaryWordCutEquiv_tail (word : Fin (a+(b+1)) → S)
    (z : OrdinaryWordColours Code (ordinaryCutHead word))
    (c : Code (ordinaryCutSite word)) (x : OrdinaryWordColours Code (ordinaryCutTail word)) (i : Fin b) :
    (ordinaryWordCutEquiv word).symm (z,(c,x)) (Fin.natAdd a i.succ) = x i :=
  congrFun (congrArg (fun p => p.2.2) ((ordinaryWordCutEquiv word).apply_symm_apply (z,(c,x)))) i

/-- The word coordinates of a cut colouring are the head coordinates followed by the cut site
    coordinate and the tail coordinates. -/
theorem ordinaryWordCoordinates_cut (coordinates : ∀ s, Code s ↪ C) (word : Fin (a+(b+1)) → S)
    (z : OrdinaryWordColours Code (ordinaryCutHead word))
    (c : Code (ordinaryCutSite word)) (x : OrdinaryWordColours Code (ordinaryCutTail word)) :
    ordinaryWordCoordinates coordinates word ((ordinaryWordCutEquiv word).symm (z,(c,x))) =
      Fin.append (ordinaryWordCoordinates coordinates (ordinaryCutHead word) z)
        (Fin.cons (coordinates (ordinaryCutSite word) c)
          (ordinaryWordCoordinates coordinates (ordinaryCutTail word) x)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact congrArg (coordinates (ordinaryCutHead word j)) (ordinaryWordCutEquiv_head word z c x j)
  · rw [Fin.append_right]
    refine Fin.cases ?_ (fun k => ?_) j
    · exact congrArg (coordinates (ordinaryCutSite word)) (ordinaryWordCutEquiv_site word z c x)
    · exact congrArg (coordinates (ordinaryCutTail word k)) (ordinaryWordCutEquiv_tail word z c x k)

end SymPlGH.TwoSorted
