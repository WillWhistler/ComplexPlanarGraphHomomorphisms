module

public import SymPlGH.Source.VariableRibbonLanes
public import SymPlGH.Source.Permutation.PermutationOrbitSum
public import Mathlib.Logic.Equiv.Bool

/-!
# Face count for occurrence-dependent parallel ribbons

The inherited faces follow the old permutation. The remaining
faces have one index for each gap between adjacent copies, with
two opposite darts at that index.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open scoped Classical BigOperators

variable {E : Type*} (turn : Equiv.Perm (E × Bool)) (extra : E → ℕ)

/-- The reversal of the orientation of an edge dart. -/
def reverseDart : Equiv.Perm (E × Bool) := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot

private abbrev Gap (extra : E → ℕ) := Σ e : E, Fin (extra e)

private def separateBoundary :
    ((E × Bool) ⊕ (Σ d : E × Bool, Fin (extra d.1))) ≃ VariableRibbonDart extra where
  toFun := Sum.elim (variableRibbonBoundary extra) (fun p => ⟨p.1,p.2.succ⟩)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr ⟨p.1,j⟩) p.2
  left_inv := by
    rintro (d | ⟨d,i⟩)
    · rfl
    · simp
  right_inv := by
    rintro ⟨d,i⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp

private def gapDarts : Gap extra × Bool ≃ (Σ d : E × Bool, Fin (extra d.1)) where
  toFun p := ⟨(p.1.1,p.2),if p.2 then p.1.2.rev else p.1.2⟩
  invFun p := (⟨p.1.1,if p.1.2 then p.2.rev else p.2⟩,p.1.2)
  left_inv := by rintro ⟨⟨e,j⟩,b⟩; cases b <;> simp
  right_inv := by rintro ⟨⟨e,b⟩,j⟩; cases b <;> simp

private def flipGap : Equiv.Perm (Gap extra × Bool) := Equiv.prodCongr (Equiv.refl _) Equiv.boolNot

private def splitFaces : ((E × Bool) ⊕ (Gap extra × Bool)) ≃ VariableRibbonDart extra :=
  (Equiv.sumCongr (Equiv.refl _) (gapDarts extra)).trans (separateBoundary extra)

private theorem splitFaces_semiconj :
    Function.Semiconj (splitFaces extra)
      (Equiv.Perm.sumCongr (reverseDart.trans turn) (flipGap extra))
      (variableRibbonFace turn extra) := by
  rintro (d | ⟨⟨e,i⟩,b⟩)
  · rcases d with ⟨e,b⟩
    exact (variableRibbonFace_boundary turn extra e b).symm
  · cases b
    · change (⟨(e,true),i.rev.succ⟩ : VariableRibbonDart extra) =
        variableRibbonFace turn extra ⟨(e,false),i.succ⟩
      rw [variableRibbonFace_interior turn extra e false i.succ (Nat.succ_pos _)]
      apply congrArg (fun j : Fin (extra e+1) => (⟨(e,true),j⟩ : VariableRibbonDart extra))
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_succ,Fin.val_rev]
    · change (⟨(e,false),i.succ⟩ : VariableRibbonDart extra) =
        variableRibbonFace turn extra ⟨(e,true),i.rev.succ⟩
      rw [variableRibbonFace_interior turn extra e true i.rev.succ (Nat.succ_pos _)]
      apply congrArg (fun j : Fin (extra e+1) => (⟨(e,false),j⟩ : VariableRibbonDart extra))
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_succ,Fin.val_rev]
      omega

private theorem flipGap_sameCycle [Finite E] (a b : Gap extra × Bool) :
    (flipGap extra).SameCycle a b ↔ a.1 = b.1 := by
  constructor
  · intro h
    have hf : Function.Semiconj Prod.fst (flipGap extra) (id : Gap extra → Gap extra) := fun _ => rfl
    obtain ⟨n,arrives⟩ := h.exists_nat_pow_eq
    have along := hf.iterate_right n a
    rw [Equiv.Perm.iterate_eq_pow,arrives,Function.iterate_id] at along
    exact along.symm
  · rintro h
    rcases a with ⟨i,side⟩
    rcases b with ⟨j,target⟩
    change i = j at h
    subst j
    cases side <;> cases target
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact ⟨1,by rw [zpow_one]; rfl⟩
    · exact ⟨1,by rw [zpow_one]; rfl⟩
    · exact Equiv.Perm.SameCycle.refl _ _

private def gapFaces [Finite E] : OrbitQuotient (flipGap extra) ≃ Gap extra where
  toFun := Quotient.lift Prod.fst (fun a b h => (flipGap_sameCycle extra a b).mp h)
  invFun g := ⟦(g,false)⟧
  left_inv q := Quotient.inductionOn q (fun _ => Quotient.sound ((flipGap_sameCycle extra _ _).mpr rfl))
  right_inv _ := rfl

/-- The variable ribbon face has the base face orbits plus one orbit per extra lane. -/
theorem variableRibbonFace_orbitCount [Fintype E] :
    orbitCount (variableRibbonFace turn extra) = orbitCount (reverseDart.trans turn) + ∑ e, extra e := by
  rw [← orbitCount_conj_equiv (splitFaces extra) (splitFaces_semiconj turn extra),orbitCount_sumCongr]
  congr 1
  rw [← card_orbitQuotient, Nat.card_congr (gapFaces extra)]
  simp [Gap,Nat.card_eq_fintype_card,Fintype.card_sigma]

end SymPlGH.Source.Permutation
