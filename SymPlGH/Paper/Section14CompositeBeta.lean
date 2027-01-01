module

public import SymPlGH.Paper.Section14CompositeKitLaws
public import SymPlGH.Paper.Section14CompositeExpansion

/-!
# The disc of `β` with its string bent in (Section 14.10, Lemma 14.43, 'The map of a form')

In the form of a rotation the inverse map `β` of a string `X` past a displacement wire stands after the cup of the
string. Written with the inclusion of the wire into the matrices `[A^∨, A]` of the colour wire of its side, the
crossings of the colour and of the dual colour with `X` and the adjoint of the inclusion (`betaInvRV`), the cup of
`X` followed by `β` is a disc of the family (`betaDisc`): the inclusion in its port (C1), the wrap (C2) by `X` round
the two colour wires, crossing them, and the adjoint of the inclusion in the port of the disc inside (C1)
(`betaDisc_valid`, `betaDisc_port`, `betaDisc_front`). Its term has the value of the cup of `X` beside the source
followed by `β` beside `X^∨` (`betaDisc_eqOn`, `betaDisc_val`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

section Values

variable {d : ℕ → ℕ}

theorem tensor_comp_idOn_eqOn (f g : NVal) (W : Word) (h : f.tgt = g.src) :
    NVal.EqOn d ((NVal.comp d f g).tensor (NVal.idOn W)) (NVal.comp d (f.tensor (NVal.idOn W)) (g.tensor (NVal.idOn W))) := by
  refine (NVal.EqOn.tensor (NVal.EqOn.refl _) (comp_idOn_left (NVal.idOn W)).symm).trans ?_
  exact (NVal.interchange_eqOn f (NVal.idOn W) g (NVal.idOn W) h rfl).symm

theorem idOn_tensor_comp_eqOn (W : Word) (f g : NVal) (h : f.tgt = g.src) :
    NVal.EqOn d ((NVal.idOn W).tensor (NVal.comp d f g)) (NVal.comp d ((NVal.idOn W).tensor f) ((NVal.idOn W).tensor g)) := by
  refine (NVal.EqOn.tensor (comp_idOn_left (NVal.idOn W)).symm (NVal.EqOn.refl _)).trans ?_
  exact (NVal.interchange_eqOn (NVal.idOn W) f (NVal.idOn W) g rfl h).symm

/-- **The disc of `β` with its string bent in**: the inclusion, then the cup of `X` beside it, the two crossings of the
colour beside `X^∨`, and the adjoint of the inclusion between `X` and `X^∨`, is the cup of `X` beside the source
followed by `β` beside `X^∨`. -/
theorem betaDisc_eqOn (I R Dv J C : NVal) (U X dX : Word) (Av A : Letter)
    (hIs : I.src = U) (hIt : I.tgt = [Av, A]) (hCs : C.src = []) (hCt : C.tgt = X ++ dX)
    (hRs : R.src = A :: X) (hRt : R.tgt = X ++ [A]) (hDs : Dv.src = Av :: X) (hDt : Dv.tgt = X ++ [Av])
    (hJs : J.src = [Av, A]) (T : Word) (hJt : J.tgt = T) :
    NVal.EqOn d
      (NVal.comp d I (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [Av, A]) C)
        (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [Av]) R) (NVal.tensor Dv (NVal.idOn [A])))
            (NVal.idOn dX))
          (NVal.tensor (NVal.idOn X) (NVal.tensor (NVal.comp d J (NVal.tensor (NVal.idOn T) (NVal.idOn [])))
            (NVal.idOn dX))))) (NVal.idOn [])))
      (NVal.comp d (NVal.tensor (NVal.idOn U) C)
        (NVal.tensor (NVal.comp d (NVal.tensor I (NVal.idOn X)) (NVal.comp d (NVal.tensor (NVal.idOn [Av]) R)
          (NVal.comp d (NVal.tensor Dv (NVal.idOn [A])) (NVal.tensor (NVal.idOn X) J)))) (NVal.idOn dX))) := by
  -- the colour crossings and the common form
  set chi := NVal.comp d (NVal.tensor (NVal.idOn [Av]) R) (NVal.tensor Dv (NVal.idOn [A])) with hchi
  have hchis : chi.src = [Av, A] ++ X := by simp [chi, NVal.comp, NVal.tensor, NVal.idOn, hRs]
  have hchit : chi.tgt = X ++ [Av, A] := by simp [chi, NVal.comp, NVal.tensor, NVal.idOn, hDt]
  set Fin2 := NVal.comp d (chi.tensor (NVal.idOn dX)) ((NVal.idOn X).tensor (J.tensor (NVal.idOn dX))) with hFin
  have hFs : Fin2.src = [Av, A] ++ X ++ dX := by simp [Fin2, NVal.comp, NVal.tensor, NVal.idOn, hchis]
  -- the left side
  have eJ : NVal.EqOn d (NVal.comp d J (NVal.tensor (NVal.idOn T) (NVal.idOn []))) J :=
    (NVal.EqOn.comp (NVal.EqOn.refl J) (tensor_idOn_eqOn T []) (by simp [NVal.tensor, NVal.idOn, hJt])).trans
      (comp_idOn_right' J (by simp [hJt]))
  have eL1 : NVal.EqOn d
      (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [Av, A]) C)
        (NVal.comp d (chi.tensor (NVal.idOn dX))
          (NVal.tensor (NVal.idOn X) (NVal.tensor (NVal.comp d J (NVal.tensor (NVal.idOn T) (NVal.idOn [])))
            (NVal.idOn dX))))) (NVal.idOn []))
      (NVal.comp d (NVal.tensor (NVal.idOn [Av, A]) C) Fin2) := by
    refine (NVal.tensor_unit_eqOn _).trans ?_
    refine NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _)
      (NVal.EqOn.tensor (NVal.EqOn.refl _) (NVal.EqOn.tensor eJ (NVal.EqOn.refl _))) ?_) ?_
    · simp [chi, NVal.comp, NVal.tensor, NVal.idOn, hDt, hJs]
    · simp [NVal.comp, NVal.tensor, NVal.idOn, hCt, chi, hRs]
  have eIC : NVal.EqOn d (NVal.comp d I (NVal.tensor (NVal.idOn [Av, A]) C)) (I.tensor C) := by
    refine (NVal.EqOn.comp (NVal.tensor_unit_eqOn I).symm (NVal.EqOn.refl _) (by simp [NVal.tensor, NVal.idOn, hIt, hCs])).trans ?_
    refine (NVal.interchange_eqOn I (NVal.idOn []) (NVal.idOn [Av, A]) C (by simp [NVal.idOn, hIt]) (by simp [NVal.idOn, hCs])).trans ?_
    exact NVal.EqOn.tensor (comp_idOn_right' I hIt) (comp_idOn_left' C hCs)
  have eL : NVal.EqOn d
      (NVal.comp d I (NVal.tensor (NVal.comp d (NVal.tensor (NVal.idOn [Av, A]) C)
        (NVal.comp d (chi.tensor (NVal.idOn dX))
          (NVal.tensor (NVal.idOn X) (NVal.tensor (NVal.comp d J (NVal.tensor (NVal.idOn T) (NVal.idOn [])))
            (NVal.idOn dX))))) (NVal.idOn [])))
      (NVal.comp d (I.tensor C) Fin2) := by
    refine (NVal.EqOn.comp (NVal.EqOn.refl I) eL1 (by simp [NVal.tensor, NVal.idOn, NVal.comp, hIt, hCs])).trans ?_
    refine (NVal.comp_assoc_eqOn I _ Fin2 (by simp [NVal.tensor, NVal.idOn, hIt, hCs])
      (by simp [NVal.tensor, NVal.idOn, hCt, hFs])).symm.trans ?_
    exact NVal.EqOn.comp eIC (NVal.EqOn.refl _) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hCt, hFs])
  refine eL.trans ?_
  refine NVal.EqOn.symm ?_
  -- the right side
  have eR1 : NVal.EqOn d
      ((NVal.comp d (NVal.tensor I (NVal.idOn X)) (NVal.comp d (NVal.tensor (NVal.idOn [Av]) R)
          (NVal.comp d (NVal.tensor Dv (NVal.idOn [A])) (NVal.tensor (NVal.idOn X) J)))).tensor (NVal.idOn dX))
      (NVal.comp d ((NVal.tensor I (NVal.idOn X)).tensor (NVal.idOn dX)) Fin2) := by
    refine (tensor_comp_idOn_eqOn _ _ dX ?_).trans ?_
    · simp [NVal.tensor, NVal.idOn, NVal.comp, hIt, hRs]
    refine NVal.EqOn.comp (NVal.EqOn.refl _) ?_ ?_
    rotate_left
    · simp [NVal.tensor, NVal.idOn, NVal.comp, hIt, hRs]
    refine (tensor_comp_idOn_eqOn _ _ dX ?_).trans ?_
    · simp [NVal.tensor, NVal.idOn, NVal.comp, hRt, hDs]
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) (tensor_comp_idOn_eqOn _ _ dX ?_) ?_).trans ?_
    · simp [NVal.tensor, NVal.idOn, hDt, hJs]
    · simp [NVal.tensor, NVal.idOn, NVal.comp, hRt, hDs]
    refine (NVal.comp_assoc_eqOn _ _ _ ?_ ?_).symm.trans ?_
    · simp [NVal.tensor, NVal.idOn, hRt, hDs]
    · simp [NVal.tensor, NVal.idOn, hDt, hJs]
    refine NVal.EqOn.comp (tensor_comp_idOn_eqOn _ _ dX ?_).symm ?_ ?_
    · simp [NVal.tensor, NVal.idOn, hRt, hDs]
    rotate_left
    · simp [NVal.tensor, NVal.idOn, NVal.comp, hDt, hJs]
    rw [NVal.tensor_assoc_eq]
    exact NVal.EqOn.refl _
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) eR1 ?_).trans ?_
  · simp [NVal.tensor, NVal.idOn, NVal.comp, hIs, hCt, hCs]
  refine (NVal.comp_assoc_eqOn _ _ Fin2 (by simp [NVal.tensor, NVal.idOn, hIs, hCt])
    (by simp [NVal.tensor, NVal.idOn, hIt, hFs])).symm.trans ?_
  refine NVal.EqOn.comp ?_ (NVal.EqOn.refl _) (by simp [NVal.comp, NVal.tensor, NVal.idOn, hIt, hFs])
  rw [NVal.tensor_assoc_eq]
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl I) (tensor_idOn_eqOn X dX))
    (by simp [NVal.tensor, NVal.idOn, hIs, hCt])).trans ?_
  refine (NVal.interchange_eqOn (NVal.idOn U) C I (NVal.idOn (X ++ dX)) (by simp [NVal.idOn, hIs]) (by simp [NVal.idOn, hCt])).trans ?_
  exact NVal.EqOn.tensor (comp_idOn_left' I hIs) (comp_idOn_right' C hCt)

end Values

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The crossings of the colour wire `A` and of its dual `A^∨` with `X`, `A^∨ A X → X A^∨ A`. -/
def betaChi (Av A : Letter) (pR pD : Piece P) : Term Letter (Piece P) :=
  .comp (.tensor (.ident [Av]) (.atom pR)) (.tensor (.atom pD) (.ident [A]))

/-- **The disc of `β` with its string `X` bent in**: the inclusion `pI` in its port (C1), the wrap (C2) by `X` round
the colour wires `A^∨ A` with the crossings `pR`, `pD`, and the adjoint `pA` of the inclusion in the port of the
disc inside (C1). -/
def betaDisc (Av A : Letter) (U X : Word) (pI pR pD pA : Piece P) : Disc Letter (Piece P) :=
  .local U (some (.atom pI)) (.disc (.wrap [Av, A] X (betaChi Av A pR pD)
    (.local [Av, A] (some (.atom pA)) (.leg pA.tgt .nil))) .nil)

theorem betaDisc_port (Av A : Letter) (U X : Word) (pI pR pD pA : Piece P) :
    (betaDisc Av A U X pI pR pD pA).port = U := rfl

theorem betaDisc_front (Av A : Letter) (U X : Word) (pI pR pD pA : Piece P) :
    Disc.front (plusKinds Cat ws) (betaDisc Av A U X pI pR pD pA) =
      X ++ (pA.tgt ++ WordNode.dualWord X) := by
  simp [betaDisc, Disc.front, Body.front, dualStr_eq]

/-- **The disc of `β` is a disc of the family**, for colour wires `A^∨`, `A`, a string `X` of other wires, the
inclusion and its adjoint as local tensors and the two crossings with the right strings. -/
theorem betaDisc_valid (Av A : Letter) (U X : Word) (pI pR pD pA : Piece P)
    (hAv : (plusKinds Cat ws).colour Av) (hA : (plusKinds Cat ws).colour A)
    (hX : ∀ a ∈ X, ¬ (plusKinds Cat ws).colour a)
    (kI : pI.kind = .local) (kR : pR.kind = .crossing) (kD : pD.kind = .crossing) (kA : pA.kind = .local)
    (hIs : pI.src = U) (hIt : pI.tgt = [Av, A]) (hRs : pR.src = A :: X) (hRt : pR.tgt = X ++ [A])
    (hDs : pD.src = Av :: X) (hDt : pD.tgt = X ++ [Av]) (hAs : pA.src = [Av, A]) :
    (betaDisc Av A U X pI pR pD pA).Valid (plusKinds Cat ws) := by
  refine ⟨⟨⟨⟨trivial, .atom _ kA, trivial, hAs, (show pA.tgt = pA.tgt ++ [] by simp), Or.inl (by simp [Term.atoms])⟩,
      .comp (.tensor (.ident _) (.atom _ kR)) (.tensor (.atom _ kD) (.ident _)),
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩, ?_, ?_, ?_, hX⟩, trivial⟩,
    .atom _ kI, trivial, hIs, ?_, Or.inl (by simp [Term.atoms])⟩
  · simp [Term.tgt, Term.src, plusKinds, hRt, hDs]
  · simp [betaChi, Term.src, plusKinds, hRs]
  · simp [betaChi, Term.tgt, plusKinds, hDt, Disc.port]
  · intro w hw
    simp only [Disc.port, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hAv
    · exact hA
  · show pI.tgt = [Av, A] ++ []
    simp [hIt]

variable {Cat ws}

/-- **The value of the disc of `β`**: the cup of `X` beside the source, followed by the inclusion, the two crossings and
the adjoint of the inclusion beside `X^∨`. -/
theorem betaDisc_val {dimE : ℕ → ℕ} (vl : Piece P → NVal) (hv : KindsVal (plusKinds Cat ws) vl)
    (Av A : Letter) (U X : Word) (pI pR pD pA : Piece P)
    (hIs : pI.src = U) (hIt : pI.tgt = [Av, A]) (hRs : pR.src = A :: X) (hRt : pR.tgt = X ++ [A])
    (hDs : pD.src = Av :: X) (hDt : pD.tgt = X ++ [Av]) (hAs : pA.src = [Av, A]) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (betaDisc Av A U X pI pR pD pA)))
      (NVal.comp dimE (NVal.tensor (NVal.idOn U) (vl ((plusKinds Cat ws).cup X)))
        (NVal.tensor (NVal.comp dimE (NVal.tensor (vl pI) (NVal.idOn X)) (NVal.comp dimE
          (NVal.tensor (NVal.idOn [Av]) (vl pR)) (NVal.comp dimE (NVal.tensor (vl pD) (NVal.idOn [A]))
            (NVal.tensor (NVal.idOn X) (vl pA))))) (NVal.idOn (WordNode.dualWord X)))) := by
  have e := betaDisc_eqOn (d := dimE) (vl pI) (vl pR) (vl pD) (vl pA) (vl ((plusKinds Cat ws).cup X)) U X
    (WordNode.dualWord X) Av A (by rw [hv.src]; exact hIs) (by rw [hv.tgt]; exact hIt) (by rw [hv.src]; rfl)
    (by rw [hv.tgt]; rfl) (by rw [hv.src]; exact hRs) (by rw [hv.tgt]; exact hRt) (by rw [hv.src]; exact hDs) (by rw [hv.tgt]; exact hDt)
    (by rw [hv.src]; exact hAs) pA.tgt (hv.tgt pA)
  simp only [betaDisc, betaChi, Disc.term, Body.term, Term.val, dualStr_eq]
  exact e

end SymPlGH.Paper.Section14Composite
