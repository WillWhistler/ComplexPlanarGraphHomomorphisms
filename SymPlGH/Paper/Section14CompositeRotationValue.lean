module

public import SymPlGH.Paper.Section14CompositeRotationAlgebra
public import SymPlGH.Paper.Section14CompositeRotationDisc
public import SymPlGH.Paper.Section14CompositeDetachedValue

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the disc of the map of a rotated form (Section 14.10, Lemma 14.43, 'The map of a form')

The crossings of the colour wires of a side with a string are the colour passing it from its left, then the dual
colour (`sideCrossV`); they satisfy the law of a concatenation (`appLaw_sideCrossV`), and so do those of the two sides (`rotB`).
The parts of the disc have these values (`sideChi_val`, `rotChi_val`), the inclusions and their adjoints are layers
round the value inside (`inclR_val`, `inclL_val`, `adjL_val`, `adjR_val`), and the wraps are nested bent maps
(`rotWraps_val`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (dimE : ℕ → ℕ)

/-- **The crossings of the colour wires of a side with a string**: the colour passing it from its left, then the dual
colour; the identity for an identity side. -/
noncomputable def sideCrossV : Option (RotSide P) → Word → NVal
  | none, Y => NVal.idOn Y
  | some sp, Y => pairCrossV dimE [Cat.colourLetter sp.side true] [Cat.colourLetter sp.side false]
      (Cat.crossDualV dimE sp.side Y) (Cat.crossRight1V dimE sp.side false Y)

/-- The crossings of the colour wires of the two sides with a string, the left side first. -/
noncomputable def rotB (oR oL : Option (RotSide P)) (Y : Word) : NVal :=
  pairCrossV dimE (rotSideColours Cat oR) (rotSideColours Cat oL) (sideCrossV Cat dimE oR Y) (sideCrossV Cat dimE oL Y)

/-- **The parts of a side are right**: the inclusion and its adjoint are local tensors between the wire and the colour
wires of the side. -/
def RotSide.OK (sp : RotSide P) : Prop :=
  sp.incl.kind = .local ∧ sp.adj.kind = .local ∧ sp.incl.tgt = colourPair Cat sp.side ∧
    sp.adj.src = colourPair Cat sp.side

/-- The parts of a side are right, or it is an identity. -/
def SideOK : Option (RotSide P) → Prop
  | none => True
  | some sp => sp.OK Cat

/-- The old strings: their letters are old letters. -/
def OldWord (Y : Word) : Prop := ∀ a ∈ Y, a.1 ∈ Cat.oldNames

theorem crossDualV_src' (hcol : ∀ s, (Cat.colour s).2 = false) (s : Bool) (Y : Word) :
    (Cat.crossDualV dimE s Y).src = [Cat.colourLetter s true] ++ Y := by
  simp [PlusCatalogue.crossDualV, currentBendV_src, PlusCatalogue.colourLetter, hcol s]

theorem crossDualV_tgt' (hcol : ∀ s, (Cat.colour s).2 = false) (s : Bool) (Y : Word) :
    (Cat.crossDualV dimE s Y).tgt = Y ++ [Cat.colourLetter s true] := by
  simp [PlusCatalogue.crossDualV, currentBendV_tgt, PlusCatalogue.colourLetter, hcol s]

/-- **The crossings of a side satisfy the law of a concatenation.** -/
theorem appLaw_sideCrossV (hcol : ∀ s, (Cat.colour s).2 = false)
    (hX : CrossAppendLaw Cat dimE (OldWord Cat)) :
    ∀ o : Option (RotSide P), AppLaw dimE (rotSideColours Cat o) (sideCrossV Cat dimE o) (OldWord Cat)
  | none => appLaw_idOn dimE _
  | some sp => by
      have hD : AppLaw dimE [Cat.colourLetter sp.side true] (Cat.crossDualV dimE sp.side) (OldWord Cat) :=
        ⟨fun Y => ⟨crossDualV_src' Cat dimE hcol _ Y, crossDualV_tgt' Cat dimE hcol _ Y⟩,
          fun Y₁ Y₂ h₁ h₂ => (hX sp.side Y₁ Y₂ h₁ h₂).2⟩
      have hR : AppLaw dimE [Cat.colourLetter sp.side false] (Cat.crossRight1V dimE sp.side false) (OldWord Cat) :=
        ⟨fun Y => ⟨crossRight1V_src (Cat := Cat) _ _ Y, crossRight1V_tgt (Cat := Cat) _ _ Y⟩,
          fun Y₁ Y₂ h₁ h₂ => (hX sp.side Y₁ Y₂ h₁ h₂).1⟩
      exact appLaw_pairCross dimE hD hR

theorem appLaw_rotB (hcol : ∀ s, (Cat.colour s).2 = false) (hX : CrossAppendLaw Cat dimE (OldWord Cat))
    (oR oL : Option (RotSide P)) :
    AppLaw dimE (rotSideColours Cat oR ++ rotSideColours Cat oL) (rotB Cat dimE oR oL) (OldWord Cat) :=
  appLaw_pairCross dimE (appLaw_sideCrossV Cat dimE hcol hX oR) (appLaw_sideCrossV Cat dimE hcol hX oL)

theorem bendColV_colour (hcol : ∀ s, (Cat.colour s).2 = false) (s : Bool) (T : NVal) (Y : Word) :
    bendColV dimE T Y (Cat.colourLetter s false) = currentBendV dimE T Y (Cat.colour s).1 (Cat.colour s).1 := by
  rw [colourLetter_false]
  have h := hcol s
  generalize Cat.colour s = A at h ⊢
  obtain ⟨n, b⟩ := A
  simp only at h
  subst h
  rfl

section Values

variable (ws : WordProgram)

theorem sideChi_src (q : ℕ × Bool) : ∀ o : Option (RotSide P),
    (sideChi Cat ws q o).src (plusKinds Cat ws) = rotSideColours Cat o ++ Cat.pws ws [q]
  | none => by simp [sideChi, rotSideColours, Term.src]
  | some sp => by simp [sideChi, rotSideColours, colourPair, Term.src, plusKinds, crossPiece]

theorem sideChi_tgt (q : ℕ × Bool) : ∀ o : Option (RotSide P),
    (sideChi Cat ws q o).tgt (plusKinds Cat ws) = Cat.pws ws [q] ++ rotSideColours Cat o
  | none => by simp [sideChi, rotSideColours, Term.tgt]
  | some sp => by simp [sideChi, rotSideColours, colourPair, Term.tgt, plusKinds, crossDualPiece]

variable {vl : Piece P → NVal}

/-- **The crossings of a side with a port have the value of the crossings of its colour wires.** -/
theorem sideChi_val (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hcol : ∀ s, (Cat.colour s).2 = false) {q : ℕ × Bool} (hq : Cat.PortOK ws q) :
    ∀ o : Option (RotSide P), NVal.EqOn dimE (Term.val dimE vl (sideChi Cat ws q o)) (sideCrossV Cat dimE o (Cat.pws ws [q]))
  | none => NVal.EqOn.refl _
  | some sp => by
      have hR := (hvl _ _ (pieceDen_crossPiece h sp.side hq)).trans
        (crossRightV_single (Cat := Cat) (dimE := dimE) sp.side false (portWordAt (Cat.plusProgram ws) q))
      have hD := hvl _ _ (pieceDen_crossDual h sp.side hq)
      rw [bendColV_colour Cat dimE hcol] at hD
      simp only [sideChi, sideCrossV, pairCrossV, Term.val]
      rw [pws_single]
      refine NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) hR) (NVal.EqOn.tensor hD (NVal.EqOn.refl _)) ?_
      simp [NVal.tensor, NVal.idOn, hv.src, hv.tgt, crossPiece, crossDualPiece, plusKinds, pws_single]

/-- **The crossings of a wrap have the value of the crossings of the colour wires of the two sides.** -/
theorem rotChi_val (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hcol : ∀ s, (Cat.colour s).2 = false) {q : ℕ × Bool} (hq : Cat.PortOK ws q) (oR oL : Option (RotSide P)) :
    NVal.EqOn dimE (Term.val dimE vl (rotChi Cat ws oR oL q)) (rotB Cat dimE oR oL (Cat.pws ws [q])) := by
  refine NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) (sideChi_val Cat dimE ws h hv hvl hcol hq oL))
    (NVal.EqOn.tensor (sideChi_val Cat dimE ws h hv hvl hcol hq oR) (NVal.EqOn.refl _)) ?_
  simp [Term.val_tgt hv, Term.val_src hv, Term.tgt, Term.src, sideChi_src, sideChi_tgt]

/-- The value of the inclusion of a side: the identity of the empty string for an identity side. -/
def inclV (vl : Piece P → NVal) : Option (RotSide P) → NVal
  | none => NVal.idOn []
  | some sp => vl sp.incl

/-- The value of the adjoint of the inclusion of a side: the identity of the empty string for an identity side. -/
def adjV (vl : Piece P → NVal) : Option (RotSide P) → NVal
  | none => NVal.idOn []
  | some sp => vl sp.adj

theorem layer_val (hv : KindsVal (plusKinds Cat ws) vl) (p : Word) (t : Term Letter (Piece P)) (Δ : Disc Letter (Piece P))
    (h : (Term.val dimE vl t).tgt = (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (.local p (some t) (.disc Δ .nil))))
      (NVal.comp dimE (Term.val dimE vl t) (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))) := by
  simp only [Disc.term, Body.term, Term.val]
  exact NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.tensor_unit_eqOn _) (by simp [NVal.tensor, NVal.idOn, h])

theorem noLayer_val (T : NVal) (U : Word) (hT : T.src = U) :
    NVal.EqOn dimE T (NVal.comp dimE (NVal.tensor (NVal.idOn []) (NVal.idOn U)) T) := by
  refine NVal.EqOn.symm ((NVal.EqOn.comp (NVal.unit_tensor_eqOn _) (NVal.EqOn.refl T) (by simp [NVal.tensor,
    NVal.idOn, hT])).trans (comp_idOn_left' T hT))

theorem inclR_val (hv : KindsVal (plusKinds Cat ws) vl) (oR oL : Option (RotSide P)) (hR : SideOK Cat oR)
    (Δ : Disc Letter (Piece P))
    (hT : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = rotSideColours Cat oR ++ sideSrc oL) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (inclR oR oL Δ)))
      (NVal.comp dimE (NVal.tensor (inclV vl oR) (NVal.idOn (sideSrc oL)))
        (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))) := by
  cases oR with
  | none => exact noLayer_val dimE _ _ hT
  | some sp =>
      obtain ⟨-, -, hIt, -⟩ := hR
      refine layer_val Cat dimE ws hv _ _ Δ ?_
      rw [hT]
      show (vl sp.incl).tgt ++ sideSrc oL = _
      rw [hv.tgt]
      show sp.incl.tgt ++ _ = _
      rw [hIt]; rfl

theorem inclL_val (hv : KindsVal (plusKinds Cat ws) vl) (oR oL : Option (RotSide P)) (hL : SideOK Cat oL)
    (Δ : Disc Letter (Piece P))
    (hT : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = rotSideColours Cat oR ++ rotSideColours Cat oL) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (inclL Cat oR oL Δ)))
      (NVal.comp dimE (NVal.tensor (NVal.idOn (rotSideColours Cat oR)) (inclV vl oL))
        (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))) := by
  cases oL with
  | none =>
      show NVal.EqOn dimE (Term.val dimE vl (Disc.term _ Δ)) _
      have hT' : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = rotSideColours Cat oR := by
        simpa [rotSideColours] using hT
      refine (noLayer_val dimE _ _ hT').trans ?_
      refine NVal.EqOn.comp ?_ (NVal.EqOn.refl _) (by simp [NVal.tensor, NVal.idOn, inclV, hT'])
      exact (NVal.unit_tensor_eqOn _).trans (NVal.tensor_unit_eqOn _).symm
  | some sp =>
      obtain ⟨-, -, hIt, -⟩ := hL
      refine layer_val Cat dimE ws hv _ _ Δ ?_
      rw [hT]
      show rotSideColours Cat oR ++ (vl sp.incl).tgt = _
      rw [hv.tgt]
      show _ ++ sp.incl.tgt = _
      rw [hIt]; rfl

theorem adjL_val (hv : KindsVal (plusKinds Cat ws) vl) (oR oL : Option (RotSide P)) (hL : SideOK Cat oL)
    (Δ : Disc Letter (Piece P))
    (hT : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = rotSideColours Cat oR ++ sideTgt oL) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjL Cat oR oL Δ)))
      (NVal.comp dimE (NVal.tensor (NVal.idOn (rotSideColours Cat oR)) (adjV vl oL))
        (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))) := by
  cases oL with
  | none =>
      show NVal.EqOn dimE (Term.val dimE vl (Disc.term _ Δ)) _
      have hT' : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = rotSideColours Cat oR := by
        simpa [sideTgt] using hT
      refine (noLayer_val dimE _ _ hT').trans ?_
      refine NVal.EqOn.comp ?_ (NVal.EqOn.refl _) (by simp [NVal.tensor, NVal.idOn, adjV, hT'])
      exact (NVal.unit_tensor_eqOn _).trans (NVal.tensor_unit_eqOn _).symm
  | some sp =>
      refine layer_val Cat dimE ws hv _ _ Δ ?_
      rw [hT]
      show rotSideColours Cat oR ++ (vl sp.adj).tgt = _
      rw [hv.tgt]; rfl

theorem adjR_val (hv : KindsVal (plusKinds Cat ws) vl) (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (hT : (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ)).src = sideTgt oR ++ sideTgt oL) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjR Cat oR oL Δ)))
      (NVal.comp dimE (NVal.tensor (adjV vl oR) (NVal.idOn (sideTgt oL)))
        (Term.val dimE vl (Disc.term (plusKinds Cat ws) Δ))) := by
  cases oR with
  | none => exact noLayer_val dimE _ _ hT
  | some sp =>
      refine layer_val Cat dimE ws hv _ _ Δ ?_
      rw [hT]
      show (vl sp.adj).tgt ++ sideTgt oL = _
      rw [hv.tgt]; rfl

/-- **The value of the wraps** is the value of nested wraps. -/
theorem rotWraps_val (oR oL : Option (RotSide P)) (A : Disc Letter (Piece P)) : ∀ D : List (ℕ × Bool),
    Term.val dimE vl (Disc.term (plusKinds Cat ws) (rotWraps Cat ws oR oL D A)) =
      wrapsV dimE (rotSideColours Cat oR ++ rotSideColours Cat oL) (fun q => Cat.pws ws [q])
        (fun q => Term.val dimE vl (rotChi Cat ws oR oL q)) (fun q => vl ((plusKinds Cat ws).cup (Cat.pws ws [q])))
        (Term.val dimE vl (Disc.term (plusKinds Cat ws) A)) D
  | [] => rfl
  | q :: D => by
      have ih := rotWraps_val oR oL A D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      simp only [Disc.term, Term.val, dualStr_eq, wrapsV, ih]

theorem inclV_src (hv : KindsVal (plusKinds Cat ws) vl) : ∀ o : Option (RotSide P), (inclV vl o).src = sideSrc o
  | none => rfl
  | some sp => hv.src sp.incl

theorem inclV_tgt (hv : KindsVal (plusKinds Cat ws) vl) : ∀ o : Option (RotSide P), SideOK Cat o →
    (inclV vl o).tgt = rotSideColours Cat o
  | none, _ => rfl
  | some sp, h => (hv.tgt sp.incl).trans h.2.2.1

theorem adjV_src (hv : KindsVal (plusKinds Cat ws) vl) : ∀ o : Option (RotSide P), SideOK Cat o →
    (adjV vl o).src = rotSideColours Cat o
  | none, _ => rfl
  | some sp, h => (hv.src sp.adj).trans h.2.2.2

theorem adjV_tgt (hv : KindsVal (plusKinds Cat ws) vl) : ∀ o : Option (RotSide P), (adjV vl o).tgt = sideTgt o
  | none => rfl
  | some sp => hv.tgt sp.adj

/-- The two maps `β` of the sides, the left one first: the map of the rotated form between the wires of the sides, the
crossings with `Y` and the wires of their targets. -/
noncomputable def rotPairG (vl : Piece P → NVal) (oR oL : Option (RotSide P)) (Y : Word) : NVal :=
  NVal.comp dimE (NVal.tensor (NVal.idOn (sideSrc oR)) (betaV dimE Y (inclV vl oL) (sideCrossV Cat dimE oL Y) (adjV vl oL)))
    (NVal.tensor (betaV dimE Y (inclV vl oR) (sideCrossV Cat dimE oR Y) (adjV vl oR)) (NVal.idOn (sideTgt oL)))

theorem oldWord_flatten : ∀ D₁ D₂ : List (ℕ × Bool), OldWord Cat ((D₁.map fun q => Cat.pws ws [q])).flatten →
    OldWord Cat ((D₂.map fun q => Cat.pws ws [q])).flatten →
    OldWord Cat (((D₁ ++ D₂).map fun q => Cat.pws ws [q])).flatten := by
  intro D₁ D₂ h₁ h₂ a ha
  simp only [List.map_append, List.flatten_append, List.mem_append] at ha
  exact ha.elim (h₁ a) (h₂ a)

theorem flatten_map_pws : ∀ L : List (ℕ × Bool), (L.map fun q => Cat.pws ws [q]).flatten = Cat.pws ws L
  | [] => rfl
  | q :: L => by
      have ih := flatten_map_pws L
      simp only [List.map_cons, List.flatten_cons, ih]
      simp [PlusCatalogue.pws]

/-- **The value of the disc of a rotated form before its pairing**: the cup of `Y` beside the wires of the sides, the
two maps `β` of the sides through the crossings with `Y`, and the map of the form beside `Y`, with `Y^∨` bent round. -/
theorem rotInner_val (h : PieceHyps Cat ws dimE) (hv : KindsVal (plusKinds Cat ws) vl)
    (hvl : ∀ a N, PieceDen (Cat := Cat) (ws := ws) a N → NVal.EqOn dimE (vl a) N)
    (hcol : ∀ s, (Cat.colour s).2 = false) (hX : CrossAppendLaw Cat dimE (OldWord Cat))
    (oR oL : Option (RotSide P)) (hR : SideOK Cat oR) (hL : SideOK Cat oL) (q₀ : ℕ × Bool) (D : List (ℕ × Bool))
    (hq : ∀ q ∈ q₀ :: D, Cat.PortOK ws q ∧ OldWord Cat (Cat.pws ws [q])) (dJ : Disc Letter (Piece P))
    (hT : (Term.val dimE vl (Disc.term (plusKinds Cat ws) dJ)).src = sideTgt oR ++ sideTgt oL) :
    NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (inclR oR oL (inclL Cat oR oL
        (rotWraps Cat ws oR oL (q₀ :: D) (adjL Cat oR oL (adjR Cat oR oL dJ)))))))
      (rotBendV dimE (sideSrc oR ++ sideSrc oL) (Cat.pws ws (q₀ :: D))
        (NVal.comp dimE (rotPairG Cat dimE vl oR oL (Cat.pws ws (q₀ :: D)))
          (NVal.tensor (NVal.idOn (Cat.pws ws (q₀ :: D))) (Term.val dimE vl (Disc.term (plusKinds Cat ws) dJ))))) := by
  set T := Term.val dimE vl (Disc.term (plusKinds Cat ws) dJ) with hTd
  set Y := Cat.pws ws (q₀ :: D) with hYd
  have hY : ((q₀ :: D).map fun q => Cat.pws ws [q]).flatten = Y := by rw [hYd]; exact flatten_map_pws Cat ws _
  have aRs := adjV_src Cat ws hv oR hR
  have aLs := adjV_src Cat ws hv oL hL
  have aRt := adjV_tgt Cat ws hv oR
  have aLt := adjV_tgt Cat ws hv oL
  have iRs := inclV_src Cat ws hv oR
  have iLs := inclV_src Cat ws hv oL
  have iRt := inclV_tgt Cat ws hv oR hR
  have iLt := inclV_tgt Cat ws hv oL hL
  have hB := appLaw_rotB Cat dimE hcol hX oR oL
  -- the adjoints of the inclusions
  have e1 := adjR_val Cat dimE ws hv oR oL dJ hT
  have s1 : (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjR Cat oR oL dJ))).src = rotSideColours Cat oR ++ sideTgt oL := by
    rw [e1.1]; simp [NVal.comp, NVal.tensor, NVal.idOn, aRs]
  have e2 := adjL_val Cat dimE ws hv oR oL hL _ s1
  set A1 := NVal.tensor (NVal.idOn (rotSideColours Cat oR)) (adjV vl oL) with hA1
  set A2 := NVal.tensor (adjV vl oR) (NVal.idOn (sideTgt oL)) with hA2
  have eA : NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))))
      (NVal.comp dimE (NVal.comp dimE A1 A2) T) := by
    refine (e2.trans (NVal.EqOn.comp (NVal.EqOn.refl _) e1 (by rw [s1]; simp [hA1, NVal.tensor, NVal.idOn, aLt]))).trans ?_
    exact (NVal.comp_assoc_eqOn A1 A2 T (by simp [hA1, hA2, NVal.tensor, NVal.idOn, aLt, aRs])
      (by simp [hA2, NVal.tensor, NVal.idOn, aRt, hT])).symm
  have s2 : (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ)))).src = rotSideColours Cat oR ++ rotSideColours Cat oL := by
    rw [eA.1]; simp [NVal.comp, hA1, NVal.tensor, NVal.idOn, aLs]
  -- the wraps
  have e3 := wrapsV_eqOn dimE (rotSideColours Cat oR ++ rotSideColours Cat oL) (fun q => Cat.pws ws [q]) (fun q => Term.val dimE vl (rotChi Cat ws oR oL q))
    (fun q => vl ((plusKinds Cat ws).cup (Cat.pws ws [q])))
    (Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ)))) s2
    (rotB Cat dimE oR oL) (OldWord Cat) hB (oldWord_flatten Cat ws) q₀ D (fun r hr => ⟨rotChi_val Cat dimE ws h hv hvl hcol
      (hq r hr).1 oR oL, (hq r hr).2, hvl _ _ (pieceDen_cup h (by rw [pws_single]; exact h.port r))⟩)
  rw [← rotWraps_val Cat dimE ws oR oL _ (q₀ :: D), hY] at e3
  set Av := Term.val dimE vl (Disc.term (plusKinds Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ))) with hAv
  set W := rotWraps Cat ws oR oL (q₀ :: D) (adjL Cat oR oL (adjR Cat oR oL dJ)) with hW
  set F := NVal.comp dimE (rotB Cat dimE oR oL Y) (NVal.tensor (NVal.idOn Y) Av) with hF
  have hFs : F.src = (rotSideColours Cat oR ++ rotSideColours Cat oL) ++ Y := (hB.1 Y).1
  have sW : (Term.val dimE vl (Disc.term (plusKinds Cat ws) W)).src = rotSideColours Cat oR ++ rotSideColours Cat oL := by
    rw [e3.1, rotBendV_src]
  have e4 := inclL_val Cat dimE ws hv oR oL hL _ sW
  have s3 : (Term.val dimE vl (Disc.term (plusKinds Cat ws) (inclL Cat oR oL W))).src =
      rotSideColours Cat oR ++ sideSrc oL := by
    rw [e4.1]; simp [NVal.comp, NVal.tensor, NVal.idOn, iLs]
  have e5 := inclR_val Cat dimE ws hv oR oL hR _ s3
  set L1 := NVal.tensor (inclV vl oR) (NVal.idOn (sideSrc oL)) with hL1
  set L2 := NVal.tensor (NVal.idOn (rotSideColours Cat oR)) (inclV vl oL) with hL2
  have L1s : L1.src = sideSrc oR ++ sideSrc oL := by simp [hL1, NVal.tensor, NVal.idOn, iRs]
  have L1t : L1.tgt = rotSideColours Cat oR ++ sideSrc oL := by simp [hL1, NVal.tensor, NVal.idOn, iRt]
  have L2s : L2.src = rotSideColours Cat oR ++ sideSrc oL := by simp [hL2, NVal.tensor, NVal.idOn, iLs]
  have L2t : L2.tgt = rotSideColours Cat oR ++ rotSideColours Cat oL := by simp [hL2, NVal.tensor, NVal.idOn, iLt]
  have eE : NVal.EqOn dimE (Term.val dimE vl (Disc.term (plusKinds Cat ws) (inclR oR oL (inclL Cat oR oL W))))
      (NVal.comp dimE L1 (NVal.comp dimE L2 (rotBendV dimE (rotSideColours Cat oR ++ rotSideColours Cat oL) Y F))) :=
    e5.trans (NVal.EqOn.comp (NVal.EqOn.refl _) (e4.trans (NVal.EqOn.comp (NVal.EqOn.refl _) e3 (by rw [L2t, sW])))
      (by rw [L1t, s3]))
  have sl2 := rotBendV_slide_eqOn dimE _ _ Y L2 F L2s L2t hFs
  have sl1 := rotBendV_slide_eqOn dimE _ _ Y L1 (NVal.comp dimE (NVal.tensor L2 (NVal.idOn Y)) F) L1s L1t
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, L2s])
  refine (eE.trans ((NVal.EqOn.comp (NVal.EqOn.refl L1) sl2 (by rw [L1t]; exact L2s.symm)).trans sl1)).trans ?_
  refine rotBendV_congr dimE (by simp [NVal.comp, NVal.tensor, NVal.idOn, L1s]) ?_
  -- the inclusions beside `Y`, the crossings, the adjoints beside `Y`, the map of the form
  have fR := (appLaw_sideCrossV Cat dimE hcol hX oR).1 Y
  have fL := (appLaw_sideCrossV Cat dimE hcol hX oL).1 Y
  have hBs := (hB.1 Y)
  have tL1Y : (NVal.tensor L1 (NVal.idOn Y)).tgt = (NVal.tensor L2 (NVal.idOn Y)).src := by
    simp [NVal.tensor, NVal.idOn, L1t, L2s]
  have tL2Y : (NVal.tensor L2 (NVal.idOn Y)).tgt = F.src := by simp [NVal.tensor, NVal.idOn, L2t, hFs]
  have tA : (NVal.comp dimE A1 A2).tgt = T.src := by simp [NVal.comp, hA2, NVal.tensor, NVal.idOn, aRt, hT]
  refine (NVal.comp_assoc_eqOn _ _ F tL1Y tL2Y).symm.trans ?_
  refine (NVal.EqOn.comp (tensor_comp_idOn_eqOn L1 L2 Y (by rw [L1t, L2s])).symm (NVal.EqOn.refl F) tL2Y).trans ?_
  have eF : NVal.EqOn dimE F (NVal.comp dimE (rotB Cat dimE oR oL Y)
      (NVal.comp dimE (NVal.tensor (NVal.idOn Y) (NVal.comp dimE A1 A2)) (NVal.tensor (NVal.idOn Y) T))) :=
    NVal.EqOn.comp (NVal.EqOn.refl _) ((NVal.EqOn.tensor (NVal.EqOn.refl _) eA).trans
      (idOn_tensor_comp_eqOn Y _ _ tA)) (by simp [NVal.tensor, NVal.idOn, hBs.2, s2])
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) eF (by simp [NVal.comp, NVal.tensor, NVal.idOn, L2t, hFs])).trans ?_
  have tBM : (rotB Cat dimE oR oL Y).tgt = (NVal.tensor (NVal.idOn Y) (NVal.comp dimE A1 A2)).src := by
    simp [NVal.tensor, NVal.idOn, NVal.comp, hBs.2, hA1, aLs]
  have tMN : (NVal.tensor (NVal.idOn Y) (NVal.comp dimE A1 A2)).tgt = (NVal.tensor (NVal.idOn Y) T).src := by
    show Y ++ (NVal.comp dimE A1 A2).tgt = Y ++ T.src
    rw [tA]
  have tX : (NVal.tensor (NVal.comp dimE L1 L2) (NVal.idOn Y)).tgt = (rotB Cat dimE oR oL Y).src := by
    simp [NVal.tensor, NVal.idOn, NVal.comp, L2t, hBs.1]
  refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.comp_assoc_eqOn _ _ (NVal.tensor (NVal.idOn Y) T) tBM tMN).symm
    tX).trans ?_
  refine (NVal.comp_assoc_eqOn (NVal.tensor (NVal.comp dimE L1 L2) (NVal.idOn Y))
    (NVal.comp dimE (rotB Cat dimE oR oL Y) (NVal.tensor (NVal.idOn Y) (NVal.comp dimE A1 A2)))
    (NVal.tensor (NVal.idOn Y) T) tX tMN).symm.trans ?_
  refine NVal.EqOn.comp ?_ (NVal.EqOn.refl _) tMN
  exact layers_eqOn dimE (inclV vl oR) (inclV vl oL) (adjV vl oR) (adjV vl oL) (sideCrossV Cat dimE oR Y)
    (sideCrossV Cat dimE oL Y) (sideSrc oR) (sideSrc oL) (rotSideColours Cat oR) (rotSideColours Cat oL) (sideTgt oR)
    (sideTgt oL) Y iRs iRt iLs iLt aRs aRt aLs aLt fR.1 fR.2 fL.1 fL.2

end Values

end SymPlGH.Paper.Section14Composite
