module

public import SymPlGH.Paper.Section14PlusRotRegroupStep
public import SymPlGH.Paper.Section14PlusRotDenShapes

/-!
# The regrouping of the wraps of the disc of the map of a rotated form (proof of Lemma 14.36, with Lemma 14.43)

The wraps with the seams (`rotWraps'`) by the ports `q₀, …, q_{n-1}` round a disc agree with their regrouping
(`rotWrapsRegrouped`): the cups of all the ports (`cupPorts`), the colour wires of the left side crossing all the ports
with its seams (`sideChainE`), then those of the right side, then the disc. By induction on the ports, each step is
`deq_step`.

* `unitOn_idPorts`, `unitOn_identity`: the identities of lists of ports are units;
* `sideSeamE`: the seam of one side, the adjoint of the inclusion then the inclusion;
* `deq_seamDisc`: the seam with its local tensors (C1) agrees with the seams of the two sides beside the colour wires.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}

/-- The letters of a word of the datum. -/
abbrev lw (w : Word) : List (Fin P.R.letters) := w.map P.X.letterOf

/-! ## Units -/

/-- **The identity of a port is a unit** on the letters of its word. -/
theorem unitOn_identity (p : ℕ × Bool) :
    UnitOn Dt P.X (Cat.plusProgram ws) (.identity p) (lw (portWordAt (Cat.plusProgram ws) p)) :=
  ⟨_, rfl, rfl⟩

/-- **The identity of a list of ports is a unit** on the letters of its string. -/
theorem unitOn_idPorts : ∀ ps : List (ℕ × Bool),
    UnitOn Dt P.X (Cat.plusProgram ws) (Cat.idPorts ws ps) (lw (Cat.pws ws ps))
  | [] => by
      have h := unitOn_identity (Dt := Dt) Cat ws (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at h
      exact h
  | [p] => by
      have h := unitOn_identity (Dt := Dt) Cat ws p
      have e : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by simp [PlusCatalogue.pws]
      rw [e]
      exact h
  | p :: q :: ps => by
      have h := (unitOn_identity (Dt := Dt) Cat ws p).tensor (unitOn_idPorts (q :: ps))
      rw [← List.map_append, ← pws_cons] at h
      exact h

/-- **The identity of a word of listed letters is a unit** on its letters. -/
theorem unitOn_wrapI {w : Word} (hw : Cat.Listed w) :
    UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident w)) (lw w) := by
  have h := unitOn_idPorts (Dt := Dt) Cat ws (leafPorts Cat ws w)
  rwa [pws_leafPorts w hw] at h

/-- **Units of composites.** -/
theorem UnitOn.comp' {c₁ c₂ : CExpr P.R.signature} {w : List (Fin P.R.letters)}
    (h₁ : UnitOn Dt P.X (Cat.plusProgram ws) c₁ w) (h₂ : UnitOn Dt P.X (Cat.plusProgram ws) c₂ w) :
    UnitOn Dt P.X (Cat.plusProgram ws) (.comp c₁ c₂) w := by
  obtain ⟨e₁, he₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, hv₂⟩ := h₂
  refine ⟨Expr.comp e₁ e₂, ?_, ?_⟩
  · have := expandVars_comp_eqSome he₁ he₂
    simpa [armCoords] using this
  · simp only [Expr.value, hv₁, hv₂, Matrix.one_mul]

/-! ## The seams -/

/-- **The seam of one side**: the adjoint of the inclusion, then the inclusion; the identity of the empty word where
the side has no seam. -/
def sideSeamE : Option (RotSide P) → CExpr P.R.signature
  | none => flatten Cat ws (.ident [])
  | some sm => .comp sm.adj.expr sm.incl.expr

/-- The keys of the seam of one side, from the keys of its adjoint and of its inclusion. -/
def sideSeamK (ka ki : List PlusVarKey) : Option (RotSide P) → List PlusVarKey
  | none => []
  | some _ => ka ++ ki

variable {Cat ws}

/-- A local tensor with its disc, without the identity of the empty word beside the disc. -/
theorem deq_local_nil {lam T : CExpr P.R.signature} {kl kT : List PlusVarKey}
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hl : KOk P.X (Cat.plusProgram ws) lam kl) (hT : KOk P.X (Cat.plusProgram ws) T kT) :
    DEq Dt P.X (Cat.plusProgram ws) (.comp lam (.tensor T (flatten Cat ws (.ident [])))) (kl ++ kT)
      (.comp lam T) (kl ++ kT) :=
  deq_comp (DEq.refl lam kl) ((deq_tensor_nil_right (Dt := Dt) T _ kT hT hI).keys (List.append_nil kT) rfl) hl hl

/-- **The seam with its local tensors (C1)** agrees with the seam of the left side beside the colour wires of the
right side, then the seam of the right side beside those of the left side, then the disc inside. -/
theorem deq_seamDisc (oR oL sR sL : Option (RotSide P)) (W : Disc Letter (Piece P))
    (kW kaR kiR kaL kiL : List PlusVarKey)
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hIR : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oR)))
      (lw (rotSideColours Cat oR)))
    (hIL : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oL)))
      (lw (rotSideColours Cat oL)))
    (hW : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (W.term (plusKinds Cat ws))) kW)
    (hsL : ∀ sm, sL = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr kaL ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr kiL ∧ ∃ M, Words P.X (Cat.plusProgram ws) sm.adj.expr
        (lw (rotSideColours Cat oL)) M ∧ Words P.X (Cat.plusProgram ws) sm.incl.expr M (lw (rotSideColours Cat oL)))
    (hsR : ∀ sm, sR = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr kaR ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr kiR ∧ ∃ M, Words P.X (Cat.plusProgram ws) sm.adj.expr
        (lw (rotSideColours Cat oR)) M ∧ Words P.X (Cat.plusProgram ws) sm.incl.expr M (lw (rotSideColours Cat oR)))
    (hLn : sL = none → rotSideColours Cat oL = []) (hRn : sR = none → rotSideColours Cat oR = [])
    (hWw : sL = none → sR = none → ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws)
      (flatten Cat ws (W.term (plusKinds Cat ws))) = some (⟨u, v, x⟩, p) →
        u = lw (rotSideColours Cat oR ++ rotSideColours Cat oL)) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((seamDisc Cat oR oL (sR, sL) W).term (plusKinds Cat ws)))
      (sideSeamK kaL kiL sL ++ sideSeamK kaR kiR sR ++ kW)
      (.comp (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideSeamE Cat ws sL))
        (.tensor (sideSeamE Cat ws sR) (flatten Cat ws (.ident (rotSideColours Cat oL)))))
        (flatten Cat ws (W.term (plusKinds Cat ws))))
      (sideSeamK kaL kiL sL ++ sideSeamK kaR kiR sR ++ kW) := by
  set IAR := flatten Cat ws (.ident (rotSideColours Cat oR)) with hIARd
  set IAL := flatten Cat ws (.ident (rotSideColours Cat oL)) with hIALd
  set I0 := flatten Cat ws (.ident ([] : Word)) with hI0d
  set Wt := flatten Cat ws (W.term (plusKinds Cat ws)) with hWtd
  rcases sR with _ | r <;> rcases sL with _ | l
  · -- no seams
    have hT := hWw rfl rfl
    have hR0 := hRn rfl
    have hL0 := hLn rfl
    have hF : flatten Cat ws ((seamDisc Cat oR oL (none, none) W).term (plusKinds Cat ws)) = Wt := rfl
    rw [hF]
    have hU1 : UnitOn Dt P.X (Cat.plusProgram ws) (.tensor IAR (sideSeamE Cat ws none)) [] := by
      have := hIR.tensor hI
      rw [hR0] at this
      exact this
    have hU2 : UnitOn Dt P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws none) IAL) [] := by
      have := hI.tensor hIL
      rw [hL0] at this
      exact this
    have hU := UnitOn.comp' Cat ws hU1 hU2
    refine (deq_comp_unit_left (Dt := Dt) _ Wt kW ?_).symm.keys rfl (by simp [sideSeamK])
    intro u v x p h
    rw [hT _ _ _ _ h, hR0, hL0]
    exact hU
  · -- a seam on the left side only
    obtain ⟨kla, kli, M, wla, wli⟩ := hsL l rfl
    have hR0 := hRn rfl
    have kA1 : KOk P.X (Cat.plusProgram ws) (.tensor IAR l.adj.expr) kaL := kla.unit_tensor hIR
    have kA2 : KOk P.X (Cat.plusProgram ws) (.tensor IAR l.incl.expr) kiL := kli.unit_tensor hIR
    have hF : flatten Cat ws ((seamDisc Cat oR oL (none, some l) W).term (plusKinds Cat ws)) =
        .comp (.tensor IAR l.adj.expr) (.tensor (.comp (.tensor IAR l.incl.expr) (.tensor Wt I0)) I0) := rfl
    rw [hF]
    have c2 := deq_local_nil (Dt := Dt) hI kA2 hW
    have c1 := (deq_local_nil (Dt := Dt) hI kA1 (kA2.comp (hW.tensor_unit hI))).trans
      (deq_comp (DEq.refl _ kaL) c2 kA1 kA1)
    have r1 := (deq_comp_assoc (Dt := Dt) _ _ Wt kaL kiL kW kA1 kA2).symm
    have u1 : DEq Dt P.X (Cat.plusProgram ws) (.comp (.tensor IAR l.adj.expr) (.tensor IAR l.incl.expr)) (kaL ++ kiL)
        (.tensor IAR (sideSeamE Cat ws (some l))) (kaL ++ kiL) :=
      (deq_unit_comp (Dt := Dt) IAR l.adj.expr l.incl.expr kaL kiL hIR kla).symm.keys (by simp) (by simp)
    have kL' : KOk P.X (Cat.plusProgram ws) (.tensor IAR (sideSeamE Cat ws (some l))) (kaL ++ kiL) :=
      (kla.comp kli).unit_tensor hIR
    have u2 := deq_comp u1 (DEq.refl Wt kW) (kA1.comp kA2) kL'
    have hU : ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (.tensor IAR (sideSeamE Cat ws (some l))) =
        some (⟨u, v, x⟩, p) → UnitOn Dt P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws none) IAL) v := by
      intro u v x p h
      have hw := (hIR.words.tensor (wla.comp wli)) u v x p h
      rw [hw.2, hR0]
      exact hI.tensor hIL
    have kU : KOk P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws none) IAL) [] := (hI.tensor hIL).kOk
    have u3 := (deq_comp_unit_right (Dt := Dt) _ (.tensor (sideSeamE Cat ws none) IAL) (kaL ++ kiL) kL' hU).symm
    have u4 := deq_comp u3 (DEq.refl Wt kW) kL' (kL'.comp kU)
    exact (((c1.trans r1).trans u2).trans u4).keys (by simp [sideSeamK]) (by simp [sideSeamK])
  · -- a seam on the right side only
    obtain ⟨kra, kri, M, wra, wri⟩ := hsR r rfl
    have hL0 := hLn rfl
    have kA3 : KOk P.X (Cat.plusProgram ws) (.tensor r.adj.expr IAL) kaR := kra.tensor_unit hIL
    have kA4 : KOk P.X (Cat.plusProgram ws) (.tensor r.incl.expr IAL) kiR := kri.tensor_unit hIL
    have hF : flatten Cat ws ((seamDisc Cat oR oL (some r, none) W).term (plusKinds Cat ws)) =
        .comp (.tensor r.adj.expr IAL) (.tensor (.comp (.tensor r.incl.expr IAL) (.tensor Wt I0)) I0) := rfl
    rw [hF]
    have c2 := deq_local_nil (Dt := Dt) hI kA4 hW
    have c1 := (deq_local_nil (Dt := Dt) hI kA3 (kA4.comp (hW.tensor_unit hI))).trans
      (deq_comp (DEq.refl _ kaR) c2 kA3 kA3)
    have r1 := (deq_comp_assoc (Dt := Dt) _ _ Wt kaR kiR kW kA3 kA4).symm
    have u1 : DEq Dt P.X (Cat.plusProgram ws) (.comp (.tensor r.adj.expr IAL) (.tensor r.incl.expr IAL)) (kaR ++ kiR)
        (.tensor (sideSeamE Cat ws (some r)) IAL) (kaR ++ kiR) :=
      (deq_comp_unit (Dt := Dt) r.adj.expr r.incl.expr IAL kaR kiR hIL kra kri).symm.keys (by simp) (by simp)
    have kR' : KOk P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws (some r)) IAL) (kaR ++ kiR) :=
      (kra.comp kri).tensor_unit hIL
    have u2 := deq_comp u1 (DEq.refl Wt kW) (kA3.comp kA4) kR'
    have hU : ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws (some r)) IAL) =
        some (⟨u, v, x⟩, p) → UnitOn Dt P.X (Cat.plusProgram ws) (.tensor IAR (sideSeamE Cat ws none)) u := by
      intro u v x p h
      have hw := ((wra.comp wri).tensor hIL.words) u v x p h
      rw [hw.1, hL0]
      exact hIR.tensor hI
    have u3 := (deq_comp_unit_left (Dt := Dt) (.tensor IAR (sideSeamE Cat ws none)) _ (kaR ++ kiR) hU).symm
    have kU : KOk P.X (Cat.plusProgram ws) (.tensor IAR (sideSeamE Cat ws none)) [] := (hIR.tensor hI).kOk
    have u4 := deq_comp u3 (DEq.refl Wt kW) kR' (kU.comp kR')
    exact (((c1.trans r1).trans u2).trans u4).keys (by simp [sideSeamK]) (by simp [sideSeamK])
  · -- seams on both sides
    obtain ⟨kla, kli, -⟩ := hsL l rfl
    obtain ⟨kra, kri, -⟩ := hsR r rfl
    have kA1 : KOk P.X (Cat.plusProgram ws) (.tensor IAR l.adj.expr) kaL := kla.unit_tensor hIR
    have kA2 : KOk P.X (Cat.plusProgram ws) (.tensor IAR l.incl.expr) kiL := kli.unit_tensor hIR
    have kA3 : KOk P.X (Cat.plusProgram ws) (.tensor r.adj.expr IAL) kaR := kra.tensor_unit hIL
    have kA4 : KOk P.X (Cat.plusProgram ws) (.tensor r.incl.expr IAL) kiR := kri.tensor_unit hIL
    have hF : flatten Cat ws ((seamDisc Cat oR oL (some r, some l) W).term (plusKinds Cat ws)) =
        .comp (.tensor IAR l.adj.expr) (.tensor (.comp (.tensor IAR l.incl.expr) (.tensor (.comp
          (.tensor r.adj.expr IAL) (.tensor (.comp (.tensor r.incl.expr IAL) (.tensor Wt I0)) I0)) I0)) I0) := rfl
    rw [hF]
    have c4 := deq_local_nil (Dt := Dt) hI kA4 hW
    have k4 := kA4.comp (hW.tensor_unit hI)
    have c3 := (deq_local_nil (Dt := Dt) hI kA3 k4).trans (deq_comp (DEq.refl _ kaR) c4 kA3 kA3)
    have k3 := kA3.comp (k4.tensor_unit hI)
    have c2 := (deq_local_nil (Dt := Dt) hI kA2 k3).trans (deq_comp (DEq.refl _ kiL) c3 kA2 kA2)
    have k2 := kA2.comp (k3.tensor_unit hI)
    have c1 := (deq_local_nil (Dt := Dt) hI kA1 k2).trans (deq_comp (DEq.refl _ kaL) c2 kA1 kA1)
    have kG34 : KOk P.X (Cat.plusProgram ws) (.comp (.tensor r.adj.expr IAL) (.comp (.tensor r.incl.expr IAL) Wt))
        (kaR ++ (kiR ++ kW)) := kA3.comp (kA4.comp hW)
    have r1 := (deq_comp_assoc (Dt := Dt) (.tensor IAR l.adj.expr) (.tensor IAR l.incl.expr)
      (.comp (.tensor r.adj.expr IAL) (.comp (.tensor r.incl.expr IAL) Wt)) kaL kiL (kaR ++ (kiR ++ kW)) kA1 kA2).symm
    have r2 := (deq_comp_assoc (Dt := Dt) (.tensor r.adj.expr IAL) (.tensor r.incl.expr IAL) Wt kaR kiR kW kA3 kA4).symm
    have r12 := r1.trans (deq_comp (DEq.refl _ (kaL ++ kiL)) r2 (kA1.comp kA2) (kA1.comp kA2))
    have r3 := (deq_comp_assoc (Dt := Dt) (.comp (.tensor IAR l.adj.expr) (.tensor IAR l.incl.expr))
      (.comp (.tensor r.adj.expr IAL) (.tensor r.incl.expr IAL)) Wt (kaL ++ kiL) (kaR ++ kiR) kW (kA1.comp kA2)
      (kA3.comp kA4)).symm
    have u1 : DEq Dt P.X (Cat.plusProgram ws) (.comp (.tensor IAR l.adj.expr) (.tensor IAR l.incl.expr)) (kaL ++ kiL)
        (.tensor IAR (sideSeamE Cat ws (some l))) (kaL ++ kiL) :=
      (deq_unit_comp (Dt := Dt) IAR l.adj.expr l.incl.expr kaL kiL hIR kla).symm.keys (by simp) (by simp)
    have u2 : DEq Dt P.X (Cat.plusProgram ws) (.comp (.tensor r.adj.expr IAL) (.tensor r.incl.expr IAL)) (kaR ++ kiR)
        (.tensor (sideSeamE Cat ws (some r)) IAL) (kaR ++ kiR) :=
      (deq_comp_unit (Dt := Dt) r.adj.expr r.incl.expr IAL kaR kiR hIL kra kri).symm.keys (by simp) (by simp)
    have u12 := deq_comp (deq_comp u1 u2 (kA1.comp kA2) ((kla.comp kli).unit_tensor hIR)) (DEq.refl Wt kW)
      ((kA1.comp kA2).comp (kA3.comp kA4)) (((kla.comp kli).unit_tensor hIR).comp ((kra.comp kri).tensor_unit hIL))
    exact ((((c1.trans r12).trans r3).trans u12)).keys (by simp [sideSeamK]) (by simp [sideSeamK])

end SymPlGH.Paper.Section14Composite
