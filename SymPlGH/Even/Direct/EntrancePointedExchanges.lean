module

public import SymPlGH.Even.Direct.EntranceExchanges
public import SymPlGH.Even.Direct.CoherentRootFlip
public import SymPlGH.Even.Direct.OppositeProbeRoot
public import SymPlGH.Even.Direct.BankCodeFamily
public import SymPlGH.Problem.Native.NativeOwnCodeSelfExchange

/-!
# The exchanges of the three codes flip the roots of the maximal codes

Lemmas 14.24 and 14.32 and Corollary 13.8: the points e_0^L, e_0^R pass every passage of F. The self
exchanges of `Q_R`, `Q_L`
and the mixed exchanges `Q_R → Q_L`, `Q_R → D_R`, `Q_L → D_R` are the restrictions of the matrix cables of
the probes of the second code through the strand of the first, at its root (the coherent exchanges); each
flips the root of its first code (`coherentExchange_rootFlip`). The exchange `Q_R → Q_L` also flips the root of
`Q_L`: the opposite probe of `Q_L` through `A_R` passes its root through the whole strand
(`exists_pointedOppositeCodeProbe`, `coherentExchange_probePointFlip`). The opposite exchanges are the reflected
rectangles, and the self exchange of `D_R` is that of the record frame.

* `exists_pointedEntranceExchanges`: the nine exchanges, opposite exchanges adjoint, self exchanges fixing
  the copied diagonal, and the columns of the root flips of `Q_R` and of `Q_L` against every code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

section Own

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour emb} (B : NativeBankShoreData C)

/-- **The self exchange of a maximal code with its root flip** (Section 13): the coherent self exchange
of the own probe is self-adjoint, an involution, fixes the copied diagonal, and sends `e_a ⊗ e_root` to
`e_root ⊗ e_a`. -/
theorem exists_pointedOwnSelfExchange (root : P.field.K) (rootRead : emb root = C.codeAtomLength B.root)
    (finiteSelf : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append (neutralChannelWord side)
      (neutralChannelWord side)) (Fin.append (neutralChannelWord side) (neutralChannelWord side)))).Finite) :
    ∃ Y : NativeProbeExchange R emb (neutralChannelWord side) (neutralChannelWord side)
        (C.physicalCodeAtomProbeChart B.root) (C.physicalCodeAtomProbeChart B.root),
      Y.exchangeᴴ = Y.exchange ∧ Y.exchange * coordinateCopy (C := Fin C.split.blockCount) = coordinateCopy ∧
        ∀ a, Y.exchange *ᵥ Pi.single (a, B.root) 1 = Pi.single (B.root, a) 1 := by
  have _ : Nonempty (Fin C.split.blockCount) := ⟨B.root⟩
  obtain ⟨V, -, vacuum⟩ := B.exists_originalOwnCodeProbe root rootRead
  have blocks := checkerboardBlockProjections_of_copyNatural V.passage V.iso V.coiso V.copyNatural V.probeUnit
  have picked (g a : Fin C.split.blockCount) : passageBlock V.passage g a * C.split.codeAtom a =
      if g = B.root then C.split.codeAtom a else 0 := by
    rw [← vacuum a, blocks.columnProduct]
    by_cases same : g = B.root <;> simp [same]
  obtain ⟨Y, restrictY, adj, -, diag⟩ := C.exists_paidOwnCodeSelfExchange B.root V B.control vacuum picked
    B.finiteHost finiteSelf
  obtain ⟨X, restrictX, slideX⟩ := C.exists_nativeCoherentProbeExchange B.control.complete B.finiteHost B.root V
    B.control.wire B.control.wireScale B.control.wireScale.ne_zero B.control.readWire
    B.control.mirror B.control.conjugate B.control.compatible
    (fun x y => emb.injective ((B.control.edge x y).trans (B.control.compatible _).symm))
    (fun m x => emb.injective ((B.control.left m x).trans (B.control.compatible _).symm))
    (fun m x => emb.injective ((B.control.right m x).trans (B.control.compatible _).symm))
  have same : Y.exchangeᴴ = X.exchangeᴴ := restrictY.trans restrictX.symm
  have slideY : ∀ a c, passageBlock V.matrixPassage a c * C.codeAtomProbeChart B.root =
      C.codeAtomProbeChart B.root * passageBlock Y.exchangeᴴ a c := by
    intro a c
    rw [same]
    exact slideX a c
  have flip := (coherentExchange_rootFlip C B V Y slideY restrictY).1
  refine ⟨Y, adj, diag, fun a => ?_⟩
  rw [← adj]
  exact flip a

/-- **A mixed coherent exchange with its root flip** (Section 13): the exchange of the code of a
bank, at its root, with the code of a probe through the strand of the bank, sends `e_root ⊗ e_d` to
`e_d ⊗ e_root`, and its adjoint `e_d ⊗ e_root` to `e_root ⊗ e_d`. -/
theorem exists_pointedCoherentExchange {b : ℕ} {probe : Fin b → Bool} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ} (V : NativeProbePlacement R colour emb side probe J) :
    ∃ X : NativeProbeExchange R emb (neutralChannelWord side) probe (C.physicalCodeAtomProbeChart B.root) J,
      (∀ d, X.exchangeᴴ *ᵥ Pi.single (d, B.root) 1 = Pi.single (B.root, d) 1) ∧
        (∀ d, X.exchange *ᵥ Pi.single (B.root, d) 1 = Pi.single (d, B.root) 1) ∧
        ∀ p, (∀ k, passageBlock V.passage k p = if k = p then 1 else 0) → ∀ g,
          X.exchange *ᵥ Pi.single (g, p) 1 = Pi.single (p, g) 1 := by
  obtain ⟨X, restrictX, slideX⟩ := C.exists_nativeCoherentProbeExchange B.control.complete B.finiteHost B.root V
    B.control.wire B.control.wireScale B.control.wireScale.ne_zero B.control.readWire
    B.control.mirror B.control.conjugate B.control.compatible
    (fun x y => emb.injective ((B.control.edge x y).trans (B.control.compatible _).symm))
    (fun m x => emb.injective ((B.control.left m x).trans (B.control.compatible _).symm))
    (fun m x => emb.injective ((B.control.right m x).trans (B.control.compatible _).symm))
  obtain ⟨first, second⟩ := coherentExchange_rootFlip C B V X slideX restrictX
  exact ⟨X, first, second, fun p point g => coherentExchange_probePointFlip C B V X restrictX p point g⟩

end Own

/-- The coordinate copy is the copy matrix. -/
theorem coordinateCopy_eq_copyMatrix_of (C : Type) [DecidableEq C] :
    coordinateCopy (C := C) = copyMatrix C := by
  ext ⟨k, l⟩ i
  simp only [coordinateCopy, copyMatrix, Prod.mk.injEq]

section Datum

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The placed exchanges of the three codes, with the root flips of the maximal codes** (Lemmas 14.24 and 14.32 and
Corollary 13.8): the nine exchanges of `exists_entranceExchanges`, now with the exchanges of the maximal codes taken as
coherent exchanges at their roots; the column of the root of `Q_R` passes every exchange into `Q_R`, and the root of
`Q_L` every exchange into `Q_L` (the column form of `PointFlips`). -/
theorem exists_pointedEntranceExchanges
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (name : NativeSourceUnit period phasePeriod) :
    ∃ ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
        (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t),
      (∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ) ∧
      (∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
          copyMatrix (EntranceCodeType D (L := L) (T := T) DR s)) ∧
      (∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
        (ex t .right).exchange *ᵥ
            (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
              EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
          Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1) ∧
      ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
        (ex t .left).exchange *ᵥ
            (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
              EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
          Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1 := by
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients DL DR C fixed
  have _ : Nonempty (Fin L.split.blockCount) := ⟨DL.root⟩
  have _ : Nonempty (Fin T.split.blockCount) := ⟨DR.root⟩
  have _ := entranceCodeType_nonempty D DL DR .classCode
  obtain ⟨-, -, E, -, -, -, -, -, -, -, -, hE⟩ :=
    D.exists_originalGroupedRegularBank DL DR C name lRoot rRoot dRoot lRead rRead dRead finite
  obtain ⟨-, -, ⟨VDR⟩⟩ := D.exists_codeProbes_right DL DR C fixed
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control)
  obtain ⟨-, -, ⟨VDL⟩⟩ := D.exists_codeProbes_left DL DR C fixed (C.source DL.control (nativeSourceOne C.large))
  obtain ⟨xRR, adjR, diagR, flipR⟩ := exists_pointedOwnSelfExchange DR rRoot rRead (finite _ _)
  obtain ⟨xLL, adjL, diagL, flipL⟩ := exists_pointedOwnSelfExchange DL lRoot lRead (finite _ _)
  obtain ⟨VL, -, -⟩ := DL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨TL, -, tlRoot⟩ := DL.exists_pointedOppositeCodeProbe DR.control
    ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control) VL
  obtain ⟨xRL, flipRL, -, pointRL⟩ := exists_pointedCoherentExchange DR TL
  obtain ⟨xRD, flipRD, -, -⟩ := exists_pointedCoherentExchange DR VDR
  obtain ⟨xLD, flipLD, -, -⟩ := exists_pointedCoherentExchange DL VDL
  have ew : E.width * 1 = 1 := by rw [Nat.mul_one, hE.1]
  have eWord : HEq (fun _ : Fin (E.width * 1) => E.shore) (fun _ : Fin 1 => true) := by
    rw [hE.1, hE.2.1]
  let xDD := NativeProbeExchange.recast ew ew eWord eWord hE.2.2 hE.2.2 E.exchange
  have lawsD := seedExchange_laws E.exchange.exchange E.seed.exchange E.exchangeRead E.adjoint E.fixed
  let control := DR.control
  let inv := fun {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {X Y : Type} [Fintype X] [DecidableEq X]
      [Fintype Y] [DecidableEq Y] {J : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
      (G : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u v J K) =>
    G.inverse control.mirror control.conjugate control.compatible control.edge control.left control.right
  have invEx : ∀ {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool} {X Y : Type} [Fintype X] [DecidableEq X]
      [Fintype Y] [DecidableEq Y] {J : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {K : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
      (G : NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding u v J K),
      (inv G).exchange = G.exchangeᴴ := fun _ => rfl
  let ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t)
    | .right, .right => xRR
    | .left, .left => xLL
    | .classCode, .classCode => xDD
    | .right, .left => xRL
    | .right, .classCode => xRD
    | .left, .classCode => xLD
    | .left, .right => inv xRL
    | .classCode, .right => inv xRD
    | .classCode, .left => inv xLD
  refine ⟨ex, fun s t => ?_, fun s => ?_, fun t a => ?_, fun t a => ?_⟩
  · cases s <;> cases t
    · exact adjR.symm
    · exact invEx xRL
    · exact invEx xRD
    · show xRL.exchange = (inv xRL).exchangeᴴ
      rw [invEx, Matrix.conjTranspose_conjTranspose]
    · exact adjL.symm
    · exact invEx xLD
    · show xRD.exchange = (inv xRD).exchangeᴴ
      rw [invEx, Matrix.conjTranspose_conjTranspose]
    · show xLD.exchange = (inv xLD).exchangeᴴ
      rw [invEx, Matrix.conjTranspose_conjTranspose]
    · exact (NativeProbeExchange.recast_exchange _ _ _ _ _ _ _).trans
        (lawsD.1.symm.trans (congrArg Matrix.conjTranspose (NativeProbeExchange.recast_exchange _ _ _ _ _ _ _).symm))
  · cases s
    · have h := diagR
      rw [coordinateCopy_eq_copyMatrix_of] at h
      exact h
    · have h := diagL
      rw [coordinateCopy_eq_copyMatrix_of] at h
      exact h
    · have h : (ex .classCode .classCode).exchange = E.exchange.exchange :=
        NativeProbeExchange.recast_exchange ew ew eWord eWord hE.2.2 hE.2.2 E.exchange
      rw [h]
      exact lawsD.2
  · cases t
    · exact flipR a
    · exact flipRL a
    · exact flipRD a
  · cases t
    · exact pointRL DL.root tlRoot a
    · exact flipL a
    · exact flipLD a

end Datum

end SymPlGH.Record.Direct
