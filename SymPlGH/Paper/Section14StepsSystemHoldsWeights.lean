module

public import SymPlGH.Paper.Section14StepsEntranceChain
public import SymPlGH.Paper.Section14StepsSystem
public import SymPlGH.Paper.Section14StepsRealisableBase
public import SymPlGH.Paper.Section14StepsWeightRealisable
public import SymPlGH.Paper.Section14StepsWeightRealisableLeft

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire system of Lemma 14.19 holds the weights (Section 14.6, Lemma 14.19)

At a framed product datum with Hadamard block `C`, the wire system `I.system` of Lemma 14.19 is framed by the
range of the squares (`squareWire`) and the displacement wires on the matrices of the colour wires
(`dispFrameC`): the class wires by `𝕎 ⊗ 𝕹`, the strings of the weights by `chainFrameR`, `chainFrameL`
(`framing`). With the class wires, their forms, and the boxes of Lemma 14.19, it holds the weights
(`holdsWeights`): the boxes are realisable and satisfy the entrance identities (E1)–(E4).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemHolds

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.Paper.StepsEntranceBoxes SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsOtherPassage SymPlGH.Paper.StepsBaseVector
  SymPlGH.Paper.StepsSquareRange.SquareClasses

variable {q : ℕ} {Pq : Presentation q q} {Rq : ResiduePalette Pq} (D : FramedProductData Pq Rq)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {Q : SquareClasses (blockMatrix D) Cl}
  {WL WR : Type} [Fintype WL] [Fintype WR] {jL : WL → ℕ} {jR : WR → ℕ}

local notation "emb" => D.presentation.field.complexEmbedding

/-- **The frames of the system**: the colour controls of the two sides, a positive order, and the
realisable projections onto the displacement wires of the system on the matrices of the colour wires. -/
structure FrameInputs (I : SystemInputs (blockMatrix D) Q jL jR) where
  positive : 0 < q
  lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb
  lcR : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb
  projNL : RealisableOnMatrices (controlWire D lc) (dispProj I.NL)
  projNR : RealisableOnMatrices (controlWire D lcR) (dispProj I.NR)
  projMR : ∀ w, RealisableOnMatrices (controlWire D lc) (dispProj (I.MR w))
  projML : ∀ w, RealisableOnMatrices (controlWire D lcR) (dispProj (I.ML w))
  projDL : ∀ i, RealisableOnMatrices (controlWire D lc) (dispProj (I.DL i))
  projDR : ∀ i, RealisableOnMatrices (controlWire D lcR) (dispProj (I.DR i))

variable {D} {I : SystemInputs (blockMatrix D) Q jL jR} (F : FrameInputs D I)



/-- The frame of the range of the squares. -/
def FrameInputs.FW : ChargedWire D Cl := squareWire D F.positive F.lc Q

def FrameInputs.FNL : ChargedWire D (Fin I.rL) := haveI := I.hne; dispFrameC (controlWire D F.lc) I.NL F.projNL
def FrameInputs.FNR : ChargedWire D (Fin I.rR) := haveI := I.hne; dispFrameC (controlWire D F.lcR) I.NR F.projNR
def FrameInputs.FMR (w : WR) : ChargedWire D (Fin I.rL) :=
  haveI := I.hne; dispFrameC (controlWire D F.lc) (I.MR w) (F.projMR w)
def FrameInputs.FML (w : WL) : ChargedWire D (Fin I.rR) :=
  haveI := I.hne; dispFrameC (controlWire D F.lcR) (I.ML w) (F.projML w)

/-- **The framing of the system**: `𝕎 ⊗ 𝕹_R`, `𝕎 ⊗ 𝕹_L` for the class wires, and the frames of the strings of
the weights. -/
def framing : I.system.Framing D where
  frame t := match t with
    | Sum.inl false => prodC F.FW F.FNR
    | Sum.inl true => prodC F.FW F.FNL
    | Sum.inr (Sum.inl (Sum.inl w)) => chainFrameL Q F.FW (F.FML w) 1 (jL w)
    | Sum.inr (Sum.inl (Sum.inr w)) => chainFrameR Q F.FW (F.FMR w) 3 (jR w)
    | Sum.inr (Sum.inr (Sum.inl i)) => haveI := I.hne; dispFrameC (controlWire D F.lc) (I.DL i) (F.projDL i)
    | Sum.inr (Sum.inr (Sum.inr i)) => haveI := I.hne; dispFrameC (controlWire D F.lcR) (I.DR i) (F.projDR i)

/-- **The weights held by the system**: half the period `h` with `α_x^h = β_y^h = 1`, the orders of the shores
and of the entries dividing `2h`, the half-degrees of the weights in `1, …, h`, and each weight of the system a
product of fields of its side at the degree `2j`, with the conjugate weight a product of fields at the degree
`-2j`. -/
structure WeightInputs (F : FrameInputs D I) (h : ℕ) where
  hh : Q.HalfOrders h
  h_pos : 1 ≤ h
  divL : D.residuePalette.leftOrder ∣ 2 * h
  divR : D.residuePalette.rightOrder ∣ 2 * h
  torsion : ∀ i j, D.presentation.block i j ^ (2 * h) = 1
  jL_mem : ∀ w, 1 ≤ jL w ∧ jL w ≤ h
  jR_mem : ∀ w, 1 ≤ jR w ∧ jR w ≤ h
  marksL : WL → List (Fin D.presentation.leftFields.length)
  conjMarksL : WL → List (Fin D.presentation.leftFields.length)
  hfL : ∀ w x, emb (gradedProductTable D.presentation.leftFields (marksL w) x) = I.fL w x
  hfL' : ∀ w x, emb (gradedProductTable D.presentation.leftFields (conjMarksL w) x) = star (I.fL w x)
  gradeL : ∀ w, ((((marksL w).map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
    ((2 * jL w : ℤ) : ZMod D.residuePalette.leftOrder)
  gradeL' : ∀ w, ((((conjMarksL w).map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
    ((-(2 * jL w) : ℤ) : ZMod D.residuePalette.leftOrder)
  marksR : WR → List (Fin D.presentation.rightFields.length)
  conjMarksR : WR → List (Fin D.presentation.rightFields.length)
  hfR : ∀ w y, emb (gradedProductTable D.presentation.rightFields (marksR w) y) = I.fR w y
  hfR' : ∀ w y, emb (gradedProductTable D.presentation.rightFields (conjMarksR w) y) = star (I.fR w y)
  gradeR : ∀ w, ((((marksR w).map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
    ((2 * jR w : ℤ) : ZMod D.residuePalette.rightOrder)
  gradeR' : ∀ w, ((((conjMarksR w).map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
    ((-(2 * jR w) : ℤ) : ZMod D.residuePalette.rightOrder)

/-- **Lemma 14.18 for the left weights of the system**: `J f` is realisable on the frame of `𝕄̂_f`. -/
theorem JfL {h : ℕ} (W : WeightInputs F h) (w : WL) : RealisableVector (F.FML w) (I.JL w *ᵥ I.fL w) := by
  have : Nonempty (Fin q) := ⟨⟨0, F.positive⟩⟩
  obtain ⟨c, hc, hcol⟩ := I.colL w
  have pp : 0 < 2 * h := by have := W.h_pos; omega
  obtain ⟨k, hk, hb⟩ := StepsWeightRealisableLeft.realisable_isoJ_weightL_charged D F.lcR (I.ML w) (F.projML w) pp
    W.divL W.divR W.torsion I.hC (2 * jL w - 1) (-1) (W.marksL w) (W.conjMarksL w) (W.hfL w) (W.hfL' w)
    (by rw [W.gradeL w]; congr 1; ring) (by rw [W.gradeL' w]; congr 1; ring) hc hcol
  refine ⟨k, hk, ?_⟩
  have e : (Matrix.of fun g (_ : Unit) => k * (I.JL w *ᵥ I.fL w) g) =
      k • Matrix.of fun g (_ : Unit) => (I.JL w *ᵥ I.fL w) g := by
    ext; simp
  rw [e]
  convert hb using 2
  all_goals first | rfl | exact Subsingleton.elim _ _

/-- **Lemma 14.18 for the right weights of the system**: `J f` is realisable on the frame of `𝕄̂_f`. -/
theorem JfR {h : ℕ} (W : WeightInputs F h) (w : WR) : RealisableVector (F.FMR w) (I.JR w *ᵥ I.fR w) := by
  have : Nonempty (Fin q) := ⟨⟨0, F.positive⟩⟩
  obtain ⟨c, hc, hcol⟩ := I.colR w
  have pp : 0 < 2 * h := by have := W.h_pos; omega
  obtain ⟨k, hk, hb⟩ := StepsWeightRealisable.realisable_isoJ_weight_charged D F.lc (I.MR w) (F.projMR w) pp
    W.divL W.divR W.torsion I.hC (3 + 2 * jR w - 2) 1 (W.marksR w) (W.conjMarksR w) (W.hfR w) (W.hfR' w)
    (by rw [W.gradeR w]; congr 1; ring) (by rw [W.gradeR' w]; congr 1; ring) hc hcol
  refine ⟨k, hk, ?_⟩
  have e : (Matrix.of fun g (_ : Unit) => k * (I.JR w *ᵥ I.fR w) g) =
      k • Matrix.of fun g (_ : Unit) => (I.JR w *ᵥ I.fR w) g := by
    ext; simp
  rw [e]
  convert hb using 2
  all_goals first | rfl | exact Subsingleton.elim _ _

/-- **(B3) on the charged frame**: the base vector of a displacement wire framed on the matrices of a colour wire
is realisable. -/
theorem baseVector_realisableC {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour emb) [Nonempty (Fin q)] {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (M : DisplacementWire A) (proj : RealisableOnMatrices (controlWire D c) (dispProj M)) :
    RealisableVector (dispFrameC (controlWire D c) M proj) e₀ := by
  obtain ⟨k, hk, h⟩ := StepsWeightRealisable.currentBank_smul_of_neutral D (baseVector_realisable D c M proj)
  refine ⟨k, hk, ?_⟩
  have h2 := D.residuePalette.currentCodeMapBank_recastCuts h rfl rfl (u' := (Fin.elim0 : Fin 0 → Bool))
    (v' := (dispFrameC (controlWire D c) M proj).word) (p' := Fin.elim0)
    (q' := (dispFrameC (controlWire D c) M proj).cur) (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl
    (Equiv.refl Unit) (Equiv.refl _) (A' := emptyPacketChart) (B' := (dispFrameC (controlWire D c) M proj).chart)
    (by ext; rfl) (by ext; rfl)
  convert h2 using 1
  ext g u
  simp

theorem unit_e₀ (r : ℕ) [NeZero r] : star (e₀ : Fin r → ℂ) ⬝ᵥ e₀ = 1 := by
  simp [e₀, dotProduct, Pi.single_apply]

section Defs

variable (Q I)

/-- The class wire of half-degree `j` of the left side, `j` copies of `ℂ = 𝕎^{(1)} 𝕹_R`. -/
def classL (j : ℕ) : List (I.system.T × Bool) := List.replicate j (Sum.inl false, false)

/-- The class wire of half-degree `j` of the right side, `j` copies of `ℂ'^∨`. -/
def classR (j : ℕ) : List (I.system.T × Bool) := List.replicate j (Sum.inl true, true)

/-- The forms `v_{j,x} = v_{1,x}^{⊗ j}`. -/
def classPowFormL (j : ℕ) (x : Fin q) : (I.system.wire (classL Q I j)).X → ℂ :=
  powVec I.system (Sum.inl false, false)
    (classFormL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀ x) j

/-- The forms `v'_{j,y} = v'^{⊗ j}_{1,y}`. -/
def classPowFormR (j : ℕ) (y : Fin q) : (I.system.wire (classR Q I j)).X → ℂ :=
  powVec I.system (Sum.inl true, true)
    (classFormR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀ y) j

/-- The boxes `s_j` of the left side. -/
def splitL (h j : ℕ) : (WireType.join (I.system.wire (classL Q I j)) (WireType.join
    (I.system.wire (classL Q I 1)) (I.system.wire (classL Q I (prevHalf h j))))).X → ℂ := splitBox I.system (Sum.inl false, false) h (classScale Q)
  (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (frameL Q e₀) j

/-- The boxes `s_j` of the right side. -/
def splitR (h j : ℕ) : (WireType.join (I.system.wire (classR Q I j)) (WireType.join
    (I.system.wire (classR Q I 1)) (I.system.wire (classR Q I (prevHalf h j))))).X → ℂ := splitBox I.system (Sum.inl true, true) h 1
  (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) (coframeR Q e₀) j

/-- The boxes `w_f` of the left side. -/
def boxWL (fL : WL → Fin q → ℂ) (w : WL) :
    (WireType.join (I.system.wire (classL Q I (jL w))) (I.system.wire (I.system.stringL (some (Sum.inl w))))).X → ℂ :=
  weightBox I.system (Sum.inl false, false) (classScale Q)
    (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (jL w)
    (I.system.wire (I.system.stringL (some (Sum.inl w)))) (fun J => chainVecL Q (Q.pI J) (I.JL w *ᵥ fL w) 1 (jL w))

/-- The boxes `w_f` of the right side. -/
def boxWR (fR : WR → Fin q → ℂ) (w : WR) :
    (WireType.join (I.system.wire (classR Q I (jR w))) (I.system.wire (I.system.stringR (some (Sum.inl w))))).X → ℂ :=
  weightBox I.system (Sum.inl true, true) 1 (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) (jR w)
    (I.system.wire (I.system.stringR (some (Sum.inl w))))
    (fun J => chainVecR Q (Pi.single J 1) (I.JR w *ᵥ fR w) 3 (jR w))

/-- The box `e`. -/
def boxE : (WireType.join (I.system.wire (classR Q I 1)) (I.system.wire (classL Q I 1))).X → ℂ := edgeBox I.system (Sum.inl true, true) (Sum.inl false, false)
  (coframeR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀)
  (edgeVecL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀)

end Defs

section Identities

theorem hadT (u : ℤ) (hu : (pw (blockMatrix D) u).IsHadamard) : (pw (blockMatrix D)ᵀ u).IsHadamard := by
  rw [pw_transpose]; exact hu.transpose

theorem odd_m1 : Odd (-1 : ℤ) := ⟨-1, by norm_num⟩
theorem odd_1m2 : Odd ((1 : ℤ) - 2) := ⟨-1, by norm_num⟩

local notation "NRt" => dispTypeR I.NR (blockMatrix D) 1 (-1)
local notation "NLt" => dispType I.NL (blockMatrix D) (-1) 1

/-- **(E1)**, left side. -/
theorem E1L_holds {h : ℕ} (W : WeightInputs F h) :
    ∀ j, 1 ≤ j → j ≤ h → ∀ x, classPowFormL Q I j x ᵥ* (I.system.wire (classL Q I j)).L x x = classPowFormL Q I j x := by
  intro j _ _ x
  haveI := I.hne
  have tr : ∀ x, StepsFiveWire.Matched (NRt).L e₀ x :=
    fun x z => transparent_of_mem I.NR (hadT 1 I.h1) (hadT (-1) (I.hadW _ odd_m1)) I.memNR z x
  have hu := classFormL_vecMul (N := NRt) Q I.hC I.h1 (I.hadW _ odd_1m2) e₀ (fun z x => I.passNR.1.herm z x) tr x
  exact powVec_vecMul_L I.system (Sum.inl false, false) _ x hu j

/-- **(E1)**, right side. -/
theorem E1R_holds {h : ℕ} (W : WeightInputs F h) :
    ∀ j, 1 ≤ j → j ≤ h → ∀ y, classPowFormR Q I j y ᵥ* (I.system.wire (classR Q I j)).R y y = classPowFormR Q I j y := by
  intro j _ _ y
  haveI := I.hne
  have tr : ∀ y, StepsFiveWire.Matched (NLt).R e₀ y :=
    fun y z => transparent_of_mem I.NL (I.hadW _ odd_m1) I.h1 I.memNL z y
  have hu := classFormR_vecMul (N := NLt) Q I.hC I.h1 (I.hadW _ odd_1m2) e₀ tr y
  exact powVec_vecMul_R I.system (Sum.inl true, true) _ y hu j

/-- The readout of a right weight on its vector `e_J^{⊗ j} ⊗ J f`: `β_y^j f(y) [ȷy = J]`. -/
theorem valueR {h : ℕ} (W : WeightInputs F h) (w : WR)
    (y : Fin q) (J : Cl) :
    ∑ ζ, chainVecR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single J 1)
      (I.JR w *ᵥ I.fR w) 3 (jR w) ζ * chainFormR Q (phiR Q) (psiJ (I.JR w)) 3 (jR w) y ζ = Q.β y ^ jR w * I.fR w y * if Q.clR y = J then 1 else 0 := by
  have c2 : ∑ ζ : (dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1).X,
      (I.JR w *ᵥ I.fR w) ζ * psiJ (I.JR w) y ζ = I.fR w y := by
    refine (psiJ_value (I.JR w) (I.fR w) y).trans ?_
    rw [I.hJR w, I.hPR w]
  refine (chain_valueR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single J 1)
    (I.JR w *ᵥ I.fR w) (phiR Q) (psiJ (I.JR w)) 3 (jR w) y).trans ?_
  refine (congrArg (fun s => (∑ μ, (Pi.single J 1 : Cl → ℂ) μ * phiR Q y μ) ^ jR w * s) c2).trans ?_
  have e : ∑ μ, (Pi.single J 1 : Cl → ℂ) μ * phiR Q y μ = if Q.clR y = J then Q.β y else 0 := by
    rw [Fintype.sum_eq_single J (fun μ hμ => by simp [Pi.single_apply, hμ])]
    simp [phiR]
  rw [e]
  obtain ⟨k, hk⟩ : ∃ k, jR w = k + 1 := ⟨jR w - 1, by have := (W.jR_mem w).1; omega⟩
  rw [hk]
  split_ifs <;> simp

/-- The readout of a left weight on its vector `p_I^{⊗ j} ⊗ J f`: `α_x^j f(x) [ιx = I]`. -/
theorem valueL {h : ℕ} (W : WeightInputs F h) (w : WL)
    (x : Fin q) (J : Cl) :
    ∑ ζ, chainVecL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI J)
      (I.JL w *ᵥ I.fL w) 1 (jL w) ζ * chainFormL Q (phiL Q) (psiJ (I.JL w)) 1 (jL w) x ζ = Q.α x ^ jL w * I.fL w x * if Q.clL x = J then 1 else 0 := by
  haveI := I.hne
  have c2 : ∑ ζ : (dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)).X,
      (I.JL w *ᵥ I.fL w) ζ * psiJ (I.JL w) x ζ = I.fL w x := by
    refine (psiJ_value (I.JL w) (I.fL w) x).trans ?_
    rw [I.hJL w, I.hPL w]
  refine (chain_valueL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI J)
    (I.JL w *ᵥ I.fL w) (phiL Q) (psiJ (I.JL w)) 1 (jL w) x).trans ?_
  refine (congrArg (fun s => (∑ μ, Q.pI J μ * phiL Q x μ) ^ jL w * s) c2).trans ?_
  rw [phiL_pI]
  obtain ⟨k, hk⟩ : ∃ k, jL w = k + 1 := ⟨jL w - 1, by have := (W.jL_mem w).1; omega⟩
  rw [hk]
  split_ifs <;> simp

/-- **(E4)**. -/
theorem E4_holds : ∀ x y, ∑ μ, ∑ ν, classPowFormR Q I 1 y μ * classPowFormL Q I 1 x ν * boxE Q I (μ, ν) =
    blockMatrix D x y ^ 2 := by
  intro x y
  haveI := I.hne
  have hd := frameR_dual (N := NLt) Q e₀ (unit_e₀ _)
  have he := frameL_edge (N := NRt) Q e₀ (unit_e₀ _)
  exact edge_entrance I.system (Sum.inl true, true) (Sum.inl false, false) 1 (classScale Q)
    (frameR (N := NLt) Q e₀) (coframeR (N := NLt) Q e₀) hd (coframeL (N := NRt) Q e₀) (edgeVecL (N := NRt) Q e₀)
    (fun I J => star (Q.pI I J)) he Q.clL Q.clR Q.α Q.β (classFormR (N := NLt) Q e₀) (fun y => rfl)
    (classFormL (N := NRt) Q e₀) (fun x => rfl) (edge_square Q I.hC) x y

end Identities

theorem pin_real {I' : Type} [DecidableEq I'] (colour : I' ↪ Fin q ⊕ Fin q) :
    ∀ p i, star (physicalPinChart (singleHostNumbering colour) p i) = physicalPinChart (singleHostNumbering colour) p i := by
  intro p i
  simp only [physicalPinChart, Matrix.of_apply]
  split_ifs <;> simp

theorem classScale_ne [Nonempty (Fin q)] : classScale Q ≠ 0 :=
  div_ne_zero (sn_ne_zero' (ι := Fin q)) Q.st_ne_zero

theorem t_ne : (Q.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Q.t_pos.ne'

theorem fibL (Fn : Cl → ℂ) : ∑ x, Fn (Q.clL x) = (Q.t : ℂ) * ∑ I, Fn I := by
  rw [Q.sum_clL]; rfl

theorem fibR (Fn : Cl → ℂ) : ∑ y, Fn (Q.clR y) = (Q.t : ℂ) * ∑ J, Fn J := by
  rw [Q.sum_clR]; rfl


/-- **The system of Lemma 14.19 holds the weights** (Lemma 14.19): the class wires, their forms and the boxes
satisfy the entrance identities (E1)–(E4), and the boxes are realisable on the frames of the system. -/
def holdsWeights {h : ℕ} (W : WeightInputs F h) :
    HoldsWeights I.system (framing F) h I.fL jL I.fR jR where
  classL := classL Q I
  classR := classR Q I
  classL_ne j hj := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact List.cons_ne_nil _ _
  classR_ne j hj := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact List.cons_ne_nil _ _
  formL := classPowFormL Q I
  formR := classPowFormR Q I
  readWL w := some (Sum.inl w)
  readWR w := some (Sum.inl w)
  readWL_ne _ := List.cons_ne_nil _ _
  readWR_ne _ := List.cons_ne_nil _ _
  jL_mem := W.jL_mem
  jR_mem := W.jR_mem
  h_pos := W.h_pos
  splitL := splitL Q I h
  splitR := splitR Q I h
  boxWL := boxWL Q I I.fL
  boxWR := boxWR Q I I.fR
  boxE := boxE Q I
  real_splitL := by
    haveI := I.hne
    haveI : Nonempty (I.system.wt (Sum.inl false, false)).X := ⟨(Q.clL ⟨0, F.positive⟩, (0 : Fin I.rR))⟩
    obtain ⟨cR, hcR, hβR⟩ := baseVector_realisableC F.lcR I.NR F.projNR
    obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by have := W.h_pos; omega⟩
    have ha := bank_classLeg F.FW F.FNR (bank_leftToSquare D F.positive F.lc Q) hβR
    have hb := bank_dualLeg F.lc (pin_real _) (prodC F.FW F.FNR) ha
    have hn := neutral_fan (D := D) false m (by rw [← hm]; exact W.divL)
    intro j hj hj'
    exact realSplit_field I.system (framing F) (Sum.inl false, false) ⟨Sum.inl, Sum.inl_injective⟩ false
      (Matrix.of fun (p : Cl × Fin I.rR) (y : Fin q) =>
        (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) p.1 y * (cR * e₀ p.2))
      ((Matrix.of fun (p : Cl × Fin I.rR) (y : Fin q) =>
        (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) p.1 y * (cR * e₀ p.2)).map star) ha hb h m hm hn
      (classScale Q) classScale_ne
      (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (frameL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀)
      Q.clL Q.α (sn (ι := Fin q) * cR) (sn (ι := Fin q) * star cR) (Q.t : ℂ)
      (mul_ne_zero (sn_ne_zero' (ι := Fin q)) hcR) (mul_ne_zero (sn_ne_zero' (ι := Fin q)) (star_ne_zero.mpr hcR))
      t_ne (fun μ y => legL_b (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀ cR μ y)
      (fun ξ y => legL_a (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀ cR ξ y) Q.α_unit W.hh.1 fibL j hj hj' _ _ _
  real_splitR := by
    haveI := I.hne
    haveI : Nonempty (I.system.wt (Sum.inl true, true)).X := ⟨(Q.clL ⟨0, F.positive⟩, (0 : Fin I.rL))⟩
    obtain ⟨cL, hc_l, hβL⟩ := baseVector_realisableC F.lc I.NL F.projNL
    obtain ⟨m, hm⟩ : ∃ m, h = m + 1 := ⟨h - 1, by have := W.h_pos; omega⟩
    have hB0 := bank_classLeg F.FW F.FNL (bank_toSquare D F.positive F.lc Q) hβL
    have ha := bank_dualLeg F.lc (pin_real _) (prodC F.FW F.FNL) hB0
    have hb := bank_toDualDual (prodC F.FW F.FNL) hB0
    have hn := neutral_fan' (D := D) true m (by rw [← hm]; exact W.divR)
    intro j hj hj'
    exact realSplit_field I.system (framing F) (Sum.inl true, true) (FieldReaderCycle.rightCarryColour q q) true
      ((Matrix.of fun (p : Cl × Fin I.rL) (y : Fin q) => Q.eWᴴ p.1 y * (cL * e₀ p.2)).map star)
      (Matrix.of fun (p : Cl × Fin I.rL) (y : Fin q) => Q.eWᴴ p.1 y * (cL * e₀ p.2)) ha hb h m hm hn
      1 one_ne_zero (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) (coframeR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) Q.clR Q.β (star cL * Q.st⁻¹) (cL * Q.st⁻¹) (Q.t : ℂ)
      (mul_ne_zero (star_ne_zero.mpr hc_l) (inv_ne_zero Q.st_ne_zero)) (mul_ne_zero hc_l (inv_ne_zero Q.st_ne_zero))
      t_ne (fun μ y => legR_b (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀ cL μ y) (fun ξ y => legR_a (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀ cL ξ y) Q.β_unit W.hh.2 fibR
      j hj hj' _ _ _
  real_boxWL := by
    haveI := I.hne
    intro w
    obtain ⟨cR, hcR, hβR⟩ := baseVector_realisableC F.lcR I.NR F.projNR
    obtain ⟨cJ, hcJ, hJ⟩ := JfL F W w
    obtain ⟨m, hm⟩ : ∃ m, jL w = m + 1 := ⟨jL w - 1, by have := (W.jL_mem w).1; omega⟩
    have ha := bank_classLeg F.FW F.FNR (bank_leftToSquare D F.positive F.lc Q) hβR
    have hb := bank_dualLeg F.lc (pin_real _) (prodC F.FW F.FNR) ha
    have hK := bank_chainKL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q F.FW (F.FML w) (bank_leftToSquare D F.positive F.lc Q)
      (τ := cJ • (I.JL w *ᵥ I.fL w)) hJ 1 (jL w)
    have hK' : ∀ (ζ : (chainL Q 1 (jL w) (dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1))).X) (y : Fin q),
        chainKL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) (cJ • (I.JL w *ᵥ I.fL w)) 1 (jL w) ζ (dgK y (jL w)) =
          ((sn (ι := Fin q) * star (Q.α y)) ^ jL w * cJ) *
            chainVecL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI (Q.clL y)) (I.JL w *ᵥ I.fL w) 1 (jL w) ζ := fun ζ y => by
      have e1 := chainK_valueL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) (cJ • (I.JL w *ᵥ I.fL w))
        (sn (ι := Fin q)) (fun y => star (Q.α y)) Q.clL (fun I => Q.pI I) (fun J y => chainLegL Q J y) y 1 (jL w) ζ
      have e2 := chainVecL_smul (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI (Q.clL y)) (I.JL w *ᵥ I.fL w) cJ 1 (jL w) ζ
      rw [e1]
      refine (congrArg (fun s => (sn (ι := Fin q) * star (Q.α y)) ^ jL w * s) e2).trans ?_
      ring
    exact realisable_weightBox_of I.system (framing F) (Sum.inl false, false) ⟨Sum.inl, Sum.inl_injective⟩ false
      ((Matrix.of fun (p : Cl × Fin I.rR) (y : Fin q) =>
        (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) p.1 y * (cR * e₀ p.2)).map star) hb (jL w) m hm
      (I.system.wire (I.system.stringL (some (Sum.inl w))))
      ((framing F).stringFrame (I.system.stringL (some (Sum.inl w))) (List.cons_ne_nil _ _))
      (chartK (physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))) (jL w))
      (fun y => dgK y (jL w)) (chartK_colour _ · (jL w))
      (fun x hx z => chartK_out' _ x hx (W.jL_mem w).1 z)
      (chainKL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.eWᴴ * (pw (blockMatrix D) 2)ᴴ) (cJ • (I.JL w *ᵥ I.fL w)) 1 (jL w)) hK
      (neutral_balanced (D := D) false m 2) (classScale Q) classScale_ne (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) Q.clL Q.α
      (fun y => (sn (ι := Fin q) * star (Q.α y)) ^ jL w * cJ) (sn (ι := Fin q) * star cR)
      (sn (ι := Fin q) ^ jL w * cJ) (Q.t : ℂ)
      (mul_ne_zero (sn_ne_zero' (ι := Fin q)) (star_ne_zero.mpr hcR))
      (mul_ne_zero (pow_ne_zero _ (sn_ne_zero' (ι := Fin q))) hcJ) t_ne
      (fun J => chainVecL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI J) (I.JL w *ᵥ I.fL w) 1 (jL w))
      (fun μ y => legL_b (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀ cR μ y) hK'
      (fun y => by
        have u := Q.α_unit y
        rw [← mul_assoc, ← mul_pow, show Q.α y * (sn (ι := Fin q) * star (Q.α y)) = sn (ι := Fin q) by
          linear_combination sn (ι := Fin q) * u])
      fibL _
  real_boxWR := by
    haveI := I.hne
    intro w
    obtain ⟨cL, hc_l, hβL⟩ := baseVector_realisableC F.lc I.NL F.projNL
    obtain ⟨cJ, hcJ, hJ⟩ := JfR F W w
    obtain ⟨m, hm⟩ : ∃ m, jR w = m + 1 := ⟨jR w - 1, by have := (W.jR_mem w).1; omega⟩
    have hB0 := bank_classLeg F.FW F.FNL (bank_toSquare D F.positive F.lc Q) hβL
    have hb := bank_toDualDual (prodC F.FW F.FNL) hB0
    have hc := bank_dualLeg F.lc (pin_real _) F.FW (bank_toSquare D F.positive F.lc Q)
    have hK := bank_chainKR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q F.FW (F.FMR w) hc (τ := cJ • (I.JR w *ᵥ I.fR w)) hJ 3 (jR w)
    have hK' : ∀ (ζ : (chainR Q 3 (jR w) (dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1)).X) (y : Fin q),
        chainKR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q ((Q.eWᴴ).map star) (cJ • (I.JR w *ᵥ I.fR w)) 3 (jR w) ζ (dgK y (jR w)) =
          ((Q.st⁻¹ * star (Q.β y)) ^ jR w * cJ) *
            chainVecR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single (Q.clR y) 1) (I.JR w *ᵥ I.fR w) 3 (jR w) ζ := fun ζ y => by
      have e1 := chainK_valueR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q ((Q.eWᴴ).map star) (cJ • (I.JR w *ᵥ I.fR w)) Q.st⁻¹ (fun y => star (Q.β y))
        Q.clR (fun I => Pi.single I 1) (fun J y => chainLegR Q J y) y 3 (jR w) ζ
      have e2 := chainVecR_smul (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single (Q.clR y) 1) (I.JR w *ᵥ I.fR w) cJ 3 (jR w) ζ
      rw [e1]
      refine (congrArg (fun s => (Q.st⁻¹ * star (Q.β y)) ^ jR w * s) e2).trans ?_
      ring
    exact realisable_weightBox_of I.system (framing F) (Sum.inl true, true) (FieldReaderCycle.rightCarryColour q q) true
      (Matrix.of fun (p : Cl × Fin I.rL) (y : Fin q) => Q.eWᴴ p.1 y * (cL * e₀ p.2)) hb (jR w) m hm
      (I.system.wire (I.system.stringR (some (Sum.inl w))))
      ((framing F).stringFrame (I.system.stringR (some (Sum.inl w))) (List.cons_ne_nil _ _))
      (chartK (physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q))) (jR w))
      (fun y => dgK y (jR w)) (chartK_colour _ · (jR w))
      (fun x hx z => chartK_out' _ x hx (W.jR_mem w).1 z)
      (chainKR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q ((Q.eWᴴ).map star) (cJ • (I.JR w *ᵥ I.fR w)) 3 (jR w)) hK
      (neutral_balanced' (D := D) true m (-2)) 1 one_ne_zero (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) Q.clR Q.β
      (fun y => (Q.st⁻¹ * star (Q.β y)) ^ jR w * cJ) (cL * Q.st⁻¹) (Q.st⁻¹ ^ jR w * cJ) (Q.t : ℂ)
      (mul_ne_zero hc_l (inv_ne_zero Q.st_ne_zero)) (mul_ne_zero (pow_ne_zero _ (inv_ne_zero Q.st_ne_zero)) hcJ) t_ne
      (fun J => chainVecR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single J 1) (I.JR w *ᵥ I.fR w) 3 (jR w))
      (fun μ y => legR_b (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀ cL μ y) hK'
      (fun y => by
        have u := Q.β_unit y
        rw [← mul_assoc, ← mul_pow, show Q.β y * (Q.st⁻¹ * star (Q.β y)) = Q.st⁻¹ by
          linear_combination Q.st⁻¹ * u])
      fibR _
  real_boxE := by
    haveI := I.hne
    haveI : Nonempty Cl := ⟨Q.clL ⟨0, F.positive⟩⟩
    obtain ⟨cL, hc_l, hβL⟩ := baseVector_realisableC F.lc I.NL F.projNL
    obtain ⟨cR, hcR, hβR⟩ := baseVector_realisableC F.lcR I.NR F.projNR
    exact realisable_edgeBox (NL := dispType I.NL (blockMatrix D) (-1) 1) (NR := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q F.lc F.FW F.FNL F.FNR e₀ e₀ ⟨cL, hc_l, hβL⟩ ⟨cR, hcR, hβR⟩
  E1L := E1L_holds F W
  E1R := E1R_holds F W
  E2L := by
    haveI := I.hne
    have hd := frameL_dual (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀ (unit_e₀ _)
    exact E2_field I.system (Sum.inl false, false) h (classScale Q)
      (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (frameL Q e₀) hd Q.clL Q.α W.hh.1
      (classFormL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (fun x => rfl)
  E2R := by
    have hd := frameR_dual (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀ (unit_e₀ _)
    exact E2_field I.system (Sum.inl true, true) h 1 (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀)
      (coframeR Q e₀) hd Q.clR Q.β W.hh.2 (classFormR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀)
      (fun y => rfl)
  E3L := by
    have hk : ∀ (w : WL) (x : Fin q) (J : Cl), ∑ ζ, chainVecL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1))
        Q (Q.pI J) (I.JL w *ᵥ I.fL w) 1 (jL w) ζ * chainFormL Q (phiL Q) (psiJ (I.JL w)) 1 (jL w) x ζ =
        Q.α x ^ jL w * I.fL w x * if Q.clL x = J then 1 else 0 := fun w x J => valueL F W w x J
    have e := E3L_field I.system (Sum.inl false, false) (classScale Q)
      (coframeL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) Q.clL Q.α
      (classFormL (N := dispTypeR I.NR (blockMatrix D) 1 (-1)) Q e₀) (fun x => rfl) jL (fun w => some (Sum.inl w))
      (fun w J => chainVecL (top := dispTypeR (I.ML w) (blockMatrix D) (2 * jL w - 1) (-1)) Q (Q.pI J)
        (I.JL w *ᵥ I.fL w) 1 (jL w)) I.fL hk
    exact e
  E3R := by
    have hk : ∀ (w : WR) (y : Fin q) (J : Cl), ∑ ζ, chainVecR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1)
        Q (Pi.single J 1) (I.JR w *ᵥ I.fR w) 3 (jR w) ζ * chainFormR Q (phiR Q) (psiJ (I.JR w)) 3 (jR w) y ζ =
        Q.β y ^ jR w * I.fR w y * if Q.clR y = J then 1 else 0 := fun w y J => valueR F W w y J
    have e := E3R_field I.system (Sum.inl true, true) 1 (frameR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀)
      Q.clR Q.β (classFormR (N := dispType I.NL (blockMatrix D) (-1) 1) Q e₀) (fun y => rfl) jR
      (fun w => some (Sum.inl w))
      (fun w J => chainVecR (top := dispType (I.MR w) (blockMatrix D) (3 + 2 * jR w - 2) 1) Q (Pi.single J 1)
        (I.JR w *ᵥ I.fR w) 3 (jR w)) I.fR hk
    exact e
  E4 := E4_holds

end SymPlGH.Paper.StepsSystemHolds
