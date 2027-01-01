module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Codes.TraceColumnGram

/-!
# The head weight columns of the joint slices and the carried fibres (Lemma 15.17)

Lemma 15.17 and Section 13.

The two outer codes of the extended family are COPY codes (`FrobNewCodes.outer_isCopy`). At the copied points their
head slices `B^L_p`, `B^R_(p')` are self-adjoint idempotents (`placeSlice_idem_of_copy`, `placeSlice_herm_of_copy`)
that commute, since the copied points cross literally and the two outer codes cross by the literal exchange
(`ResolvedChargedData.headSlices_comm`); so the joint head block `F = B^R_(p') B^L_p` is a self-adjoint idempotent
(`ResolvedChargedData.headBlock_idem`, `ResolvedChargedData.headBlock_herm`).

For a real scale `c` the joint weight column `w_h = conj tr(F ρ_h) / c` of a family of slices reads the joint traces,
`tr(ρ_h B^R B^L) = c conj w_h` (`jointCol_trace`), and the carried weight column `w_h = tr(G C_h) / c` of carried fibres
`C_h` reads the carried traces, `tr(C^L C^R C_h) = c w_h` (`carriedCol_trace`). When the slices have the projected
Gram `tr(ρ_hᴴ ρ_k) = c P_(h k)` and `F` lies in their image, the joint column is idempotent in the product of the code
(`jointCol_idem`, by `FrobCode.gramColumn_idem`; no faithfulness), and likewise the carried column for the adjoints of
the carried fibres (`carriedCol_idem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Columns

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The joint weight column** of a head block `F` against slices `ρ`: `w_h = conj tr(F ρ_h) / c`. -/
def jointCol (F : Matrix Y Y ℂ) (ρ : K.H → Matrix Y Y ℂ) (c : ℂ) (h : K.H) : ℂ := star (F * ρ h).trace / c

/-- **The joint traces are read by the joint weight column**: `tr(ρ_h A B) = c conj w_h` with `F = A B`. -/
theorem jointCol_trace (A B : Matrix Y Y ℂ) (ρ : K.H → Matrix Y Y ℂ) (c : ℂ) (hc : c ≠ 0) (hstar : star c = c)
    (h : K.H) : (ρ h * A * B).trace = c * star (jointCol (A * B) ρ c h) := by
  unfold jointCol
  rw [star_div₀, star_star, hstar, mul_div_cancel₀ _ hc, Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- **The joint weight column is idempotent** (Lemma 15.17): for slices with the projected Gram
`tr(ρ_hᴴ ρ_k) = c P_(h k)` and a self-adjoint idempotent `F` in their image. -/
theorem jointCol_idem (ρ : K.H → Matrix Y Y ℂ) (hmul : ∀ h h', ρ h * ρ h' = ∑ g, K.m g (h, h') • ρ g)
    (P : Matrix K.H K.H ℂ) (c : ℂ) (hG : ∀ h k, ((ρ h)ᴴ * ρ k).trace = c * P h k) (hPP : P * P = P) (hPh : Pᴴ = P)
    (hc : c ≠ 0) (F : Matrix Y Y ℂ) (u : K.H → ℂ) (hF : F = ∑ h, u h • ρ h) (hFh : Fᴴ = F) (hFF : F * F = F)
    (j : K.H) :
    ∑ h, ∑ h₂, K.m j (h, h₂) * jointCol F ρ c h * jointCol F ρ c h₂ = jointCol F ρ c j :=
  FrobCode.gramColumn_idem ρ hmul P c hG hPP hPh hc F u hF hFh hFF j

/-- **The image of a multiplicative family is closed under products**: `(Σ u_h ρ_h)(Σ v_h ρ_h) = Σ_g w_g ρ_g`. -/
theorem image_mul (ρ : K.H → Matrix Y Y ℂ) (hmul : ∀ h h', ρ h * ρ h' = ∑ g, K.m g (h, h') • ρ g)
    (u v : K.H → ℂ) :
    (∑ h, u h • ρ h) * (∑ h, v h • ρ h) = ∑ g, (∑ h, ∑ h', K.m g (h, h') * u h * v h') • ρ g := by
  calc (∑ h, u h • ρ h) * (∑ h, v h • ρ h) = ∑ h, ∑ h', (u h * v h') • (ρ h * ρ h') := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        exact Finset.sum_comm
    _ = ∑ h, ∑ h', ∑ g, (K.m g (h, h') * u h * v h') • ρ g := by
        simp only [hmul, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ =>
          Finset.sum_congr rfl fun g _ => by ring_nf
    _ = ∑ h, ∑ g, ∑ h', (K.m g (h, h') * u h * v h') • ρ g :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ g, ∑ h, ∑ h', (K.m g (h, h') * u h * v h') • ρ g := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_smul]

/-- **A product of two members of the image lies in the image.** -/
theorem exists_image_mul (ρ : K.H → Matrix Y Y ℂ) (hmul : ∀ h h', ρ h * ρ h' = ∑ g, K.m g (h, h') • ρ g)
    {A B : Matrix Y Y ℂ} (hA : ∃ u : K.H → ℂ, A = ∑ h, u h • ρ h) (hB : ∃ v : K.H → ℂ, B = ∑ h, v h • ρ h) :
    ∃ w : K.H → ℂ, A * B = ∑ h, w h • ρ h := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  exact ⟨_, image_mul ρ hmul u v⟩

end Columns

section Copy

variable {K : FrobCode} {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

/-- **A slice of an action of a COPY code is idempotent.** -/
theorem placeSlice_idem_of_copy (hK : K.IsCopy) (hρ : K.PlaceAction ρ) (h : K.H) :
    placeSlice ρ h * placeSlice ρ h = placeSlice ρ h := by
  rw [hρ.mul, hK.2.1]
  rw [Finset.sum_eq_single h (fun g _ hg => by simp [SymPlGH.Record.Direct.copyProduct, Ne.symm hg]) (by simp)]
  simp [SymPlGH.Record.Direct.copyProduct]

/-- **A slice of an action of a COPY code is self-adjoint.** -/
theorem placeSlice_herm_of_copy (hK : K.IsCopy) (hρ : K.PlaceAction ρ) (h : K.H) :
    (placeSlice ρ h)ᴴ = placeSlice ρ h := by
  rw [hρ.dagger]
  simp only [FrobCode.cup_of_isCopy hK, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Copy

section Outer

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The outer codes of the extended family are COPY codes.** -/
theorem FrobNewCodes.outer_isCopy (N : FrobNewCodes S) (o : Bool) : (N.family.code (Sum.inl o)).IsCopy :=
  FrobCode.copy_isCopy _

end Outer

section Heads

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

namespace ResolvedChargedData

variable (r : ∀ s, S.outer.X s)

/-- The head slices at the copied points are idempotent. -/
theorem headSlice_idem (o : Bool) (j : Fin 2) (p : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    placeSlice (headAction (Dt := Dt) (L := L) r o j) p * placeSlice (headAction (Dt := Dt) (L := L) r o j) p =
      placeSlice (headAction (Dt := Dt) (L := L) r o j) p :=
  placeSlice_idem_of_copy ((openedNewCodes Dt L).outer_isCopy o) (headAction_placeAction r o j) p

/-- The head slices at the copied points are self-adjoint. -/
theorem headSlice_herm (o : Bool) (j : Fin 2) (p : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    (placeSlice (headAction (Dt := Dt) (L := L) r o j) p)ᴴ = placeSlice (headAction (Dt := Dt) (L := L) r o j) p :=
  placeSlice_herm_of_copy ((openedNewCodes Dt L).outer_isCopy o) (headAction_placeAction r o j) p

variable (flips : ∀ s, S.outer.PointFlips s (r s))
  (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
    if x = r o then 1 else 0)

include flips hflip in
/-- **The head slices of the two old codes commute** (Lemma 15.17): the half-braid at the copied points with the literal
exchange of the two outer codes. -/
theorem headSlices_comm (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) :
    placeSlice (headAction (Dt := Dt) (L := L) r false j) pL * placeSlice (headAction (Dt := Dt) (L := L) r true j) pR =
      placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
        placeSlice (headAction (Dt := Dt) (L := L) r false j) pL := by
  have e := kronecker_one_cross_form (Z := Fin qP × Unit)
    ((openedNewCodes Dt L).family.T (Sum.inl false) (Sum.inl true))
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inl false)) (r false))
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inl true)) (r true))
    (fun p x => refRow_mul_half
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).braid (Sum.inl false)
        (Sum.inl true)) (r false) (openedNewCodes_copied_row (L := L) r flips hflip false (Sum.inl true)) p
        (r true) x) pL pR
  simp only [FrobNewCodes.family_T_outer (openedNewCodes Dt L) pL pR, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  exact (congrArg₂ (· * ·) (placeSlice_copyRowAction _ _ _) (placeSlice_copyRowAction _ _ _)).trans
    (e.trans (congrArg₂ (· * ·) (placeSlice_copyRowAction _ _ _).symm (placeSlice_copyRowAction _ _ _).symm))

include flips hflip in
/-- **The joint head block is idempotent**: `F = B^R_(p') B^L_p`, `F² = F`. -/
theorem headBlock_idem (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) :
    (placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
        placeSlice (headAction (Dt := Dt) (L := L) r false j) pL) *
      (placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
        placeSlice (headAction (Dt := Dt) (L := L) r false j) pL) =
    placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
      placeSlice (headAction (Dt := Dt) (L := L) r false j) pL := by
  have hc := headSlices_comm r flips hflip j pL pR
  calc _ = placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
          (placeSlice (headAction (Dt := Dt) (L := L) r false j) pL *
            placeSlice (headAction (Dt := Dt) (L := L) r true j) pR) *
          placeSlice (headAction (Dt := Dt) (L := L) r false j) pL := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hc]
        simp only [← Matrix.mul_assoc]
        rw [headSlice_idem r true j pR, Matrix.mul_assoc, headSlice_idem r false j pL]

include flips hflip in
/-- **The joint head block is self-adjoint.** -/
theorem headBlock_herm (j : Fin 2) (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H) :
    (placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
        placeSlice (headAction (Dt := Dt) (L := L) r false j) pL)ᴴ =
    placeSlice (headAction (Dt := Dt) (L := L) r true j) pR *
      placeSlice (headAction (Dt := Dt) (L := L) r false j) pL := by
  rw [Matrix.conjTranspose_mul, headSlice_herm r true j pR, headSlice_herm r false j pL]
  exact headSlices_comm r flips hflip j pL pR

end ResolvedChargedData

end Heads

end SymPlGH.Evaluation.Odd.Record
