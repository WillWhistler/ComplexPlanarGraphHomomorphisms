module

public import SymPlGH.Paper.Section15PiecesT3_1572Cell
public import SymPlGH.Paper.Section15PiecesT3_1572Lemma

/-!
# Lemma 15.76 ((T3) insertion) at the cells, from the inputs

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`, from the product of the chart of `ι x` with the placed projection of the arcs
(`InsertProductTarget`) and the passage of that projection by the words (`ArcProjPass`).

* `lemma_15_76_printedFamily_of_inputs`: **Lemma 15.76**, the clauses (i), (ii) and (iii) at every unit `u` of `𝖠₀`;
* `lemma_15_76_printedFamily_exists_of_inputs`: the same at a unit of `𝖠₀`, which exists;
* `lemma_15_76_printed_at_cells_of_inputs`: **Lemma 15.76** as printed, for a string `T₁ T_I T₂` from `k₀` and a cut
  under `k₀`.

Paper: Lemma 15.76.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

open SymPlGH.Paper.Section15 SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

/-- **Lemma 15.76 ((T3) insertion)** at a cell, the lifts taken at all places: for every unit `u` of `𝖠₀`
(`∑ u_l B_l = 1`, `u` passing `Vᵛ V` unchanged), a system of labelled arcs `a` on `T_I`, cut by elements of `𝒞`,
fixed by the pieces of `T_I`, with `a^* a = ϰ` times the cut `ẽ` reached after `T₁`, and `z` the vector at `ẽ` of
`E_arc = ϰ⁻¹ a a^*`: (i) the lift of every object of grade zero passes `a` unchanged ((15.arcpass)); (ii) the
insertion of the arcs multiplies the chart of a vector of `T₁ T₂` into `ϰ` times the chart of the inserted vector;
(iii) in signed coordinates the column of the inserted vector is `1 ⊗ φ ⊗ 1` applied to the column of the vector. -/
theorem lemma_15_76_printedFamily_of_inputs (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
    {u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ}
    (hu : ∀ (y y'' : strType q₀ [false, true]) (l'' : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L),
      ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) [false, true] (y, l'') (l, y'') =
        if y = y'' then u l'' else 0)
    (hB : ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1) 
    (hP : ∀ u, InsertProductTarget Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (u := u)) (hEP : ArcProjPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O):
    Lemma1576Family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (u := u) O :=
  lemma_15_76_of_pieceInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs hu hB O (hP u) (hEP)

/-- **Lemma 15.76 ((T3) insertion)** at a cell, at a unit of `𝖠₀`: there is a unit `u` of `𝖠₀` (`∑ u_l B_l = 1`, `u`
passing `Vᵛ V` unchanged) at which the clauses (i), (ii) and (iii) of `lemma_15_76_printedFamily_of_inputs` hold. -/
theorem lemma_15_76_printedFamily_exists_of_inputs
    (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) 
    (hP : ∀ u, InsertProductTarget Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (u := u)) (hEP : ArcProjPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O):
    ∃ u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ,
      (∀ (y y'' : strType q₀ [false, true]) (l'' : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L),
        ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) [false, true] (y, l'') (l, y'') =
          if y = y'' then u l'' else 0) ∧
      ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1 ∧
      Lemma1576Family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (u := u) O := by
  obtain ⟨u, hu, hB⟩ := t3Unit_exists_cell Yc hpc
  exact ⟨u, hu, hB, lemma_15_76_printedFamily_of_inputs Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL hu hB hP hEP⟩

/-- **Lemma 15.76 ((T3) insertion)** at a cell, as printed: let `T = T₁ T_I T₂` be the string of the pieces of a
string `Lw = Lw₁ Lw_I Lw₂` running from a minimal realisable central projection `k₀`, `u` a unit of `𝖠₀`, `e` a cut
under `k₀`, and `arc` a system of labelled arcs on `T_I`, cut by elements of `𝒞`, fixed by the pieces of `T_I`, with
`arc^* arc = ϰ` times a cut `ẽ` under the projection reached after `T₁`, where `(L_e ⊗ 1) T₁ = T₁ (right action of
ẽ)`, `z` the vector at `ẽ` of `E_arc = ϰ⁻¹ arc arc^*`, and `x′` a vector whose insertion into the unit of `T₁ T₂`
gives the chart of `T` times the placed `E_arc`. Then (i) the lift of every object of grade zero passes `arc`
unchanged ((15.arcpass)); (ii) for every vector `x` of `T₁ T₂` at `e`, `ins(ch(x)) = ϰ ch(x″)`, `x″` the vector `x`
with `x′` inserted in the gap; (iii) in signed coordinates `K` at `e`, the column of `x″` is `1 ⊗ φ ⊗ 1` applied to
the column of `x`, `φ` the column of `x′` in the coordinates carried along `T₁`. -/
theorem lemma_15_76_printed_at_cells_of_inputs
    (L : CrossLaws (cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)))
    (a : Fin (centreCutBlocks (FineCut.centreCutCopiesAt Yc.jFineCut)).r)
    {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    (Lw : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    (hk₀ : MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs k₀)
    (hL : (printedCuts Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs).StringRuns (MinimalRealisableCentralProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs) k₀
      (Lw.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2)))
    {u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ}
    (hu : ∀ (y y'' : strType q₀ [false, true]) (l'' : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L),
      ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) [false, true] (y, l'') (l, y'') =
        if y = y'' then u l'' else 0)
    (hB : ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1) 
    (hP : ∀ u, InsertProductTarget Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (u := u)) (hEP : ArcProjPass Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O)
    (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))) (hsplit : Lw = Lw₁ ++ (LwI ++ Lw₂))
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w)
    {arc : Matrix (Fin k × strType q₀ (doubledWord (LwI.map Prod.fst).length)) (Fin k × strType q₀ (doubledWord 0)) ℂ}
    (ha : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs)
      (LwI.map Prod.fst) arc)
    (hfix : pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (LwI.map Prod.fst) * arc = arc)
    {κ : ℂ} (hκ : κ ≠ 0) {e et : Fin k → ℂ}
    (he : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e)
    (het : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
      (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) et)
    (haa : arcᴴ * arc = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ
      (1 : Matrix (strType q₀ (doubledWord 0)) (strType q₀ (doubledWord 0)) ℂ)))
    {z : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (LwI.map Prod.fst).length) → ℂ}
    (hz : pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et (LwI.map Prod.fst) z = κ⁻¹ • (arc * arcᴴ))
    (x' : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (LwI.map Prod.fst).length) → ℂ)
    (hrun : (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord (Lw₁.map Prod.fst).length))
        (strType q₀ (doubledWord (Lw₁.map Prod.fst).length)) ℂ)) * pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) =
      pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) * numRightString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst).length et)
    (hT : pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst)))
        (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst)
          (chartPure (frobRegAlg Rs).unit (stringUnitVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc u ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length)) x') =
      (leftMulR (frobRegAlg Rs) e ⊗ₖ (1 : Matrix (strType q₀ (doubledWord ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length))
          (strType q₀ (doubledWord ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length)) ℂ)) *
        pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))) *
        placeBetween (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (Lw₁.map Prod.fst) (LwI.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst)
          (pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et (LwI.map Prod.fst) z)) :
    ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs (A := (LwI.map Prod.fst)) (B := []) arc ∧
    (∀ x : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) → ℂ,
      insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) arc
          (pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)) x) =
        κ • pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs e ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst)))
          (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) x x')) ∧
    (regAlgProd (frobRegAlg Rs) e e = e →
      (∀ U, wordRight Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs U e = wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs U e) →
      ∀ (K : CutSignedCoords (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e)),
      (∀ {X X' Y Y' : List (LiftObj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)}
        (f : Matrix (liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k X') (liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k X) ℂ) (g : Matrix (liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k Y') (liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k Y) ℂ),
        f ∈ (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e).maps X X' →
        g ∈ (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e).maps Y Y' →
        liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs f g ∈ (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e).maps (X ++ Y) (X' ++ Y')) →
      ∀ (x : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) → ℂ)
        (φ : Matrix (K.S (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (LwI.map Prod.fst).length)) (K.S []) ℂ),
      CarriedColumn Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) x' φ →
      vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x ∈ (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e).maps [] (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) →
      IsWordLiftMap Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x') →
      liftWordProd Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (wordLeft Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (Lw₁.map Prod.fst).length) e) (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x') ∈
        (cutLiftCalc Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs e).maps (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (Lw₁.map Prod.fst).length ++ [])
          (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (Lw₁.map Prod.fst).length ++ zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (LwI.map Prod.fst).length) →
      K.ω [] (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ ((LwI.map Prod.fst) ++ (Lw₂.map Prod.fst))).length)
          (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ (insVec Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) x x')) =
        midCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs K (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) φ *
          K.ω [] (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) (vecCol Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs _ x)) :=

  lemma_15_76_printed_of_family Yc hper hpc Rs O
    (lemma_15_76_printedFamily_of_inputs Yc hper Hg Hz comp kc Dd L a hpc Rs O Lw hk₀ hL hu hB hP hEP) Lw₁ LwI Lw₂
    hSc ha hfix hκ he het haa hz x' hrun hT

end SymPlGH.Paper.Section15Steps
