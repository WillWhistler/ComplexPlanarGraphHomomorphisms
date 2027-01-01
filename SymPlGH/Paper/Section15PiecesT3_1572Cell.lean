module

public import SymPlGH.Paper.Section15PiecesT3_1572CellInputs
public import SymPlGH.Paper.Section15PiecesT3_1572Statement
public import SymPlGH.Paper.Section15Lemma1575Assembly

/-!
# Lemma 15.76 ((T3) insertion) at the cells

At a cell of the odd route (a place and a component of the unit), at the family of Lemma 15.67(a) with one numbering
adjoined, over `ℂ`.

* `t3Unit_exists_cell`: the unit of `𝖠₀` passing `Vᵛ V`;
* `arcSystemM_gapInputs_cell`: a system of labelled arcs cut by elements of `𝒞` is right- and left-linear and passed
  by the lift of every object of grade zero;
* `lemma_15_76_printed_of_family`: the family clauses of (T3) give (T3) as printed, for a string `T₁ T_I T₂` of
  the pieces of a string from `k₀` and a cut `e` under `k₀`.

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

/-- **The unit of `𝖠₀` at a cell** (Lemma 15.76, the proof): `∑ u_l B_l = 1`, and `u` passes `Vᵛ V` unchanged. -/
theorem t3Unit_exists_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ} (hpc : IsPlace Yc.M bundleSort pc) :
    ∃ u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ,
      (∀ (y y'' : strType q₀ [false, true])
          (l'' : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L),
        ∑ l, u l * bundlePassB Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
          (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) [false, true]
            (y, l'') (l, y'') = if y = y'' then u l'' else 0) ∧
      ∑ l, u l • chartSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc l = 1 :=
  t3Unit_exists Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc

/-- **A system of labelled arcs at a cell** (Lemma 15.76, (15.arcpass)): cut by elements of `𝒞`, it is right- and
left-linear and the lift of every object of grade zero passes it. -/
theorem arcSystemM_gapInputs_cell {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k) (O : OuterOpening (shoreFamily Yc.M))
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ z, Sc z → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O z)
    {Ms : List (Cs.X pieceSort)} {a}
    (ha : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive
        Yc.d.conjMirror Yc.lxfer hpc))
      (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc
      (frobRegAlg Rs) Ms a) :
    RightLinStr (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
        Yc.lxfer hpc)) (frobRegAlg Rs) (A := Ms) (B := []) a ∧
      LeftLinStr (frobRegAlg Rs) (A := Ms) (B := []) a ∧
      ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc
        (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs
        (A := Ms) (B := []) a :=
  arcSystemM_printed_gapInputs Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs O
    hSc ha

/-- **Lemma 15.76 ((T3) insertion) as printed, from the family clauses**: let `T = T₁ T_I T₂` be the string of the
pieces of strings `Lw₁`, `Lw_I`, `Lw₂`, `e` a cut under `k₀`, and `a` a system of labelled arcs on `T_I`, cut by
elements of `𝒞`, fixed by the pieces of `T_I`, with `a^* a = ϰ` times a cut `ẽ` under the projection reached after
`T₁`, where `(L_e ⊗ 1) T₁ = T₁ (right action of ẽ)`, `z` the vector at `ẽ` of `E_arc = ϰ⁻¹ a a^*`, and `x′` a vector
whose insertion into the unit of `T₁ T₂` gives the chart of `T` times the placed `E_arc`. Then (i) the lift of every
object of grade zero passes `a` unchanged ((15.arcpass)); (ii) for every vector `x` of `T₁ T₂` at `e`,
`ins(ch(x)) = ϰ ch(x″)`, `x″` the vector `x` with `x′` inserted in the gap; (iii) in signed coordinates `K` at `e`,
the column of `x″` is `1 ⊗ φ ⊗ 1` applied to the column of `x`, `φ` the column of `x′` in the coordinates carried
along `T₁`. -/
theorem lemma_15_76_printed_of_family (hper : 2 < period) {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc)
    {Cs : (jointFamily Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).Coords} {k : ℕ} (Rs : Cs.FrameResolution k)
    (O : OuterOpening (shoreFamily Yc.M))
    {u : (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc).L → ℂ}
    (hF : Lemma1576Family Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc hper Rs (u := u) O)
    (Lw₁ LwI Lw₂ : List (Cs.X pieceSort × (Fin k → ℂ))) {k₀ : Fin k → ℂ}
    {Sc : (Fin k → ℂ) → Prop}
    (hSc : ∀ w, Sc w → InNumberedC Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O w)
    {a : Matrix (Fin k × strType q₀ (doubledWord (LwI.map Prod.fst).length)) (Fin k × strType q₀ (doubledWord 0)) ℂ}
    (ha : ArcSystemM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs) Sc (frobRegAlg Rs)
      (LwI.map Prod.fst) a)
    (hfix : pieceString Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs (LwI.map Prod.fst) * a = a)
    {κ : ℂ} (hκ : κ ≠ 0) {e et : Fin k → ℂ}
    (he : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O k₀ e)
    (het : IsNumberedCutUnder Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O
      (CutAlgebra.stringEnd k₀ (Lw₁.map fun p => (pieceProj Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs p.1, p.2))) et)
    (haa : aᴴ * a = κ • (leftMulR (frobRegAlg Rs) et ⊗ₖ
      (1 : Matrix (strType q₀ (doubledWord 0)) (strType q₀ (doubledWord 0)) ℂ)))
    {z : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc (LwI.map Prod.fst).length) → ℂ}
    (hz : pieceStringChart Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc Rs et (LwI.map Prod.fst) z = κ⁻¹ • (a * aᴴ))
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
    ArcPassLift Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs (A := (LwI.map Prod.fst)) (B := []) a ∧
    (∀ x : liftL Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc k (zeroWord Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc ((Lw₁.map Prod.fst) ++ (Lw₂.map Prod.fst)).length) → ℂ,
      insM (Rs.carrierPass (doubledCarrier Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer hpc)) (Lw₁.map Prod.fst) (LwI.map Prod.fst) (Lw₂.map Prod.fst) a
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
  hF hSc ha hfix hκ ⟨he.1.1, he.2.2.1, he.2.1⟩
    ((inNumberedC_algebra Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror Yc.lxfer
      (partCFamily Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) Rs O).2.2.2.2.2.2.2 e he.1
      (zeroAlgPairBundle Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc)).symm
    ⟨het.1.1, het.2.2.1, het.2.1⟩ haa hz (Lw₁.map Prod.fst) (Lw₂.map Prod.fst) x' hrun hT

end SymPlGH.Paper.Section15Steps
