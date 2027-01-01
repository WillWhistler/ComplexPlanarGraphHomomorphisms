module

public import SymPlGH.Paper.Section13LabelWireLabels
public import SymPlGH.Paper.Section13PrintedBRigidity

/-!
# Corollary 13.8 with its uniqueness clause

`FramedProductData.labelWire_labelsPass_unique`: the passage of a label wire `V` (closed under
conjugation) through a wire `X` with zero currents, applied to both factors of `V ⊗ V`, restricts to
a passage `f` of the label wire of `V` through `X`, and the basis vector of the label whose projection
fixes `1` passes unchanged. When `X` is a label wire, the passage of `V` carrying its vector `1`
across, and there are finitely many lines at four legs of the label wire, `f` is the only realisable
passage of the label wire through `X` (between label wires) for which that vector passes unchanged
(Lemma 13.12).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Structural
  SymPlGH.Paper.LabelWireLabels SymPlGH.Paper.LabelWirePasses SymPlGH.TwoSorted.LabelWireRigidity
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)

section Blocks

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Blocks that fix the vector `1` of `X` give the second unit law. -/
theorem probeUnits_of_blocks {C : Matrix (X × Z) (Z × X) ℂ} (blocks : CheckerboardBlockProjections C)
    (ones : ∀ k i, passageBlock C k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) :
    ProbeExchangeUnits C := by
  constructor
  · intro u v b
    have h := congrFun (congrFun (blocks.rowSum v) u) b
    simpa [Matrix.sum_apply, passageBlock, Matrix.one_apply] using h
  · intro u v a
    have h := congrFun (ones v a) u
    by_cases e : v = a
    · subst e; simpa [Matrix.mulVec, dotProduct, passageBlock] using h
    · simpa [Matrix.mulVec, dotProduct, passageBlock, e] using h

/-- A block at the root equal to the identity carries `e_root ⊗ e_b` to `e_b ⊗ e_root`. -/
theorem mulVec_single_of_rootBlock {C : Matrix (X × Z) (Z × X) ℂ} (root : Z)
    (h : ∀ k, passageBlock C k root = if k = root then 1 else 0) (b : X) :
    C *ᵥ Pi.single (root, b) 1 = Pi.single (b, root) 1 := by
  funext ⟨y, k⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e := congrFun (congrFun (h k) y) b
  change passageBlock C k root y b = _
  rw [e]
  by_cases hk : k = root
  · subst hk
    by_cases hy : y = b
    · subst hy; simp
    · simp [Matrix.one_apply_ne hy, Pi.single_apply, hy]
  · simp [hk, Pi.single_apply]

end Blocks

section Restrict

variable {X : Type} [Fintype X] [DecidableEq X] {E : Matrix (I × I) (I × I) ℂ}

/-- If the passage of `V` carries the vector `1` of `X` across, so does its restriction to the
atoms. -/
theorem restrictToAtoms_ones (D : SplitExpectationModel I E) (root : Fin D.blockCount)
    (bIso : (D.uniformAtomChart root)ᴴ * D.uniformAtomChart root = 1)
    (Wop : Matrix (X × I) (I × X) ℂ)
    (wOnes : ∀ k i, passageBlock Wop k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) (k a : Fin D.blockCount) :
    passageBlock (restrictToAtoms D root (successiveCablePassage Wop Wop)) k a *ᵥ (1 : X → ℂ) =
      if k = a then 1 else 0 := by
  let B := D.uniformAtomChart root
  let T := successiveCablePassage Wop Wop
  have key (p q : I × I) : passageBlock T p q *ᵥ (1 : X → ℂ) = if p = q then 1 else 0 := by
    rw [show passageBlock T p q = passageBlock Wop p.1 q.1 * passageBlock Wop p.2 q.2 from rfl,
      ← Matrix.mulVec_mulVec, wOnes p.2 q.2]
    by_cases h2 : p.2 = q.2
    · by_cases h1 : p.1 = q.1
      · simp [h1, h2, wOnes, Prod.ext_iff]
      · simp [h1, h2, wOnes, Prod.ext_iff]
    · simp [h2, Prod.ext_iff]
  have s1 : (B ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ (fun q : Fin D.blockCount × X => if q.1 = a then 1 else 0) =
      fun q => B q.1 a := by
    funext ⟨q, z⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.kronecker_apply, Matrix.one_apply]
  have s2 (v : I × I → ℂ) : T *ᵥ (fun q : (I × I) × X => v q.1) = fun x => v x.2 := by
    funext ⟨y, p⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have inner (q : I × I) : (∑ z, T (y, p) (q, z) * v q) = v q * (if p = q then 1 else 0) := by
      have h := congrFun (key p q) y
      have h' : (∑ z, T (y, p) (q, z)) = (if p = q then (1 : X → ℂ) else 0) y := by
        simpa [Matrix.mulVec, dotProduct, passageBlock] using h
      rw [← Finset.sum_mul, mul_comm, h']
      split_ifs <;> rfl
    simp only [inner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have s3 (v : I × I → ℂ) : ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) *ᵥ (fun x : X × (I × I) => v x.2) =
      fun x => (Bᴴ *ᵥ v) x.2 := by
    funext ⟨y, k'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [Matrix.kronecker_apply, Matrix.one_apply, Matrix.mulVec, dotProduct]
  have whole : restrictToAtoms D root T *ᵥ
      (fun q : Fin D.blockCount × X => if q.1 = a then 1 else 0) = fun x => (Bᴴ * B) x.2 a := by
    rw [restrictToAtoms, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change ((1 : Matrix X X ℂ) ⊗ₖ Bᴴ) *ᵥ (T *ᵥ ((B ⊗ₖ (1 : Matrix X X ℂ)) *ᵥ _)) = _
    rw [s1, s2 (fun q => B q a), s3 (fun q => B q a)]
    funext x
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  funext y
  have h := congrFun whole (y, k)
  have lhs : (passageBlock (restrictToAtoms D root T) k a *ᵥ (1 : X → ℂ)) y =
      (restrictToAtoms D root T *ᵥ
        (fun q : Fin D.blockCount × X => if q.1 = a then 1 else 0)) (y, k) := by
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp [passageBlock]
  change (passageBlock (restrictToAtoms D root T) k a *ᵥ (1 : X → ℂ)) y = _
  rw [lhs, h]
  change ((D.uniformAtomChart root)ᴴ * D.uniformAtomChart root) k a = _
  rw [bIso]
  by_cases e : k = a
  · subst e; simp
  · simp [e, Matrix.one_apply_ne e]

end Restrict

section Framed

variable {X : Type} [Fintype X] [DecidableEq X] {b' : ℕ} {u' : Fin b' → Bool}
variable {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D₀ : FramedProductData P₀ R₀)
  {A₀ : NativePacketCut D₀.residuePalette P₀.field.complexEmbedding u' 0 X}

/-- **Corollary 13.8, with its uniqueness clause**, for a label wire closed under conjugation, in
the setting of framed product tables whose entries have a common period, with a coefficient field
closed under complex conjugation. Let the label wire `V` (on one leg, chart `J`, with its equality
structure) be closed under conjugation, with finitely many lines at four legs, and let it pass a
wire `X` (with zero currents) by a realisable passage `W.operator` that carries the vector `1` of
`X` across. Then for the least realisable expectation `E` of Theorem 13.6, with its split model `D`
and the atom `root` whose projection fixes `1`, the passage applied to both factors of `V ⊗ V`
restricts, through the atom chart, to a realisable passage `f` of the label wire of `V` through `X`,
and the basis vector of the label `root` passes unchanged. If the copying tensors and the vectors
`1` of the label wire and of `X` are realisable, and there are finitely many lines at four legs of
the label wire, then `f` is the only realisable passage of the label wire through `X` between label
wires (block projections, each block fixing the vector `1` of `X`) for which that vector passes
unchanged. -/
theorem FramedProductData.labelWire_labelsPass_unique [Nonempty X] (entryPeriod : ℕ)
    (positive : 0 < entryPeriod) (periodic : ∀ x y, D₀.presentation.block x y ^ entryPeriod = 1)
    (conjugation : ∃ conj : P₀.field.K →+* P₀.field.K,
      ∀ z, P₀.field.complexEmbedding (conj z) = star (P₀.field.complexEmbedding z))
    (iso : Jᴴ * J = 1) (inhabited : Nonempty I)
    (wire : (1 : Matrix I I ℂ) ∈ D₀.residuePalette.currentCodeMapBank site site 0 0 J J)
    (copy : copyingTensor I ∈ D₀.residuePalette.currentCodeMapBank site word 0 0 J pair)
    (ones : (Matrix.of fun (_ : I) (_ : Unit) => (1 : ℂ)) ∈
      D₀.residuePalette.currentCodeMapBank Fin.elim0 site 0 0 emptyPacketChart J)
    (conjugate : ∀ Y, Y ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair →
      Y.map (starRingEnd ℂ) ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair)
    (finite : (ResidueBoundaryGadget.rays D₀.residuePalette (operatorContour word word)).Finite)
    (W : LabelPacketPassage A₀ side J)
    (wOnes : ∀ k i, passageBlock W.operator k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) :
    ∃ E, SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair E ∧
      (∀ A', SupportedAnchoredExpectation (I := I) D₀.residuePalette word 0 pair A' →
        E * A' = E ∧ A' * E = E) ∧
      ∃ D : SplitExpectationModel I E, (∀ a, D.multiplicity a = 1) ∧
        (∀ a b, D.size a = D.size b) ∧
        D.commutantChannel ∈ D₀.residuePalette.currentCodeMapBank word word 0 0 pair pair ∧
        ∃ root : Fin D.blockCount, (∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0) ∧
          let T := successiveCablePassage W.operator W.operator
          let f := SymPlGH.Paper.LabelWirePasses.restrictToAtoms D root T
          T * (D.uniformAtomChart root ⊗ₖ (1 : Matrix X X ℂ)) =
              ((1 : Matrix X X ℂ) ⊗ₖ D.uniformAtomChart root) * f ∧
            CheckerboardBlockProjections f ∧
            (∀ k, passageBlock f k root = if k = root then 1 else 0) ∧
            f ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word)
              (Fin.append 0 0) (Fin.append 0 0)
              (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
              (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) ∧
            -- uniqueness: with the equality structures of the label wire and of `X`, and finitely
            -- many lines at four legs of the label wire
            (coordinateCopy (C := Fin D.blockCount) ∈ D₀.residuePalette.currentCodeMapBank word
                (Fin.append word word) 0 0 (pair * D.uniformAtomChart root)
                (orderedProductChart (pair * D.uniformAtomChart root) (pair * D.uniformAtomChart root)) →
              onesColumn (Fin D.blockCount) ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 word 0 0
                emptyPacketChart (pair * D.uniformAtomChart root) →
              coordinateCopy (C := X) ∈ D₀.residuePalette.currentCodeMapBank u' (Fin.append u' u') 0 0
                A₀.chart (orderedProductChart A₀.chart A₀.chart) →
              onesColumn X ∈ D₀.residuePalette.currentCodeMapBank Fin.elim0 u' 0 0 emptyPacketChart
                A₀.chart →
              (ResidueBoundaryGadget.rays D₀.residuePalette
                (operatorContour (Fin.append word word) (Fin.append word word))).Finite →
              ∀ g : Matrix (X × Fin D.blockCount) (Fin D.blockCount × X) ℂ,
                CheckerboardBlockProjections g →
                (∀ k i, passageBlock g k i *ᵥ (1 : X → ℂ) = if k = i then 1 else 0) →
                g ∈ D₀.residuePalette.currentCodeMapBank (Fin.append word u') (Fin.append u' word) 0 0
                  (orderedProductChart (pair * D.uniformAtomChart root) A₀.chart)
                  (orderedProductChart A₀.chart (pair * D.uniformAtomChart root)) →
                (∀ k, passageBlock g k root = if k = root then 1 else 0) → g = f) := by

  obtain ⟨E, actual, least, D, one, size, placedQ, root, line, rest⟩ :=
    D₀.labelWire_labelsPass J entryPeriod positive periodic conjugation iso inhabited wire copy ones
      conjugate finite W
  refine ⟨E, actual, least, D, one, size, placedQ, root, line, ?_⟩
  intro T f
  obtain ⟨h1, h2, h3, h4⟩ := rest
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro copyL onesL copyX onesX finiteL g gBlocks gOnes gMem gRoot
  obtain ⟨Mi⟩ := D₀.exists_bankAdjointData entryPeriod positive periodic conjugation
  have bIso := D.uniformAtomChart_isometry root one (fun a => size a root)
  have jIso : (pair * D.uniformAtomChart root)ᴴ * (pair * D.uniformAtomChart root) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc pairᴴ,
      orderedProductChart_isometry J J iso iso, Matrix.one_mul, bIso]
  have fUnits := probeUnits_of_blocks h2 (restrictToAtoms_ones D root bIso W.operator wOnes)
  have gUnits := probeUnits_of_blocks gBlocks gOnes
  obtain ⟨Gf, sf, lf, rf⟩ := h4
  obtain ⟨Gg, sg, lg, rg⟩ := gMem
  obtain ⟨Gc, sc, lc, rc⟩ := copyL
  obtain ⟨Go, so, lo, ro⟩ := onesL
  obtain ⟨Gx, sx, lx, rx⟩ := copyX
  obtain ⟨Gy, sy, ly, ry⟩ := onesX
  let Uf : NativeProbeExchange.UnitaryPlacement D₀.residuePalette P₀.field.complexEmbedding word u'
      (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨f, h2.unitary.1, h2.unitary.2, fUnits, Gf.castWordsAndCurrents rfl rfl zeroAppend zeroAppend,
      sf, lf, by rw [table_castWordsAndCurrents]; exact rf⟩
  let Ug : NativeProbeExchange.UnitaryPlacement D₀.residuePalette P₀.field.complexEmbedding word u'
      (pair * D.uniformAtomChart root) A₀.chart :=
    ⟨g, gBlocks.unitary.1, gBlocks.unitary.2, gUnits, Gg, sg, lg, rg⟩
  have : Nonempty (Fin D.blockCount) := ⟨root⟩
  exact ((Uf.eq_of_root_passes Ug jIso A₀.isometry Gc sc lc rc Go so lo ro Gx sx lx rx Gy sy ly ry
    Mi.mirror Mi.conj Mi.compatible Mi.edge Mi.left Mi.right finiteL root
    (mulVec_single_of_rootBlock root h3) (mulVec_single_of_rootBlock root gRoot)).1).symm

end Framed

end SymPlGH.TwoSorted

