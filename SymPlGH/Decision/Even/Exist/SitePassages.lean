module

public import SymPlGH.Decision.Even.Exist.SiteObjects
public import SymPlGH.Even.Direct.Table.TableWordStates
public import SymPlGH.Even.Support.TableBridge

/-!
# The passages of old words through a physical site are native

Section 14, read for the strips of Section 42 on that
strand, and Theorem 42.2 (actualness of the pieces). The physical passage of a packet is an actual
placed map from the site
followed by the cut to the cut followed by the site, so it is native between the site and the object of the cut
(`passage_mem`). The coordinates of a word packet are a native isometry from the object of its cut to the object of
the old word (`coord_mem`), and they carry the packet passages to the passage of the old word (Theorem 14.1), which is
therefore native (`wordPassage_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix Kronecker BigOperators

section Passage

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool} {I : Type} [Fintype I]
  [DecidableEq I] {colour : I ↪ Fin l ⊕ Fin r} {n : ℕ} {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {X : Type}
  [Fintype X] [DecidableEq X]

/-- **The physical passage of a packet is native** (Theorem 14.1): from the site followed by the cut
to the cut followed by
the site. -/
theorem passage_mem (control : CheckerboardEncoderControl R side colour P.field.complexEmbedding)
    {A : NativePacketCut R P.field.complexEmbedding u p X} (W : NativePacketPassage A side colour) :
    W.operator ∈ ((siteObj control).tensor (ofCut A)).Hom ((ofCut A).tensor (siteObj control)) := by
  refine mem_hom_iff.2 ?_
  have hs : P.field.complexEmbedding (W.scale : P.field.K) ≠ 0 := (map_ne_zero _).mpr W.scale.ne_zero
  have hr : W.placed.table.map P.field.complexEmbedding = P.field.complexEmbedding (W.scale : P.field.K) •
      (orderedProductChart A.chart (physicalPinChart (singleHostNumbering colour)) * W.operator *
        (orderedProductChart (physicalPinChart (singleHostNumbering colour)) A.chart)ᴴ) := W.read
  have e : orderedProductChart A.chart (physicalPinChart (singleHostNumbering colour)) * W.operator *
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) A.chart)ᴴ =
      (P.field.complexEmbedding (W.scale : P.field.K))⁻¹ • W.placed.table.map P.field.complexEmbedding := by
    rw [hr, smul_smul, inv_mul_cancel₀ hs, one_smul]
  show orderedProductChart A.chart (physicalPinChart (singleHostNumbering colour)) * W.operator *
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) A.chart)ᴴ ∈
      nativeSpan R (Fin.append (fun _ : Fin 1 => side) u) (Fin.append u (fun _ : Fin 1 => side))
        (Fin.append (0 : Fin 1 → R.PortCurrent) p) (Fin.append p (0 : Fin 1 → R.PortCurrent))
  rw [e]
  exact Submodule.smul_mem _ _ (table_mem_nativeSpan _)

end Passage

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

variable {E : EvenTableLetters D DL DR C} {V : Word} {src : NativeSourceUnit period phasePeriod}

/-- Taking rows of `M` before multiplying is taking rows of the product. -/
theorem submatrix_left_mul {m n o m' : Type} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n o ℂ) (f : m' → m) :
    M.submatrix f id * N = (M * N).submatrix f id := by
  ext i j
  simp [Matrix.mul_apply]

/-- The chart of an old word is the chart of the cut of a packet of the word, carried by its coordinates. -/
theorem flatChart_eq_packet (Y : E.WordChain V src) :
    OldTable.flatChart E V = (Y.packet.cut.chart * Y.coordᴴ).submatrix
      (fun y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q => y ∘ Fin.cast Y.length.symm) id := by
  ext y t
  simp only [Matrix.submatrix_apply, id]
  rw [← Y.embedRead t (y ∘ Fin.cast Y.length.symm)]
  simp only [OldTable.flatChart, Matrix.of_apply]
  rw [ofFn_comp_cast]

/-- **The coordinates of a word packet are native** (Theorem 14.1): an isometry from the object of the cut of the packet
to the object of the old word. -/
theorem coord_mem (Y : E.WordChain V src) : Y.coord ∈ (ofCut Y.packet.cut).Hom (OldTable.flatObj E V) := by
  refine mem_hom_iff.2 ?_
  have hiso : Y.coordᴴ * Y.coord = 1 := (Y.transport false).iso
  have e : OldTable.flatChart E V * Y.coord * Y.packet.cut.chartᴴ =
      (Y.packet.cut.chart * Y.packet.cut.chartᴴ).submatrix
        (fun y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q => y ∘ Fin.cast Y.length.symm) id := by
    rw [flatChart_eq_packet Y, submatrix_left_mul (Y.packet.cut.chart * Y.coordᴴ) Y.coord,
      submatrix_left_mul (Y.packet.cut.chart * Y.coordᴴ * Y.coord) Y.packet.cut.chartᴴ,
      Matrix.mul_assoc Y.packet.cut.chart, hiso, Matrix.mul_one]
  have h : (Y.packet.cut.chart * Y.packet.cut.chartᴴ).submatrix
      (fun y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q => y ∘ Fin.cast Y.length.symm)
      (fun x : Fin Y.arity → Fin q ⊕ Fin q => x ∘ Fin.cast (rfl : Y.arity = Y.arity).symm) ∈
      nativeSpan D.residuePalette (Y.word ∘ Fin.cast (rfl : Y.arity = Y.arity)) (Y.word ∘ Fin.cast Y.length)
        (Y.currents ∘ Fin.cast (rfl : Y.arity = Y.arity)) (Y.currents ∘ Fin.cast Y.length) :=
    nativeSpan_cast (rfl : Y.arity = Y.arity) Y.length (ofCut Y.packet.cut).proj
  rw [EvenTableLetters.get_of_ofFn Y.word _ Y.fine Y.length,
    EvenTableLetters.currentAt_of_ofFn Y.currents _ Y.current Y.length] at h
  change OldTable.flatChart E V * Y.coord * Y.packet.cut.chartᴴ ∈ nativeSpan D.residuePalette Y.word
    (wordFine E.fine V).get Y.currents (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
  rw [e]
  exact h

/-- **The passage of an old word through a site is native** (Theorem 14.1): the coordinates of a packet of the word
carry the physical passage of the packet to the passage of the word. -/
theorem wordPassage_mem (Mi : MirrorData D.residuePalette) (Y : E.WordChain V src) (s : Bool)
    (control : CheckerboardEncoderControl D.residuePalette s
      (if s then (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
        else (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q))
      D.presentation.field.complexEmbedding) :
    letterWordPassage (E.passMatrix s) V ∈ ((siteObj control).tensor (OldTable.flatObj E V)).Hom
      ((OldTable.flatObj E V).tensor (siteObj control)) := by
  have hO := passage_mem control (packetPassage Y.packet s)
  have hc := coord_mem Y
  have e : letterWordPassage (E.passMatrix s) V =
      (Y.coord ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (packetPassage Y.packet s).operator *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Y.coord)ᴴ := by
    ext ⟨t', j⟩ ⟨i, t⟩
    have hb := congrFun (congrFun ((Y.transport s).block j i) t') t
    simp only [passageBlock] at hb
    change passageBlock (letterWordPassage (E.passMatrix s) V) j i t' t = _
    rw [passageBlock, hb]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply]
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_mul]
    simp only [passageBlock, apply_ite (star : ℂ → ℂ), star_zero, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i (fun x _ hx => Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun i1 _ => by
      rw [ite_eq_right (Ne.symm hx)]) (by simp)]
    simp only [ite_true]
  rw [e]
  exact comp_mem (adjoint_mem Mi (tensor_mem (one_mem (siteObj control)) hc))
    (comp_mem hO (tensor_mem hc (one_mem (siteObj control))))

end SymPlGH.Decision.Even.Exist
