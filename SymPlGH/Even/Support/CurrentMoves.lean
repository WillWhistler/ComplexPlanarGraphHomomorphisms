module

public import SymPlGH.Even.Support.WordReduction
public import SymPlGH.Even.Support.BankCode
public import SymPlGH.Problem.Native.NativeChargedBankTransport

/-!
# A bank current passes a packet to the left

Theorem 42.2 (for any preceding packet cut `A` with the required physical passage,
charged transport (Section 14) gives `Ax≃x'A` with `x'` in the same bank as `x`; this puts first all left currents at
the front in order, then all right currents immediately behind them), with Section 14.

* `NativeObject.mem_hom_of_intertwine`: a matrix `β` with `T Y = Z β` for a map `T` in the native span between the
  two cuts is a native map `Y → Z`.
* `Dominated.of_isEmpty`: an object with no coordinates is dominated by every family.
* `currentMove_dominated`: for a packet cut `A` with a physical passage of the shore of a bank and a current `x` of
  the bank, `A x ⪯ x' A` for a current `x'` of the same bank. The isometry is the unitary `β` of the charged
  transport of `x` through the passage (`NativeBankShoreData.exists_chargedBankTransport`); it is native because
  the placed matrix cable of the passage (`exists_placedChargedOldCarrierCable`) carries the chart of `A x` to the
  chart of `x' A` composed with `β`.
* `push_dominated`: a letter that every letter of a family passes to the left passes a whole word of that family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition Matrix NativeObject MarkedRectangularOperator
open scoped Matrix Kronecker

section Intertwine

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace NativeObject

/-- **An intertwiner of the charts is native**: if `T` lies in the native span between the cuts of `Y` and `Z` and
`T Y.chart = Z.chart β`, then `β` is a native map `Y → Z`. -/
theorem mem_hom_of_intertwine {Y Z : NativeObject R} {T : Matrix (Fin Z.n → Fin l ⊕ Fin r) (Fin Y.n → Fin l ⊕ Fin r) ℂ}
    (hT : T ∈ nativeSpan R Y.word Z.word Y.cur Z.cur) {β : Matrix Z.X Y.X ℂ} (h : T * Y.chart = Z.chart * β) :
    β ∈ Y.Hom Z := by
  refine mem_hom_iff.2 ?_
  rw [← h, Matrix.mul_assoc]
  exact nativeSpan_series Y.proj hT

end NativeObject

/-- **An object with no coordinates is dominated by every family.** -/
theorem Dominated.of_isEmpty {β : Type} {Y : NativeObject R} (B : β → NativeObject R) [IsEmpty Y.X] :
    Dominated Y B := by
  refine ⟨Empty, inferInstance, Empty.elim, fun k => k.elim, fun k => k.elim, ?_⟩
  ext a
  exact isEmptyElim a

end Intertwine

section Move

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData C₀)

local notation "Atom" => Fin C₀.split.blockCount
local notation "K" => physicalPinChart (physicalChannelNumbering colour)

/-- **A bank current passes a packet to the left** (Section 14): for a packet cut `A` with a physical passage of the
shore of the bank `B` and a current `x` of `B`, `A x ⪯ x' A` for a current `x'` of `B`; the isometry is the unitary
of the charged transport of `x` through the passage, read on the placed matrix cable of the passage. -/
theorem currentMove_dominated {n : ℕ} {u : Fin n → Bool} {p : Fin n → D.residuePalette.PortCurrent} {X : Type}
    [Fintype X] [DecidableEq X] (A : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u p X)
    (W : NativePacketPassage A side colour) (x : B.Label) :
    ∃ x' : B.Label, Dominated ((ofCut A).tensor (shoreLetter D B x))
      (fun _ : Unit => (shoreLetter D B x').tensor (ofCut A)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨x, ?_⟩
    have : IsEmpty ((ofCut A).tensor (shoreLetter D B x)).X := by
      change IsEmpty (X × Atom)
      infer_instance
    exact Dominated.of_isEmpty _
  · let old := W.chargedOldWord B.control
    obtain ⟨N, β, hcable, -, iso, -, -, -⟩ := B.exists_chargedBankTransport p old x
    obtain ⟨L, readL⟩ := exists_placedChargedOldCarrierCable colour B.control.complete old.chart old.chartIso
      old.passage p B.control.wire old.placed D.presentation.field.complexEmbedding B.control.wireScale
      old.passageScale B.control.readWire old.passageRead
    refine ⟨N, Dominated.of_isometry () β ?_ iso⟩
    set κ : ℂ := D.presentation.field.complexEmbedding
      ((B.control.wireScale : D.presentation.field.K) ^ 2 * (old.passageScale : D.presentation.field.K) *
        (old.passageScale : D.presentation.field.K)) with hκ
    have κne : κ ≠ 0 := by
      rw [hκ]
      refine (map_ne_zero _).2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ B.control.wireScale.ne_zero)
        old.passageScale.ne_zero) old.passageScale.ne_zero)
    set JM := C₀.carriedAtomProbeChart x.selected.representative B.root
    set JN := C₀.carriedAtomProbeChart N.selected.representative B.root
    have chartJ : old.chart = A.chart := rfl
    have kIso : Kᴴ * K = 1 := physicalPinChart_isometry _
    have split_y : orderedProductChart A.chart (K * JM) =
        orderedProductChart A.chart K * ((1 : Matrix X X ℂ) ⊗ₖ JM) := by
      rw [orderedProductChart_mul_kronecker, Matrix.mul_one]
    have splitZ : orderedProductChart K A.chart * (JN ⊗ₖ (1 : Matrix X X ℂ)) =
        orderedProductChart (K * JN) A.chart := by
      rw [orderedProductChart_mul_kronecker, Matrix.mul_one]
    have isoJK : (orderedProductChart A.chart K)ᴴ * orderedProductChart A.chart K = 1 :=
      orderedProductChart_isometry _ _ A.isometry kIso
    have inter : L.table.map D.presentation.field.complexEmbedding *
        orderedProductChart A.chart (K * JM) = orderedProductChart (K * JN) A.chart * (κ • β) := by
      rw [readL, chartJ, split_y, ← splitZ, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      calc orderedProductChart K A.chart * mixedProbePassage old.passage (oppositeProbePassage old.passage) *
            (orderedProductChart A.chart K)ᴴ * (orderedProductChart A.chart K * ((1 : Matrix X X ℂ) ⊗ₖ JM))
          = orderedProductChart K A.chart * mixedProbePassage old.passage (oppositeProbePassage old.passage) *
            ((orderedProductChart A.chart K)ᴴ * orderedProductChart A.chart K) * ((1 : Matrix X X ℂ) ⊗ₖ JM) := by
            simp only [Matrix.mul_assoc]
        _ = orderedProductChart K A.chart *
            (mixedProbePassage old.passage (oppositeProbePassage old.passage) * ((1 : Matrix X X ℂ) ⊗ₖ JM)) := by
            rw [isoJK, Matrix.mul_one, Matrix.mul_assoc]
        _ = orderedProductChart K A.chart * (JN ⊗ₖ (1 : Matrix X X ℂ)) * β := by
            rw [hcable, Matrix.mul_assoc]
    have hT : L.table.map D.presentation.field.complexEmbedding ∈
        nativeSpan D.residuePalette ((ofCut A).tensor (shoreLetter D B x)).word
          ((shoreLetter D B N).tensor (ofCut A)).word ((ofCut A).tensor (shoreLetter D B x)).cur
          ((shoreLetter D B N).tensor (ofCut A)).cur :=
      table_mem_nativeSpan L
    have mem : κ • β ∈ ((ofCut A).tensor (shoreLetter D B x)).Hom ((shoreLetter D B N).tensor (ofCut A)) := by
      refine mem_hom_of_intertwine hT ?_
      change L.table.map D.presentation.field.complexEmbedding *
          orderedProductChart A.chart (B.labelPacketCut x).chart =
        orderedProductChart (B.labelPacketCut N).chart A.chart * (κ • β)
      rw [B.labelPacketCut_chart, B.labelPacketCut_chart]
      exact inter
    have back : β = κ⁻¹ • (κ • β) := by rw [smul_smul, inv_mul_cancel₀ κne, one_smul]
    rw [back]
    exact Submodule.smul_mem _ _ mem

end Move

section Push

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (Mi : MirrorData R) {α : Type}
  (M : α → NativeObject R)

include Mi in
/-- **A letter passes a word to the left**: if the letter `g` passes every letter `cur x` to the left, changing
`x` into `x'`, it passes every word of such letters. -/
theorem push_dominated {κ : Type} (cur : κ → α) (g : α)
    (move : ∀ x, ∃ x', Dominated (wordObj M [g, cur x]) (fun _ : Unit => wordObj M [cur x', g])) :
    ∀ a : List κ, ∃ a' : List κ,
      Dominated (wordObj M (g :: a.map cur)) (fun _ : Unit => wordObj M (a'.map cur ++ [g]))
  | [] => ⟨[], Dominated.single () rfl⟩
  | x :: a => by
    obtain ⟨x', hx⟩ := move x
    obtain ⟨a', ha⟩ := push_dominated cur g move a
    refine ⟨x' :: a', ?_⟩
    have first := Dominated.in_context Mi M [] (a.map cur) hx
    have second := Dominated.in_context Mi M [cur x'] [] ha
    simp only [List.nil_append, List.cons_append, List.append_nil] at first second
    refine wordDominated_trans M first ?_
    simpa only [List.map_cons, List.cons_append] using second

end Push

end SymPlGH.Even.Support
