module

public import SymPlGH.Paper.Section15StepsSymmetryKeepsFrame
public import SymPlGH.Even.Direct.Even.EvenRouteBankLetters

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii), (15.keeps) for the passage of the fine code frame through a string

The frame of the fine code family on slots `sort` is placed on the concatenated words of its codes, each code at its
atom chart (`codePl`). The codes pass the fine strands by members of the palette (`pass_mem`), and a dual letter is
passed as its letter, so the passage `Φ_L` of the frame through a string `L` of fine classes and their duals is a
member of the palette (`framePassage_mem`). It is unitary, carries the vector `𝟙` of the string across (the code
passages fix the unit of a strand, `strandCarrier_rowUnit`), and the vector `𝟙` of the frame is transparent for it
(the blocks of a magic array sum to the identity along every column). By the mirror form of the range lemma
(`keeps_of_transparent_bank`), (15.keeps) holds: `(P_X ⊗ 1) Φ_L = Φ_L (1 ⊗ P_X)` (`frame_keeps_gradeZeroProj`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Record.Direct
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **A letter is passed by the codes as its fine strand**: a dual letter is passed by the mates of the passages,
which are the passages themselves. -/
theorem fineLetterCarrier_pass_eq (l : FineLetter) (s : Bool) :
    (fineLetterCarrier d l).pass s = d.pass s l.1 := by
  rw [fineLetterCarrier_pass]
  unfold labelCross
  split_ifs
  · exact labelPassDual_pass l.1 s
  · rfl

/-- The code passages through a string fix the unit of the string. -/
theorem strCar_rowUnit : ∀ (L : List FineLetter) (t : Bool),
    CarrierRowUnit ((strCar (fineLetterCarrier d) L).pass t)
  | [], t => by
    intro u w a
    change ∑ x, passageBlock ((CodeFamily.Carrier.unitC d.codeFamily).pass t) w u x a = _
    rw [CodeFamily.Carrier.unitC_block]
    cases a
    by_cases h : w = u
    · subst h
      simp only [Fintype.univ_unit, Finset.sum_singleton, ite_true, ↓reduceIte, Matrix.one_apply_eq]
    · simp only [Fintype.univ_unit, Finset.sum_singleton, ite_eq_right h, ite_eq_right (Ne.symm h),
        Matrix.zero_apply]
  | l :: L, t => by
    rw [strCar_cons]
    refine CodeFamily.Carrier.carrierRowUnit_tensor _ _ (fun t' => ?_) (fun t' => strCar_rowUnit L t') t
    rw [fineLetterCarrier_pass_eq]
    exact d.strandCarrier_rowUnit l.1 t'

/-- **The passage of a code through a strand is a member at the word of the code.** -/
theorem pass_mem_codeWord (s b : Bool) :
    d.pass s b ∈ X.palette.currentCodeMapBank (Fin.append (shores (d.codePl s).word) (fun _ : Fin 1 => d.F.shore b))
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (shores (d.codePl s).word))
      (Fin.append (currents (d.codePl s).word) 0) (Fin.append 0 (currents (d.codePl s).word))
      (orderedProductChart (d.codePl s).wordChart (d.F.chart b))
      (orderedProductChart (d.F.chart b) (d.codePl s).wordChart) := by
  set Lc := d.codePl s with hLc
  have h : d.pass s b ∈ X.palette.currentCodeMapBank (Fin.append Lc.shore (fun _ : Fin 1 => d.F.shore b))
      (Fin.append (fun _ : Fin 1 => d.F.shore b) Lc.shore) (Fin.append Lc.current 0) (Fin.append 0 Lc.current)
      (orderedProductChart Lc.chart (d.F.chart b)) (orderedProductChart (d.F.chart b) Lc.chart) := by
    change d.pass s b ∈ X.palette.currentCodeMapBank _ _ (Fin.append (0 : Fin 2 → X.palette.PortCurrent) 0)
      (Fin.append (0 : Fin 1 → X.palette.PortCurrent) 0) _ _
    rw [zeroAppend_currents, zeroAppend_currents]
    exact d.pass_mem s b
  have hLM : len Lc.word + 1 = Lc.n + 1 := by rw [Lc.len_word]
  have hML : 1 + len Lc.word = 1 + Lc.n := by rw [Lc.len_word]
  have k := X.palette.currentCodeMapBank_recastCuts
    (u' := Fin.append (shores Lc.word) (fun _ : Fin 1 => d.F.shore b))
    (v' := Fin.append (fun _ : Fin 1 => d.F.shore b) (shores Lc.word))
    (p' := Fin.append (currents Lc.word) 0) (q' := Fin.append 0 (currents Lc.word)) h hLM hML
    (by rw [Lc.shores_word]; exact (PortPlacement.append_comp_cast₂ Lc.len_word rfl _ _ hLM).symm)
    (by rw [Lc.shores_word]; exact (PortPlacement.append_comp_cast₂ rfl Lc.len_word _ _ hML).symm)
    (by rw [Lc.currents_word]; exact (PortPlacement.append_comp_cast₂ Lc.len_word rfl _ _ hLM).symm)
    (by rw [Lc.currents_word]; exact (PortPlacement.append_comp_cast₂ rfl Lc.len_word _ _ hML).symm)
    (Equiv.refl _) (Equiv.refl _)
    (A' := orderedProductChart Lc.wordChart (d.F.chart b)) (B' := orderedProductChart (d.F.chart b) Lc.wordChart)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv (len Lc.word) 1).surjective z
      change orderedProductChart Lc.chart (d.F.chart b) (Fin.append u v ∘ Fin.cast hLM.symm) (x, y) =
        orderedProductChart Lc.wordChart (d.F.chart b) (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ Lc.len_word.symm rfl u v hLM.symm, PortPlacement.orderedProductChart_apply_append,
        PortPlacement.orderedProductChart_apply_append]
      rfl)
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := (Fin.appendEquiv 1 (len Lc.word)).surjective z
      change orderedProductChart (d.F.chart b) Lc.chart (Fin.append u v ∘ Fin.cast hML.symm) (x, y) =
        orderedProductChart (d.F.chart b) Lc.wordChart (Fin.append u v) (x, y)
      rw [← PortPlacement.append_comp_cast₂ rfl Lc.len_word.symm u v hML.symm, PortPlacement.orderedProductChart_apply_append,
        PortPlacement.orderedProductChart_apply_append]
      rfl)
  exact k

/-- **The passage of a code through a string is a member** at the word of the code beside the string. -/
theorem strCar_pass_mem (s : Bool) : ∀ L : List FineLetter,
    (strCar (fineLetterCarrier d) L).pass s ∈ X.palette.currentCodeMapBank
      (Fin.append (shores (d.codePl s).word) (stringWord d L)) (Fin.append (stringWord d L) (shores (d.codePl s).word))
      (Fin.append (currents (d.codePl s).word) 0) (Fin.append 0 (currents (d.codePl s).word))
      (orderedProductChart (d.codePl s).wordChart (stringChart d L))
      (orderedProductChart (stringChart d L) (d.codePl s).wordChart)
  | [] => bank_unitPass (stringWord d []) 0 (d.codePl s).wordChart_wire
  | l :: L => by
    have h := X.palette.currentCodeMapBank_successiveCarrierPassage (d.codePl s).wordChart_iso (d.F.isometry l.1)
      (stringChart_isometry d L) (pass_mem_codeWord d s l.1) (strCar_pass_mem s L) (d.F.wire l.1)
      (stringWire_one_mem d L)
    rw [append_zero_zero] at h
    rw [strCar_cons, CodeFamily.Carrier.tensor_pass, fineLetterCarrier_pass_eq]
    exact h

variable {N : ℕ} (sort : Fin (N + 1) → Bool)

/-- The words of the codes at the slots. -/
abbrev slotWords : Fin (N + 1) → Word (Letter X.palette) := fun i => (d.codePl (sort i)).word

/-- **The chart of the frame**: the ordered product of the atom charts of the codes at the slots. -/
abbrev frameChartAt : Matrix (Fin (len (frameCableWord (slotWords d sort))) → Fin q ⊕ Fin q) (d.codeFamily.Tup sort) ℂ :=
  frameCableChart (slotWords d sort) (fun i => (d.codePl (sort i)).wordChart)

theorem frameChartAt_iso : (frameChartAt d sort)ᴴ * frameChartAt d sort = 1 :=
  frameCableChart_isometry _ _ fun i => (d.codePl (sort i)).wordChart_iso

theorem frameChartAt_wire : (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ∈
    X.palette.currentCodeMapBank (shores (frameCableWord (slotWords d sort))) (shores (frameCableWord (slotWords d sort)))
      (currents (frameCableWord (slotWords d sort))) (currents (frameCableWord (slotWords d sort)))
      (frameChartAt d sort) (frameChartAt d sort) :=
  frameCableChart_wire _ _ fun i => (d.codePl (sort i)).wordChart_wire

/-- **The passage of the frame through a string is a member** at the chart of the frame beside the string. -/
theorem framePassage_mem (L : List FineLetter) :
    d.codeFamily.framePassage (strCar (fineLetterCarrier d) L) sort ∈ X.palette.currentCodeMapBank
      (Fin.append (shores (frameCableWord (slotWords d sort))) (stringWord d L))
      (Fin.append (stringWord d L) (shores (frameCableWord (slotWords d sort))))
      (Fin.append (currents (frameCableWord (slotWords d sort))) 0)
      (Fin.append 0 (currents (frameCableWord (slotWords d sort))))
      (orderedProductChart (frameChartAt d sort) (stringChart d L))
      (orderedProductChart (stringChart d L) (frameChartAt d sort)) :=
  currentCodeMapBank_frameCable (stringChart_isometry d L) (stringWire_one_mem d L) (slotWords d sort)
    (fun i => (d.codePl (sort i)).wordChart) (fun i => (d.codePl (sort i)).wordChart_iso)
    (fun i => (d.codePl (sort i)).wordChart_wire) (fun i => (strCar (fineLetterCarrier d) L).pass (sort i))
    (fun i => strCar_pass_mem d (sort i) L)

/-- **(15.keeps) for the passage of the frame through a string**: `(P_X ⊗ 1) Φ_L = Φ_L (1 ⊗ P_X)`. -/
theorem frame_keeps_gradeZeroProj (L : List FineLetter) :
    (gradeZeroProj d L ⊗ₖ (1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ)) *
        d.codeFamily.framePassage (strCar (fineLetterCarrier d) L) sort =
      d.codeFamily.framePassage (strCar (fineLetterCarrier d) L) sort *
        ((1 : Matrix (d.codeFamily.Tup sort) (d.codeFamily.Tup sort) ℂ) ⊗ₖ gradeZeroProj d L) := by
  have hne : ∀ i, Nonempty (d.codeFamily.X (sort i)) := fun i => ⟨⟨0, d.atoms_pos (sort i)⟩⟩
  have : Nonempty (d.codeFamily.Tup sort) := ⟨fun i => (hne i).some⟩
  exact framePassage_keeps_of_mem sort X.palette (adjointDataOf X) _ _ (frameChartAt d sort) (frameChartAt_iso d sort)
    (frameChartAt_wire d sort) L (X.finite _) _ (strCar_rowUnit d L)
    (X.palette.currentCodeMapBank_adjoint X.mirror X.edge X.left X.right X.conj X.keep (framePassage_mem d sort L))
    (gradeZeroProj_herm d L) (gradeZeroProj_idem d L) (gradeZeroProj_actual d L) (gradeZeroProj_ones d L)

/-- **(15.keeps) for the passage of one code through a string**: `P_X` commutes with every block of the passage of
a code of the fine code family through the string. -/
theorem strCar_blocks_gradeZeroProj (s : Bool) (L : List FineLetter) (a c : d.codeFamily.X s) :
    gradeZeroProj d L * passageBlock ((strCar (fineLetterCarrier d) L).pass s) a c =
      passageBlock ((strCar (fineLetterCarrier d) L).pass s) a c * gradeZeroProj d L := by
  have h := (keeps_iff_blocks_comm _ _).mp (frame_keeps_gradeZeroProj d (fun _ : Fin 1 => s) L) (fun _ => a)
    (fun _ => c)
  simpa only [CodeFamily.framePassage, Opened.passageBlock_cablePass, Opened.cableBlocks_succ, Opened.cableBlocks,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one] using h

end SymPlGH.Paper.Section15Steps
