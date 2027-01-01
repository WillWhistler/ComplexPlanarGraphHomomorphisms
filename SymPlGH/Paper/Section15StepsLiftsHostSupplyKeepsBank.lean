module

public import SymPlGH.Paper.Section15GradeZeroKeeps
public import SymPlGH.Paper.Section15StepsLiftsHostSupplyStrings

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, (15.keeps) at a wire of any palette with any currents

The proof of (15.keeps) from a transparent vector (`keeps_of_transparent`) uses of the wire only its chart,
the realisability of its identity and of the passages of the fine classes through it, their unitarity, the unit
law and a transparent vector. This file states it for a wire of any palette `R` whose boundary carries any
currents, the fine classes and the projection being realisable in `R` at current zero:

* `bank_of_table`: a map with the same table as a realisable map, in other charts, is realisable;
* `keeps_of_transparent_bank`: (15.keeps) from a unitary passage realisable in `R`, the unit law and a nonzero
  transparent vector;
* `stringPass_unitary_of`, `stringPass_rowSum_of`, `stringPass_transparent_of`: the passage of a string of fine
  classes is unitary, carries `𝟙` across, and passes a vector that every letter passes, when the letters do;
* `stringPass_mem_bank`: the passage of a string through the wire is realisable in `R` when those of the fine
  classes are.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

section Bank

variable {l r : ℕ} {Pr : Presentation l r} (R : ResiduePalette Pr)

/-- **A map with the same table as a realisable map is realisable**, in the new charts. -/
theorem bank_of_table {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
    {A' : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B' : Matrix (Fin b → Fin l ⊕ Fin r) J' ℂ}
    {Mt : Matrix J I ℂ} {Mt' : Matrix J' I' ℂ} (h : Mt ∈ R.currentCodeMapBank u v p p' A B)
    (e : B' * Mt' * A'ᴴ = B * Mt * Aᴴ) : Mt' ∈ R.currentCodeMapBank u v p p' A' B' := by
  obtain ⟨G, s, hs, table⟩ := h
  exact ⟨G, s, hs, by rw [table, e]⟩

end Bank

section Strings

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] (u : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)
  (hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a')

include hh in
theorem letterPass_eq_of_herm (l : FineLetter) : letterPass d u l = u l.1 := by
  ext ⟨t, a⟩ ⟨a', t'⟩
  have e := congrFun (congrFun (passageBlock_letterPass d u hh l a a') t) t'
  exact e

include hh in
/-- **The passage of a string is unitary** when those of its letters are. -/
theorem stringPass_unitary_of (hu : ∀ b, (u b)ᴴ * u b = 1 ∧ u b * (u b)ᴴ = 1) :
    ∀ L : List FineLetter, (stringPass d u L)ᴴ * stringPass d u L = 1 ∧ stringPass d u L * (stringPass d u L)ᴴ = 1
  | [] => by
      have hu' : ∀ x y : stringWire d [], (x = y) = True := fun _ _ => eq_true (Subsingleton.elim _ _)
      constructor <;> ext ⟨a, t⟩ ⟨a', t'⟩ <;>
        simp [stringPass, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Prod.ext_iff,
          Fintype.sum_prod_type, hu', eq_comm] <;> split_ifs <;> simp
  | l :: L => by
      have h := successiveCablePassage_unitary (u l.1) (stringPass d u L) (hu l.1).1 (hu l.1).2
        (stringPass_unitary_of hu L).1 (stringPass_unitary_of hu L).2
      show (successiveCablePassage (letterPass d u l) (stringPass d u L))ᴴ *
          successiveCablePassage (letterPass d u l) (stringPass d u L) = 1 ∧
        successiveCablePassage (letterPass d u l) (stringPass d u L) *
          (successiveCablePassage (letterPass d u l) (stringPass d u L))ᴴ = 1
      rw [letterPass_eq_of_herm d u hh]
      exact h

include hh in
/-- **The unit law for a string** when its letters satisfy it. -/
theorem stringPass_rowSum_of (hrow : ∀ (b : Bool) (a : fineWire d b), ∑ a', passageBlock (u b) a a' = 1) :
    ∀ (L : List FineLetter) (a : stringWire d L), ∑ a', passageBlock (stringPass d u L) a a' = 1
  | [], a => by
      have e : ∀ a' : stringWire d [], passageBlock (stringPass d u []) a a' = 1 := fun a' => by
        ext t t'; simp [passageBlock, stringPass, Matrix.one_apply]
      simp [e]
  | l :: L, a => by
      obtain ⟨⟨v, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      rw [stringWire_sum_cons d l L]
      have e : ∀ v' s', passageBlock (stringPass d u (l :: L)) ((stringSplit d l L).symm (v, s))
          ((stringSplit d l L).symm (v', s')) = passageBlock (u l.1) v v' * passageBlock (stringPass d u L) s s' := by
        intro v' s'
        have := passageBlock_successiveCablePassage (letterPass d u l) (stringPass d u L) v v' s s'
        rw [passageBlock_letterPass d u hh] at this
        exact this
      simp only [e, ← Matrix.mul_sum, stringPass_rowSum_of hrow L s, Matrix.mul_one]
      exact hrow l.1 v

include hh in
/-- **Transparency for a string** when every letter passes the vector. -/
theorem stringPass_transparent_of {t₀ : Tw → ℂ} (ht : ∀ b, Transparent (u b) t₀) :
    ∀ L : List FineLetter, Transparent (stringPass d u L) t₀
  | [] => fun a b => by
      have e : passageBlock (stringPass d u []) a b = 1 := by
        ext t t'; simp [passageBlock, stringPass, Matrix.one_apply]
      rw [e, if_pos (Subsingleton.elim a b), Matrix.one_mulVec]
  | l :: L => fun a a' => by
      obtain ⟨⟨v, s⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a := ⟨stringSplit d l L a, by simp⟩
      obtain ⟨⟨v', s'⟩, rfl⟩ : ∃ p, (stringSplit d l L).symm p = a' := ⟨stringSplit d l L a', by simp⟩
      have e := passageBlock_successiveCablePassage (letterPass d u l) (stringPass d u L) v v' s s'
      rw [passageBlock_letterPass d u hh] at e
      change passageBlock (stringPass d u (l :: L)) _ _ *ᵥ t₀ = _
      rw [show passageBlock (stringPass d u (l :: L)) ((stringSplit d l L).symm (v, s))
          ((stringSplit d l L).symm (v', s')) = passageBlock (u l.1) v v' * passageBlock (stringPass d u L) s s' from e,
        ← Matrix.mulVec_mulVec, stringPass_transparent_of ht L s s']
      simp only [stringSplit_symm_eq_iff]
      by_cases hs : s = s'
      · subst hs
        simp only [if_true, and_true]
        exact ht l.1 v v'
      · simp [hs]

end Strings

section KeepsBank

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Pr : Presentation q q} (R : ResiduePalette Pr)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] {len : ℕ} (word : Fin len → Bool) (cur : Fin len → R.PortCurrent)
  (H : Matrix (Fin len → Fin q ⊕ Fin q) Tw ℂ)

/-- **(15.keeps) at a wire of the palette `R`**: a unitary passage of a string through the wire, realisable in
`R`, carrying `𝟙` across and passing a nonzero vector `t₀`, commutes with a realisable orthogonal projection on
the string that fixes `𝟙`. -/
theorem keeps_of_transparent_bank (Mi : BankAdjointData R) (iso : Hᴴ * H = 1)
    (wire : (1 : Matrix Tw Tw ℂ) ∈ R.currentCodeMapBank word word cur cur H H)
    (L : List FineLetter) (finite : (ResidueBoundaryGadget.rays R (operatorContour (stringWord d L) (stringWord d L))).Finite)
    (Cs : Matrix (Tw × stringWire d L) (stringWire d L × Tw) ℂ) (hU : Csᴴ * Cs = 1 ∧ Cs * Csᴴ = 1)
    (hrowSum : ∀ a, ∑ b, passageBlock Cs a b = 1) {t₀ : Tw → ℂ} (ht₀ : t₀ ≠ 0) (htr : Transparent Cs t₀)
    (hmem : Cs ∈ R.currentCodeMapBank (Fin.append (stringWord d L) word) (Fin.append word (stringWord d L))
      (Fin.append 0 cur) (Fin.append cur 0) (orderedProductChart (stringChart d L) H) (orderedProductChart H (stringChart d L)))
    {P : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pᴴ = P) (hPi : P * P = P)
    (hPr : P ∈ R.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hP1 : P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) : KeepsPart P Cs := by
  have : Nonempty Tw := by
    obtain ⟨t, -⟩ := Function.ne_iff.mp ht₀
    exact ⟨t⟩
  have one_ne : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := by
    intro h
    obtain ⟨s⟩ := stringWire_nonempty d L
    exact one_ne_zero (congrFun h s)
  have hrow := passage_unit_anchor hrowSum
  have htr' := passage_transparent_anchor htr
  have back : ∀ v w, Cs *ᵥ v = w → Csᴴ *ᵥ w = v := fun v w h => by
    rw [← h, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  have TR : RangeTransport Csᴴ (fun _ : stringWire d L => (1 : ℂ)) (fun _ => 1) P :=
    { unitaryLeft := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.2
      unitaryRight := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.1
      anchor := fun x => back _ _ (hrow x)
      projection := ⟨hPi, hPh⟩
      fixed := hP1 }
  have hmem' := Mi.adjoint_mem hmem
  have fin := finitePowerRays_transportedProjection_of_passage Mi iso (stringChart_isometry d L)
    (stringChart_isometry d L) finite hmem' wire hPr
  have hrange := TR.range_eq_kronecker one_ne fin
  have hP' := RangeTransport.projection_eq_of_anchor TR one_ne fin ht₀ (fun a => back _ _ (htr' a))
  rw [hP'] at hrange
  unfold transportedRange at hrange
  rw [Matrix.conjTranspose_conjTranspose] at hrange
  unfold KeepsPart
  calc Cs * (P ⊗ₖ (1 : Matrix Tw Tw ℂ)) = Cs * (Csᴴ * ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs) := by rw [hrange]
    _ = (Cs * Csᴴ) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs := by rw [hU.2, Matrix.one_mul]

end KeepsBank

section MemBank

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Pr : Presentation q q} (R : ResiduePalette Pr)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] {len : ℕ} (word : Fin len → Bool) (cur : Fin len → R.PortCurrent)
  (H : Matrix (Fin len → Fin q ⊕ Fin q) Tw ℂ)
  (u : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ)

theorem stringPass_nil_mem_bank (wire : (1 : Matrix Tw Tw ℂ) ∈ R.currentCodeMapBank word word cur cur H H) :
    stringPass d u [] ∈ R.currentCodeMapBank
      (Fin.append (stringWord d []) word) (Fin.append word (stringWord d [])) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (stringChart d []) H) (orderedProductChart H (stringChart d [])) := by
  have h := R.currentCodeMapBank_recastCuts wire
    (show stringLen [] + len = len by rw [stringLen_nil', Nat.zero_add])
    (show len + stringLen [] = len by rw [stringLen_nil', Nat.add_zero])
    (u' := Fin.append (stringWord d []) word) (v' := Fin.append word (stringWord d []))
    (p' := Fin.append 0 cur) (q' := Fin.append cur 0) (A' := orderedProductChart (stringChart d []) H)
    (B' := orderedProductChart H (stringChart d []))
    (by funext i; simp [stringWord, Fin.append, Fin.addCases, Fin.cast]; rfl)
    (by funext i; show _ = Fin.append word Fin.elim0 i; rw [Fin.append_elim0]; rfl)
    (by funext i; simp [Fin.append, Fin.addCases, Fin.cast]; rfl)
    (Fin.append_right_nil cur _ rfl).symm
    (Equiv.punitProd Tw) (Equiv.prodPUnit Tw)
    (by
      ext w ⟨⟨⟩, t⟩
      change H (fun i => w (Fin.cast _ i)) t =
        (1 : ℂ) * H (fun i => w (Fin.natAdd (stringLen []) i)) t
      rw [one_mul]
      congr 1
      funext i
      congr 1
      ext
      simp only [Fin.coe_natAdd, stringLen, Nat.zero_add]
      rfl)
    (by
      ext w ⟨t, ⟨⟩⟩
      change H (fun i => w (Fin.cast _ i)) t =
        H (fun i => w (Fin.castAdd (stringLen []) i)) t * (1 : ℂ)
      rw [mul_one]
      rfl)
  convert h using 1
  ext ⟨t, ⟨⟩⟩ ⟨⟨⟩, t'⟩
  simp [stringPass, Matrix.one_apply]
  rfl

include u in
theorem stringWire_one_mem_bank (hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      R.currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b))
    (hempty : (1 : Matrix Unit Unit ℂ) ∈ R.currentCodeMapBank Fin.elim0 Fin.elim0 0 0 emptyPacketChart emptyPacketChart) :
    ∀ L : List FineLetter, (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ∈
      R.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L)
  | [] => hempty
  | l :: L => by
    have h := R.currentCodeMapBank_parallel (hfine l.1) (stringWire_one_mem_bank hfine hempty L)
    rw [Matrix.one_kronecker_one, append_zero_zero] at h
    exact h

/-- **The passage of a string through the wire is realisable in `R`** when those of the fine classes are. -/
theorem stringPass_mem_bank (hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a')
    (iso : Hᴴ * H = 1) (wire : (1 : Matrix Tw Tw ℂ) ∈ R.currentCodeMapBank word word cur cur H H)
    (hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      R.currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b))
    (hempty : (1 : Matrix Unit Unit ℂ) ∈ R.currentCodeMapBank Fin.elim0 Fin.elim0 0 0 emptyPacketChart emptyPacketChart)
    (hletter : ∀ b : Bool, u b ∈ R.currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) word)
      (Fin.append word (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (d.F.chart b) H) (orderedProductChart H (d.F.chart b))) :
    ∀ L : List FineLetter, stringPass d u L ∈ R.currentCodeMapBank
      (Fin.append (stringWord d L) word) (Fin.append word (stringWord d L)) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (stringChart d L) H) (orderedProductChart H (stringChart d L))
  | [] => stringPass_nil_mem_bank d R word cur H u wire
  | l :: L => by
    have left := hletter l.1
    have right := stringPass_mem_bank hh iso wire hfine hempty hletter L
    have h := R.currentCodeMapBank_orderedCable (d.F.isometry l.1) (stringChart_isometry d L) iso
      (u l.1) (stringPass d u L) (hfine l.1) (stringWire_one_mem_bank d R u hfine hempty L) left right
    simp only [append_zero_zero] at h
    show successiveCablePassage (letterPass d u l) (stringPass d u L) ∈ _
    rw [letterPass_eq_of_herm d u hh]
    exact h

end MemBank

end SymPlGH.Paper.Section15Steps
