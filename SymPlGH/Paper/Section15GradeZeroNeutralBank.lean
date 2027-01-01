module

public import SymPlGH.Paper.Section15GradeZeroNeutral
public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Problem.Marked.MarkedOrderedCable
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Paper.Section13LabelWireConjugation

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.31: the passage of a string of fine classes through a wire is realisable

For a wire `T` that the fine classes pass, the passage `c_X` of a string `X` of fine classes and their duals
through `T` is realisable, from the leg `X` beside `T` to `T` beside `X` (`stringPass_mem`); the chart of a
string is an isometry (`stringChart_isometry`) and its identity is realisable (`stringWire_one_mem`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

theorem stringChart_isometry : ∀ L : List FineLetter, (stringChart d L)ᴴ * stringChart d L = 1
  | [] => emptyPacketChart_isometry
  | l :: L => orderedProductChart_isometry _ _ (d.F.isometry l.1) (stringChart_isometry L)

include d in
theorem emptyWire_mem : (1 : Matrix Unit Unit ℂ) ∈ X.palette.currentCodeMapBank Fin.elim0 Fin.elim0 0 0
    emptyPacketChart emptyPacketChart := by
  have h := SymPlGH.Evaluation.Odd.Fine.FineCodeData.emptyWire d
  have hs : (Typed.shores (Decision.Spaces.Word.empty : Decision.Spaces.Word (Typed.Letter X.palette))) =
      (Fin.elim0 : Fin 0 → Bool) := funext fun i => i.elim0
  have hc : (Typed.currents (Decision.Spaces.Word.empty : Decision.Spaces.Word (Typed.Letter X.palette))) =
      (0 : Fin 0 → X.palette.PortCurrent) := funext fun i => i.elim0
  have he : SymPlGH.Record.Direct.emptyChart q = emptyPacketChart := rfl
  rw [hs, hc, he] at h
  exact h

theorem stringWire_one_mem : ∀ L : List FineLetter,
    (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ∈ X.palette.currentCodeMapBank (stringWord d L) (stringWord d L)
      0 0 (stringChart d L) (stringChart d L)
  | [] => emptyWire_mem d
  | l :: L => by
    have h := X.palette.currentCodeMapBank_parallel (d.F.wire l.1) (stringWire_one_mem L)
    rw [Matrix.one_kronecker_one, append_zero_zero] at h
    exact h

theorem stringLen_nil' : stringLen [] = 0 := rfl

namespace FineSidesWire

variable {d} {B : Bool → Prop} (W : FineSidesWire d B)

theorem stringPass_nil_mem : stringPass d W.pass [] ∈ X.palette.currentCodeMapBank
    (Fin.append (stringWord d []) W.word) (Fin.append W.word (stringWord d [])) 0 0
    (orderedProductChart (stringChart d []) W.chart) (orderedProductChart W.chart (stringChart d [])) := by
  have h := X.palette.currentCodeMapBank_recastCuts W.wire
    (show stringLen [] + W.len = W.len by rw [stringLen_nil', Nat.zero_add]) (show W.len + stringLen [] = W.len by rw [stringLen_nil', Nat.add_zero])
    (u' := Fin.append (stringWord d []) W.word) (v' := Fin.append W.word (stringWord d []))
    (p' := 0) (q' := 0) (A' := orderedProductChart (stringChart d []) W.chart)
    (B' := orderedProductChart W.chart (stringChart d []))
    (by funext i; simp [stringWord, Fin.append, Fin.addCases, Fin.cast]; rfl)
    (by funext i; show _ = Fin.append W.word Fin.elim0 i; rw [Fin.append_elim0]; rfl)
    rfl rfl (Equiv.punitProd W.Tw) (Equiv.prodPUnit W.Tw)
    (by
      ext u ⟨⟨⟩, t⟩
      change W.chart (fun i => u (Fin.cast _ i)) t =
        (1 : ℂ) * W.chart (fun i => u (Fin.natAdd (stringLen []) i)) t
      rw [one_mul]
      congr 1
      funext i
      congr 1
      ext
      simp only [Fin.coe_natAdd, stringLen, Nat.zero_add]
      rfl)
    (by
      ext u ⟨t, ⟨⟩⟩
      change W.chart (fun i => u (Fin.cast _ i)) t =
        W.chart (fun i => u (Fin.castAdd (stringLen []) i)) t * (1 : ℂ)
      rw [mul_one]
      rfl)
  convert h using 1
  ext ⟨t, ⟨⟩⟩ ⟨⟨⟩, t'⟩
  simp [stringPass, Matrix.one_apply]
  rfl

/-- **The passage of a string of fine classes of the sides `B` through `T` is realisable.** -/
theorem stringPass_mem : ∀ L : List FineLetter, (∀ l ∈ L, B l.1) → stringPass d W.pass L ∈ X.palette.currentCodeMapBank
    (Fin.append (stringWord d L) W.word) (Fin.append W.word (stringWord d L)) 0 0
    (orderedProductChart (stringChart d L) W.chart) (orderedProductChart W.chart (stringChart d L))
  | [], _ => W.stringPass_nil_mem
  | l :: L, hL => by
    have hl := hL l List.mem_cons_self
    have left := W.pass_actual l.1 hl
    have right := stringPass_mem L fun l' h' => hL l' (List.mem_cons_of_mem _ h')
    rw [← append_zero_zero (a := 1) (b := W.len), ← append_zero_zero (a := W.len) (b := 1)] at left
    rw [← append_zero_zero (a := stringLen L) (b := W.len), ← append_zero_zero (a := W.len) (b := stringLen L)] at right
    have h := X.palette.currentCodeMapBank_orderedCable (d.F.isometry l.1) (stringChart_isometry d L) W.iso
      (W.pass l.1) (stringPass d W.pass L) (d.F.wire l.1) (stringWire_one_mem d L) left right
    simp only [append_zero_zero] at h
    show successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L) ∈ _
    rw [W.letterPass_pass l hl]
    exact h

end FineSidesWire

namespace FinePassedWire

variable {d} (W : FinePassedWire d)

theorem stringPass_nil_mem : stringPass d W.pass [] ∈ X.palette.currentCodeMapBank
    (Fin.append (stringWord d []) W.word) (Fin.append W.word (stringWord d [])) 0 0
    (orderedProductChart (stringChart d []) W.chart) (orderedProductChart W.chart (stringChart d [])) :=
  FineSidesWire.stringPass_nil_mem W.toSides

/-- **The passage of a string of fine classes through `T` is realisable.** -/
theorem stringPass_mem (L : List FineLetter) : stringPass d W.pass L ∈ X.palette.currentCodeMapBank
    (Fin.append (stringWord d L) W.word) (Fin.append W.word (stringWord d L)) 0 0
    (orderedProductChart (stringChart d L) W.chart) (orderedProductChart W.chart (stringChart d L)) :=
  FineSidesWire.stringPass_mem W.toSides L fun _ _ => trivial

end FinePassedWire

end SymPlGH.Paper.Section15Steps
