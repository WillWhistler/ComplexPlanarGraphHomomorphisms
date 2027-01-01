module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberLinesPass

/-!
# Two blocks of lines side by side are one block of lines

Lemmas 13.19 and 13.28 (cabling: a word of lines is the concatenation of its lines).

At a placement of a member frame (lines with the last line outermost), the line word of the sorts `τ₁` followed by
the line word of the sorts `τ₂` is the line word of `Fin.append τ₁ τ₂`, up to reassociation; the identity on the
lines between them is a member (`LinesPlacement.linesAppend_mem`, by induction on the second block, read on the lines
by `LineCoords.linesAppendMat` so that the sorts of the joined block need agree with `Fin.append τ₁ τ₂` only
pointwise). At the placement of a code family it is read on the points (`linesAppendMat`, `linesAppend_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- `Fin.append u v` at a `castSucc` position is `Fin.append u (Fin.init v)` there. -/
theorem append_castSucc' {α : Type} {m k : ℕ} (u : Fin m → α) (v : Fin (k + 1) → α) (l : Fin (m + k)) :
    Fin.append u v l.castSucc = Fin.append u (Fin.init v) l := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [Fin.append_left, show (Fin.castAdd k i).castSucc = Fin.castAdd (k + 1) i from rfl, Fin.append_left]
  · rw [Fin.append_right, show (Fin.natAdd m i).castSucc = Fin.natAdd m i.castSucc from rfl, Fin.append_right]
    rfl

/-- `Fin.append u v` at the last position is the last entry of `v`. -/
theorem append_last' {α : Type} {m k : ℕ} (u : Fin m → α) (v : Fin (k + 1) → α) :
    Fin.append u v (Fin.last (m + k)) = v (Fin.last k) := by
  rw [show Fin.last (m + k) = Fin.natAdd m (Fin.last k) from rfl, Fin.append_right]

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP)

/-- **Two blocks of lines joined into one**, on the lines. -/
def linesAppendMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (p₁ + p₂) → D.sorts) :
    Matrix (Lc.LinesTup τ') (Lc.LinesTup τ₁ × Lc.LinesTup τ₂) ℂ :=
  fun y' yy => if ∀ l, Lc.linePt (y' l) =
    Fin.append (fun l => Lc.linePt (yy.1 l)) (fun l => Lc.linePt (yy.2 l)) l then 1 else 0

end LineCoords

namespace LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (Lp : LinesPlacement D sortP (Rp := Rp))

/-- **Two blocks of lines side by side are one block** (Lemma 13.28, cabling): a member from the two line words to the
line word of the joined sorts. -/
theorem linesAppend_mem {p₁ : ℕ} (τ₁ : Fin p₁ → D.sorts) : ∀ {p₂ : ℕ} (τ₂ : Fin p₂ → D.sorts)
    (τ' : Fin (p₁ + p₂) → D.sorts), (∀ l, τ' l = Fin.append τ₁ τ₂ l) →
    Lp.linesAppendMat τ₁ τ₂ τ' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.linesWord τ₁)) (shores (Lp.linesWord τ₂))) (shores (Lp.linesWord τ'))
      (Fin.append (currents (Lp.linesWord τ₁)) (currents (Lp.linesWord τ₂))) (currents (Lp.linesWord τ'))
      (orderedProductChart (Lp.linesChart τ₁) (Lp.linesChart τ₂)) (Lp.linesChart τ')
  | 0, τ₂, τ', h => by
    have hl : ∀ l, τ' l = τ₁ l := fun l => by rw [h, Fin.append_right_nil τ₁ τ₂ rfl]; rfl
    have la := Lp.linesAcross_mem τ₁ τ' hl
    let e : Lp.LinesTup τ₂ ≃ Unit := ⟨fun _ => (), fun _ i => i.elim0, fun _ => funext fun i => i.elim0,
      fun _ => rfl⟩
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ₁)) (shores (Lp.linesWord τ₂))) (v' := shores (Lp.linesWord τ'))
      (p' := Fin.append (currents (Lp.linesWord τ₁)) (currents (Lp.linesWord τ₂)))
      (q' := currents (Lp.linesWord τ'))
      (A' := orderedProductChart (Lp.linesChart τ₁) (Lp.linesChart τ₂)) (B' := Lp.linesChart τ') la rfl rfl
      (Fine.append_emptyRight _ _) rfl (Fine.append_emptyRight _ _) rfl
      ((Equiv.prodPUnit _).symm.trans ((Equiv.refl _).prodCongr e.symm)).symm (Equiv.refl _)
      (by
        ext z ⟨y, u⟩
        change Lp.linesChart τ₁ _ y = Lp.linesChart τ₁ _ y * 1
        rw [mul_one]
        rfl) (by ext z y; rfl)
    refine (congrArg (· ∈ _) ?_).mpr r
    ext y' ⟨y, u⟩
    change (if (∀ l, Lp.linePt (y' l) = Fin.append (fun l => Lp.linePt (y l)) (fun l => Lp.linePt (u l)) l)
        then (1 : ℂ) else 0) = (if (∀ l, Lp.linePt (y' l) = Lp.linePt (y l)) then (1 : ℂ) else 0)
    refine if_congr ⟨fun hA l => ?_, fun hB l => ?_⟩ rfl rfl
    · rw [hA l, Fin.append_right_nil (fun l => Lp.linePt (y l)) (fun l => Lp.linePt (u l)) rfl]
      rfl
    · rw [hB l, Fin.append_right_nil (fun l => Lp.linePt (y l)) (fun l => Lp.linePt (u l)) rfl]
      rfl
  | p₂ + 1, τ₂, τ', h => by
    have ih := linesAppend_mem τ₁ (Fin.init τ₂) (Fin.init τ') (fun l => by
      simp only [Fin.init]
      rw [h, append_castSucc'])
    have cl := Lp.wireAcross_mem (τ₂ (Fin.last p₂)) (τ' (Fin.last (p₁ + p₂))) (by rw [h, append_last'])
    have P' := Rp.currentCodeMapBank_assocInputRight (Rp.currentCodeMapBank_parallel ih cl)
    have r := Rp.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (Lp.linesWord τ₁)) (shores (Lp.linesWord τ₂))) (v' := shores (Lp.linesWord τ'))
      (p' := Fin.append (currents (Lp.linesWord τ₁)) (currents (Lp.linesWord τ₂)))
      (q' := currents (Lp.linesWord τ'))
      (A' := orderedProductChart (Lp.linesChart τ₁) (Lp.linesChart τ₂)) (B' := Lp.linesChart τ') P' rfl rfl
      (congrArg (Fin.append (shores (Lp.linesWord τ₁)))
        (shores_tensor (Lp.linesWord (Fin.init τ₂)) (Lp.lineWord (τ₂ (Fin.last p₂)))).symm)
      (shores_tensor _ _).symm
      (congrArg (Fin.append (currents (Lp.linesWord τ₁)))
        (currents_tensor (Lp.linesWord (Fin.init τ₂)) (Lp.lineWord (τ₂ (Fin.last p₂)))).symm)
      (currents_tensor _ _).symm
      ((Equiv.refl _).prodCongr (Lp.snocLines τ₂)) (Lp.snocLines τ') (by ext z x; rfl) (by ext z x; rfl)
    refine (congrArg (· ∈ _) ?_).mpr r
    ext y' ⟨y₁, y₂⟩
    change (if (∀ l, Lp.linePt (y' l) = Fin.append (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (y₂ l)) l)
        then (1 : ℂ) else 0) =
      (if (∀ l, Lp.linePt (Fin.init y' l) =
          Fin.append (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (Fin.init y₂ l)) l) then (1 : ℂ) else 0) *
      (if Lp.linePt (y' (Fin.last (p₁ + p₂))) = Lp.linePt (y₂ (Fin.last p₂)) then (1 : ℂ) else 0)
    rw [ite_zero_mul_ite_zero, one_mul]
    refine if_congr ⟨fun hA => ⟨fun l => ?_, ?_⟩, fun hB l => ?_⟩ rfl rfl
    · exact (hA l.castSucc).trans (append_castSucc' (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (y₂ l)) l)
    · exact (hA (Fin.last (p₁ + p₂))).trans (append_last' (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (y₂ l)))
    · induction l using Fin.lastCases with
      | last => exact hB.2.trans (append_last' (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (y₂ l))).symm
      | cast l =>
        exact (hB.1 l).trans (append_castSucc' (fun l => Lp.linePt (y₁ l)) (fun l => Lp.linePt (y₂ l)) l).symm

end LinesPlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts}

/-- **Two blocks of lines joined into one**, on the points. -/
def linesAppendMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts) (τ' : Fin (p₁ + p₂) → D.sorts) :
    Matrix (F.Tup τ') (F.Tup τ₁ × F.Tup τ₂) ℂ :=
  fun y' yy => if ∀ l, ptOf τ' y' l = Fin.append (ptOf τ₁ yy.1) (ptOf τ₂ yy.2) l then 1 else 0

/-- **Two blocks of code lines joined into one are two blocks of the lines of the points joined.** -/
theorem codeLineCoords_linesAppendMat {p₁ p₂ : ℕ} (τ₁ : Fin p₁ → D.sorts) (τ₂ : Fin p₂ → D.sorts)
    (τ' : Fin (p₁ + p₂) → D.sorts) :
    (codeLineCoords D F).linesAppendMat τ₁ τ₂ τ' = linesAppendMat τ₁ τ₂ τ' :=
  rfl

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (S : SlotPlacementData D F (Rp := Rp))

namespace SlotPlacementData

/-- **Two blocks of lines side by side are one block** (Lemma 13.28, cabling): a member from the two line words to the
line word of the joined sorts. -/
theorem linesAppend_mem {p₁ : ℕ} (τ₁ : Fin p₁ → D.sorts) {p₂ : ℕ} (τ₂ : Fin p₂ → D.sorts)
    (τ' : Fin (p₁ + p₂) → D.sorts) (h : ∀ l, τ' l = Fin.append τ₁ τ₂ l) :
    linesAppendMat (F := F) τ₁ τ₂ τ' ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.linesWord τ₁)) (shores (S.linesWord τ₂))) (shores (S.linesWord τ'))
      (Fin.append (currents (S.linesWord τ₁)) (currents (S.linesWord τ₂))) (currents (S.linesWord τ'))
      (orderedProductChart (S.linesChart τ₁) (S.linesChart τ₂)) (S.linesChart τ') :=
  S.toLines.linesAppend_mem τ₁ τ₂ τ' h

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
