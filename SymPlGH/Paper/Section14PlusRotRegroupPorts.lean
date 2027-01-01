module

public import SymPlGH.Paper.Section14PlusRotRegroupAtoms
public import SymPlGH.Paper.Section14PlusRotRegroupWrapsInd
public import SymPlGH.Paper.Section14PlusDetachedPlain
public import SymPlGH.Paper.Section14PlusRotSideExpand
public import SymPlGH.Paper.Section14PlusLightNodeSimTurns

/-!
# The conditions on the cups and the ports of the regrouping at the expansion (proof of Lemma 14.36, with Lemma 14.43)

At the data of the summed terms of the expansion (`plusPTData`) every expansion of a compressed expression without
occurrences acts trivially on the register (Lemmas 14.23 and 14.24), so with no keys it commutes with the left action
(`plus_lCc_nil_of_occFree`) and keeps the permutation of its words (`plus_uTc_of_occFree`). Hence:

* `cupsOK_plus`: the cups of the lists of ports have their words, no keys, commute with the left action and keep the
  permutation of their words (`CupsOK`);
* `rotPortOK_plus`: at a port of a node before the duals, the cup of the leaves of its string is its genuine cup, its
  string is listed, and the crossings of the colour wires of the two sides with it have their words and no keys and
  commute with the left action and keep the permutation of their words (`RotPortOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open scoped Kronecker

attribute [local instance] Classical.propDecidable

/-! ## Words of typed expressions -/

theorem words_of_typed {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
    {c : CExpr S} {U V : List (Fin n)} (h : CExpr.Typed X ws c U V) : Words X ws c U V := by
  intro u v x p hx
  obtain ⟨E, ps, he⟩ := h
  rw [he, Option.some.injEq, Prod.mk.injEq] at hx
  obtain ⟨h1, -⟩ := hx
  cases h1
  exact ⟨rfl, rfl⟩

theorem pw_eq_lw {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (ps : List (ℕ × Bool)) :
    Cat.pw ws ps = lw (P := P) (Cat.pws ws ps) := by
  simp only [PlusCatalogue.pw, PlusCatalogue.pws, List.map_flatMap]
  rfl

theorem occFree_cupPorts {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) :
    ∀ ps : List (ℕ × Bool), OccFree (Cat.cupPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | p :: q :: ps => by
      simp only [PlusCatalogue.cupPorts, OccFree, occFree_cupPorts Cat ws (q :: ps), Bool.and_self]

theorem denLeftComm_one_kron {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    (laws : R.Laws) {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] (M : Matrix V Y L.K) :
    DenLeftComm laws ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ M) := by
  intro x
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]

section Generic

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {d : ℕ} {Dt : PTData P.R.signature d}

/-- The crossings of the colour wires of a side with a port have no occurrence. -/
theorem occFree_sideChi (qp : ℕ × Bool) : ∀ o : Option (RotSide P),
    OccFree (flatten Cat ws (sideChi Cat ws qp o)) = true
  | none => occFree_idPorts Cat ws _
  | some sp => by
      simp only [sideChi, flatten, crossPiece, crossDualPiece, crossDualExpr, OccFree, occFree_idPorts,
        occFree_crossRight_ports, PlusCatalogue.crossLeft, occFree_crossLeftRev, Bool.and_self]

/-- **The crossings of the colour wires of a side with a port** have their words, no keys, commute with the left action
and keep the permutation of their words, where the expressions without occurrences and keys do. -/
theorem sideChi_ok (hlc : ∀ c, OccFree c = true → LCc Dt P.X (Cat.plusProgram ws) c [])
    (hut : ∀ c, OccFree c = true → UTc Dt P.X (Cat.plusProgram ws) c)
    (hl : Cat.WordsListed ws) {qp : ℕ × Bool} (hq : Cat.PortOK ws qp) (o : Option (RotSide P)) :
    Words P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws qp o))
        (lw (rotSideColours Cat o) ++ lw (Cat.pws ws [qp])) (lw (Cat.pws ws [qp]) ++ lw (rotSideColours Cat o)) ∧
      KOk P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws qp o)) [] ∧
      LCc Dt P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws qp o)) [] ∧
      UTc Dt P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws qp o)) := by
  refine ⟨?_, ?_, hlc _ (occFree_sideChi qp o), hut _ (occFree_sideChi qp o)⟩
  · rcases o with _ | sp
    · have hL : Cat.Listed (Cat.pws ws [qp]) := fun a ha =>
        PlusCatalogue.portWordAt_listed hl qp a (by simpa [PlusCatalogue.pws] using ha)
      have h := (unitOn_wrapI (Dt := Dt) Cat ws hL).words
      simp only [sideChi, rotSideColours, lw, List.map_nil, List.nil_append, List.append_nil]
      exact h
    · have hq' : ∀ p ∈ [qp], Cat.PortOK ws p := by simpa using hq
      have hA : ∀ c, Cat.Listed [Cat.colourLetter sp.side c] := fun c => by simp
      have t1 := typed_tensor (PlusCatalogue.typed_idPorts (Cat := Cat) (ws := ws)
        (leafPorts Cat ws [Cat.colourLetter sp.side true])) (PlusCatalogue.typed_crossRight hl sp.side [qp] hq')
      have t2 := typed_tensor (typed_crossDualExpr hl sp.side [qp] hq') (PlusCatalogue.typed_idPorts (Cat := Cat)
        (ws := ws) (leafPorts Cat ws [Cat.colourLetter sp.side false]))
      simp only [pw_eq_lw, pws_leafPorts _ (hA true)] at t1
      simp only [pw_eq_lw, pws_leafPorts _ (hA false)] at t2
      have t := typed_comp t1 (typed_congr t2 (by simp [pw_eq_lw]) rfl)
      refine words_of_typed (typed_congr t ?_ ?_)
      · simp [rotSideColours, colourPair, pw_eq_lw]
      · simp [rotSideColours, colourPair, pw_eq_lw]
  · refine kOk_of_count ?_
    rcases o with _ | sp
    · exact (plusVarCount_idPorts Cat ws _).symm
    · simp [sideChi, flatten, crossPiece, crossDualPiece, crossDualExpr, plusVarCount, plusVarCount_idPorts,
        plusVarCount_crossRight, plusVarCount_crossLeft]

/-- **The conditions at a port** (`RotPortOK`), where the expressions without occurrences and keys commute with the left
action and keep the permutation of their words, and the cup of the leaves of the string of the port is its genuine
cup. -/
theorem rotPortOK_of (hlc : ∀ c, OccFree c = true → LCc Dt P.X (Cat.plusProgram ws) c [])
    (hut : ∀ c, OccFree c = true → UTc Dt P.X (Cat.plusProgram ws) c)
    (hl : Cat.WordsListed ws) {qp : ℕ × Bool} (hq : Cat.PortOK ws qp)
    (hcup : DEq Dt P.X (Cat.plusProgram ws) (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [qp]))) [] (.cup qp) [])
    (oR oL : Option (RotSide P)) : RotPortOK Cat ws Dt oR oL qp := by
  have hL : Cat.Listed (Cat.pws ws [qp]) := fun a ha =>
    PlusCatalogue.portWordAt_listed hl qp a (by simpa [PlusCatalogue.pws] using ha)
  obtain ⟨wL, kL, lL, uL⟩ := sideChi_ok hlc hut hl hq oL
  obtain ⟨wR, kR, -, -⟩ := sideChi_ok hlc hut hl hq oR
  exact ⟨hcup, hL, wL, kL, wR, kR, lL, uL⟩

end Generic

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

/-- **An expression without occurrences, with no keys, commutes with the left action** at the expansion. -/
theorem plus_lCc_nil_of_occFree {ws : WordProgram} (c : CExpr (plusRD X R ex).signature) (hc : OccFree c = true) :
    LCc (plusPTData X R ex) (plusX X R ex) ws c [] := by
  intro ρ α u v x p h
  rw [keyCodesL_nil]
  have e := plus_den_noCodes_of_occFree c hc h ρ
  change DenLeftComm _ ((plusPTData X R ex).den ρ x fun _ => none)
  rw [e]
  exact denLeftComm_one_kron _ _

/-- **An expression without occurrences keeps the permutation of its words** at the expansion. -/
theorem plus_uTc_of_occFree {ws : WordProgram} (c : CExpr (plusRD X R ex).signature) (hc : OccFree c = true) :
    UTc (plusPTData X R ex) (plusX X R ex) ws c := by
  intro u v x p h
  exact (plainAt_of_coupons _ _ _ _ x (allCoupons_expand_of_occFree _ (allCoupons_plusX_table X R ex)
    (allCoupons_plusX_cup X R ex) (allCoupons_plusX_cap X R ex) c hc h)).1

variable (Cat : PlusCatalogue (plusDataAt X R ex)) (ws : WordProgram)

/-- **The conditions on the cups at the expansion** (`CupsOK`), where the words of the program are listed. -/
theorem cupsOK_plus (hl : Cat.WordsListed ws) : CupsOK Cat ws (plusPTData X R ex) := by
  intro ps
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := words_of_typed (PlusCatalogue.typed_cupPorts hl ps)
    rwa [pw_eq_lw, pw_eq_lw] at h
  · exact kOk_of_count (plusVarCount_cupPorts Cat ws ps).symm
  · exact plus_lCc_nil_of_occFree _ (occFree_cupPorts Cat ws ps)
  · exact plus_uTc_of_occFree _ (occFree_cupPorts Cat ws ps)

variable {Cat ws}

/-- **The cup of the leaves of the string of a port is its genuine cup** at the expansion, under the hypotheses on the
pieces. -/
theorem deq_cupLeaves_plus {dimE : ℕ → ℕ} (h : PieceHyps Cat ws dimE) (qp : ℕ × Bool) :
    DEq (plusPTData X R ex) (plusDataAt X R ex).X (Cat.plusProgram ws)
      (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [qp]))) [] (.cup qp) [] := by
  have hl := h.listed
  have hL : Cat.Listed (Cat.pws ws [qp]) := h.pws [qp]
  have ew : Cat.pws ws [qp] = portWordAt (Cat.plusProgram ws) qp := by simp [PlusCatalogue.pws]
  have c1 := cden_cupPorts h (leafPorts Cat ws (Cat.pws ws [qp]))
  rw [pws_leafPorts _ hL] at c1
  rw [ew] at c1 hL ⊢
  have c2 := cden_cup (pw := Cat.plusProgram ws) h.turns qp (h.dfits (h.port qp))
  have hF := freeOK_plus_of_cden (plusVarCount_cupPorts Cat ws _) rfl c1 c2
  obtain ⟨E, ps, hE⟩ := PlusCatalogue.typed_cupPorts hl (leafPorts Cat ws (portWordAt (Cat.plusProgram ws) qp))
  obtain ⟨E', ps', hE'⟩ := PlusCatalogue.typed_cup1 hl qp
  obtain ⟨hu, hv, hval⟩ := hF.2.2 _ _ _ _ _ _ _ _ hE hE'
  exact deq_free hE hE' hu hv hval

/-- **The conditions at a port of a node before the duals at the expansion** (`RotPortOK`), under the hypotheses on the
pieces. -/
theorem rotPortOK_plus {dimE : ℕ → ℕ} (h : PieceHyps Cat ws dimE) {qp : ℕ × Bool} (hq : Cat.PortOK ws qp)
    (oR oL : Option (RotSide (plusDataAt X R ex))) : RotPortOK Cat ws (plusPTData X R ex) oR oL qp :=
  by
    refine rotPortOK_of ?_ ?_ h.listed hq ?_ oR oL
    · intro c hc
      exact plus_lCc_nil_of_occFree c hc
    · intro c hc
      exact plus_uTc_of_occFree c hc
    · exact deq_cupLeaves_plus h qp

end Plus

end SymPlGH.Paper.Section14Composite
