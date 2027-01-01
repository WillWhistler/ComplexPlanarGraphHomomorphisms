module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapLiveRead

/-! # At matching reader labels the wrap gate covers the selected subspace -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

open SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)


/-- Coverage through the two matched readers of a cup. -/
theorem readCupT_rangeO {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hF : sd.val = sf.val → FactorProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (hsd : sd.val = sf.val)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [y, y'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ)
    (hag : R.Agree [y, y'] (fun k => if k = 0 then sf.val else sd.val) (readsPos [y, y'] ℓ.2.2)) :
    (∃ Z : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) *
          (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [y, y'])) ℓ * Z) =
        R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val])) := by
  classical
  have hO : R.selAtO laws [y, y'] (optPos [some sf.val, some sd.val]) =
      R.selAt laws [y, y'] (fun k => if k = 0 then sf.val else sd.val) :=
    selAtO_pair_some_some laws y y' sf.val sd.val
  have hU := R.unitOf_comp laws cupT _ ℓ hc
  rw [unitOf_readsOn laws [y, y'] ℓ.2.2 hc.2.1] at hU
  rw [hU, hO]
  have hm := R.selAt_mul laws [y, y'] (fun k => if k = 0 then sf.val else sd.val) (readsPos [y, y'] ℓ.2.2)
  rw [ite_eq_left hag] at hm
  obtain ⟨Z, hZ⟩ := hF hsd ℓ.2.1 hc.1
  rw [hO] at hZ
  refine ⟨Z, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (R.selAt laws [y, y'] (readsPos [y, y'] ℓ.2.2)), hm, hZ]

/-- The two reader positions of the wrap gate are at offsets 13 and 16. -/
theorem readCupGateT_range {y y' : Fin R.letters} (cupT : Expr R.signature [] [y, y'])
    (sf : Fin (R.readerCount y)) (sd : Fin (R.readerCount y'))
    (hF : sd.val = sf.val → FactorProp R laws (optPos [some sf.val, some sd.val]) _ _ cupT)
    (hsd : sd.val = sf.val)
    (ℓ : Expr.Labels R.Perms R.readerCount (readCupGateT cupT))
    (hc : R.ConsistentNode laws (readCupGateT cupT) ℓ)
    (h7 : Expr.arity cupT = 7)
    (h13 : valsAt (readCupGateT cupT) ℓ 13 = sd.val)
    (h16 : valsAt (readCupGateT cupT) ℓ 16 = sd.val) :
    (∃ Z : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim [y, y']) L.K,
      R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y']) *
          (R.unitOf laws (readCupGateT cupT) ℓ * Z) =
        R.selOn laws [y, y'] (EndSelP y y' sf sd [y, y'])) := by
  have hU := R.unitOf_comp laws _ _ ℓ hc
  have h2 : R.unitOf laws (Expr.tensor (Expr.id [y]) (Expr.id (S := R.signature) [y'])) ℓ.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [y] _ ℓ.2.2 hc.2.1, R.unitOf_id laws [y'] _ hc.2.1.2.1, passOnR_one]
    exact Matrix.submatrix_one_equiv _
  rw [h2, Matrix.one_mul] at hU
  rw [hU, ← selOn_endSelP_pair_mul laws sf sd]
  have hp : R.appendPosO [] (fun _ => none) (optPos [some sf.val, some sd.val]) =
      optPos [some sf.val, some sd.val] := by
    funext k
    simp [RecordDatum.appendPosO]
  have hag : R.Agree [y, y'] (fun k => if k = 0 then sf.val else sd.val)
      (readsPos [y, y'] ℓ.2.1.2.2.2.2) := by
    have hs := ((labShift_comp_left _ _ ℓ).trans (labShift_tensor_right _ _ ℓ.2.1)).trans
      (labShift_comp_right cupT _ ℓ.2.1.2.2)
    rw [h7] at hs
    intro k hk
    rcases k with _|_|k
    · exact hsd.symm.trans (h13.symm.trans (hs.2 2 (by change 2 < 7; decide)))
    · exact h16.symm.trans (hs.2 5 (by change 5 < 7; decide))
    · simp at hk
  obtain ⟨Z, hZ⟩ := readCupT_rangeO laws cupT sf sd hF hsd ℓ.2.1.2.2 hc.1.2.1 hag
  obtain ⟨Z', hZ'⟩ := R.exists_factor_sel_tensor_id_left laws [] _ ℓ.2.1 hc.1 _ ⟨Z, hZ⟩
  rw [hp] at hZ'
  exact ⟨Z', by rw [Matrix.mul_assoc]; erw [hZ']; rfl⟩


end SymPlGH.Paper.StepsDiscs
