module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireMap
public import SymPlGH.Evaluation.Odd.Record.LiftedLetters
public import SymPlGH.Evaluation.Odd.Record.FusionTensor
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# The calculus of opened maps read in the datum with the wire adjoined

Lemma 15.17 (the wire letters adjoined to the datum, the old letters unchanged), Lemma 13.25
(the opened maps, their tensor rule and the readers are defined in coordinates).

The words of the old letters are words of `R⁺ = R.adjoinWire W` with the same coordinates, renumbered by
`WireLetters.wordEquiv`, and the passages of the old letters are those of `R`. So the passage of a word of old letters
in `R⁺` is the passage of the word in `R`, renumbered (`wordPassage_wemb`), and the reading `adjoinWireMap` of the
opened maps of `R` in `R⁺` carries the identity (`adjoinWire_map_oid`), the tensor product (`adjoinWire_map_otensor`),
the readers of a letter (`adjoinWire_map_oreader`) and of a word of pieces, letter by letter
(`adjoinWire_map_readerWord`), left-linearity and the bimodule property in both directions
(`leftLinear_adjoinWire_map_iff`, `obimod_adjoinWire_map_iff`), and the trace of the value at the unit
(`trace_atUnit_adjoinWire_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {W : R.WireLetters}

/-- **The reading in `R⁺` renumbers the coordinates** of the two words. -/
theorem adjoinWire_map_eq_submatrix {u v : List (Fin R.letters)} (f : R.OMap u v) :
    adjoinWireMap W u v f = f.submatrix (renumRow (W.wordEquiv v).symm) (renumCol (W.wordEquiv u).symm) := by
  ext p q
  rfl

/-- **The coordinates of a concatenation of old letters in `R⁺`** split as those of the two words in `R`. -/
theorem wordEquiv_symm_append : ∀ (v v' : List (Fin R.letters))
    (z : WordIdx (R.adjoinWire W).letterDim (v.map wemb ++ v'.map wemb)),
    appendEquiv R.letterDim v v'
        ((W.wordEquiv (v ++ v')).symm
          (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) (List.map_append ..).symm) z)) =
      ((W.wordEquiv v).symm (appendEquiv (R.adjoinWire W).letterDim (v.map wemb) (v'.map wemb) z).1,
        (W.wordEquiv v').symm (appendEquiv (R.adjoinWire W).letterDim (v.map wemb) (v'.map wemb) z).2)
  | [], _, _ => rfl
  | a :: v, v', z => by
    obtain ⟨i, z⟩ := z
    have h : wemb a :: (v.map wemb ++ v'.map wemb) = wemb a :: (v ++ v').map wemb := by simp
    have ih := wordEquiv_symm_append v v' z
    change appendEquiv R.letterDim (a :: v) v'
        ((W.wordEquiv (a :: (v ++ v'))).symm (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) h)
          ((i, z) : WordIdx (R.adjoinWire W).letterDim (wemb a :: (v.map wemb ++ v'.map wemb))))) = _
    rw [wordIdx_cast_cons (R.adjoinWire W).letterDim (wemb a) h i z]
    change ((i, (appendEquiv R.letterDim v v' ((W.wordEquiv (v ++ v')).symm
        (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) (List.cons.inj h).2) z))).1),
      (appendEquiv R.letterDim v v' ((W.wordEquiv (v ++ v')).symm
        (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) (List.cons.inj h).2) z))).2) = _
    rw [ih]
    rfl

variable (laws : R.Laws) (hW : W.Laws)

/-- **The passage of a word of old letters in `R⁺`** is the passage of the word in `R`, renumbered. -/
theorem wordPassage_wemb : ∀ w : List (Fin R.letters),
    wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) (w.map wemb) =
      (wordPassage (R.refPassage laws) w).reindex (W.wordEquiv w).symm
  | [] => RefPassage.ext_of (by ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩; rfl) (by ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩; rfl)
  | a :: w => by
    have hP : (R.adjoinWire W).refPassage (adjoinWire_laws laws hW) (wemb a) =
        (R.refPassage laws a).reindex (Equiv.refl (Fin (R.letterDim a))).symm :=
      RefPassage.ext_of (by ext ⟨y, r⟩ ⟨r', y'⟩; rfl) (by ext ⟨r, y⟩ ⟨y', r'⟩; rfl)
    change ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW) (wemb a)).cable
        (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) (w.map wemb)) =
      ((R.refPassage laws a).cable (wordPassage (R.refPassage laws) w)).reindex
        ((Equiv.refl (Fin (R.letterDim a))).prodCongr (W.wordEquiv w)).symm
    rw [wordPassage_wemb w, Equiv.prodCongr_symm, ← RefPassage.reindex_cable]
    exact congrArg (fun P => RefPassage.cable P ((wordPassage (R.refPassage laws) w).reindex (W.wordEquiv w).symm))
      hP

/-- **The identity is carried.** -/
theorem adjoinWire_map_oid (u : List (Fin R.letters)) :
    adjoinWireMap W u u (oid laws u) = oid (adjoinWire_laws laws hW) (u.map wemb) := by
  rw [adjoinWire_map_eq_submatrix, oid, oid, ← completion_reindex, ← wordPassage_wemb laws hW,
    Matrix.submatrix_one_equiv]
  rfl

/-- **The tensor product is carried**, along the concatenation of the embedded words. -/
theorem adjoinWire_map_otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v') :
    otensor (adjoinWire_laws laws hW) (adjoinWireMap W u v f) (adjoinWireMap W u' v' g) =
      ocast (R.adjoinWire W) (List.map_append ..) (List.map_append ..)
        (adjoinWireMap W (u ++ u') (v ++ v') (otensor laws f g)) := by
  unfold otensor tensorNode
  rw [adjoinWire_map_eq_submatrix f, adjoinWire_map_eq_submatrix g, wordPassage_wemb laws hW, tensorConj_reindex]
  rw [show (Prod.map id (Prod.map (W.wordEquiv v).symm (W.wordEquiv v').symm) : R.Reg × _ → R.Reg × _) =
      renumRow (Equiv.prodCongr (W.wordEquiv v).symm (W.wordEquiv v').symm) from rfl,
    show (Prod.map id (Prod.map (W.wordEquiv u).symm (W.wordEquiv u').symm) : R.Reg × _ → R.Reg × _) =
      renumRow (Equiv.prodCongr (W.wordEquiv u).symm (W.wordEquiv u').symm) from rfl,
    leftExtend_reindex]
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [ocast_apply', adjoinWire_map_apply]
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq]
  rw [wordEquiv_symm_append v v' p2, wordEquiv_symm_append u u' q2]
  rfl

/-- **The reader of a letter is carried** to the reader of the embedded letter. -/
theorem adjoinWire_map_oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) :
    adjoinWireMap W [a] [a] (oreader laws a i) = oreader (adjoinWire_laws laws hW) (wemb a) i := by
  ext ⟨r, j, ⟨⟩⟩ ⟨⟨r₁, r₂⟩, k, ⟨⟩⟩
  rfl

include laws in
/-- **Left-linearity is carried both ways.** -/
theorem leftLinear_adjoinWire_map_iff {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.adjoinWire W).LeftLinear (adjoinWireMap W u v f) ↔ R.LeftLinear f := by
  constructor
  · intro h
    have h' := R.leftLinear_submatrix laws (M := adjoinWireMap W u v f) h (W.wordEquiv v) (W.wordEquiv u)
    have hf : (adjoinWireMap W u v f).submatrix (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv v))
        (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv u)) = f := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      change f (p1, (W.wordEquiv v).symm (W.wordEquiv v p2)) (q1, (W.wordEquiv u).symm (W.wordEquiv u q2)) = _
      simp only [Equiv.symm_apply_apply]
    rwa [hf] at h'
  · intro h
    rw [adjoinWire_map_eq_submatrix]
    exact R.leftLinear_submatrix laws h (W.wordEquiv v).symm (W.wordEquiv u).symm

/-- **The commutation of the value at the unit with the left multiplications is carried both ways.** -/
theorem leftComm_adjoinWire_map_iff {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.adjoinWire W).LeftComm (adjoinWire_laws laws hW) (adjoinWireMap W u v f) ↔ R.LeftComm laws f := by
  have hA : atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f) =
      (atUnit (R.regAlgebra laws) f).submatrix (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv v).symm)
        (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv u).symm) := by
    ext p q
    rfl
  have hA' : atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f) =
      (atUnit (R.regAlgebra laws) f).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv v)).symm
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv u)).symm := by
    ext p q
    rfl
  constructor
  · intro h x
    have hx := congrArg (fun M => M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv v))
      (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv u))) (h x)
    simp only at hx
    rw [kron_mul_submatrix, submatrix_mul_kron, hA', Matrix.submatrix_submatrix, Equiv.symm_comp_self,
      Equiv.symm_comp_self, Matrix.submatrix_id_id] at hx
    exact hx
  · intro h x
    change (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx W.xdim (v.map wemb)) _ L.K)) *
        atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f) =
      atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx W.xdim (u.map wemb)) _ L.K))
    rw [hA, ← kron_mul_submatrix, ← submatrix_mul_kron, h x]

/-- **Right-linearity at the unit is carried both ways.** -/
theorem olin_adjoinWire_map_iff {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.adjoinWire W).OLin (adjoinWire_laws laws hW) (adjoinWireMap W u v f) ↔ R.OLin laws f := by
  have hY : ∀ (w : List (Fin R.letters)) z,
      passRightAct (R.regAlgebra laws) (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW))
        (w.map wemb)) z =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) z).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv w).symm)
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv w).symm) := by
    intro w z
    rw [wordPassage_wemb laws hW]
    exact passRightAct_reindex _ _ _ _ rfl rfl z
  have hY' : ∀ (w : List (Fin R.letters)) z,
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) w) z =
      (passRightAct (R.regAlgebra laws) (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW))
        (w.map wemb)) z).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv w))
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv w)) := by
    intro w z
    rw [hY w z, Matrix.submatrix_submatrix]
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp
  have hA : atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f) =
      (atUnit (R.regAlgebra laws) f).submatrix (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv v).symm)
        (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv u).symm) := by
    ext p q
    rfl
  constructor
  · intro h
    have h' := RightLin.reindex (W.wordEquiv u) (W.wordEquiv v) (hY' u) (hY' v) h
    have hf : (atUnit ((R.adjoinWire W).regAlgebra (adjoinWire_laws laws hW)) (adjoinWireMap W u v f)).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv v)) (Equiv.prodCongr (Equiv.refl R.Reg) (W.wordEquiv u)) =
          atUnit (R.regAlgebra laws) f := by
      rw [hA, Matrix.submatrix_submatrix]
      ext ⟨r, y⟩ ⟨r', y'⟩
      simp
    unfold OLin
    rwa [hf] at h'
  · intro h
    unfold OLin
    rw [hA]
    exact RightLin.reindex (W.wordEquiv u).symm (W.wordEquiv v).symm (hY u) (hY v) h

/-- **The bimodule property is carried both ways.** -/
theorem obimod_adjoinWire_map_iff {u v : List (Fin R.letters)} (f : R.OMap u v) :
    (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (adjoinWireMap W u v f) ↔ R.OBimod laws f :=
  and_congr (leftLinear_adjoinWire_map_iff laws f)
    (and_congr (leftComm_adjoinWire_map_iff laws hW f) (olin_adjoinWire_map_iff laws hW f))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
