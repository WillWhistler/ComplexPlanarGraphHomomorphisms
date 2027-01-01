module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireDatum
public import SymPlGH.Evaluation.Odd.Record.LetterFrobeniusPhys
public import SymPlGH.Evaluation.Odd.Record.WordSnake
public import SymPlGH.Evaluation.Odd.Record.TermDiagram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The wire datum of a fused datum

Lemmas 15.7 and 15.17.

At a datum whose letters are the pair words `V^v V` fused into single letters, the identification of a letter with its
wire word is a reindexing of coordinates, hence unitary. `FusedCoords W` records the reindexing `e_b` of every
letter `b` onto the word `[V^v, V]` of the extended datum, with:
* the passage of `b` the reindexed word passage;
* the cup and cap of `b` the reindexed nested cup and cap of the word.
`FusedCoords.ofFused` is the wire datum whose identifications `isoW b` are these reindexings: they are unitary
(`isoW_isom`, `isoW_coisom`), bimodule maps (`isoW_bimod`), and carry the cup of `b` to the nested cup of the word
(`ocup_eq`, `cup_law`), and the identification of `b^v` is the mate of the adjoint of that of `b` (`mate_law`).

`FusedCoordsAt W b` records the same data at one letter `b` and its dual only (the reindexings `e`, `eD`, their
passages, the cup and cap of `b`), with the same laws (`FusedCoordsAt.isoW`, `isoWD`, `ocup_eq`, `cup_law`,
`mate_law`); `FusedCoords.at b` reads it off the fused coordinates of every letter. At a datum with the pairs of two
shores fused, the pair of one shore is the word `[V^v, V]` of the wire of that shore and the other is not, so the maps
of the supports over that wire use the fused coordinates at the pair of its own shore.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-- A permutation matrix times its adjoint is the identity. -/
theorem permMat_mul_adj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) : permMat (L := L) e * R.adj (permMat (L := L) e) = (1 : Matrix Y Y L.K) := by
  ext y y'
  simp only [Matrix.mul_apply, adj, Matrix.map_apply, Matrix.transpose_apply, permMat, Matrix.of_apply]
  have hc0 : R.conj 0 = 0 := map_zero _
  have hc1 : R.conj 1 = 1 := map_one _
  simp only [apply_ite R.conj, hc0, hc1, mul_ite, mul_one, mul_zero, Matrix.one_apply]
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  by_cases h : y = y'
  · subst h; simp
  · simp [h]

end RecordDatum

open RecordDatum

/-- Splitting a concatenation after a reindexing of the second word. -/
theorem appendEquiv_cast_symm {n : ℕ} {d : Fin n → ℕ} (u v v' : List (Fin n)) (hv : v = v')
    (h : WordIdx d (u ++ v) = WordIdx d (u ++ v')) (y1 : WordIdx d u) (y2 : WordIdx d v) :
    appendEquiv d u v' (cast h ((appendEquiv d u v).symm (y1, y2))) =
      (y1, cast (congrArg (WordIdx d) hv) y2) := by
  subst hv
  simp

/-- Bracketing identity for the pair of an embedded letter. -/
theorem pairT_eq (W : R.WireLetters) (b : Fin R.letters) :
    [wemb b, (R.adjoinWire W).dual (wemb b)] = [wemb b] ++ [wemb (R.dual b)] := rfl

/-- Bracketing identity for the doubled wire pair. -/
theorem pairR_eq (W : R.WireLetters) :
    ([wireDual, wire] ++ (R.adjoinWire W).revDual [wireDual, wire] : List (Fin (R.letters + 2))) =
      [wireDual, wire] ++ [wireDual, wire] := rfl

/-- **Fused coordinates at a letter**: the letter `b` and its dual are the word `[V^v, V]` of the extended datum,
through reindexings `e`, `eD` of coordinates, with the passages of `b` and `b^v` the reindexed word passage and the cup
and cap of `b` the reindexed nested cup and cap of the word (the fusion of Lemma 15.7 pairs, at the pair of one
shore). -/
structure FusedCoordsAt (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) (b : Fin R.letters) where
  e : WordIdx (R.adjoinWire W).letterDim [wemb b] ≃ WordIdx (R.adjoinWire W).letterDim [wireDual, wire]
  eD : WordIdx (R.adjoinWire W).letterDim [wemb (R.dual b)] ≃ WordIdx (R.adjoinWire W).letterDim [wireDual, wire]
  pass_natural : ∀ (q : WordIdx (R.adjoinWire W).letterDim [wireDual, wire] × (R.adjoinWire W).Reg)
      (p : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim [wemb b]),
    ∑ x, (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wireDual, wire]).c q (p.1, x) *
        permMat (L := L) e x p.2 =
      ∑ y, permMat (L := L) e q.1 y *
        (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wemb b]).c (y, q.2) p
  pass_naturalD : ∀ (q : WordIdx (R.adjoinWire W).letterDim [wireDual, wire] × (R.adjoinWire W).Reg)
      (p : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim [wemb (R.dual b)]),
    ∑ x, (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wireDual, wire]).c q (p.1, x) *
        permMat (L := L) eD x p.2 =
      ∑ y, permMat (L := L) eD q.1 y *
        (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wemb (R.dual b)]).c (y, q.2) p
  cup : ∀ i j, R.cup b (i, (j, ())) () = (R.adjoinWire W).cupMat [wireDual, wire] (e (i, ())) (eD (j, ()))
  cap : ∀ i j, R.cap b () (j, (i, ())) = (R.adjoinWire W).capMat [wireDual, wire] (eD (j, ())) (e (i, ()))

namespace FusedCoordsAt

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} {b : Fin R.letters} (F : FusedCoordsAt laws W hW b)

/-- The identification of the fused letter `b` with its wire word: the reindexing, opened. -/
def isoW : (R.adjoinWire W).OMap [wemb b] [wireDual, wire] :=
  ocomplete (adjoinWire_laws laws hW) (permMat (L := L) F.e)

/-- The identification of the dual fused letter `b^v` with its wire word: the reindexing, opened. -/
def isoWD : (R.adjoinWire W).OMap [wemb (R.dual b)] [wireDual, wire] :=
  ocomplete (adjoinWire_laws laws hW) (permMat (L := L) F.eD)

/-- The fused isomorphism of a letter is a coisometry onto the wire pair. -/
theorem isoW_coisom :
    ocomp (adjoinWire_laws laws hW) F.isoW (oadj (adjoinWire_laws laws hW) F.isoW) =
      oid (adjoinWire_laws laws hW) [wireDual, wire] := by
  unfold isoW
  rw [oadj_ocomplete, ocomp_ocomplete, oid_eq_ocomplete, permMat_mul_adj]

/-- The fused isomorphism of the dual letter is a coisometry onto the wire pair. -/
theorem isoWD_coisom :
    ocomp (adjoinWire_laws laws hW) F.isoWD (oadj (adjoinWire_laws laws hW) F.isoWD) =
      oid (adjoinWire_laws laws hW) [wireDual, wire] := by
  unfold isoWD
  rw [oadj_ocomplete, ocomp_ocomplete, oid_eq_ocomplete, permMat_mul_adj]

/-- The fused isomorphism of a letter is a bimodule map. -/
theorem isoW_bimod : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) F.isoW :=
  obimod_ocomplete_of_natural _ _ F.pass_natural

/-- The fused isomorphism of the dual letter is a bimodule map. -/
theorem isoWD_bimod : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) F.isoWD :=
  obimod_ocomplete_of_natural _ _ F.pass_naturalD

/-- The transported cup of an embedded letter is the fused isomorphisms applied to the wire pair
cup. -/
theorem ocup_eq :
    ocast (R.adjoinWire W) rfl
        (pairT_eq W b)
        (ocup (adjoinWire_laws laws hW) (wemb b)) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) (F.isoW))
          (oadj (adjoinWire_laws laws hW) (F.isoWD)))
        (ocast (R.adjoinWire W) rfl
          (pairR_eq W)
          (cupWord (adjoinWire_laws laws hW) [wireDual, wire])) := by
  simp only [isoW, isoWD, ocup, RecordDatum.oadj_ocomplete, cupWord_eq, otensor_ocomplete, ocast_ocomplete,
    ocomp_ocomplete]
  congr 1
  ext x j
  obtain ⟨⟨⟨xi, ⟨⟩⟩, ⟨xj, ⟨⟩⟩⟩, rfl⟩ := (appendEquiv W.xdim [wemb b] [wemb (R.dual b)]).symm.surjective x
  rw [Matrix.mul_apply, ← (appendEquiv W.xdim [wireDual, wire] [wireDual, wire]).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
  have hc0 : R.conj 0 = 0 := map_zero _
  have hc1 : R.conj 1 = 1 := map_one _
  simp only [permMat, Matrix.of_apply, adj, Matrix.map_apply, Matrix.transpose_apply, apply_ite R.conj, hc0, hc1, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_eq_single (F.e (xi, ())) (fun x hx => by simp [hx])]
  rw [Fintype.sum_eq_single (F.eD (xj, ())) (fun x hx => by simp [hx])]
  simp only [ite_true]
  simp only [cupFlat]
  rw [appendEquiv_cast_symm [wireDual, wire] [wireDual, wire] ((R.adjoinWire W).revDual [wireDual, wire]) rfl]
  exact F.cup xi xj

/-- The cup law of the fused letters. -/
theorem cup_law :
    ocomp (adjoinWire_laws laws hW) (otensor (adjoinWire_laws laws hW) (F.isoW) (F.isoWD))
        (ocast (R.adjoinWire W) rfl
          (pairT_eq W b)
          (ocup (adjoinWire_laws laws hW) (wemb b))) =
      ocast (R.adjoinWire W) rfl
        (pairR_eq W)
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW)
            (ocomp (adjoinWire_laws laws hW) (F.isoW) (oadj (adjoinWire_laws laws hW) (F.isoW)))
            (oid (adjoinWire_laws laws hW) ((R.adjoinWire W).revDual [wireDual, wire])))
          (cupWord (adjoinWire_laws laws hW) [wireDual, wire])) := by
  have hX := obimod_ocast rfl
    (pairR_eq W) (obimod_cupWord (adjoinWire_laws laws hW) [wireDual, wire])
  rw [F.ocup_eq, ocomp_assoc, otensor_ocomp_obimod _ _ _ _ _ (obimod_oadj _ (F.isoW_bimod))
      (F.isoWD_bimod), F.isoW_coisom, F.isoWD_coisom, otensor_oid_oid, ocomp_oid_left _ _ hX.1,
    otensor_oid_oid, ocomp_oid_left _ _ (obimod_cupWord _ _).1]

end FusedCoordsAt

/-- **Fused coordinates over a wire**: every letter `b` of `R` is the word `[V^v, V]` of the extended datum, through a
reindexing `e b` of coordinates, with the passage of `b` the reindexed word passage and the cup and cap of `b` the
reindexed nested cup and cap of the word (the fusion of Lemma 15.7 pairs). -/
structure FusedCoords (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) where
  e : ∀ b, WordIdx (R.adjoinWire W).letterDim [wemb b] ≃ WordIdx (R.adjoinWire W).letterDim [wireDual, wire]
  pass_natural : ∀ b (q : WordIdx (R.adjoinWire W).letterDim [wireDual, wire] × (R.adjoinWire W).Reg)
      (p : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim [wemb b]),
    ∑ x, (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wireDual, wire]).c q (p.1, x) *
        permMat (L := L) (e b) x p.2 =
      ∑ y, permMat (L := L) (e b) q.1 y *
        (wordPassage ((R.adjoinWire W).refPassage (adjoinWire_laws laws hW)) [wemb b]).c (y, q.2) p
  cup : ∀ b i j, R.cup b (i, (j, ())) () =
    (R.adjoinWire W).cupMat [wireDual, wire] (e b (i, ())) (e (R.dual b) (j, ()))
  cap : ∀ b i j, R.cap b () (j, (i, ())) =
    (R.adjoinWire W).capMat [wireDual, wire] (e (R.dual b) (j, ())) (e b (i, ()))

namespace FusedCoords

variable {laws : R.Laws} {W : R.WireLetters} {hW : W.Laws} (F : FusedCoords laws W hW)

/-- **The fused coordinates at one letter**: those of the letter and of its dual. -/
def «at» (b : Fin R.letters) : FusedCoordsAt laws W hW b where
  e := F.e b
  eD := F.e (R.dual b)
  pass_natural := F.pass_natural b
  pass_naturalD := F.pass_natural (R.dual b)
  cup := F.cup b
  cap := F.cap b

/-- The identification of a fused letter with its wire word: the reindexing, opened. -/
def isoW (b : Fin R.letters) : (R.adjoinWire W).OMap [wemb b] [wireDual, wire] :=
  ocomplete (adjoinWire_laws laws hW) (permMat (L := L) (F.e b))

/-- The fused isomorphism of each letter is a coisometry onto the wire pair. -/
theorem isoW_coisom (b : Fin R.letters) :
    ocomp (adjoinWire_laws laws hW) (F.isoW b) (oadj (adjoinWire_laws laws hW) (F.isoW b)) =
      oid (adjoinWire_laws laws hW) [wireDual, wire] :=
  (F.at b).isoW_coisom

/-- The fused isomorphism of each letter is a bimodule map. -/
theorem isoW_bimod (b : Fin R.letters) : (R.adjoinWire W).OBimod (adjoinWire_laws laws hW) (F.isoW b) :=
  (F.at b).isoW_bimod

/-- The transported cup of each embedded letter is the fused isomorphisms applied to the wire pair
cup. -/
theorem ocup_eq (b : Fin R.letters) :
    ocast (R.adjoinWire W) rfl
        (pairT_eq W b)
        (ocup (adjoinWire_laws laws hW) (wemb b)) =
      ocomp (adjoinWire_laws laws hW)
        (otensor (adjoinWire_laws laws hW) (oadj (adjoinWire_laws laws hW) (F.isoW b))
          (oadj (adjoinWire_laws laws hW) (F.isoW (R.dual b))))
        (ocast (R.adjoinWire W) rfl
          (pairR_eq W)
          (cupWord (adjoinWire_laws laws hW) [wireDual, wire])) :=
  (F.at b).ocup_eq

/-- **(W3) for the fused identifications.** -/
theorem cup_law (b : Fin R.letters) :
    ocomp (adjoinWire_laws laws hW) (otensor (adjoinWire_laws laws hW) (F.isoW b) (F.isoW (R.dual b)))
        (ocast (R.adjoinWire W) rfl
          (pairT_eq W b)
          (ocup (adjoinWire_laws laws hW) (wemb b))) =
      ocast (R.adjoinWire W) rfl
        (pairR_eq W)
        (ocomp (adjoinWire_laws laws hW)
          (otensor (adjoinWire_laws laws hW)
            (ocomp (adjoinWire_laws laws hW) (F.isoW b) (oadj (adjoinWire_laws laws hW) (F.isoW b)))
            (oid (adjoinWire_laws laws hW) ((R.adjoinWire W).revDual [wireDual, wire])))
          (cupWord (adjoinWire_laws laws hW) [wireDual, wire])) :=
  (F.at b).cup_law

end FusedCoords


end SymPlGH.Evaluation.Odd.Record
