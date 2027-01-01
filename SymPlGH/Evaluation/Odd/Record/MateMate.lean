module

public import SymPlGH.Evaluation.Odd.Record.NestNeutral
public import SymPlGH.Evaluation.Odd.Record.LetterRightAdjoint
public import SymPlGH.Evaluation.Odd.Record.WeightFaithful
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCapsPlanar
public import SymPlGH.Evaluation.Odd.Record.LetterFrobeniusPhys
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.PassageRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate of the mate of a self-adjoint map is the map (Section 15)

See Section 15.

With the snake identities, standard bends and pivotal bends (the cap of the dual letter is the adjoint of the cup of
the letter), the genuine dual of the genuine dual of a self-adjoint bimodule map `Θ` of a letter is `Θ`
(`RecordDatum.mateLetter_mateLetter_of_adj`); in particular for the readers of the slots
(`RecordDatum.mateLetter_mateLetter_oreader`).

The argument is planar apart from one input. The outer cup and cap of the second mate are the adjoints of the cap and
the cup of the letter (pivotal bends, `heq_ocup_dual`, `heq_ocap_dual`), so the second mate is the adjoint of the left
mate `(1 ⊗ cap)(1 ⊗ Y ⊗ 1)(cup ⊗ 1)` of the adjoint of the first mate. The mate of a self-adjoint map is self-adjoint
(`oadj_mateLetter_self`): `1 ⊗ Θ^∨` is the right multiplication by the bend of `Θ` in the letter algebra, which is
self-adjoint for a state fixed by the reflection (`oadj_physRMul_of_reflect`, from the traces of the left and right
multiplications with standard bends); this is the non-planar input. The left mate undoes the mate by the snake
(`leftMate_mateLetter`), and `Θ^* = Θ`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Tensoring with the identity of a letter on the left is injective** on the bimodule maps of the dual letter (the
snake, `cap_oid_otensor_cup`). -/
theorem oid_otensor_cancel (snake : R.Snake) {b : Fin R.letters} {Y Y' : R.OMap [R.dual b] [R.dual b]}
    (hY : R.OBimod laws Y) (hY' : R.OBimod laws Y')
    (h : otensor laws (oid laws [b]) Y = otensor laws (oid laws [b]) Y') : Y = Y' := by
  have k1 := cap_oid_otensor_cup laws snake hY
  have k2 := cap_oid_otensor_cup laws snake hY'
  rw [h] at k1
  exact eq_of_heq (k1.symm.trans k2)

/-- **The mate of a self-adjoint bimodule map is self-adjoint** (standard bends, Lemma 15.17): `1 ⊗ Θ^∨` is the right
multiplication by the bend of `Θ`, and the bend of a self-adjoint map is fixed by the reflection. -/
theorem oadj_mateLetter_self (snake : R.Snake) (hsb : R.StandardBends) {b : Fin R.letters} {Θ : R.OMap [b] [b]}
    (hΘ : R.OBimod laws Θ) (hadj : oadj laws Θ = Θ) : oadj laws (mateLetter laws b Θ) = mateLetter laws b Θ := by
  have hm := obimod_mateLetter (laws := laws) hΘ
  have hθ : R.OBimod laws (letterBend laws b Θ) := obimod_bent hΘ
  have h1 : oadj laws (otensor laws (oid laws [b]) (mateLetter laws b Θ)) =
      otensor laws (oid laws [b]) (mateLetter laws b Θ) := by
    rw [← physRMul_bent hΘ]
    exact oadj_physRMul_of_reflect snake hsb hθ (physReflect_bent snake hΘ hadj)
  have h2 : oadj laws (otensor laws (oid laws [b]) (mateLetter laws b Θ)) =
      otensor laws (oid laws [b]) (oadj laws (mateLetter laws b Θ)) := by
    rw [oadj_otensor laws _ _ (obimod_oid laws _).2.2 hm.2.1, oadj_oid]
  exact oid_otensor_cancel laws snake (obimod_oadj laws hm) hm (h2.symm.trans h1)

/-- The completion `ocomplete` respects heterogeneous equality of matrices along equalities of their
domain and codomain words. -/
theorem heq_ocomplete {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K}
    {M' : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K} (h : HEq M M') :
    HEq (ocomplete laws M) (ocomplete laws M') := by
  subst hu hv
  cases eq_of_heq h
  rfl

/-- **The cap of the dual letter is the adjoint of the cup** (pivotal bends), opened. -/
theorem heq_ocap_dual (hp : R.PivotalBends') (b : Fin R.letters) :
    HEq (ocap laws (R.dual b)) (oadj laws (ocup laws b)) := by
  rw [ocup, oadj_ocomplete]
  exact heq_ocomplete laws (by rw [hp.1 b]) rfl (heq_adj_cup hp b).symm

/-- **The cup of the dual letter is the adjoint of the cap** (pivotal bends), opened. -/
theorem heq_ocup_dual (hp : R.PivotalBends') (b : Fin R.letters) :
    HEq (ocup laws (R.dual b)) (oadj laws (ocap laws b)) := by
  rw [ocap, oadj_ocomplete]
  exact heq_ocomplete laws rfl (by rw [hp.1 b]) (heq_adj_cap (laws := laws) hp b).symm

/-- **The left mate undoes the mate** (the snake): `(1 ⊗ cap)(1 ⊗ Θ^∨ ⊗ 1)(cup ⊗ 1) = Θ`. -/
theorem leftMate_mateLetter (snake : R.Snake) {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    HEq (ocomp laws (otensor laws (oid laws [b]) (ocap laws b))
      (ocomp laws (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])))
        (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])))) Θ := by
  have hm := obimod_mateLetter (laws := laws) hΘ
  -- the mate on the middle strand, moved onto the cup
  have e1 : HEq (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])))
      (otensor laws (otensor laws (oid laws [b]) (mateLetter laws b Θ)) (oid laws [b])) :=
    (heq_otensor_assoc _ _ _).symm
  have e2 : ocomp laws (otensor laws (otensor laws (oid laws [b]) (mateLetter laws b Θ)) (oid laws [b]))
      (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])) =
      otensor laws (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) (oid laws [b]) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocup laws b) (obimod_oid laws _), ocomp_oid_right,
      otensor_oid_mateLetter_ocup snake hΘ]
    rfl
  have e3 : otensor laws (ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b)) (oid laws [b]) =
      ocomp laws (otensor laws (otensor laws Θ (oid laws [R.dual b])) (oid laws [b]))
        (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocup laws b) (obimod_oid laws _), ocomp_oid_right]
  have e4 : HEq (otensor laws (otensor laws Θ (oid laws [R.dual b])) (oid laws [b]))
      (otensor laws Θ (oid laws [R.dual b, b])) := by
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
    rfl
  have e5 : ocomp laws (otensor laws (oid laws [b]) (ocap laws b)) (otensor laws Θ (oid laws [R.dual b, b])) =
      ocomp laws (otensor laws Θ (oid laws [])) (otensor laws (oid laws [b]) (ocap laws b)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ (obimod_ocap laws b), ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (obimod_ocap laws b).1]
  have hstep : HEq (ocomp laws (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])))
      (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])))
      (ocomp laws (otensor laws Θ (oid laws [R.dual b, b]))
        (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b]))) := by
    refine (heq_ocomp rfl (by simp) (by simp) e1 HEq.rfl).trans ?_
    rw [e2, e3]
    exact heq_ocomp rfl rfl (by simp) e4 HEq.rfl
  refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl hstep).trans ?_
  have hsn : ocomp laws (otensor laws (oid laws [b]) (ocap laws b))
      (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])) = oid laws [b] :=
    snake_opened laws snake b
  rw [ocomp_assoc, e5, ← ocomp_assoc, hsn]
  refine (heq_of_eq (ocomp_oid_right laws (otensor laws Θ (oid laws [])))).trans ?_
  rw [otensor_oid_nil laws Θ hΘ.1]
  exact heq_ocast _ _ _

/-- **The genuine dual of the genuine dual of a self-adjoint bimodule map is the map** (Section 15): with the
snake identities, standard bends and pivotal bends, `(Θ^∨)^∨ = Θ` for `Θ^* = Θ`. -/
theorem heq_mateLetter_mateLetter_of_adj (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) (hadj : oadj laws Θ = Θ) :
    HEq (mateLetter laws (R.dual b) (mateLetter laws b Θ)) Θ := by
  have hM : R.OBimod laws (mateLetter laws b Θ) := obimod_mateLetter hΘ
  have hMadj : oadj laws (mateLetter laws b Θ) = mateLetter laws b Θ := oadj_mateLetter_self laws snake hsb hΘ hadj
  have hdd : R.dual (R.dual b) = b := hp.1 b
  have hw : [R.dual (R.dual b)] = [b] := congrArg (fun x => [x]) hdd
  -- the second mate with its cup and cap replaced by the adjoints of the cap and the cup of the letter
  have hA : HEq (mateLetter laws (R.dual b) (mateLetter laws b Θ))
      (ocomp laws (otensor laws (oadj laws (ocup laws b)) (oid laws [b]))
        (ocomp laws (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])) :
            R.OMap ([b] ++ ([R.dual b] ++ [b])) ([b] ++ ([R.dual b] ++ [b])))
          (otensor laws (oid laws [b]) (oadj laws (ocap laws b)) :
            R.OMap ([b] ++ []) ([b] ++ ([R.dual b] ++ [b]))) :
          R.OMap ([b] ++ []) ([b] ++ ([R.dual b] ++ [b])))) := by
    unfold mateLetter
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp (by simp [hdd]) (by simp [hdd]) (by simp [hdd]) ?_ ?_
    · refine (heq_ocast _ _ _).trans ?_
      exact heq_otensor (by simp [hdd]) rfl hw hw (heq_ocap_dual laws hp b) (heq_oid hw)
    · refine heq_ocomp (by simp [hdd]) (by simp [hdd]) (by simp [hdd]) ?_ ?_
      · exact heq_otensor hw hw (by simp [hdd]) (by simp [hdd]) (heq_oid hw)
          (heq_otensor rfl rfl hw hw HEq.rfl (heq_oid hw))
      · refine (heq_ocast _ _ _).trans ?_
        exact heq_otensor hw hw rfl (by simp [hdd]) (heq_oid hw) (heq_ocup_dual laws hp b)
  -- that composite is the adjoint of the left mate of the mate
  have hB : (ocomp laws (otensor laws (oadj laws (ocup laws b)) (oid laws [b]))
        (ocomp laws (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])) :
            R.OMap ([b] ++ ([R.dual b] ++ [b])) ([b] ++ ([R.dual b] ++ [b])))
          (otensor laws (oid laws [b]) (oadj laws (ocap laws b)) :
            R.OMap ([b] ++ []) ([b] ++ ([R.dual b] ++ [b]))) :
          R.OMap ([b] ++ []) ([b] ++ ([R.dual b] ++ [b])))) =
      oadj laws (ocomp laws (otensor laws (oid laws [b]) (ocap laws b))
        (ocomp laws (otensor laws (oid laws [b]) (otensor laws (mateLetter laws b Θ) (oid laws [b])))
          (otensor laws (ocup laws b) (oid laws [b]) : R.OMap ([] ++ [b]) ([b, R.dual b] ++ [b])))) := by
    rw [oadj_ocomp, oadj_ocomp, oadj_otensor laws _ _ (olin_ocup b) (leftComm_oid laws _),
      oadj_otensor laws _ _ (olin_oid _) (obimod_otensor hM (obimod_oid laws _)).2.1,
      oadj_otensor laws _ _ hM.2.2 (leftComm_oid laws _), hMadj,
      oadj_otensor laws _ _ (olin_oid _) (obimod_ocap laws b).2.1, oadj_oid, ocomp_assoc]
  refine hA.trans ?_
  rw [hB]
  refine (heq_oadj (by simp) (by simp) (leftMate_mateLetter laws snake hΘ)).trans ?_
  rw [hadj]

/-- **The genuine dual of the genuine dual of a self-adjoint bimodule map is the map**, read on the letter through
`a^∨∨ = a` (Section 15). -/
theorem mateLetter_mateLetter_of_adj (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    {b : Fin R.letters} (hdd : R.dual (R.dual b) = b) {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ)
    (hadj : oadj laws Θ = Θ) :
    mateLetter laws (R.dual b) (mateLetter laws b Θ) =
      ocast R (congrArg (fun x => [x]) hdd).symm (congrArg (fun x => [x]) hdd).symm Θ :=
  eq_of_heq ((heq_mateLetter_mateLetter_of_adj laws snake hsb hp hΘ hadj).trans (heq_ocast _ _ _).symm)

/-- **The genuine dual of the genuine dual of the reader of a slot is the reader** (Section 15): the readers are
self-adjoint bimodule maps. -/
theorem mateLetter_mateLetter_oreader (snake : R.Snake) (hsb : R.StandardBends) (hp : R.PivotalBends')
    (hdd : ∀ a, R.dual (R.dual a) = a) (a : Fin R.letters) (j : Fin (R.readerCount a)) :
    mateLetter laws (R.dual a) (mateLetter laws a (oreader laws a j)) =
      ocast R (congrArg (fun x => [x]) (hdd a)).symm (congrArg (fun x => [x]) (hdd a)).symm (oreader laws a j) :=
  mateLetter_mateLetter_of_adj laws snake hsb hp (hdd a) (obimod_oreader laws a j) (oadj_oreader laws a j)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
