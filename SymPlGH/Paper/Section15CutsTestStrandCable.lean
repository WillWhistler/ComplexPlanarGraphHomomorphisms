module

public import SymPlGH.Paper.Section15CutsTestStrand
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCross
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTensor
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua

/-!
# Section 15.12, clause (T0): the strand of a test as the cable of its passages through the letters

The passage of the lift of an object of grade zero through a word is the cable of its passages through the letters
(clause (T0), the passage of the lift through the doubled wire). For a bimodule map `e` on a word `h` and passages
`p_c : h c → c h` through the letters, in the range of `e` and unitary there, the record cable `letterCable e p`
(the passages through the letters one after the other):

* `letterCable_proj`, `letterCable_range`: **the cable lies in the range of `e` on both sides**;
* `letterCable_unitary`: **the cable is unitary on the ranges**, `π^† π = e ⊗ 1` and `π π^† = 1 ⊗ e`;
* `heq_letterCable_append`: **the cable through a joined word is the cable of the cables through the parts**.

For a family of tests the passages of each test through the letters (`TestLetters`) give the strand of the tests
through the record words (`TestLetters.strand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open PlanarCounting.Statement (ExactFieldPresentation)
open WholeLifts (heq_otensor_assoc heq_otensor_oid_cons heq_otensor_cons_oid
  heq_oid_append)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}

/-- The cable through the empty word is the projection. -/
theorem heq_letterCable_nil : HEq (letterCable laws e pass []) e := heq_ocast _ _ _

/-- The cable through `c :: x` is the passage through `c` followed by the cable through `x`. -/
theorem heq_letterCable_cons (c : Fin R.letters) (x : List (Fin R.letters)) :
    HEq (letterCable laws e pass (c :: x)) (ocomp laws (otensor laws (oid laws [c]) (letterCable laws e pass x))
      (ocast R (u' := (h ++ [c]) ++ x) (v' := [c] ++ (h ++ x)) rfl (by simp)
        (otensor laws (pass c) (oid laws x)))) :=
  heq_ocast _ _ _

variable (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c))
  (hee : ocomp laws e e = e) (hpe : ∀ c, ocomp laws (pass c) (otensor laws e (oid laws [c])) = pass c)

include he hee hpe in
/-- **The cable absorbs the projection on its source.** -/
theorem letterCable_proj : ∀ x : List (Fin R.letters),
    ocomp laws (letterCable laws e pass x) (otensor laws e (oid laws x)) = letterCable laws e pass x
  | [] => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (List.append_nil _) (List.append_nil _) (by simp) heq_letterCable_nil ?_)
      ((congrArg (fun y => HEq y e) hee).mpr HEq.rfl) |>.trans heq_letterCable_nil.symm
    rw [otensor_oid_nil laws _ he.1]
    exact heq_ocast _ _ _
  | c :: x => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (heq_letterCable_cons c x)
      (heq_otensor_oid_cons e c x)) ?_
    refine HEq.trans ?_ (heq_letterCable_cons c x).symm
    rw [← ocomp_assoc]
    refine heq_ocomp rfl rfl rfl HEq.rfl ?_
    refine HEq.trans (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) HEq.rfl) ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor he (obimod_oid laws _)) (obimod_oid laws _), hpe,
      ocomp_oid_right]

variable (hu : ∀ c, ocomp laws (oadj laws (pass c)) (pass c) = otensor laws e (oid laws [c]) ∧
  ocomp laws (pass c) (oadj laws (pass c)) = otensor laws (oid laws [c]) e)

include hu hpe in
/-- A passage through a letter lands in the range of the projection. -/
theorem pass_range_of_unitary (c : Fin R.letters) :
    ocomp laws (otensor laws (oid laws [c]) e) (pass c) = pass c := by
  rw [← (hu c).2, ← ocomp_assoc, (hu c).1, hpe]

include he hee in
/-- **The cable lands in the range of the projection.** -/
theorem letterCable_range : ∀ x : List (Fin R.letters),
    ocomp laws (otensor laws (oid laws x) e) (letterCable laws e pass x) = letterCable laws e pass x
  | [] => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (List.append_nil _) (by simp) (by simp) ?_ heq_letterCable_nil)
      ((congrArg (fun y => HEq y e) hee).mpr HEq.rfl) |>.trans heq_letterCable_nil.symm
    rw [oid_nil_otensor laws _ he.1]
  | c :: x => by
    apply eq_of_heq
    refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_cons_oid e c x)
      (heq_letterCable_cons c x)) ?_
    refine HEq.trans ?_ (heq_letterCable_cons c x).symm
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_otensor (obimod_oid laws _) he), ocomp_oid_right,
      letterCable_range x]

include he hp hee hpe hu in
/-- **The cable is unitary on the ranges**: `π^† π = e ⊗ 1` and `π π^† = 1 ⊗ e`. -/
theorem letterCable_unitary (hea : oadj laws e = e) : ∀ x : List (Fin R.letters),
    ocomp laws (oadj laws (letterCable laws e pass x)) (letterCable laws e pass x) = otensor laws e (oid laws x) ∧
      ocomp laws (letterCable laws e pass x) (oadj laws (letterCable laws e pass x)) = otensor laws (oid laws x) e
  | [] => by
    constructor
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (List.append_nil _) (List.nil_append _) (List.append_nil _)
        (heq_oadj (List.append_nil _) (List.nil_append _) heq_letterCable_nil) heq_letterCable_nil) ?_
      rw [hea, hee, otensor_oid_nil laws _ he.1]
      exact (heq_ocast _ _ _).symm
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (List.nil_append _) (List.append_nil _) (List.nil_append _)
        heq_letterCable_nil (heq_oadj (List.append_nil _) (List.nil_append _) heq_letterCable_nil)) ?_
      rw [hea, hee, oid_nil_otensor laws _ he.1]
  | c :: x => by
    have ih := letterCable_unitary hea x
    have hcx := obimod_letterCable laws he hp x
    set X := ocast R (u' := (h ++ [c]) ++ x) (v' := [c] ++ (h ++ x)) rfl (by simp)
      (otensor laws (pass c) (oid laws x)) with hX
    set Y := otensor laws (oid laws [c]) (letterCable laws e pass x) with hY
    have hYY : ocomp laws (oadj laws Y) Y = otensor laws (oid laws [c]) (otensor laws e (oid laws x)) := by
      rw [hY, oadj_otensor laws _ _ (obimod_oid laws _).2.2 hcx.2.1,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oadj laws hcx), ih.1,
        oadj_oid, ocomp_oid_right]
    have hYY' : ocomp laws Y (ocomp laws (otensor laws (oid laws [c]) (otensor laws e (oid laws x)))
        (oadj laws Y)) = otensor laws (oid laws [c]) (otensor laws (oid laws x) e) := by
      rw [hY, oadj_otensor laws _ _ (obimod_oid laws _).2.2 hcx.2.1, oadj_oid,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
          (obimod_otensor he (obimod_oid laws _)),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp (obimod_oid laws _) (obimod_oid laws _)) hcx,
        ocomp_assoc laws (letterCable laws e pass x), letterCable_proj he hee hpe x, ih.2]
      simp only [ocomp_oid_right]
    have hXX : ocomp laws (oadj laws X)
        (ocomp laws (otensor laws (oid laws [c]) (otensor laws e (oid laws x))) X) =
        otensor laws (otensor laws e (oid laws [c])) (oid laws x) := by
      apply eq_of_heq
      refine HEq.trans (heq_ocomp rfl (by simp) rfl (heq_oadj rfl (by simp) (heq_ocast _ _ _))
        (heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc (oid laws [c]) e (oid laws x)).symm
          (heq_ocast _ _ _))) ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (hp c) (obimod_oid laws _), pass_range_of_unitary hpe hu c,
        oadj_otensor laws _ _ (hp c).2.2 (obimod_oid laws _).2.1,
        otensor_ocomp_obimod laws _ _ _ _ (hp c) (obimod_oadj laws (obimod_oid laws _)),
        (hu c).1, oadj_oid]
      simp only [ocomp_oid_right, heq_eq_eq]
    have hXX' : ocomp laws X (oadj laws X) = otensor laws (oid laws [c]) (otensor laws e (oid laws x)) := by
      apply eq_of_heq
      refine HEq.trans (heq_ocomp rfl (by simp) (by simp) (heq_ocast _ _ _) (heq_oadj rfl (by simp) (heq_ocast _ _ _)))
        ?_
      refine HEq.trans ?_ (heq_otensor_assoc (oid laws [c]) e (oid laws x))
      rw [oadj_otensor laws _ _ (hp c).2.2 (obimod_oid laws _).2.1,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oadj laws (hp c)) (obimod_oid laws _),
        (hu c).2, oadj_oid, ocomp_oid_right]
    constructor
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp)
        (heq_oadj (by simp) (by simp) (heq_letterCable_cons c x)) (heq_letterCable_cons c x)) ?_
      refine HEq.trans ?_ (heq_otensor_oid_cons e c x).symm
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws (oadj laws Y), hYY, hXX]
    · apply eq_of_heq
      refine HEq.trans (heq_ocomp (by simp) (by simp) (by simp) (heq_letterCable_cons c x)
        (heq_oadj (by simp) (by simp) (heq_letterCable_cons c x))) ?_
      refine HEq.trans ?_ (heq_otensor_cons_oid e c x).symm
      rw [oadj_ocomp, ← ocomp_assoc, ocomp_assoc laws X, hXX', hYY']

include he hp hee hpe in
/-- **The cable through a joined word is the cable of the cables through the parts.** -/
theorem heq_letterCable_append : ∀ x x' : List (Fin R.letters),
    HEq (letterCable laws e pass (x ++ x')) (ocomp laws (otensor laws (oid laws x) (letterCable laws e pass x'))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (letterCable laws e pass x) (oid laws x'))))
  | [], x' => by
    have e1 : HEq (ocomp laws (otensor laws (oid laws []) (letterCable laws e pass x'))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (letterCable laws e pass []) (oid laws x'))))
        (ocomp laws (letterCable laws e pass x') (otensor laws e (oid laws x'))) := by
      refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
      · rw [oid_nil_otensor laws _ (obimod_letterCable laws he hp x').1]
      · exact (heq_ocast _ _ _).trans (heq_otensor (by simp) (by simp) rfl rfl heq_letterCable_nil HEq.rfl)
    rw [letterCable_proj he hee hpe] at e1
    exact e1.symm
  | c :: x, x' => by
    have ih := heq_letterCable_append x x'
    set CW := ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (letterCable laws e pass x) (oid laws x')) with hCW
    set H1 : R.OMap ((h ++ [c]) ++ x) ([c] ++ (h ++ x)) :=
      ocast R rfl (by simp) (otensor laws (pass c) (oid laws x)) with hH1
    set H2 : R.OMap ((h ++ [c]) ++ (x ++ x')) ([c] ++ (h ++ (x ++ x'))) :=
      ocast R rfl (by simp) (otensor laws (pass c) (oid laws (x ++ x'))) with hH2
    have hH1b : HEq H1 (otensor laws (pass c) (oid laws x)) := heq_ocast _ _ _
    have hH2b : HEq (otensor laws H1 (oid laws x')) H2 := by
      refine HEq.trans (heq_otensor rfl (List.append_assoc _ _ _).symm rfl rfl hH1b HEq.rfl) ?_
      refine (heq_otensor_assoc (pass c) (oid laws x) (oid laws x')).trans ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _).symm
    have hL : HEq (letterCable laws e pass (c :: x ++ x'))
        (ocomp laws (otensor laws (oid laws [c]) (ocomp laws (otensor laws (oid laws x)
          (letterCable laws e pass x')) CW)) H2) := by
      rw [List.cons_append]
      refine (heq_letterCable_cons c (x ++ x')).trans ?_
      exact heq_ocomp rfl (by simp) (by simp) (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ih) HEq.rfl
    have hK : HEq (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (letterCable laws e pass (c :: x)) (oid laws x')))
        (ocomp laws (otensor laws (oid laws [c]) CW) H2) := by
      have e1 : HEq (otensor laws (letterCable laws e pass (c :: x)) (oid laws x'))
          (otensor laws (ocomp laws (otensor laws (oid laws [c]) (letterCable laws e pass x)) H1) (oid laws x')) :=
        heq_otensor (by simp) (by simp) rfl rfl (heq_letterCable_cons c x) HEq.rfl
      refine (heq_ocast _ _ _).trans (e1.trans ?_)
      rw [WholeLifts.otensor_ocomp_oid _ _ _ (obimod_ocast _ _ (obimod_otensor (hp c) (obimod_oid laws _)))]
      exact heq_ocomp (by simp) (by simp) (by simp)
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          HEq.rfl (heq_ocast _ _ _).symm)) hH2b
    have hA : HEq (otensor laws (oid laws (c :: x)) (letterCable laws e pass x'))
        (otensor laws (oid laws [c]) (otensor laws (oid laws x) (letterCable laws e pass x'))) :=
      heq_otensor_cons_oid (letterCable laws e pass x') c x
    refine hL.trans ?_
    rw [WholeLifts.otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) (obimod_letterCable laws he hp x')),
      ← ocomp_assoc]
    exact (heq_ocomp (by simp) (by simp) (by simp) hA hK).symm

end SymPlGH.Evaluation.Odd.Record.RecordDatum

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The passages of the tests through the letters** (clause (T0)): for each test and each letter a bimodule map
`p_c : w c → c w`, in the range of the test on its source and unitary on the ranges; the tests are idempotent. -/
structure TestLetters (T : LiftTests R laws) where
  pass : ∀ i (c : Fin R.letters), R.OMap (T.word i ++ [c]) ([c] ++ T.word i)
  obimod : ∀ i c, R.OBimod laws (pass i c)
  proj_idem : ∀ i, ocomp laws (T.proj i) (T.proj i) = T.proj i
  in_proj : ∀ i c, ocomp laws (pass i c) (otensor laws (T.proj i) (oid laws [c])) = pass i c
  unitary : ∀ i c, ocomp laws (oadj laws (pass i c)) (pass i c) = otensor laws (T.proj i) (oid laws [c]) ∧
    ocomp laws (pass i c) (oadj laws (pass i c)) = otensor laws (oid laws [c]) (T.proj i)

namespace TestLetters

variable {T : LiftTests R laws} (P : TestLetters T)

/-- **The strand of the tests through the record words** (clause (T0)): the cable of the passages through the
letters. -/
def strand : TestStrand T where
  pass i := letterCable laws (T.proj i) (P.pass i)
  obimod i := obimod_letterCable laws (T.obimod i) (P.obimod i)
  proj_idem := P.proj_idem
  nil _ := heq_letterCable_nil
  append i := heq_letterCable_append (T.obimod i) (P.obimod i) (P.proj_idem i) (P.in_proj i)
  in_proj i := letterCable_proj (T.obimod i) (P.proj_idem i) (P.in_proj i)
  out_proj i := letterCable_range (T.obimod i) (P.proj_idem i)
  unitary i := letterCable_unitary (T.obimod i) (P.obimod i) (P.proj_idem i) (P.in_proj i) (P.unitary i) (T.adj i)

theorem strand_pass (i : T.ι) (u : List (Fin R.letters)) :
    P.strand.pass i u = letterCable laws (T.proj i) (P.pass i) u := rfl

/-- The strand through a single letter is the passage through the letter. -/
theorem heq_strand_single (i : T.ι) (c : Fin R.letters) : HEq (P.strand.pass i [c]) (P.pass i c) := by
  rw [strand_pass]
  refine (heq_letterCable_cons c []).trans ?_
  have h0 : HEq (otensor laws (oid laws [c]) (letterCable laws (T.proj i) (P.pass i) []))
      (otensor laws (oid laws [c]) (T.proj i)) :=
    heq_otensor rfl rfl (by simp) (by simp) HEq.rfl heq_letterCable_nil
  have h1 : HEq (ocast R (u' := (T.word i ++ [c]) ++ []) (v' := [c] ++ (T.word i ++ [])) rfl (by simp)
      (otensor laws (P.pass i c) (oid laws []))) (P.pass i c) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [otensor_oid_nil laws _ (P.obimod i c).1]
    exact heq_ocast _ _ _
  refine (heq_ocomp (by simp) (by simp) (by simp) h0 h1).trans ?_
  rw [pass_range_of_unitary (P.in_proj i) (P.unitary i)]

/-- **A cup passed by the cable is passed by the strand**: when the cable through `c cᵛ` carries the cup of `c` beside
the word of the test to the cup beside the test, the strand passes the cup. -/
theorem nat_ocup_of (i : T.ι) (c : Fin R.letters)
    (h : ocomp laws (letterCable laws (T.proj i) (P.pass i) [c, R.dual c])
        (otensor laws (oid laws (T.word i)) (ocup laws c)) =
      ocast R (List.append_nil _).symm rfl (otensor laws (ocup laws c) (T.proj i))) :
    P.strand.Nat i (ocup laws c) := by
  unfold TestStrand.Nat
  rw [strand_pass, strand_pass]
  have hP := T.obimod i
  have hcup : R.OBimod laws (ocup laws c) := obimod_ocup laws c
  have e1 : otensor laws (T.proj i) (ocup laws c) =
      ocomp laws (otensor laws (oid laws (T.word i)) (ocup laws c)) (otensor laws (T.proj i) (oid laws [])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hcup, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
  rw [e1, ocomp_assoc, h]
  apply eq_of_heq
  have e2 : HEq (otensor laws (T.proj i) (oid laws [])) (T.proj i) := by
    rw [otensor_oid_nil laws _ hP.1]
    exact heq_ocast _ _ _
  exact (heq_ocomp (List.append_nil _) (by simp) rfl (heq_ocast _ _ _) e2).trans
    (heq_ocomp (List.append_nil _).symm rfl rfl HEq.rfl heq_letterCable_nil.symm)

end TestLetters

end SymPlGH.Paper.Section15Steps
