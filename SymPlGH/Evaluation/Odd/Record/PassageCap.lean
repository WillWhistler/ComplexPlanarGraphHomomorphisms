module

public import SymPlGH.Evaluation.Odd.Record.MoveLeftPassage
public import SymPlGH.Evaluation.Odd.Record.PhysicalActionUnit
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceReaders
public import SymPlGH.Evaluation.Odd.Record.VerificationSyntax

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages are natural for the cups and caps of the letters

Lemma 15.24 (the identifications are nested; the product of `H_T` is
composition), Lemmas 13.25 and 15.17 (snakes).

* `VerificationData.passTwo_cup`: a word `U` of letter algebras passes the cup of a letter `Y` and its dual,
  uncut, `passTwo_U ∘ (⊗Q_U ⊗ cup_Y) = cup_Y ⊗ ⊗Q_U`, by induction on `U` from the letter case `pass_cup` of the
  supplied passages.
* `VerificationData.passWord_cup_range`, `passWord_cup_adj`, `capBack_bend`, `capBack_range`: the cap
  compatibility of the passages on the uncut neutral range `⊗Q_U`. The cut by a component is applied at the left
  end afterwards; on the cut range the inner projection would sit after `Y`, where the component is carried to
  its transported support.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The other snake identity on opened maps**: `(cap ⊗ I)(I ⊗ cup) = I` on the dual of a letter. -/
theorem snake_opened_right (snake : R.Snake) (a : Fin R.letters) :
    ocomp laws (v := [R.dual a, a, R.dual a])
        (otensor laws (u := [R.dual a, a]) (v := []) (u' := [R.dual a]) (v' := [R.dual a]) (ocap laws a)
          (oid laws [R.dual a]))
        (otensor laws (u := [R.dual a]) (v := [R.dual a]) (u' := []) (v' := [a, R.dual a]) (oid laws [R.dual a])
          (ocup laws a)) =
      oid laws [R.dual a] := by
  rw [oid_eq_ocomplete, ocap, ocup, otensor_ocomplete, otensor_ocomplete, ocomp_ocomplete]
  congr 1
  ext ⟨y, ⟨⟩⟩ ⟨y', ⟨⟩⟩
  rw [Matrix.mul_apply]
  have hsum : ∀ F : WordIdx R.letterDim [R.dual a, a, R.dual a] → L.K,
      ∑ j, F j = ∑ j₁, ∑ j₂, ∑ j₃, F (j₁, (j₂, (j₃, ()))) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j₃ _ => Fintype.sum_unique _
  refine (hsum _).trans ?_
  change ∑ j₁, ∑ j₂, ∑ j₃,
      (R.cap a () (j₁, (j₂, ())) *
        (1 : Matrix (WordIdx R.letterDim [R.dual a]) (WordIdx R.letterDim [R.dual a]) L.K) (y, ()) (j₃, ())) *
      ((1 : Matrix (WordIdx R.letterDim [R.dual a]) (WordIdx R.letterDim [R.dual a]) L.K) (j₁, ()) (y', ()) *
        R.cup a (j₂, (j₃, ())) ()) =
    (1 : Matrix (WordIdx R.letterDim [R.dual a]) (WordIdx R.letterDim [R.dual a]) L.K) (y, ()) (y', ())
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  rw [Finset.sum_eq_single y' (fun j _ hj => by simp [hj]) (by simp)]
  simp only [ite_true, one_mul]
  rw [Finset.sum_congr rfl fun j₂ _ => Finset.sum_eq_single y (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [ite_true, mul_one]
  refine (snake.snake_right a y' y).trans ?_
  by_cases h : y' = y
  · subst h; simp
  · simp [h, Ne.symm h]

variable {laws}

/-- **Unbending the dual input** of a map `Δ : Y^v J Y → K`: `Δ = (cap ⊗ 1_K)(1_{Y^v} ⊗ β Δ)` with
`β Δ = (1_Y ⊗ Δ)(cup ⊗ 1_{J Y})`, by the snake identity on `Y^v`. -/
theorem unbend_dual (snake : R.Snake) (Y : Fin R.letters) {J K : List (Fin R.letters)}
    (Δ : R.OMap (([R.dual Y] ++ J) ++ [Y]) K) (hΔ : R.OBimod laws Δ) :
    HEq Δ (ocomp laws (otensor laws (ocap laws Y) (oid laws K))
      (ocast R rfl (by simp) (otensor laws (oid laws [R.dual Y])
        (ocomp laws (otensor laws (oid laws [Y]) Δ)
          (ocast R rfl (by simp) (otensor laws (ocup laws Y) (oid laws (J ++ [Y])))))))) := by
  have hcap := obimod_ocap laws Y
  have hcup := obimod_ocup laws Y
  have hG := obimod_otensor (obimod_oid laws [Y]) hΔ
  rw [oid_otensor_ocomp _ _ hG]
  -- slide `Δ` past the cap
  have s1 : HEq (ocomp laws (otensor laws (ocap laws Y) (oid laws K))
      (ocast R rfl (by simp) (otensor laws (oid laws [R.dual Y]) (otensor laws (oid laws [Y]) Δ))))
      (ocomp laws (v := [] ++ (([R.dual Y] ++ J) ++ [Y])) Δ
        (otensor laws (ocap laws Y) (oid laws (([R.dual Y] ++ J) ++ [Y])))) := by
    have e1 : ocomp laws (otensor laws (ocap laws Y) (oid laws K)) (otensor laws (oid laws ([R.dual Y] ++ [Y])) Δ) =
        ocomp laws (otensor laws (oid laws []) Δ)
          (otensor laws (u' := ([R.dual Y] ++ J) ++ [Y]) (ocap laws Y) (oid laws (([R.dual Y] ++ J) ++ [Y]))) := by
      exact (ocomp_otensor_oid_oid_otensor (ocap laws Y) Δ hΔ).trans
        (ocomp_oid_otensor_otensor_oid (ocap laws Y) Δ hcap hΔ).symm
    refine (heq_ocomp rfl ?_ rfl HEq.rfl ((heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws [R.dual Y] [Y])) HEq.rfl)))).trans ?_
    · simp
    rw [e1]
    exact heq_ocomp rfl rfl rfl (heq_of_eq (oid_nil_otensor laws _ hΔ.1)) HEq.rfl
  -- the snake on the dual letter
  have s2 : HEq (ocomp laws (otensor laws (ocap laws Y) (oid laws (([R.dual Y] ++ J) ++ [Y])))
      (ocast R (v' := [R.dual Y, Y] ++ (([R.dual Y] ++ J) ++ [Y])) rfl (by simp)
        (otensor laws (oid laws [R.dual Y]) (ocast R (v' := [Y] ++ (([R.dual Y] ++ J) ++ [Y])) rfl (by simp)
          (otensor laws (ocup laws Y) (oid laws (J ++ [Y])))))))
      (oid laws (([R.dual Y] ++ J) ++ [Y])) := by
    have hsn := snake_opened_right laws snake Y
    have hW : HEq (oid laws (([R.dual Y] ++ J) ++ [Y]))
        (otensor laws (oid laws [R.dual Y]) (oid laws (J ++ [Y]))) :=
      (heq_oid (List.append_assoc _ _ _)).trans (heq_of_eq (otensor_oid_oid laws _ _)).symm
    have hg : HEq (otensor laws (ocap laws Y) (oid laws (([R.dual Y] ++ J) ++ [Y])))
        (otensor laws (otensor laws (ocap laws Y) (oid laws [R.dual Y])) (oid laws (J ++ [Y]))) :=
      (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) HEq.rfl hW).trans
        (heq_otensor_assoc _ _ _).symm
    have hmid : [R.dual Y] ++ [Y, R.dual Y] = [R.dual Y, Y] ++ [R.dual Y] := rfl
    have hf : HEq (ocast R (v' := [R.dual Y, Y] ++ (([R.dual Y] ++ J) ++ [Y])) rfl (by simp)
        (otensor laws (oid laws [R.dual Y]) (ocast R (v' := [Y] ++ (([R.dual Y] ++ J) ++ [Y])) rfl (by simp)
          (otensor laws (ocup laws Y) (oid laws (J ++ [Y]))))))
        (otensor laws (ocast R rfl hmid (otensor laws (oid laws [R.dual Y]) (ocup laws Y))) (oid laws (J ++ [Y]))) :=
      (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl)))
    refine (heq_ocomp ?hu ?hv ?hw hg hf).trans ?_
    case hu => simp
    case hv => simp
    case hw => simp
    have hX : R.OBimod laws (ocast R rfl hmid (otensor laws (oid laws [R.dual Y]) (ocup laws Y))) :=
      obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hcup)
    rw [← otensor_ocomp_oid _ _ hX]
    have hs' : HEq (ocomp laws (otensor laws (ocap laws Y) (oid laws [R.dual Y]))
        (ocast R rfl hmid (otensor laws (oid laws [R.dual Y]) (ocup laws Y)))) (oid laws [R.dual Y]) :=
      (heq_ocomp rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans (heq_of_eq hsn)
    refine (heq_otensor rfl rfl rfl rfl hs' HEq.rfl).trans ?_
    exact (heq_of_eq (otensor_oid_oid laws _ _)).trans (heq_oid (by simp))
  refine (HEq.symm ?_)
  refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl ?_ rfl ((heq_ocomp rfl ?_ rfl HEq.rfl (heq_ocast _ _ _).symm).trans s1) HEq.rfl).trans ?_
  · simp
  · simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocomp rfl ?_ rfl HEq.rfl (heq_ocast _ _ _).symm).trans s2)).trans ?_
  · simp
  exact heq_of_eq (ocomp_oid_right laws _)

/-- Transport commutes with finite sums. -/
theorem ocast_sum {ι : Type} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (s : Finset ι)
    (f : ι → R.OMap u v) : ocast R hu hv (∑ i ∈ s, f i) = ∑ i ∈ s, ocast R hu hv (f i) := by
  subst hu hv
  rfl

end RecordDatum

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The underlying map of a composite of neutral maps is the composite of the maps. -/
theorem NMor.comp_val {U W X : List (Fin V.pieces)} (g : V.NMor W X) (f : V.NMor U W) :
    (g.comp f).1 = ocomp laws g.1 f.1 := rfl

/-- The passage of a word past the letter algebra of a piece is the passage past its letter and the dual. -/
theorem passLetter_heq (c : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (passLetter laws V.pass c U) (passTwo laws V.pass (V.base c) U) := by
  unfold passLetter passTwo
  exact heq_ocast _ _ _

/-- **A word passes the cup of a letter and its dual** (Section 15), uncut:
`passTwo_U (⊗Q_U ⊗ cup) = cup ⊗ ⊗Q_U`, by induction on `U` from the letter case (`pass_cup`) and the cabling
`passTwo_{bU} = (passTwo_b ⊗ 1)(1 ⊗ passTwo_U)`. -/
theorem passTwo_cup (c : Fin V.pieces) : ∀ U : List (Fin V.pieces),
    HEq (ocomp laws (passTwo laws V.pass (V.base c) U)
        (ocast R (u' := R.jflat V.base U ++ []) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base c)))))
      (otensor laws (ocup laws (V.base c)) (projWord laws V.proj U))
  | [] => by
    have hcup := obimod_ocup laws (V.base c)
    refine (heq_ocomp (u' := []) (v' := [V.base c, R.dual (V.base c)]) (w' := [V.base c, R.dual (V.base c)])
      (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) (V.passTwo_nil _)
      ((heq_ocast _ _ _).trans (heq_of_eq (oid_nil_otensor laws _ hcup.1)))).trans ?_
    rw [ocomp_oid_left laws _ hcup.1]
    exact ((heq_of_eq (otensor_oid_nil laws _ hcup.1)).trans (heq_ocast _ _ _)).symm
  | b :: U => by
    have hcup := obimod_ocup laws (V.base c)
    have hQ := V.obimod_proj b
    have hP := obimod_projWord laws V.proj V.obimod_proj U
    have hT := obimod_passTwo V.pass V.obimod_pass (V.base c) U
    have hT1 := obimod_passTwo V.pass V.obimod_pass (V.base c) [b]
    have hPc : R.OBimod laws (ocast R (u' := R.jflat V.base U ++ []) rfl
        (by simp : R.jflat V.base U ++ [V.base c, R.dual (V.base c)] =
          (R.jflat V.base U ++ [V.base c]) ++ [R.dual (V.base c)])
        (otensor laws (projWord laws V.proj U) (ocup laws (V.base c)))) :=
      obimod_ocast _ _ (obimod_otensor hP hcup)
    -- the letter case
    have hL : HEq (ocomp laws (passTwo laws V.pass (V.base c) [b])
        (ocast R (u' := [V.base b, R.dual (V.base b)] ++ []) rfl (by simp [jflat])
          (otensor laws (V.proj b) (ocup laws (V.base c)))))
        (otensor laws (ocup laws (V.base c)) (V.proj b)) := by
      refine HEq.trans ?_ (heq_of_eq (V.pass_cup b c))
      exact heq_ocomp rfl (by simp [jflat]) (by simp [jflat]) (V.passLetter_heq c [b]).symm (heq_ocast _ _ _)
    -- the inner passage: `1_b ⊗ passTwo_U` on `Q_b ⊗ (⊗Q_U ⊗ cup)`
    have k1 : ocomp laws (otensor laws (oid laws [V.base b, R.dual (V.base b)]) (passTwo laws V.pass (V.base c) U))
        (otensor laws (V.proj b) (ocast R (u' := R.jflat V.base U ++ []) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base c))))) =
        otensor laws (V.proj b) (ocomp laws (passTwo laws V.pass (V.base c) U)
          (ocast R (u' := R.jflat V.base U ++ []) rfl (by simp)
            (otensor laws (projWord laws V.proj U) (ocup laws (V.base c))))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hQ hT, ocomp_oid_left laws _ hQ.1]
    have k2 : HEq (otensor laws (V.proj b) (ocomp laws (passTwo laws V.pass (V.base c) U)
          (ocast R (u' := R.jflat V.base U ++ []) rfl (by simp)
            (otensor laws (projWord laws V.proj U) (ocup laws (V.base c))))))
        (otensor laws (otensor laws (V.proj b) (ocup laws (V.base c))) (projWord laws V.proj U)) :=
      (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (passTwo_cup c U)).trans (heq_otensor_assoc _ _ _).symm
    -- the outer passage: `passTwo_b ⊗ 1_U`
    have k3 : HEq (ocomp laws (otensor laws (passTwo laws V.pass (V.base c) [b]) (oid laws (R.jflat V.base U)))
        (otensor laws (ocast R (u' := [V.base b, R.dual (V.base b)] ++ []) rfl (by simp [jflat])
          (otensor laws (V.proj b) (ocup laws (V.base c)))) (projWord laws V.proj U)))
        (otensor laws (otensor laws (ocup laws (V.base c)) (V.proj b)) (projWord laws V.proj U)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_ocast _ _ (obimod_otensor hQ hcup)) (obimod_oid laws _),
        ocomp_oid_left laws _ hP.1]
      exact heq_otensor (by simp) rfl rfl rfl hL HEq.rfl
    have hcons := passTwo_cons V.pass V.obimod_pass (V.base c) b U
    have hX : HEq (ocast R (u' := R.jflat V.base (b :: U) ++ []) rfl
          (by simp : R.jflat V.base (b :: U) ++ [V.base c, R.dual (V.base c)] =
            (R.jflat V.base (b :: U) ++ [V.base c]) ++ [R.dual (V.base c)])
          (otensor laws (projWord laws V.proj (b :: U)) (ocup laws (V.base c))))
        (otensor laws (V.proj b) (ocast R (u' := R.jflat V.base U ++ []) rfl
          (by simp : R.jflat V.base U ++ [V.base c, R.dual (V.base c)] =
            (R.jflat V.base U ++ [V.base c]) ++ [R.dual (V.base c)])
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base c))))) := by
      refine (heq_ocast _ _ _).trans ((heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
        (V.heq_projWord_cons b U) HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans ?_))
      exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _).symm
    have hB : HEq (ocast R rfl (by simp) (otensor laws (oid laws (R.jflat V.base [b])) (passTwo laws V.pass (V.base c) U)) :
          R.OMap (R.jflat V.base [b] ++ ((R.jflat V.base U ++ [V.base c]) ++ [R.dual (V.base c)]))
            ((R.jflat V.base [b] ++ [V.base c]) ++ ([R.dual (V.base c)] ++ R.jflat V.base U)))
        (otensor laws (oid laws [V.base b, R.dual (V.base b)]) (passTwo laws V.pass (V.base c) U)) :=
      (heq_ocast _ _ _).trans (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl
        (heq_oid (by simp [jflat])) HEq.rfl)
    refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) rfl hcons hX).trans ?_
    refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
    have inner := (heq_ocomp rfl (by simp [jflat]) (by simp [jflat]) hB HEq.rfl).trans
      ((heq_of_eq k1).trans (k2.trans (heq_otensor rfl (by simp [jflat]) rfl rfl
        (heq_ocast (R := R) (u' := [V.base b, R.dual (V.base b)] ++ []) rfl
          (by simp [jflat] : [V.base b, R.dual (V.base b)] ++ [V.base c, R.dual (V.base c)] =
            (R.jflat V.base [b] ++ [V.base c]) ++ [R.dual (V.base c)])
          (otensor laws (V.proj b) (ocup laws (V.base c)))).symm HEq.rfl)))
    refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) rfl HEq.rfl inner).trans (k3.trans ?_)
    exact (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
      (V.heq_projWord_cons b U).symm)

/-- The passage of `U` past `Y` keeps the neutral range of a cup: `(1_Y ⊗ P_U ⊗ 1)(A ⊗ 1)(P_U ⊗ cup) =
(A ⊗ 1)(P_U ⊗ cup)`. -/
theorem passWord_cup_range (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)])))
        (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
            (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
          (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a))))) =
      ocomp laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
        (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))) := by
  have hA := obimod_passWord laws V.pass V.obimod_pass (V.base a) U
  have hE := obimod_projWord laws V.proj V.obimod_proj U
  have hEY := obimod_otensor hE (obimod_oid laws [V.base a])
  have nA := V.pass_natural (projWord laws V.proj U) (V.base a) (V.neutral_id U)
  rw [ocomp_assoc]
  apply eq_of_heq
  -- the passage commutes with the neutral identity
  have k1 : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (projWord laws V.proj U) (oid laws [R.dual (V.base a)])))
      (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)]))))
      (ocomp laws (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)]))
        (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) (oid laws [R.dual (V.base a)]))) := by
    refine HEq.trans ?_ (heq_of_eq (otensor_ocomp_oid _ _ hEY _))
    rw [nA]
    refine HEq.trans ?_ (heq_of_eq (otensor_ocomp_oid _ _ hA _)).symm
    refine heq_ocomp rfl ?_ ?_ (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)
    all_goals simp
  -- the neutral identity is absorbed by the cup state
  have k2 : HEq (ocomp laws (otensor laws (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) (oid laws [R.dual (V.base a)]))
      (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))))
      (otensor laws (projWord laws V.proj U) (ocup laws (V.base a))) := by
    have e2 : otensor laws (projWord laws V.proj U) (otensor laws (oid laws [V.base a]) (oid laws [R.dual (V.base a)])) =
        otensor laws (projWord laws V.proj U) (oid laws ([V.base a] ++ [R.dual (V.base a)])) := by
      rw [otensor_oid_oid]
    refine (heq_ocomp rfl ?_ ?_ ((heq_otensor_assoc _ _ _).trans (heq_of_eq e2)) (heq_ocast _ _ _)).trans ?_
    · simp
    · simp
    refine (heq_of_eq (otensor_ocomp_obimod laws _ _ _ _ hE (obimod_oid laws _))).trans ?_
    rw [V.projWord_idem']
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_oid_left laws _ (obimod_ocup laws _).1))
  refine (heq_ocomp rfl ?_ rfl k1 HEq.rfl).trans ?_
  · simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine heq_ocomp rfl ?_ rfl HEq.rfl (k2.trans (heq_ocast _ _ _).symm)
  simp

/-- **The passage of `U` past `Y` against a cup is the adjoint passage past `Y^v`**:
`(A ⊗ 1)(P_U ⊗ cup) = (1 ⊗ B^*)(cup ⊗ P_U)`, with `A = pass_U(Y)`, `B = pass_U(Y^v)`. -/
theorem passWord_cup_adj (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
        (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))))
      (ocomp laws (otensor laws (oid laws [V.base a]) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)))
        (ocast R rfl (by simp) (otensor laws (ocup laws (V.base a)) (projWord laws V.proj U)))) := by
  have hB := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have iB := V.passWord_isom_uncut (R.dual (V.base a)) U
  have hrange := V.passWord_cup_range a U
  -- `(1 ⊗ B^*)(1 ⊗ B) N = N` on the range
  have key : ocomp laws (otensor laws (oid laws [V.base a]) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)))
      (ocomp laws (otensor laws (oid laws [V.base a]) (passWord laws V.pass (R.dual (V.base a)) U))
        (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
            (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
          (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))))) =
      ocomp laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
        (ocast R rfl (by simp) (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))) := by
    rw [← hrange, ocomp_assoc laws (otensor laws (oid laws [V.base a]) (passWord laws V.pass (R.dual (V.base a)) U)),
      ← oid_otensor_ocomp _ _ hB,
      ocomp_assoc laws (otensor laws (oid laws [V.base a]) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U))),
      ← oid_otensor_ocomp _ _ (obimod_oadj laws hB), iB]
  have hc := V.passTwo_cup a U
  unfold passTwo at hc
  refine HEq.trans (heq_of_eq key.symm) ?_
  refine heq_ocomp ?hu ?hv rfl HEq.rfl ?hf
  case hu => simp
  case hf => exact (heq_of_eq (ocomp_assoc laws _ _ _)).trans (hc.trans (heq_ocast _ _ _).symm)
  case hv => simp
/-- The dual letter bent back by the adjoint passage and capped: `Γ = (1_U ⊗ cap)(B^* ⊗ 1_Y)`, the
part of the action of a state of `H_a H_U` that caps the dual letter of `a` against the input letter. -/
def capBack (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    R.OMap (([R.dual (V.base a)] ++ R.jflat V.base U) ++ [V.base a]) (R.jflat V.base U ++ []) :=
  ocomp laws (otensor laws (oid laws (R.jflat V.base U)) (ocap laws (V.base a)))
    (ocast R rfl (List.append_assoc _ _ _)
      (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a])))

/-- The cap back of a piece across a word is a bimodule map. -/
theorem obimod_capBack (a : Fin V.pieces) (U : List (Fin V.pieces)) : R.OBimod laws (V.capBack a U) :=
  obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_ocap laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oadj laws (obimod_passWord laws V.pass V.obimod_pass _ U))
      (obimod_oid laws _)))

/-- **The bent form of `capBack`** on the neutral range: `(1_Y ⊗ Γ (1 ⊗ P_U ⊗ 1))(cup ⊗ 1) = A (P_U ⊗ 1)`. -/
theorem capBack_bend (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (otensor laws (oid laws [V.base a])
        (ocomp laws (V.capBack a U) (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))
          (oid laws [V.base a]))))
        (ocast R rfl (by simp) (otensor laws (ocup laws (V.base a)) (oid laws (R.jflat V.base U ++ [V.base a])))))
      (ocomp laws (passWord laws V.pass (V.base a) U) (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))) := by
  have hA := obimod_passWord laws V.pass V.obimod_pass (V.base a) U
  have hB := obimod_passWord laws V.pass V.obimod_pass (R.dual (V.base a)) U
  have hE := obimod_projWord laws V.proj V.obimod_proj U
  have hcup := obimod_ocup laws (V.base a)
  have hcap := obimod_ocap laws (V.base a)
  have hE1 := obimod_otensor hE (obimod_oid laws [V.base a])
  -- S1: the cup and the neutral identity
  have S1 : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (otensor laws
        (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)) (oid laws [V.base a])))
        (ocast R rfl (by simp) (otensor laws (ocup laws (V.base a)) (oid laws (R.jflat V.base U ++ [V.base a])))))
      (otensor laws (ocup laws (V.base a)) (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))) := by
    have h1 : HEq (otensor laws (oid laws [V.base a]) (otensor laws (otensor laws
        (oid laws [R.dual (V.base a)]) (projWord laws V.proj U)) (oid laws [V.base a])))
        (otensor laws (oid laws [V.base a, R.dual (V.base a)]) (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))) :=
      (heq_otensor rfl rfl ?_ ?_ HEq.rfl (heq_otensor_assoc _ _ _)).trans
        ((heq_otensor_assoc _ _ _).symm.trans (heq_otensor ?_ ?_ rfl rfl
          (heq_of_eq (otensor_oid_oid laws [V.base a] [R.dual (V.base a)])) HEq.rfl))
    · refine (heq_ocomp ?u ?v ?w h1 (heq_ocast _ _ _)).trans
        (heq_of_eq (ocomp_oid_otensor_otensor_oid _ _ hcup hE1))
      all_goals simp
    all_goals simp
  -- S2a: the adjoint passage against the cup
  have hcE := obimod_ocast (u' := [] ++ R.jflat V.base U)
    (v' := [V.base a] ++ ([R.dual (V.base a)] ++ R.jflat V.base U)) rfl (by simp)
    (obimod_otensor hcup hE)
  have S2a : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a]))))
        (ocast R (v' := [V.base a] ++ (([R.dual (V.base a)] ++ R.jflat V.base U) ++ [V.base a])) rfl (by simp)
          (otensor laws (ocup laws (V.base a)) (otensor laws (projWord laws V.proj U) (oid laws [V.base a])))))
      (otensor laws (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
        (ocast R (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base a))))) (oid laws [V.base a])) := by
    have hg : HEq (otensor laws (oid laws [V.base a]) (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a]))))
        (otensor laws (otensor laws (oid laws [V.base a]) (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)))
          (oid laws [V.base a])) := by
      refine (heq_otensor rfl rfl rfl ?_ HEq.rfl (heq_ocast _ _ _)).trans (heq_otensor_assoc _ _ _).symm
      simp
    have hf : HEq (ocast R (v' := [V.base a] ++ (([R.dual (V.base a)] ++ R.jflat V.base U) ++ [V.base a])) rfl
          (by simp) (otensor laws (ocup laws (V.base a)) (otensor laws (projWord laws V.proj U) (oid laws [V.base a]))))
        (otensor laws (ocast R (u' := [] ++ R.jflat V.base U)
          (v' := [V.base a] ++ ([R.dual (V.base a)] ++ R.jflat V.base U)) rfl (by simp)
          (otensor laws (ocup laws (V.base a)) (projWord laws V.proj U))) (oid laws [V.base a])) := by
      refine (heq_ocast _ _ _).trans ((heq_otensor_assoc _ _ _).symm.trans
        (heq_otensor rfl ?_ rfl rfl (heq_ocast _ _ _).symm HEq.rfl))
      simp
    refine (heq_ocomp ?u2 ?v2 ?w2 hg hf).trans ?_
    case u2 => simp
    case v2 => simp
    case w2 => simp
    rw [← otensor_ocomp_oid _ _ hcE]
    refine heq_otensor ?a1 ?a2 rfl rfl (V.passWord_cup_adj a U).symm HEq.rfl
    case a1 => simp
    case a2 => simp
  -- S2b: the cap against the bent letter, and the snake
  have hEc := obimod_ocast (u' := R.jflat V.base U ++ [])
    (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) rfl (by simp) (obimod_otensor hE hcup)
  have P1 : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws (R.jflat V.base U))
        (ocap laws (V.base a))))
        (ocast R (v' := [V.base a] ++ (R.jflat V.base U ++ [R.dual (V.base a), V.base a])) rfl (by simp)
          (otensor laws (ocast R rfl (List.append_assoc _ _ _)
            (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a]))))
      (ocomp laws (otensor laws (passWord laws V.pass (V.base a) U) (oid laws []))
        (otensor laws (oid laws (R.jflat V.base U ++ [V.base a])) (ocap laws (V.base a)))) := by
    have g1 : HEq (otensor laws (oid laws [V.base a]) (otensor laws (oid laws (R.jflat V.base U))
        (ocap laws (V.base a)))) (otensor laws (oid laws ([V.base a] ++ R.jflat V.base U)) (ocap laws (V.base a))) :=
      (heq_otensor_assoc _ _ _).symm.trans (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl)
    have f1 : HEq (ocast R (v' := [V.base a] ++ (R.jflat V.base U ++ [R.dual (V.base a), V.base a])) rfl (by simp)
          (otensor laws (ocast R rfl (List.append_assoc _ _ _)
            (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)]))) (oid laws [V.base a])))
        (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a), V.base a])) := by
      refine (heq_ocast _ _ _).trans ((heq_otensor rfl ?b1 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
          (heq_of_eq (otensor_oid_oid laws [R.dual (V.base a)] [V.base a])))))
      case b1 => simp
    refine (heq_ocomp ?c1 ?c2 ?c3 g1 f1).trans ?_
    case c1 => simp
    case c2 => simp
    case c3 => simp
    rw [ocomp_oid_otensor_otensor_oid _ _ hA hcap, ← ocomp_otensor_oid_oid_otensor _ _ hcap]
  have Q1 : HEq (ocomp laws (otensor laws (oid laws (R.jflat V.base U ++ [V.base a])) (ocap laws (V.base a)))
        (ocast R (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a), V.base a]) rfl (by simp)
          (otensor laws (ocast R (u' := R.jflat V.base U ++ [])
          (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))) (oid laws [V.base a]))))
      (otensor laws (projWord laws V.proj U) (oid laws [V.base a])) := by
    have hsn := snake_opened laws snake (V.base a)
    have g2 : HEq (otensor laws (oid laws (R.jflat V.base U ++ [V.base a])) (ocap laws (V.base a)))
        (otensor laws (oid laws (R.jflat V.base U)) (otensor laws (oid laws [V.base a]) (ocap laws (V.base a)))) :=
      (heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)).symm HEq.rfl).trans
        (heq_otensor_assoc _ _ _)
    have f2 : HEq (ocast R (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a), V.base a]) rfl (by simp)
          (otensor laws (ocast R (u' := R.jflat V.base U ++ [])
          (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base a)))) (oid laws [V.base a])))
        (otensor laws (projWord laws V.proj U) (otensor laws (ocup laws (V.base a)) (oid laws [V.base a]))) := by
      refine (heq_ocast _ _ _).trans ((heq_otensor rfl ?d1 rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        (heq_otensor_assoc _ _ _))
      case d1 => simp
    refine (heq_ocomp ?e1 ?e2 ?e3 g2 f2).trans ?_
    case e1 => simp
    case e2 => simp
    case e3 => simp
    rw [otensor_ocomp_obimod laws _ _ _ _ hE (obimod_otensor (obimod_oid laws _) hcap),
      ocomp_oid_left laws _ hE.1]
    refine heq_otensor rfl rfl rfl ?e4 HEq.rfl ((heq_ocomp rfl rfl rfl HEq.rfl HEq.rfl).trans (heq_of_eq hsn))
    case e4 => simp
  -- assembly
  have hK1 := obimod_otensor (obimod_oid laws (R.jflat V.base U)) hcap
  have hsplit : otensor laws (oid laws [V.base a]) (V.capBack a U) =
      ocomp laws (otensor laws (oid laws [V.base a]) (otensor laws (oid laws (R.jflat V.base U))
          (ocap laws (V.base a))))
        (otensor laws (oid laws [V.base a]) (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a])))) :=
    oid_otensor_ocomp _ _ hK1 _
  rw [oid_otensor_ocomp _ _ (V.obimod_capBack a U), ← ocomp_assoc]
  refine (heq_ocomp rfl ?f1 rfl (heq_of_eq hsplit) (S1.trans (heq_ocast (R := R)
    (v' := [V.base a] ++ (([R.dual (V.base a)] ++ R.jflat V.base U) ++ [V.base a])) rfl (by simp) _).symm)).trans ?_
  case f1 => simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  have hS2 : HEq (ocomp laws (otensor laws (oid laws [V.base a]) (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (oadj laws (passWord laws V.pass (R.dual (V.base a)) U)) (oid laws [V.base a]))))
        (ocast R (v' := [V.base a] ++ (([R.dual (V.base a)] ++ R.jflat V.base U) ++ [V.base a])) rfl (by simp)
          (otensor laws (ocup laws (V.base a)) (otensor laws (projWord laws V.proj U) (oid laws [V.base a])))))
      (ocast R (v' := [V.base a] ++ (R.jflat V.base U ++ [R.dual (V.base a), V.base a])) rfl (by simp)
        (otensor laws (ocomp laws (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (passWord laws V.pass (V.base a) U) (oid laws [R.dual (V.base a)])))
        (ocast R (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) rfl (by simp)
          (otensor laws (projWord laws V.proj U) (ocup laws (V.base a))))) (oid laws [V.base a]))) :=
    S2a.trans (heq_ocast _ _ _).symm
  refine (heq_ocomp ?g1 rfl rfl HEq.rfl hS2).trans ?_
  case g1 => simp
  rw [otensor_ocomp_oid _ _ hEc]
  refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?_
  refine (heq_ocomp rfl ?f2 rfl P1 (heq_ocast (R := R)
    (v' := (R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a), V.base a]) rfl (by simp) _).symm).trans ?_
  case f2 => simp
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp ?f4 ?f5 ?f3 ((heq_of_eq (otensor_oid_nil laws _ hA.1)).trans (heq_ocast _ _ _)) Q1).trans ?_
  case f3 => simp
  case f4 => simp
  case f5 => simp
  exact HEq.rfl

/-- **Cap compatibility of the passages** (Section 15): on the neutral range, bending the dual letter
back past `U` by the adjoint passage and capping it against the letter `Y` is the same as passing `Y` forward
past `U` and capping, `(1_U ⊗ cap)(B^* ⊗ 1_Y) = (cap ⊗ 1_U)(1_{Y^v} ⊗ A)`. -/
theorem capBack_range (snake : R.Snake) (a : Fin V.pieces) (U : List (Fin V.pieces)) :
    HEq (ocomp laws (V.capBack a U) (otensor laws (otensor laws (oid laws [R.dual (V.base a)]) (projWord laws V.proj U))
        (oid laws [V.base a])))
      (ocomp laws (otensor laws (ocap laws (V.base a)) (oid laws (R.jflat V.base U)))
        (ocast R rfl (by simp) (otensor laws (oid laws [R.dual (V.base a)])
          (ocomp laws (passWord laws V.pass (V.base a) U) (otensor laws (projWord laws V.proj U) (oid laws [V.base a])))))) := by
  have hΔ : R.OBimod laws (ocomp laws (V.capBack a U) (otensor laws (otensor laws (oid laws [R.dual (V.base a)])
      (projWord laws V.proj U)) (oid laws [V.base a]))) :=
    obimod_ocomp (V.obimod_capBack a U) (obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_projWord laws V.proj V.obimod_proj U))
      (obimod_oid laws _))
  refine (unbend_dual snake (V.base a) _ hΔ).trans ?_
  refine heq_ocomp rfl ?h1 ?h2 (heq_otensor rfl rfl ?h3 ?h4 HEq.rfl (heq_oid (List.append_nil _)))
    ((heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl ?h5 HEq.rfl (V.capBack_bend snake a U)).trans
      (heq_ocast _ _ _).symm))
  all_goals simp

end VerificationData

end SymPlGH.Evaluation.Odd.Record
