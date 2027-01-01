module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCables
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceCornerMate
public import SymPlGH.Evaluation.Odd.Record.LetterUnitLaw
public import SymPlGH.Evaluation.Odd.Record.MiddleCut

/-!
# The local chart of a piece from the action of its whole letter

Lemma 15.17 (the actions of the vacuum blocks on the selected rows), Lemma 15.16 (the projection rule for the readers).

An action of the whole letter of a piece on its reader (`LocalActions`, with the laws `LocalActions.Laws`: it lands in
the reader, absorbs the range projection and the reader on its source, is a module for the product and the unit of the
letter, and every whole type passes it through the reader) gives the chart `P_a = (λ_a ⊗ 1)(1 ⊗ cup)` of the piece
(`LocalActions.charts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- Composing with a map heterogeneously equal to the identity gives a map heterogeneously equal to
the other factor. -/
theorem heq_ocomp_oid_right {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) (hu : u = v)
    (hf : HEq f (oid laws u)) : HEq (ocomp laws g f) g := by
  subst hu
  cases eq_of_heq hf
  rw [ocomp_oid_right]

variable (W) in
/-- **The actions of the whole letters on the readers of the pieces.** -/
structure LocalActions (rd : R.PieceReaders base) where
  ty : Fin p → W.T
  act : ∀ a, R.OMap (W.word (ty a) ++ [base a]) [base a]

namespace LocalActions

variable {rd : R.PieceReaders base} (Λ : W.LocalActions rd)

/-- **The laws of an action of a whole letter on a reader**: it lands in the reader and absorbs the range projection
and the reader on its source; it is a module for the product and the unit of the letter; every whole type passes it
through the reader, crossing the letter. -/
structure Laws : Prop where
  obimod_act : ∀ a, R.OBimod laws (Λ.act a)
  reader_act : ∀ a, ocomp laws (rd a) (Λ.act a) = Λ.act a
  act_reader : ∀ a, ocomp laws (Λ.act a) (otensor laws (W.proj (Λ.ty a)) (rd a)) = Λ.act a
  act_mul : ∀ a, ocomp laws (Λ.act a) (otensor laws (W.mul (Λ.ty a)) (rd a)) =
    ocomp laws (Λ.act a) (ocast R (List.append_assoc _ _ _).symm rfl (otensor laws (W.proj (Λ.ty a)) (Λ.act a)))
  act_unit : ∀ a, ocomp laws (Λ.act a) (otensor laws (W.unit (Λ.ty a)) (rd a)) = rd a
  act_pass : ∀ a t, ocomp laws (W.passPhys t [base a]) (otensor laws (W.proj t) (Λ.act a)) =
    ocomp laws (otensor laws (Λ.act a) (W.proj t))
      (ocast R rfl (List.append_assoc _ _ _).symm
        (ocomp laws (otensor laws (oid laws (W.word (Λ.ty a))) (W.passPhys t [base a]))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.cross t (Λ.ty a)) (oid laws [base a])))))

/-- **The chart of a piece**: `P_a = (λ_a ⊗ 1)(1 ⊗ cup)`. -/
def chart (a : Fin p) : R.OMap (W.word (Λ.ty a)) [base a, R.dual (base a)] :=
  ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
    (ocast R (List.append_nil _) (by simp) (otensor laws (oid laws (W.word (Λ.ty a))) (ocup laws (base a))))

/-- **The local charts from the actions.** -/
def charts : W.LocalCharts rd := ⟨Λ.ty, Λ.chart⟩

variable {Λ}

variable (laws) in
/-- The cup of a letter placed after a word: `1_v ⊗ cup`. -/
def cupTail (v : List (Fin R.letters)) (c : Fin R.letters) : R.OMap v ((v ++ [c]) ++ [R.dual c]) :=
  ocast R (List.append_nil _) (by simp) (otensor laws (oid laws v) (ocup laws c))

/-- **The cup after a word is natural**: a map on the word passes it. -/
theorem cupTail_natural {u v : List (Fin R.letters)} (c : Fin R.letters) (f : R.OMap u v) (hf : R.OBimod laws f) :
    ocomp laws (cupTail laws v c) f = ocomp laws (otensor laws (otensor laws f (oid laws [c])) (oid laws [R.dual c]))
      (cupTail laws u c) := by
  have hcup : R.OBimod laws (ocup laws c) := obimod_ocup laws _
  have hT : ocomp laws (otensor laws (oid laws v) (ocup laws c)) (otensor laws f (oid laws [])) =
      otensor laws f (ocup laws c) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hf hcup, ocomp_oid_left laws _ hf.1, ocomp_oid_right]
  have hT' : ocomp laws (otensor laws f (oid laws [c, R.dual c])) (otensor laws (oid laws u) (ocup laws c)) =
      otensor laws f (ocup laws c) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcup.1]
  have e0 : HEq f (otensor laws f (oid laws [])) := by
    rw [otensor_oid_nil laws _ hf.1]
    exact (heq_ocast _ _ _).symm
  have e3 : HEq (otensor laws (otensor laws f (oid laws [c])) (oid laws [R.dual c]))
      (otensor laws f (oid laws [c, R.dual c])) := by
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
    exact HEq.rfl
  apply eq_of_heq
  refine (heq_ocomp (List.append_nil _).symm (List.append_nil _).symm (by simp) (heq_ocast _ _ _) e0).trans ?_
  rw [hT, ← hT']
  exact (heq_ocomp (List.append_nil _).symm (by simp) (by simp) e3 (heq_ocast _ _ _)).symm

/-- **The mate of a map on a letter passes the cup**: `(1 ⊗ Θ^∨) cup = (Θ ⊗ 1) cup`. -/
theorem mate_cup (snake : R.Snake) {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    ocomp laws (otensor laws (oid laws [b]) (mateLetter laws b Θ)) (ocup laws b) =
      ocomp laws (otensor laws Θ (oid laws [R.dual b])) (ocup laws b) := by
  rw [← physRMul_bent hΘ]
  unfold letterBend
  rw [physRMul_ocomp_state (obimod_bent hΘ) (obimod_ocup laws b), stateMul_cup_left snake _ (obimod_bent hΘ)]

/-- The cup tail of `v` and `c` is heterogeneously the identity of `v` tensored with the cup of `c`.
-/
theorem heq_cupTail (v : List (Fin R.letters)) (c : Fin R.letters) :
    HEq (cupTail laws v c) (otensor laws (oid laws v) (ocup laws c)) := heq_ocast _ _ _

/-- The mate on the dual leg of the cup after a word is the map on the letter leg. -/
theorem cupTail_mate (snake : R.Snake) (v : List (Fin R.letters)) {c : Fin R.letters} {Θ : R.OMap [c] [c]}
    (hΘ : R.OBimod laws Θ) :
    ocomp laws (otensor laws (oid laws (v ++ [c])) (mateLetter laws c Θ)) (cupTail laws v c) =
      ocomp laws (otensor laws (otensor laws (oid laws v) Θ) (oid laws [R.dual c])) (cupTail laws v c) := by
  have hm : R.OBimod laws (mateLetter laws c Θ) := obimod_mateLetter hΘ
  have e1 : HEq (ocomp laws (otensor laws (oid laws (v ++ [c])) (mateLetter laws c Θ)) (cupTail laws v c))
      (otensor laws (oid laws v) (ocomp laws (otensor laws (oid laws [c]) (mateLetter laws c Θ)) (ocup laws c))) := by
    have h1 : HEq (otensor laws (oid laws (v ++ [c])) (mateLetter laws c Θ))
        (otensor laws (oid laws v) (otensor laws (oid laws [c]) (mateLetter laws c Θ))) := by
      refine HEq.trans ?_ (heq_otensor_assoc _ _ _)
      rw [otensor_oid_oid]
    refine (heq_ocomp (List.append_nil v).symm (List.append_assoc v [c] [R.dual c])
      (List.append_assoc v [c] [R.dual c]) h1 (heq_cupTail v c)).trans ?_
    rw [← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hm)]
  have e2 : HEq (ocomp laws (otensor laws (otensor laws (oid laws v) Θ) (oid laws [R.dual c])) (cupTail laws v c))
      (otensor laws (oid laws v) (ocomp laws (otensor laws Θ (oid laws [R.dual c])) (ocup laws c))) := by
    refine (heq_ocomp (List.append_nil v).symm (List.append_assoc v [c] [R.dual c])
      (List.append_assoc v [c] [R.dual c]) (heq_otensor_assoc _ _ _) (heq_cupTail v c)).trans ?_
    rw [← otensor_oid_ocomp _ _ _ (obimod_otensor hΘ (obimod_oid laws _))]
  apply eq_of_heq
  refine e1.trans (HEq.trans ?_ e2.symm)
  rw [mate_cup snake hΘ]

/-- The chart of a piece is its reader composed with the cup tail. -/
theorem chart_eq (a : Fin p) :
    Λ.chart a = ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)])) (cupTail laws _ (base a)) := rfl

/-- The chart of every piece is a bimodule map. -/
theorem obimod_chart (hΛ : Λ.Laws) (a : Fin p) : R.OBimod laws (Λ.chart a) :=
  obimod_ocomp (obimod_otensor (hΛ.obimod_act a) (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws _)))

variable (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) (hΛ : Λ.Laws)
include hW hrd hΛ

/-- The action absorbs the range projection of the letter. -/
theorem act_proj (a : Fin p) :
    ocomp laws (Λ.act a) (otensor laws (W.proj (Λ.ty a)) (oid laws [base a])) = Λ.act a := by
  conv_lhs => rw [← hΛ.act_reader a]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _) (hrd a), hW.proj_idem, ocomp_oid_right,
    hΛ.act_reader]

/-- The action absorbs the reader. -/
theorem act_rd (a : Fin p) :
    ocomp laws (Λ.act a) (otensor laws (oid laws (W.word (Λ.ty a))) (rd a)) = Λ.act a := by
  conv_lhs => rw [← act_proj hW hrd hΛ a]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ (hrd a).1, hΛ.act_reader]

/-- The unit of the letter acts as the reader. -/
theorem act_unit' (a : Fin p) :
    ocomp laws (Λ.act a) (otensor laws (W.unit (Λ.ty a)) (oid laws [base a])) = rd a := by
  conv_lhs => rw [← act_rd hW hrd hΛ a]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_unit _) (hrd a), ocomp_oid_left laws _
    (hW.obimod_unit _).1, ocomp_oid_right, hΛ.act_unit]

/-- **The chart absorbs the range projection of the letter.** -/
theorem chart_proj (a : Fin p) : ocomp laws (Λ.chart a) (W.proj (Λ.ty a)) = Λ.chart a := by
  rw [chart_eq, ← ocomp_assoc, cupTail_natural _ _ (hW.obimod_proj _), ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (hW.obimod_proj _) (obimod_oid laws _)) (obimod_oid laws _),
    act_proj hW hrd hΛ a, ocomp_oid_right]

/-- **The chart lands in the reader corner of `F_a`** (the identity of `F_a = Y_a Y_a^v`). -/
theorem corner_chart (snake : R.Snake) (a : Fin p) : ocomp laws (pieceCorner laws rd a) (Λ.chart a) = Λ.chart a := by
  have hm : R.OBimod laws (mateLetter laws (base a) (rd a)) := obimod_mateLetter (hrd a)
  have hsplit : otensor laws (Λ.act a) (mateLetter laws (base a) (rd a)) =
      ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
        (otensor laws (oid laws (W.word (Λ.ty a) ++ [base a])) (mateLetter laws (base a) (rd a))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (leftLinear_mateLetter laws _ _)]
  rw [pieceCorner_eq_otensor_mate snake hrd a, chart_eq, ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (hΛ.obimod_act a) hm, hΛ.reader_act, ocomp_oid_right, hsplit,
    ← ocomp_assoc, cupTail_mate snake _ (hrd a), ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hrd a)) (obimod_oid laws _),
    act_rd hW hrd hΛ a, ocomp_oid_right]

omit hW hrd in
/-- **The chart acts by composition**: `μ_F (P_a x ⊗ y) = (λ_a ⊗ 1)(x ⊗ y)` (the snake). -/
theorem pieceMul_chart_left (snake : R.Snake) (a : Fin p) :
    ocomp laws (pieceMul laws (base a)) (otensor laws (Λ.chart a) (oid laws [base a, R.dual (base a)])) =
      ocast R (List.append_assoc _ _ _) rfl (otensor laws (Λ.act a) (oid laws [R.dual (base a)])) := by
  have hact := hΛ.obimod_act a
  have hcup : R.OBimod laws (ocup laws (base a)) := obimod_ocup laws _
  have hcap : R.OBimod laws (ocap laws (base a)) := obimod_ocap laws _
  have hcT : R.OBimod laws (cupTail laws (W.word (Λ.ty a)) (base a)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hcup)
  -- the snake on the letter, tensored with the dual letter
  have hsn : ocomp laws (u := [base a, R.dual (base a)]) (v := [base a, R.dual (base a)] ++ [base a, R.dual (base a)])
      (w := [base a, R.dual (base a)])
      (otensor laws (oid laws [base a]) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
      (otensor laws (ocup laws (base a)) (oid laws [base a, R.dual (base a)])) =
        oid laws [base a, R.dual (base a)] := by
    apply eq_of_heq
    have e1 : HEq (otensor laws (oid laws [base a]) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (otensor laws (otensor laws (oid laws [base a]) (ocap laws (base a))) (oid laws [R.dual (base a)])) :=
      (heq_otensor_assoc _ _ _).symm
    have e2 : HEq (otensor laws (ocup laws (base a)) (oid laws [base a, R.dual (base a)]))
        (otensor laws (otensor laws (ocup laws (base a)) (oid laws [base a])) (oid laws [R.dual (base a)])) := by
      refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
      rw [otensor_oid_oid]
      exact HEq.rfl
    refine (heq_ocomp rfl rfl rfl e1 e2).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hcup (obimod_oid laws _)) (obimod_oid laws _),
      snake_opened laws snake, ocomp_oid_right]
    exact heq_of_eq (otensor_oid_oid laws [base a] [R.dual (base a)])
  -- the action followed by the product
  have hM1 : HEq (ocomp laws (pieceMul laws (base a))
        (otensor laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)])) (oid laws [base a, R.dual (base a)])))
      (otensor laws (Λ.act a) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)]))) := by
    have e1 : HEq (pieceMul laws (base a))
        (otensor laws (oid laws [base a]) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)]))) :=
      heq_ocast _ _ _
    have e2 : HEq (otensor laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
        (oid laws [base a, R.dual (base a)]))
        (otensor laws (Λ.act a) (oid laws ([R.dual (base a)] ++ [base a, R.dual (base a)]))) := by
      refine (heq_otensor_assoc _ _ _).trans ?_
      rw [otensor_oid_oid]
    refine (heq_ocomp (by simp) rfl rfl e1 e2).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ hact (obimod_otensor hcap (obimod_oid laws _)), ocomp_oid_left laws _ hact.1,
      ocomp_oid_right]
  -- the cup after the word and the cap
  have hM2 : HEq (ocomp laws (otensor laws (oid laws (W.word (Λ.ty a) ++ [base a]))
        (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
      (ocast R (u' := W.word (Λ.ty a) ++ [base a, R.dual (base a)])
        (v' := (W.word (Λ.ty a) ++ [base a]) ++ ([R.dual (base a)] ++ [base a, R.dual (base a)])) rfl (by simp)
        (otensor laws (cupTail laws (W.word (Λ.ty a)) (base a)) (oid laws [base a, R.dual (base a)]))))
      (oid laws (W.word (Λ.ty a) ++ [base a, R.dual (base a)])) := by
    have e1 : HEq (otensor laws (oid laws (W.word (Λ.ty a) ++ [base a]))
        (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws (W.word (Λ.ty a))) (otensor laws (oid laws [base a])
          (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))) := by
      refine HEq.trans ?_ (heq_otensor_assoc _ _ _)
      rw [otensor_oid_oid]
    have e2 : HEq (ocast R (u' := W.word (Λ.ty a) ++ [base a, R.dual (base a)])
        (v' := (W.word (Λ.ty a) ++ [base a]) ++ ([R.dual (base a)] ++ [base a, R.dual (base a)])) rfl (by simp)
        (otensor laws (cupTail laws (W.word (Λ.ty a)) (base a)) (oid laws [base a, R.dual (base a)])))
        (otensor laws (oid laws (W.word (Λ.ty a)))
          (otensor laws (ocup laws (base a)) (oid laws [base a, R.dual (base a)]))) :=
      (heq_ocast _ _ _).trans ((heq_otensor (List.append_nil (W.word (Λ.ty a))).symm
        (List.append_assoc (W.word (Λ.ty a)) [base a] [R.dual (base a)]) rfl rfl (heq_cupTail _ _) HEq.rfl).trans
        (heq_otensor_assoc _ _ _))
    refine (heq_ocomp (by simp) (by simp) (by simp) e1 e2).trans ?_
    rw [← otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) (obimod_otensor hcap (obimod_oid laws _))), hsn]
    exact heq_of_eq (otensor_oid_oid laws (W.word (Λ.ty a)) [base a, R.dual (base a)])
  have h1 : otensor laws (ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
      (cupTail laws (W.word (Λ.ty a)) (base a))) (oid laws [base a, R.dual (base a)]) =
      ocomp laws (otensor laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
          (oid laws [base a, R.dual (base a)]))
        (otensor laws (cupTail laws (W.word (Λ.ty a)) (base a)) (oid laws [base a, R.dual (base a)])) :=
    otensor_ocomp_oid _ _ _ hcT
  have hsplit : ocomp laws (otensor laws (Λ.act a) (oid laws ([] ++ [R.dual (base a)])))
      (otensor laws (oid laws (W.word (Λ.ty a) ++ [base a])) (otensor laws (ocap laws (base a))
        (oid laws [R.dual (base a)]))) =
      otensor laws (Λ.act a) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (obimod_otensor hcap (obimod_oid laws _)).1]
  apply eq_of_heq
  refine (heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq h1)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl (by simp : ((W.word (Λ.ty a) ++ [base a]) ++ [R.dual (base a)]) ++ [base a, R.dual (base a)] =
      (W.word (Λ.ty a) ++ [base a]) ++ ([R.dual (base a), base a] ++ [R.dual (base a)])) rfl hM1
    (heq_ocast (u' := W.word (Λ.ty a) ++ [base a, R.dual (base a)])
      (v' := (W.word (Λ.ty a) ++ [base a]) ++ ([R.dual (base a)] ++ [base a, R.dual (base a)])) rfl (by simp)
      (otensor laws (cupTail laws (W.word (Λ.ty a)) (base a)) (oid laws [base a, R.dual (base a)]))).symm).trans ?_
  rw [← hsplit]
  refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
  refine (heq_ocomp_oid_right _ _ (by simp) hM2).trans ?_
  exact (heq_ocast _ _ _).symm

/-- **The chart carries the product of the letter to the product of `F_a`** (Lemma 15.17, the product chart):
`P_a m_a = μ_F (P_a ⊗ P_a)`. -/
theorem chart_mul (snake : R.Snake) (a : Fin p) :
    ocomp laws (Λ.chart a) (W.mul (Λ.ty a)) =
      ocomp laws (pieceMul laws (base a)) (otensor laws (Λ.chart a) (Λ.chart a)) := by
  have hact := hΛ.obimod_act a
  have hmul : R.OBimod laws (W.mul (Λ.ty a)) := hW.obimod_mul _
  have hP := obimod_chart hΛ a
  -- the module law of the action, with the range projection absorbed
  have hK : ocomp laws (Λ.act a) (otensor laws (W.mul (Λ.ty a)) (oid laws [base a])) =
      ocomp laws (Λ.act a) (ocast R (List.append_assoc _ _ _).symm rfl
        (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a))) := by
    have hs : otensor laws (W.proj (Λ.ty a)) (Λ.act a) = ocomp laws (otensor laws (W.proj (Λ.ty a))
        (oid laws [base a])) (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hact.1]
    conv_lhs => rw [← act_rd hW hrd hΛ a]
    rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hmul (hrd a), ocomp_oid_left laws _ hmul.1,
      ocomp_oid_right, hΛ.act_mul a]
    apply eq_of_heq
    refine (heq_ocomp (List.append_assoc _ _ _) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    refine HEq.trans ?_ (heq_ocomp (List.append_assoc _ _ _) rfl rfl HEq.rfl (heq_ocast _ _ _)).symm
    rw [hs, ocomp_assoc, act_proj hW hrd hΛ a]
  -- the left side
  have hL : ocomp laws (Λ.chart a) (W.mul (Λ.ty a)) =
      ocomp laws (otensor laws (ocomp laws (Λ.act a) (otensor laws (W.mul (Λ.ty a)) (oid laws [base a])))
        (oid laws [R.dual (base a)])) (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a)) := by
    rw [chart_eq, ← ocomp_assoc, cupTail_natural _ _ hmul, ocomp_assoc,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hmul (obimod_oid laws _)) (obimod_oid laws _),
      ocomp_oid_right]
  -- the cup after the doubled word
  have ecup : HEq (otensor laws (oid laws (W.word (Λ.ty a))) (cupTail laws (W.word (Λ.ty a)) (base a)))
      (ocast R (u' := W.word (Λ.ty a) ++ W.word (Λ.ty a))
        (v' := (W.word (Λ.ty a) ++ (W.word (Λ.ty a) ++ [base a])) ++ [R.dual (base a)]) rfl (by simp)
        (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a))) := by
    refine (heq_otensor rfl rfl (List.append_nil (W.word (Λ.ty a))).symm
      (List.append_assoc (W.word (Λ.ty a)) [base a] [R.dual (base a)]) HEq.rfl (heq_cupTail _ _)).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    rw [otensor_oid_oid]
    exact (heq_cupTail _ _).symm.trans (heq_ocast _ _ _).symm
  -- both sides against one normal form
  have hLN : HEq (ocomp laws (otensor laws (ocomp laws (Λ.act a) (ocast R (List.append_assoc _ _ _).symm rfl
        (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a)))) (oid laws [R.dual (base a)]))
        (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a)))
      (ocomp laws (ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
        (otensor laws (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := W.word (Λ.ty a) ++ W.word (Λ.ty a))
          (v' := (W.word (Λ.ty a) ++ (W.word (Λ.ty a) ++ [base a])) ++ [R.dual (base a)]) rfl (by simp)
          (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a)))) := by
    have hX : HEq (otensor laws (ocomp laws (Λ.act a) (ocast R (List.append_assoc _ _ _).symm rfl
          (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a)))) (oid laws [R.dual (base a)]))
        (ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
          (otensor laws (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a))
            (oid laws [R.dual (base a)]))) := by
      rw [← otensor_ocomp_oid _ _ _ (obimod_otensor (obimod_oid laws _) hact)]
      exact heq_otensor (List.append_assoc _ _ _) rfl rfl rfl
        (heq_ocomp (List.append_assoc _ _ _) rfl rfl HEq.rfl (heq_ocast _ _ _)) HEq.rfl
    exact heq_ocomp rfl (by simp) rfl hX (heq_ocast _ _ _).symm
  have hRN : HEq (ocomp laws (ocast R (List.append_assoc _ _ _) rfl
        (otensor laws (Λ.act a) (oid laws [R.dual (base a)])))
        (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.chart a)))
      (ocomp laws (ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
        (otensor laws (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a)) (oid laws [R.dual (base a)])))
        (ocast R (u' := W.word (Λ.ty a) ++ W.word (Λ.ty a))
          (v' := (W.word (Λ.ty a) ++ (W.word (Λ.ty a) ++ [base a])) ++ [R.dual (base a)]) rfl (by simp)
          (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a)))) := by
    have e2 : HEq (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.chart a))
        (ocomp laws (otensor laws (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.act a))
          (oid laws [R.dual (base a)]))
          (ocast R (u' := W.word (Λ.ty a) ++ W.word (Λ.ty a))
            (v' := (W.word (Λ.ty a) ++ (W.word (Λ.ty a) ++ [base a])) ++ [R.dual (base a)]) rfl (by simp)
            (cupTail laws (W.word (Λ.ty a) ++ W.word (Λ.ty a)) (base a)))) := by
      refine (heq_of_eq (otensor_oid_ocomp (W.word (Λ.ty a))
        (otensor laws (Λ.act a) (oid laws [R.dual (base a)])) (cupTail laws (W.word (Λ.ty a)) (base a))
        (obimod_otensor hact (obimod_oid laws _)))).trans ?_
      exact heq_ocomp rfl (by simp) (by simp) (heq_otensor_assoc _ _ _).symm ecup
    refine (heq_ocomp rfl (by simp) rfl (heq_ocast _ _ _) e2).trans ?_
    exact heq_of_eq (ocomp_assoc laws _ _ _)
  have hR1 : otensor laws (Λ.chart a) (Λ.chart a) = ocomp laws (otensor laws (Λ.chart a)
      (oid laws [base a, R.dual (base a)])) (otensor laws (oid laws (W.word (Λ.ty a))) (Λ.chart a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  rw [hL, hK, hR1, ocomp_assoc laws (pieceMul laws (base a)), pieceMul_chart_left hΛ snake a]
  exact eq_of_heq (hLN.trans hRN.symm)

/-- **The chart carries the unit of the letter to the bent reader** (Lemma 15.17): `P_a u_a = (Θ_a ⊗ 1) cup`. -/
theorem chart_unit (a : Fin p) : ocomp laws (Λ.chart a) (W.unit (Λ.ty a)) = pieceCup laws rd a := by
  have hcup : R.OBimod laws (ocup laws (base a)) := obimod_ocup laws _
  have hu : R.OBimod laws (W.unit (Λ.ty a)) := hW.obimod_unit _
  have hT : ocomp laws (otensor laws (oid laws (W.word (Λ.ty a))) (ocup laws (base a)))
      (otensor laws (W.unit (Λ.ty a)) (oid laws [])) = otensor laws (W.unit (Λ.ty a)) (ocup laws (base a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hu hcup, ocomp_oid_left laws _ hu.1, ocomp_oid_right]
  have hT' : ocomp laws (otensor laws (W.unit (Λ.ty a)) (oid laws [base a, R.dual (base a)]))
      (otensor laws (oid laws []) (ocup laws (base a))) = otensor laws (W.unit (Λ.ty a)) (ocup laws (base a)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hcup.1]
  have e0 : HEq (W.unit (Λ.ty a)) (otensor laws (W.unit (Λ.ty a)) (oid laws [])) := by
    rw [otensor_oid_nil laws _ hu.1]
    exact (heq_ocast _ _ _).symm
  have e3 : HEq (otensor laws (otensor laws (W.unit (Λ.ty a)) (oid laws [base a])) (oid laws [R.dual (base a)]))
      (otensor laws (W.unit (Λ.ty a)) (oid laws [base a, R.dual (base a)])) := by
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
    exact HEq.rfl
  have e4 : HEq (ocup laws (base a)) (otensor laws (oid laws []) (ocup laws (base a))) := by
    rw [oid_nil_otensor laws _ hcup.1]
  have e1 : HEq (ocomp laws (ocast R (v' := (W.word (Λ.ty a) ++ [base a]) ++ [R.dual (base a)]) (List.append_nil _)
        (by simp) (otensor laws (oid laws (W.word (Λ.ty a))) (ocup laws (base a)))) (W.unit (Λ.ty a)))
      (ocomp laws (otensor laws (otensor laws (W.unit (Λ.ty a)) (oid laws [base a])) (oid laws [R.dual (base a)]))
        (ocup laws (base a))) := by
    refine (heq_ocomp rfl (List.append_nil _).symm (by simp) (heq_ocast _ _ _) e0).trans ?_
    rw [hT, ← hT']
    exact (heq_ocomp rfl rfl (by simp) e3 e4).symm
  apply eq_of_heq
  show HEq (ocomp laws (ocomp laws (otensor laws (Λ.act a) (oid laws [R.dual (base a)]))
    (ocast R (v' := (W.word (Λ.ty a) ++ [base a]) ++ [R.dual (base a)]) (List.append_nil _) (by simp)
      (otensor laws (oid laws (W.word (Λ.ty a))) (ocup laws (base a))))) (W.unit (Λ.ty a))) (pieceCup laws rd a)
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl e1).trans ?_
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hu (obimod_oid laws _)) (obimod_oid laws _),
    act_unit' hW hrd hΛ a, ocomp_oid_right]
  exact HEq.rfl

end LocalActions

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
