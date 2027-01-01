module

public import SymPlGH.Even.Direct.Route.RouteFlowInputsSteps
public import SymPlGH.Even.Direct.Lifted.LiftedElimLift

/-!
# The inputs of the transports through the instrumented elimination at the lifts

Lemma 14.34 (the decorated input words of the transports: the forward replay keeps the origin and the transported
position of every surviving old letter), read in the labelled frame. The elimination is run twice
from the same nodes, once with the
oracle values of the word nodes and once with the inputs of the transports (`SameRunW`: the two runs differ only in
their values at the keys). A pair of states is in order for the inputs at its right lift `ρ` (`ElimInputsOKL`, the lift
of the state in the elimination, Lemma 14.34) when at every admissible value of the leaves and frames, every reading of
the variables and every value of the frames at which the carried positions hold, the carried positions at the input of
every transport of the expression (`flowCL` at the oracle turn tuple of the first run) are the words of the second run
read at the lifts of the word nodes. The rotations, caps and tensor products keep it (`inputsOK_rotNodeWL`,
`inputsOK_capNodeWL`, `inputsOK_tensorWL`): every new key sits at a read cup or a read cap, the transports keep their
keys up to the shift of the keys, and the expression of a state reads the empty input there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-- **Two runs of the elimination at the same state**: the same expression, the same members of the runs of the ports
and the same carried positions; only the values at the keys differ. -/
def SameRunW {n : ℕ} {S : CouponSignature n} {R : RecordDatum L} (x x' : NodeWG S R) : Prop :=
  x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ x'.2.2.2 = x.2.2.2

section InputsL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (trLabel : ℕ) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv iv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (U : SelWord RT → TSel R₀.readerCount)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **A pair of runs of a state is in order for the inputs of the transports at the lifts** (Lemma 14.34), at its right
lift `ρ`: the two runs agree off the keys, the keys of the second are distinct word-node indices, and at every
admissible value of the leaves and of the frames, every reading of the variables (`Rd`) and every value of the frames at
which the carried positions hold (`Cr`), the carried positions at the input of every transport, at the oracle turn tuple
of the first run read by `wv`, are the words of the second run read by `iv` and `U`. -/
def ElimInputsOKL (ρ : H) (x x' : NodeWG R₀.signature R₀) : Prop :=
  SameRunW x x' ∧ KeysOK x' ∧
    ∀ (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      (∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) →
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
          (fun k => U (nodeOL mr outP iv ρ leaf fr x' k)) ρ x.1 y
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) 0 []

variable {T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop} {P : DecoProgram}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} {e0 : ℕ} {addr : ℕ → ℕ}
  {ent : ℕ × Bool → List Bool}

/-- **The rotation keeps the inputs in order at the lifts** (Lemma 14.23, the snake): the keys of the state move two on,
read at the left lift of the rotated port. -/
theorem inputsOK_rotNodeWL (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hRdRot : ∀ ρ leaf p row c y, Rd ρ leaf (rotNode e0 addr p row c) y →
      Rd (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c)))
    (hCrRot : ∀ ρ p row c y j i h, Cr ρ (rotNode e0 addr p row c) y j i h →
      Cr (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) j i h)
    (hAdmRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
      Adm (permLift (portPermL outP addr p) ρ) c leaf fr)
    {ρ : H} {p : ℕ × Bool} {row : List (ℕ × Bool)} {x x' : NodeWG R₀.signature R₀} (hin0 : inLen ws x.1 = 0)
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr (permLift (portPermL outP addr p) ρ) (p :: row) x)
    (hxn : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr ρ (row ++ [p]) (rotNodeW segs e0 addr p row x))
    (hI : ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U
      Rd Cr (permLift (portPermL outP addr p) ρ) x x') :
    ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
      ρ (rotNodeW segs e0 addr p row x) (rotNodeW segs e0 addr p row x') := by
  obtain ⟨⟨e1, e2, e3⟩, kx', H'⟩ := hI
  obtain ⟨c0, ms0, ts, es0⟩ := x
  obtain ⟨c, ms, ts', es⟩ := x'
  simp only at e1 e2 e3
  subst e1 e2 e3
  refine ⟨⟨rfl, rfl, rfl⟩, keysOK_rotNodeW segs e0 addr p row _ kx', fun leaf fr y hA hR hC => ?_⟩
  rw [rotNodeW_fst] at hA hR ⊢
  obtain ⟨-, kx, -, -, Fx, -⟩ := hx
  set ρx := permLift (portPermL outP addr p) ρ with hρx
  have hR' := hRdRot ρ leaf p row c y hR
  have hC' : ∀ e ∈ es, Cr ρx c (y.take (nVars c)) e.2.1 e.2.2 (e.1.eval leaf fr) := fun e he =>
    hCrRot ρ p row c y _ _ _ (hC e he)
  have hA' := hAdmRot ρ p row c leaf fr hA
  have hF := H' leaf fr _ hA' hR' hC'
  have tt := oracleTurns_rotL hr (mr := mr) (outP := outP) (wv := wv) (segs := segs) (e0 := e0) (addr := addr) hw0
    ρ leaf fr p row (c, ms, ts, es) kx
  set tx := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρx leaf fr (c, ms, ts, es)) c 0 with htx
  have hm : tx.length = nTurns X ws letterCup c := by
    rw [htx, length_oracleTurns_of_fitsL outP ρx c 0 (Fx leaf fr hA'), nTurns, length_wordCoords]
  have f0 := hxn.2.2.2.2.1 leaf fr hA
  simp only [rotNodeW_fst, rotNode, rotateExpr, OracleFitsL] at f0
  have h0 : (selTurns hr (nodeOL mr outP wv ρ leaf fr (rotNodeW segs e0 addr p row (c, ms, ts, es)) 0)).length =
      nTurns X ws letterCup (.cup ((portAt addr p).1, !(portAt addr p).2)) := by
    rw [nTurns, length_wordCoords, length_selTurns]
    exact f0.1.1.1
  refine T.flowInputsL_rot hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ e0 addr
    (portAt addr p) row c ρ y _ hin0 ?_
  rw [tt, List.append_assoc, List.drop_left' h0, List.take_left' hm]
  refine (T.flowInputsL_iff hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ _ ρx c _ _ 0 0
    [] (fun j hj => ?_)).mpr hF
  show U (nodeOL mr outP iv ρ leaf fr (rotNodeW segs e0 addr p row (c, ms, ts', es)) (0 + j + 2)) =
    U (nodeOL mr outP iv ρx leaf fr (c, ms, ts', es) (0 + j))
  rw [zero_add, nodeOL_rot_add mr outP iv segs e0 addr ρ leaf fr p row _ (by rw [← nWord_eq_wordCount]; exact hj)]

/-- **The cap keeps the inputs in order at the lifts**: the keys of the state stay, read at the values of the frames
after the substitution of the cap. -/
theorem inputsOK_capNodeWL (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    (hRdCap : ∀ ρ leaf p' row c y, Rd ρ leaf (capNode e0 addr p' row c) y → Rd ρ leaf c (y.take (nVars c)))
    (hCrCap : ∀ ρ p' row c y j i h, Cr ρ (capNode e0 addr p' row c) y j i h → Cr ρ c (y.take (nVars c)) j i h)
    {ρ : H} {p' : ℕ × Bool} {row row₀ : List (ℕ × Bool)} {x x' : NodeWG R₀.signature R₀}
    (hAdmCap : ∀ (leaf fr fr' : ℕ → mr.M), Adm ρ (capNode e0 addr p' row x.1) leaf fr →
      (∀ c, (capF ent p' x c).eval leaf fr = c.eval leaf fr') → Adm ρ x.1 leaf fr')
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr ρ row₀ x)
    (hI : ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U
      Rd Cr ρ x x') :
    ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
      ρ (capNodeW segs e0 addr ent p' row x) (capNodeW segs e0 addr ent p' row x') := by
  obtain ⟨⟨e1, e2, e3⟩, kx', H'⟩ := hI
  obtain ⟨c0, ms0, ts, es0⟩ := x
  obtain ⟨c, ms, ts', es⟩ := x'
  simp only at e1 e2 e3
  subst e1 e2 e3
  refine ⟨⟨rfl, rfl, rfl⟩, keysOK_capNodeW segs e0 addr ent p' row _ kx', fun leaf fr y hA hR hC => ?_⟩
  obtain ⟨-, kx, -, -, Fx, -⟩ := hx
  obtain ⟨fr', hfr⟩ := capSubst_eval leaf _ (capPairs ent p' (c, ms, ts, es)) le_rfl fr
  have hfr2 : ∀ a, (capF ent p' (c, ms, ts, es) a).eval leaf fr = a.eval leaf fr' := hfr
  have hA' := hAdmCap leaf fr fr' hA hfr2
  have hR' := hRdCap ρ leaf p' row c y hR
  have hC' : ∀ e ∈ es, Cr ρ c (y.take (nVars c)) e.2.1 e.2.2 (e.1.eval leaf fr') := by
    intro e he
    have := hC (capF ent p' (c, ms, ts, es) e.1, e.2) (by
      show _ ∈ (es ++ readEntries segs ent p' (c, ms, ts, es)).map _
      exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)
    rw [hfr2] at this
    exact hCrCap ρ p' row c y _ _ _ this
  have hF := H' leaf fr' _ hA' hR' hC'
  have tt := oracleTurns_capL hr e0 addr ent (mr := mr) (outP := outP) (wv := wv) (segs := segs) hw0 ρ leaf fr fr'
    p' row (c, ms, ts, es) hfr2 kx
  have hm : (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' (c, ms, ts, es)) c 0).length =
      nTurns X ws letterCup c := by
    rw [length_oracleTurns_of_fitsL outP ρ c 0 (Fx leaf fr' hA'), nTurns, length_wordCoords]
  show T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ ρ
    (capNode e0 addr p' row c) y _ 0 []
  refine T.flowInputsL_capNode hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ e0 addr p'
    row c ρ y _ 0 [] ?_
  erw [tt]
  rw [List.take_left' hm]
  refine (T.flowInputsL_iff hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ _ ρ c _ _ 0 0
    [] (fun j hj => ?_)).mpr hF
  show U (nodeOL mr outP iv ρ leaf fr (capNodeW segs e0 addr ent p' row (c, ms, ts', es)) (0 + j)) =
    U (nodeOL mr outP iv ρ leaf fr' (c, ms, ts', es) (0 + j))
  rw [zero_add, nodeOL_cap_lt mr outP iv segs e0 addr ent ρ leaf fr fr' p' row (c, ms, ts', es) hfr2
    (by rw [← nWord_eq_wordCount]; exact hj)]

/-- **The tensor product keeps the inputs in order at the lifts**: the keys of the second state move on by the word
nodes of the first, the first read at the left lift of the row of the second. -/
theorem inputsOK_tensorWL
    (hRd : ∀ ρ leaf f g y, Rd ρ leaf (.tensor f g) y →
      Rd (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧ Rd ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f)))
    (hCrL : ∀ ρ f g y j i h, i < nVars f → Cr ρ (.tensor f g) y j i h →
      Cr (permLift (outP g) ρ) f (y.take (nVars f)) j i h)
    (hCrR : ∀ ρ f g y j i h, Cr ρ (.tensor f g) y j (i + nVars f) h → Cr ρ g (y.drop (nVars f)) j i h)
    (hAdm : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
      Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr)
    {ρ : H} {rowx rowy : List (ℕ × Bool)} {x y x' y' : NodeWG R₀.signature R₀}
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr (permLift (rowPermL outP addr rowy) ρ) rowx x)
    (hy : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr ρ rowy y)
    (hIx : ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv
      U Rd Cr (permLift (rowPermL outP addr rowy) ρ) x x')
    (hIy : ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv
      U Rd Cr ρ y y') :
    ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv iv U Rd Cr
      ρ (tensorW x y) (tensorW x' y') := by
  obtain ⟨⟨e1, e2, e3⟩, kx', Hx'⟩ := hIx
  obtain ⟨⟨f1, f2, f3⟩, ky', Hy'⟩ := hIy
  obtain ⟨c0, ms0, ts, es0⟩ := x
  obtain ⟨c, ms, ts', es⟩ := x'
  obtain ⟨d0, ns0, us, fs0⟩ := y
  obtain ⟨dd, ns, us', fs⟩ := y'
  simp only at e1 e2 e3 f1 f2 f3
  subst e1 e2 e3 f1 f2 f3
  refine ⟨⟨rfl, rfl, rfl⟩, keysOK_tensorW _ _ kx' ky', fun leaf fr yy hA hR hC => ?_⟩
  obtain ⟨-, kx, bx, -, Fx, -⟩ := hx
  have oy : outP dd = rowPermL outP addr rowy := hy.2.2.2.1
  rw [← oy] at Fx Hx'
  set nv := nVars c with hnv
  set ρ' := permLift (outP dd) ρ with hρ'
  obtain ⟨hAx, hAy⟩ := hAdm ρ c dd leaf fr hA
  have hR' := hRd ρ leaf c dd yy hR
  have hCx : ∀ e ∈ es, Cr ρ' c (yy.take nv) e.2.1 e.2.2 (e.1.eval leaf fr) := fun e he =>
    hCrL ρ c dd yy _ _ _ (bx e he) (hC e (by simp [tensorW, he]))
  have hCy : ∀ e ∈ fs, Cr ρ dd (yy.drop nv) e.2.1 e.2.2 (e.1.eval (fun i => leaf (i + nv)) fr) := by
    intro e he
    have := hC (AccTerm.shift nv e.1, e.2.1, e.2.2 + nv)
      (by simp only [tensorW, shiftCarried, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩)
    rw [AccTerm.eval_shift] at this
    exact hCrR ρ c dd yy _ _ _ this
  have hFx := Hx' leaf fr _ hAx hR'.1 hCx
  have hFy := Hy' (fun i => leaf (i + nv)) fr _ hAy hR'.2 hCy
  set tX := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ' leaf fr (c, ms, ts, es)) c 0 with htX
  set tY := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ (fun i => leaf (i + nv)) fr (dd, ns, us, fs))
    dd 0 with htY
  have eX : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW (c, ms, ts, es)
      (dd, ns, us, fs))) c 0 = tX :=
    oracleTurns_congr c 0 fun k _ hk => nodeOL_tensorW_lt mr outP wv ρ leaf fr _ _
      (by rw [← nWord_eq_wordCount]; exact lt_of_lt_of_eq hk (zero_add _))
  have eY : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW (c, ms, ts, es)
      (dd, ns, us, fs))) dd (0 + nWord c) = tY := by
    refine (oracleTurns_add hr (A := SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW (c, ms, ts, es)
      (dd, ns, us, fs))) dd 0 (nWord c)).trans ?_
    congr 1
    funext j
    rw [nWord_eq_wordCount]
    exact nodeOL_tensorW_add mr outP wv ρ leaf fr _ _ kx j
  have hlenX : tX.length = nTurns X ws letterCup c := by
    rw [htX, length_oracleTurns_of_fitsL outP ρ' c 0 (Fx leaf fr hAx), nTurns, length_wordCoords]
  have tT : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW (c, ms, ts, es)
      (dd, ns, us, fs))) (.tensor c dd) 0 = tX ++ tY := by
    show oracleTurns hr (SelAlg.explicit RT) _ c 0 ++ oracleTurns hr (SelAlg.explicit RT) _ dd (0 + nWord c) = _
    rw [eX, eY]
  show T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ ρ (.tensor c dd) yy
    _ 0 []
  erw [tT]
  refine (T.flowInputsL_tensor_nil hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ ρ c dd
    yy _ 0).mpr ⟨?_, ?_⟩
  · rw [List.take_left' hlenX]
    refine (T.flowInputsL_iff hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ _ ρ' c _ _
      0 0 [] (fun j hj => ?_)).mpr hFx
    show U (nodeOL mr outP iv ρ leaf fr (tensorW (c, ms, ts', es) (dd, ns, us', fs)) (0 + j)) =
      U (nodeOL mr outP iv ρ' leaf fr (c, ms, ts', es) (0 + j))
    rw [zero_add, nodeOL_tensorW_lt mr outP iv ρ leaf fr _ _ (by rw [← nWord_eq_wordCount]; exact hj)]
  · rw [List.drop_left' hlenX]
    refine (T.flowInputsL_iff hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel _ _ ρ dd _ _
      (0 + nWord c) 0 [] (fun j _ => ?_)).mpr hFy
    show U (nodeOL mr outP iv ρ leaf fr (tensorW (c, ms, ts', es) (dd, ns, us', fs)) (0 + nWord c + j)) =
      U (nodeOL mr outP iv ρ (fun i => leaf (i + nv)) fr (dd, ns, us', fs) (0 + j))
    rw [show 0 + nWord c + j = j + wordCount c by rw [nWord_eq_wordCount]; omega, zero_add,
      nodeOL_tensorW_add mr outP iv ρ leaf fr _ _ kx' j]

/-- **A substitution that evaluates as other frame values keeps the inputs in order at the lifts**, from the values
admissible before the substitution to those that the substitution takes to them. -/
theorem inputsOK_substWL {Adm' : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
    (f : AccTerm → AccTerm) (g : (ℕ → mr.M) → ℕ → mr.M)
    (hfg : ∀ leaf fr c, (f c).eval leaf fr = c.eval leaf (g fr))
    (hAdm : ∀ ρ c leaf fr, Adm' ρ c leaf fr → Adm ρ c leaf (g fr)) {x x' : NodeWG R₀.signature R₀}
    {ρ : H} (hI : ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm wv
      iv U Rd Cr ρ x x') :
    ElimInputsOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabF trLabel mr Adm' wv iv U Rd Cr
      ρ (substW f x) (substW f x') := by
  obtain ⟨⟨e1, e2, e3⟩, kx', H'⟩ := hI
  have e : ∀ (rv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (z : NodeWG R₀.signature R₀) ρ leaf fr,
      nodeOL mr outP rv ρ leaf fr (substW f z) = nodeOL mr outP rv ρ leaf (g fr) z := by
    intro rv z ρ leaf fr
    funext k
    simp only [nodeOL]
    rw [nodeO_substW f g hfg z leaf fr]
    rfl
  refine ⟨⟨e1, by simp only [substW, e2], by simp only [substW, e3]⟩, keysOK_substW f kx',
    fun leaf fr y hA hR hC => ?_⟩
  have hC' : ∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf (g fr)) := fun e he => by
    have := hC (f e.1, e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)
    rwa [hfg] at this
  show T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel
    (fun k => U (nodeOL mr outP iv ρ leaf fr (substW f x') k)) ρ x.1 y
    (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (substW f x)) x.1 0) 0 []
  rw [e wv, e iv]
  exact H' leaf (g fr) y (hAdm _ _ _ _ hA) hR hC'

end InputsL

end SymPlGH.Record.Direct
