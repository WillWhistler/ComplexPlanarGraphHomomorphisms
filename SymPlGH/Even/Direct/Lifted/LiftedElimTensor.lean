module

public import SymPlGH.Even.Direct.Lifted.LiftedElimInv
public import SymPlGH.Evaluation.Odd.Record.LiftedElimCompat
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip

/-!
# The tensor product keeps the invariant at the lifts

Lemmas 14.23 and 14.34, read at the lifts. The turn tuple of an oracle
keyed by the word nodes, and its fit at the lifts, read the second arm of a composite or tensor product after the
word nodes of the first and depend only on the values at the keys of the node (`oracleTurns_add`,
`oracleTurns_congr`, `oracleFitsL_add`, `oracleFitsL_congr`). The tensor product of two states reads the first at
the left lift of the output of the second: its oracle at the lifts is that of the first at that lift followed by that
of the second (`nodeOL_tensorW_lt`, `nodeOL_tensorW_add`), and its row the row of the first read from the left lift
of the row of the second followed by the row of the second (`rowDenL_append`). So the tensor product of two states
whose oracles fit at the lifts fits (`fitOK_tensorWL`), and of two states in order at the lifts is in order
(`stateOK_tensorWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Keys of the oracle -/

section KeysL

variable {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d)
  {A : SelAlg R}

/-- The oracle turns at a shifted offset are those of the shifted oracle. -/
theorem oracleTurns_add (O : ℕ → A.Sel) : ∀ (c : CExpr S) (off k : ℕ),
    oracleTurns hr A O c (off + k) = oracleTurns hr A (fun j => O (j + k)) c off
  | .comp f g, off, k => by
      simp only [oracleTurns]
      rw [oracleTurns_add O f off k, ← oracleTurns_add O g (off + nWord f) k, Nat.add_right_comm]
  | .tensor f g, off, k => by
      simp only [oracleTurns]
      rw [oracleTurns_add O f off k, ← oracleTurns_add O g (off + nWord f) k, Nat.add_right_comm]
  | .table _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

variable {hr}

/-- The turn tuple depends only on the oracle values at the keys of the node. -/
theorem oracleTurns_congr {O O' : ℕ → A.Sel} : ∀ (c : CExpr S) (off : ℕ),
    (∀ k, off ≤ k → k < off + nWord c → O k = O' k) → oracleTurns hr A O c off = oracleTurns hr A O' c off
  | .comp f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_congr f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_congr g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .tensor f g, off, h => by
      simp only [oracleTurns]
      rw [oracleTurns_congr f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleTurns_congr g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | .table _ _ _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .identity _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cup _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .cap _, off, h => by simp only [oracleTurns, h off le_rfl (by simp [nWord])]
  | .occ _, _, _ => rfl
  | .read _, _, _ => rfl
  | .select _, _, _ => rfl

variable {H : Type} [Group H] (outP : CExpr S → H) {wp : CExpr S → List ℕ} {Q : H → CExpr S → A.Sel → Prop}

/-- Fitting the oracle at a shifted offset is fitting the shifted oracle. -/
theorem oracleFitsL_add (O : ℕ → A.Sel) : ∀ (ρ : H) (c : CExpr S) (off k : ℕ),
    OracleFitsL outP wp A O Q ρ c (off + k) ↔ OracleFitsL outP wp A (fun j => O (j + k)) Q ρ c off
  | ρ, .comp f g, off, k => by
      simp only [OracleFitsL]
      rw [oracleFitsL_add O ρ f off k, ← oracleFitsL_add O ρ g (off + nWord f) k, Nat.add_right_comm]
  | ρ, .tensor f g, off, k => by
      simp only [OracleFitsL]
      rw [oracleFitsL_add O _ f off k, ← oracleFitsL_add O ρ g (off + nWord f) k, Nat.add_right_comm]
  | _, .table _ _ _, _, _ => Iff.rfl
  | _, .identity _, _, _ => Iff.rfl
  | _, .cup _, _, _ => Iff.rfl
  | _, .cap _, _, _ => Iff.rfl
  | _, .occ _, _, _ => Iff.rfl
  | _, .read _, _, _ => Iff.rfl
  | _, .select _, _, _ => Iff.rfl

/-- The fit at the lifts depends only on the oracle values at the keys of the node. -/
theorem oracleFitsL_congr {O O' : ℕ → A.Sel} : ∀ (ρ : H) (c : CExpr S) (off : ℕ),
    (∀ k, off ≤ k → k < off + nWord c → O k = O' k) →
      (OracleFitsL outP wp A O Q ρ c off ↔ OracleFitsL outP wp A O' Q ρ c off)
  | ρ, .comp f g, off, h => by
      simp only [OracleFitsL]
      rw [oracleFitsL_congr ρ f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleFitsL_congr ρ g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | ρ, .tensor f g, off, h => by
      simp only [OracleFitsL]
      rw [oracleFitsL_congr _ f off fun k h1 h2 => h k h1 (by simp only [nWord]; omega),
        oracleFitsL_congr ρ g _ fun k h1 h2 => h k (by omega) (by simp only [nWord]; omega)]
  | _, .table _ _ _, off, h => by simp only [OracleFitsL, h off le_rfl (by simp [nWord])]
  | _, .identity _, off, h => by simp only [OracleFitsL, h off le_rfl (by simp [nWord])]
  | _, .cup _, off, h => by simp only [OracleFitsL, h off le_rfl (by simp [nWord])]
  | _, .cap _, off, h => by simp only [OracleFitsL, h off le_rfl (by simp [nWord])]
  | _, .occ _, _, _ => Iff.rfl
  | _, .read _, _, _ => Iff.rfl
  | _, .select _, _, _ => Iff.rfl

/-- The turn tuple read from an oracle fitting at the lifts has one label per turn slot. -/
theorem length_oracleTurns_of_fitsL {O : ℕ → A.Sel} : ∀ (ρ : H) (c : CExpr S) (off : ℕ),
    OracleFitsL outP wp A O Q ρ c off → (oracleTurns hr A O c off).length = turnLen wp c
  | ρ, .comp f g, off, h => by
      simp only [oracleTurns, turnLen, List.length_append, length_oracleTurns_of_fitsL ρ f off h.1,
        length_oracleTurns_of_fitsL ρ g _ h.2]
  | ρ, .tensor f g, off, h => by
      simp only [oracleTurns, turnLen, List.length_append, length_oracleTurns_of_fitsL _ f off h.1,
        length_oracleTurns_of_fitsL ρ g _ h.2]
  | _, .table _ _ _, _, h => by simpa [oracleTurns, turnLen, OracleFitsL] using h.1
  | _, .identity _, _, h => by simpa [oracleTurns, turnLen, OracleFitsL] using h.1
  | _, .cup _, _, h => by simpa [oracleTurns, turnLen, OracleFitsL] using h.1
  | _, .cap _, _, h => by simpa [oracleTurns, turnLen, OracleFitsL] using h.1
  | _, .occ _, _, _ => rfl
  | _, .read _, _, _ => rfl
  | _, .select _, _, _ => rfl

end KeysL

/-! ## Positions of concatenations over two data -/

/-- Positions of concatenations agree when the parts agree. -/
theorem posOf_append_congr₂ {R R' : RecordDatum L} {A B : SelWord R} {A' B' : SelWord R'}
    (hl : A.length = A'.length) (hA : R.posOf A = R'.posOf A') (hB : R.posOf B = R'.posOf B') :
    R.posOf (A ++ B) = R'.posOf (A' ++ B') := by
  funext k
  by_cases hk : k < A.length
  · rw [posOf_append_left _ _ hk, posOf_append_left _ _ (hl ▸ hk), hA]
  · obtain ⟨j, rfl⟩ : ∃ j, k = A.length + j := ⟨k - A.length, by omega⟩
    rw [posOf_append_right, hl, posOf_append_right, hB]

/-! ## The tensor product at the lifts -/

section TensorL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ)

/-- The oracle of a tensor at a left word is that of the left node with the lift of the right. -/
theorem nodeOL_tensorW_lt (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ρ : H)
    (leaf fr : ℕ → mr.M) (x y : NodeWG R₀.signature R₀) {k : ℕ} (hk : k < wordCount x.1) :
    nodeOL mr outP wv ρ leaf fr (tensorW x y) k = nodeOL mr outP wv (permLift (outP y.1) ρ) leaf fr x k := by
  simp only [nodeOL]
  rw [nodeO_tensorW_lt leaf fr x y hk]
  exact congrFun (wordLiftAtL_tensor_lt outP wv ρ x.1 y.1 hk) _

/-- The oracle of a tensor at a right word is that of the right node with shifted leaves. -/
theorem nodeOL_tensorW_add (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ρ : H)
    (leaf fr : ℕ → mr.M) (x y : NodeWG R₀.signature R₀) (hx : KeysOK x) (j : ℕ) :
    nodeOL mr outP wv ρ leaf fr (tensorW x y) (j + wordCount x.1) =
      nodeOL mr outP wv ρ (fun i => leaf (i + (CExpr.varKinds x.1).length)) fr y j := by
  simp only [nodeOL]
  rw [nodeO_tensorW_add leaf fr x y hx j]
  exact congrFun (wordLiftAtL_tensor_add outP wv ρ x.1 y.1 j) _

/-- The row permutation of a concatenation is the product in reverse order. -/
theorem rowPermL_append (rowx rowy : List (ℕ × Bool)) :
    rowPermL outP addr (rowx ++ rowy) = rowPermL outP addr rowy * rowPermL outP addr rowx := by
  induction rowx with
  | nil => simp [rowPermL]
  | cons q row ih => simp only [List.cons_append, rowPermL, ih, mul_assoc]

/-- The row denotation of a concatenation is the concatenation of the denotations. -/
theorem rowDenL_append (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (ρ : H)
    (rowy : List (ℕ × Bool)) (msy : List (List AccTerm)) (ev : AccTerm → mr.M) :
    ∀ {rowx : List (ℕ × Bool)} {msx : List (List AccTerm)}, rowx.length = msx.length →
      rowDenL mr P outP addr pl segs ρ (rowx ++ rowy) (msx ++ msy) ev =
        rowDenL mr P outP addr pl segs (permLift (rowPermL outP addr rowy) ρ) rowx msx ev ++
          rowDenL mr P outP addr pl segs ρ rowy msy ev
  | [], [], _ => rfl
  | q :: rowx, ms :: msx, h => by
      simp only [List.cons_append, rowDenL]
      rw [rowDenL_append pl segs ρ rowy msy ev (by simpa using h), rowPermL_append, List.append_assoc]
      congr 3
      simp only [permLift, mul_inv_rev, mul_assoc]

/-- **Members evaluated after a substitution are members evaluated at the substituted values**, at the lifts. -/
theorem rowDenL_map (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (ρ : H) (f : AccTerm → AccTerm)
    (ev ev' : AccTerm → mr.M) (h : ∀ a, ev (f a) = ev' a) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      rowDenL mr P outP addr pl segs ρ row (mss.map (List.map f)) ev = rowDenL mr P outP addr pl segs ρ row mss ev'
  | q :: row, ms :: mss => by
      simp only [List.map_cons, rowDenL]
      rw [rowDenL_map pl segs ρ f ev ev' h row mss, runSel_map_any, runSel_map_any, List.map_map]
      congr 4
      funext a
      exact h a
  | [], _ => rfl
  | _ :: _, [] => rfl

end TensorL

section TensorStep

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

variable {T inProgram outP X ws letterCup mr Adm wv segs} in
/-- The oracle of a state in order at the lifts fits at the lifts. -/
theorem elimFitOKL_of_stateOKL {ρ : H} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀}
    (h : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row x) :
    ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ row x :=
  ⟨h.1, h.2.1, h.2.2.2.2.1⟩

variable {Adm} in
/-- **The tensor product of two states whose oracles fit at the lifts fits**, the first at the left lift of the
output of the second, when admissibility passes to the two factors at their lifts. -/
theorem fitOK_tensorWL
    (hAdm : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
      Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr)
    {ρ : H} {rowx rowy : List (ℕ × Bool)} {x y : NodeWG R₀.signature R₀} (hoy : outP y.1 = rowPermL outP addr rowy)
    (hx : ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs (permLift (rowPermL outP addr rowy) ρ) rowx x)
    (hy : ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ rowy y) :
    ElimFitOKL T inProgram outP X ws letterCup mr Adm wv segs ρ (rowx ++ rowy) (tensorW x y) := by
  obtain ⟨lx, kx, Fx⟩ := hx
  obtain ⟨ly, ky, Fy⟩ := hy
  rw [← hoy] at Fx
  refine ⟨forall₂_append' lx (forall₂_map_runs segs _ ly), keysOK_tensorW x y kx ky, fun leaf fr hA => ?_⟩
  obtain ⟨hAx, hAy⟩ := hAdm ρ x.1 y.1 leaf fr hA
  refine ⟨(oracleFitsL_congr outP _ x.1 0 fun k _ hk => nodeOL_tensorW_lt mr outP wv ρ leaf fr x y
    (by rw [← nWord_eq_wordCount]; omega)).mpr (Fx leaf fr hAx), ?_⟩
  refine (oracleFitsL_add outP (A := SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW x y)) ρ y.1 0
    (nWord x.1)).mpr ?_
  have e : (fun j => nodeOL mr outP wv ρ leaf fr (tensorW x y) (j + nWord x.1)) =
      nodeOL mr outP wv ρ (fun i => leaf (i + nVars x.1)) fr y := funext fun j => by
    rw [nWord_eq_wordCount]; exact nodeOL_tensorW_add mr outP wv ρ leaf fr x y kx j
  simp only [e]
  exact Fy (fun i => leaf (i + nVars x.1)) fr hAy

variable {Adm Rd Cr} in
/-- **The tensor product of two states in order at the lifts is in order** (Lemma 14.34): the first is read at the
left lift of the output of the second, when the output of a tensor product is the word of the output of the first
followed by that of the second, and admissibility, the readings of the variables and the carried positions pass to the
two factors at their lifts. -/
theorem stateOK_tensorWL
    (houtT : ∀ f g, outP (.tensor f g) = outP g * outP f)
    (hRd : ∀ ρ leaf f g y, Rd ρ leaf (.tensor f g) y →
      Rd (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧ Rd ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f)))
    (hCrL : ∀ ρ f g y j i h, i < nVars f → Cr ρ (.tensor f g) y j i h →
      Cr (permLift (outP g) ρ) f (y.take (nVars f)) j i h)
    (hCrR : ∀ ρ f g y j i h, Cr ρ (.tensor f g) y j (i + nVars f) h → Cr ρ g (y.drop (nVars f)) j i h)
    (hAdm : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
      Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr)
    {ρ : H} {rowx rowy : List (ℕ × Bool)} {x y : NodeWG R₀.signature R₀}
    (hx : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr (permLift (rowPermL outP addr rowy) ρ) rowx x)
    (hy : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      segs addr Rd Cr ρ rowy y) :
    ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs addr
      Rd Cr ρ (rowx ++ rowy) (tensorW x y) := by
  obtain ⟨hl, hk, hfit⟩ := fitOK_tensorWL T inProgram outP X ws letterCup mr wv segs addr hAdm hy.2.2.2.1
    (elimFitOKL_of_stateOKL hreaders code hr act couponOutL carries tabC tabF P pl addr Rd Cr hx)
    (elimFitOKL_of_stateOKL hreaders code hr act couponOutL carries tabC tabF P pl addr Rd Cr hy)
  obtain ⟨lx, kx, bx, ox, Fx, Hx⟩ := hx
  obtain ⟨-, -, by', oy, -, Hy⟩ := hy
  rw [← oy] at Fx Hx
  refine ⟨hl, hk, fun e he => ?_, ?_, hfit, fun leaf fr yy hA hR hC => ?_⟩
  · simp only [tensorW, List.mem_append] at he
    simp only [tensorW, nVars, CExpr.varKinds, List.length_append]
    rcases he with he | he
    · have := bx e he; simp only [nVars] at this; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := by' e' he'; simp only [nVars] at this; simp only; omega
  · show outP (.tensor x.1 y.1) = _
    rw [houtT, rowPermL_append, ox, oy]
  set nv := nVars x.1 with hnv
  set ρ' := permLift (outP y.1) ρ with hρ'
  obtain ⟨hAx, hAy⟩ := hAdm ρ x.1 y.1 leaf fr hA
  have hR' := hRd ρ leaf x.1 y.1 yy hR
  have hCx : ∀ e ∈ x.2.2.2, Cr ρ' x.1 (yy.take nv) e.2.1 e.2.2 (e.1.eval leaf fr) := fun e he =>
    hCrL ρ x.1 y.1 yy _ _ _ (bx e he) (hC e (by simp [tensorW, he]))
  have hCy : ∀ e ∈ y.2.2.2, Cr ρ y.1 (yy.drop nv) e.2.1 e.2.2 (e.1.eval (fun i => leaf (i + nv)) fr) := by
    intro e he
    have := hC (AccTerm.shift nv e.1, e.2.1, e.2.2 + nv)
      (by simp only [tensorW, shiftCarried, List.mem_append, List.mem_map]; exact Or.inr ⟨e, he, rfl⟩)
    rw [AccTerm.eval_shift] at this
    exact hCrR ρ x.1 y.1 yy _ _ _ this
  obtain ⟨cx, lfx, px⟩ := Hx leaf fr _ hAx hR'.1 hCx
  obtain ⟨cy, lfy, py⟩ := Hy (fun i => leaf (i + nv)) fr _ hAy hR'.2 hCy
  set tX := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ' leaf fr x) x.1 0 with htX
  set tY := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ (fun i => leaf (i + nv)) fr y) y.1 0 with htY
  have eX : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW x y)) x.1 0 = tX :=
    oracleTurns_congr x.1 0 fun k _ hk => nodeOL_tensorW_lt mr outP wv ρ leaf fr x y
      (by rw [← nWord_eq_wordCount]; omega)
  have eY : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW x y)) y.1 (0 + nWord x.1) =
      tY := by
    refine (oracleTurns_add hr (A := SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW x y)) y.1 0
      (nWord x.1)).trans ?_
    congr 1
    funext j
    rw [nWord_eq_wordCount]
    exact nodeOL_tensorW_add mr outP wv ρ leaf fr x y kx j
  have hlenX : tX.length = nTurns X ws letterCup x.1 := by
    rw [htX, length_oracleTurns_of_fitsL outP ρ' x.1 0 (Fx leaf fr hAx), nTurns, length_wordCoords]
  have tT : oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr (tensorW x y)) (tensorW x y).1 0 =
      tX ++ tY := by
    show oracleTurns hr (SelAlg.explicit RT) _ x.1 0 ++ oracleTurns hr (SelAlg.explicit RT) _ y.1 (0 + nWord x.1) = _
    rw [eX, eY]
  have tk : (tX ++ tY).take (nTurns X ws letterCup x.1) = tX := List.take_left' hlenX
  have td : (tX ++ tY).drop (nTurns X ws letterCup x.1) = tY := List.drop_left' hlenX
  have hden : rowDenL mr P outP addr pl segs ρ (rowx ++ rowy) (tensorW x y).2.1 (AccTerm.eval leaf fr) =
      rowDenL mr P outP addr pl segs ρ' rowx x.2.1 (AccTerm.eval leaf fr) ++
        rowDenL mr P outP addr pl segs ρ rowy y.2.1 (AccTerm.eval (fun i => leaf (i + nv)) fr) := by
    show rowDenL mr P outP addr pl segs ρ (rowx ++ rowy) (x.2.1 ++ y.2.1.map (List.map (AccTerm.shift nv))) _ = _
    rw [rowDenL_append mr P outP addr pl segs ρ rowy _ _ lx.length_eq,
      rowDenL_map mr P outP addr pl segs ρ _ _ _ (fun a => AccTerm.eval_shift leaf fr nv a), hρ', ← oy]
  have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (tensorW x y).1 yy (tX ++ tY) [] =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ' x.1 (yy.take nv) tX [] ++
        T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ y.1 (yy.drop nv) tY [] := by
    rw [show (tensorW x y).1 = .tensor x.1 y.1 from rfl, flowCL_tensor_nil, tk, td]
  refine ⟨?_, ?_, ?_⟩
  · rw [tT, show (tensorW x y).1 = .tensor x.1 y.1 from rfl]
    refine (compatCL_tensor_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y.1
      yy _).mpr ⟨?_, ?_⟩
    · rw [tk]; exact cx
    · rw [td]; exact cy
  · rw [tT, hflow, hden, List.length_append, List.length_append, lfx, lfy]
  · rw [tT, hflow, hden]
    exact posOf_append_congr₂ lfx px py

end TensorStep

end SymPlGH.Record.Direct
