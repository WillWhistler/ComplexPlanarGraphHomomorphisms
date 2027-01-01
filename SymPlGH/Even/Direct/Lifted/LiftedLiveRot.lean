module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveInv
public import SymPlGH.Even.Direct.Lifted.LiftedElimRotStep
public import SymPlGH.Even.Direct.Replay.ReplayLiveRot

/-!
# The rotation of a live state at the lifts

Lemmas 14.23 and 14.34, read in the labelled frame. The snake of a
rotation carries the positions of the moved port through the top label of the state at its lift: at a compatible turn
tuple of the rotated state at a right lift, the position at a letter of the moved port is the position at the inner
port moved by the inverse of the top label at the typed letter of the dual port (`snake_compatL`, `snake_flowL`), and
the decorated word of the moved runs is moved alike (`RotMoveL`). So a letter of the rotated state carries the position
of its run exactly when the corresponding letter of the state does, and the rotation keeps the live invariant at the
lifts (`liveOK_rotNodeWL`). Words of two datums agree at a block rotation of their tags exactly when the rotated words
agree at the rotated tags (`agreeOnD_rotate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-- **Two pairs of words of two datums agree at the tagged letters alike** when the second pair is the first rotated by
a block. -/
theorem agreeOnD_rotate {R R' : RecordDatum L} {F F' : SelWord R} {G G' : SelWord R'} {t₁ t₂ : List (Bool × ℕ)}
    {p : Bool × ℕ → Prop}
    (h₁ : ∀ k < t₂.length, (R.posOf F' k = R'.posOf G' k ↔ R.posOf F (t₁.length + k) = R'.posOf G (t₁.length + k)))
    (h₂ : ∀ j < t₁.length,
      (R.posOf F' (t₂.length + j) = R'.posOf G' (t₂.length + j) ↔ R.posOf F j = R'.posOf G j)) :
    AgreeOnD F' G' (t₂ ++ t₁) p ↔ AgreeOnD F G (t₁ ++ t₂) p := by
  constructor
  · intro h k hk hp
    by_cases hk1 : k < t₁.length
    · rw [List.getElem_append_left hk1] at hp
      refine (h₂ k hk1).mp (h (t₂.length + k) (by simp; omega) ?_)
      rw [List.getElem_append_right (by omega)]
      simpa using hp
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₁.length + j := ⟨k - t₁.length, by omega⟩
      have hj : j < t₂.length := by simp at hk; omega
      rw [List.getElem_append_right (by omega)] at hp
      simp only [Nat.add_sub_cancel_left] at hp
      exact (h₁ j hj).mp (h j (by simp; omega) (by rw [List.getElem_append_left hj]; exact hp))
  · intro h k hk hp
    by_cases hk2 : k < t₂.length
    · rw [List.getElem_append_left hk2] at hp
      refine (h₁ k hk2).mpr (h (t₁.length + k) (by simp; omega) ?_)
      rw [List.getElem_append_right (by omega)]
      simpa using hp
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₂.length + j := ⟨k - t₂.length, by omega⟩
      have hj : j < t₁.length := by simp at hk; omega
      rw [List.getElem_append_right (by omega)] at hp
      simp only [Nat.add_sub_cancel_left] at hp
      exact (h₂ j hj).mpr (h j (by simp; omega) (by rw [List.getElem_append_left hj]; exact hp))

section RotationL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {P : DecoProgram} {D₀ : DecoReading R₀} {mr : MemberReading R₀ RT}
  {Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop}
  {pl : H → ℕ × Bool → mr.Lift} {segs : ℕ → List (ℕ × Bool)} (e0 : ℕ) {addr : ℕ → ℕ}
  {ent rd : ℕ × Bool → List Bool} {rr : ℕ × Bool → ℕ → ℕ}
  {Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop}
  {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}

/-- **The rotation keeps the live invariant at the lifts** (Lemma 14.23, the snake, Lemma 14.34): the state is read at
the left lift of the rotated port, the decorated words of the moved runs moved by the top label of the state at its
lift (`RotMoveL`). -/
theorem liveOK_rotNodeWL (hD : mr.DualLaw) (hS : mr.StepDual)
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P mr outP pl segs addr) (hPL : PortLiftsL P mr outP pl segs addr)
    (hact1 : ∀ t, act t 1 = 1)
    (hmove : RotMoveL T code act inProgram outP X ws P mr Adm pl segs addr Rd)
    (hRdRot : ∀ ρ leaf p row c y, Rd ρ leaf (rotNode e0 addr p row c) y →
      Rd (permLift (portPermL outP addr p) ρ) leaf c (y.take (nVars c)))
    (hCrRot : ∀ ρ p row c y j i h, Cr (permLift (portPermL outP addr p) ρ) c (y.take (nVars c)) j i h →
      Cr ρ (rotNode e0 addr p row c) y j i h)
    (hAdmRot : ∀ ρ p row c leaf fr, Adm ρ (rotNode e0 addr p row c) leaf fr →
      Adm (permLift (portPermL outP addr p) ρ) c leaf fr)
    (he0 : portWordAt ws (e0, false) = [])
    {ρ : H} {p : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeWG R₀.signature R₀} {mk : StartMarks}
    (hin0 : inLen ws x.1 = 0)
    (hperm : PermsL inProgram outP x.1)
    (hcap : nTurns X ws letterCup (.cap (portAt addr p)) =
      (portWordAt ws (portAt addr p)).length + (portWordAt ws (portAt addr p)).length)
    (hx : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
      addr ent rd rr Rd Cr (permLift (portPermL outP addr p) ρ) (p :: row) x mk) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr
      ent rd rr Rd Cr ρ (row ++ [p]) (rotNodeW segs e0 addr p row x) (rotMarks mk) := by
  obtain ⟨lx, bx, kx, ox, Hx⟩ := hx
  obtain ⟨ms, rest, hms, hrest, hxm⟩ := List.forall₂_cons_left_iff.mp lx
  have hms : ms.length = (segs p.1).length := hms
  have hhead : x.2.1.headD [] = ms := by rw [hxm]; rfl
  have htail : x.2.1.tail = rest := by rw [hxm]; rfl
  set Ws := ms.map fun a => AccTerm.mul (.inv (rootTerm x.1 0)) a with hWs
  have hWl : Ws.length = (segs p.1).length := by simp [hWs, hms]
  refine ⟨?_, ?_, by rw [rotNodeW_fst]; exact marksOK_rot e0 addr kx, ?_, fun leaf fr y t hA hR hSt ht hc => ?_⟩
  · show List.Forall₂ _ (row ++ [p]) (x.2.1.tail ++ [(x.2.1.headD []).map _])
    rw [hhead, htail]
    exact forall₂_append' hrest (.cons hWl .nil)
  · intro e he
    rw [rotNodeW_fst, nVars_rotNode]
    exact bx e he
  · rw [rotNodeW_fst, outProgram_rotNode e0 addr hout he0, rowPermL_append]
    simp only [rowPermL, one_mul]
  rw [rotNodeW_fst] at hR hA hSt ht hc
  set n := nVars x.1 with hn
  set m := nTurns X ws letterCup x.1 with hm
  set ρx := permLift (portPermL outP addr p) ρ with hρx
  have hR' := hRdRot ρ leaf p row x.1 y hR
  have hA' := hAdmRot ρ p row x.1 leaf fr hA
  set ev := AccTerm.eval leaf fr with hev
  set Lw := (portWordAt ws (portAt addr p)).length with hLw
  set r := inLen ws (idRow (S := R₀.signature) e0 addr row) with hr'
  set lamk := permLift (rowPermL outP addr row) ρx with hlamk
  set A1 := mr.den P (pl (permLift (portPermL outP addr p) ρ) (p.1, !p.2))
    ((runSel segs (p.1, !p.2) Ws.reverse).map ev) with hA1
  set A2 := mr.den P (pl ρ p) ((runSel segs p Ws).map ev) with hA2
  set B1 := mr.den P (pl (permLift (portPermL outP addr p) lamk) (p.1, !p.2))
    ((runSel segs (p.1, !p.2) ms.reverse).map ev) with hB1
  set B2 := mr.den P (pl lamk p) ((runSel segs p ms).map ev) with hB2
  set Rr := rowDenL mr P outP addr pl segs ρx row rest ev with hRr
  have hLf : (portWordAt ws (portAt addr (p.1, !p.2))).length = Lw := by
    show (portWordAt ws (addr p.1, !p.2)).length = _
    rw [portWordAt_flip, length_dualWord]
    rfl
  have lA1 : A1.length = Lw := (length_den_runSelL HL _ (p.1, !p.2) Ws.reverse ev (by simp [hWl])).trans hLf
  have lA2 : A2.length = Lw := length_den_runSelL HL _ p Ws ev hWl
  have lB1 : B1.length = Lw := (length_den_runSelL HL _ (p.1, !p.2) ms.reverse ev (by simp [hms])).trans hLf
  have lB2 : B2.length = Lw := length_den_runSelL HL _ p ms ev hms
  have lR : Rr.length = r := by
    rw [hRr, length_rowDenL HL ev ρx hrest, hr', inLen_idRow_ports, he0]; simp
  have dx : rowDenL mr P outP addr pl segs ρx (p :: row) x.2.1 ev = B2 ++ Rr := by
    rw [hxm]; rfl
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [Ws] := by
    show x.2.1.tail ++ [_] = _
    rw [htail, hhead]
  have hden : rowDenL mr P outP addr pl segs ρ (row ++ [p]) (rest ++ [Ws]) ev = Rr ++ A2 := by
    rw [rowDenL_append mr P outP addr pl segs ρ [p] [Ws] ev hrest.length_eq]
    simp only [rowDenL, rowPermL, one_mul, List.append_nil]
    rw [show permLift (1 : H) ρ = ρ by simp [permLift]]
  -- the tags
  have lTp : ∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ),
      (portTags P segs ent' rr' p).length = Lw := by
    intro ent' rr'
    rw [← length_den_runSel_tagsL mr P segs ent' rr' _ p ms ev hms, lB2]
  have lTr : ∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ),
      (rowTags P segs ent' rr' row).length = r := by
    intro ent' rr'
    rw [← length_rowDenL_tags mr P outP addr pl segs ent' rr' ρx ev hrest, lR]
  have hTnew : ∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ),
      rowTags P segs ent' rr' (row ++ [p]) = rowTags P segs ent' rr' row ++ portTags P segs ent' rr' p := by
    intro ent' rr'
    rw [rowTags_append]; simp [rowTags]
  have hTold : ∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ),
      rowTags P segs ent' rr' (p :: row) = portTags P segs ent' rr' p ++ rowTags P segs ent' rr' row :=
    fun ent' rr' => rowTags_cons P segs ent' rr' p row
  -- the clauses of the snake
  have hc' : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ
      (rotateExpr (addr p.1, p.2) x.1 (idRow e0 addr row)) y t [] := hc
  obtain ⟨cx, cupd, capd, caprel, posrel⟩ := LiftedLetters.snake_compatL T hreaders code act inProgram outP X ws letterCup
    couponOutL carries tabC tabF e0 addr hact1 (addr p.1) p.2 x.1 row ρ y t (n₁ := Lw) rfl hcap hm.symm hn.symm
    hr'.symm hin0 hc'
  set tx := (t.drop (Lw + Lw)).take m with htx
  have ltx : tx.length = m := by
    have : t.length = Lw + Lw + m + (Lw + Lw) := by
      rw [ht]
      simp only [rotNode, rotateExpr, nTurns_comp, nTurns_tensor, nTurns_cup, nTurns_identity, nTurns_idRow, portAt]
      rw [show nTurns X ws letterCup (.cap (addr p.1, p.2)) = Lw + Lw from hcap]
      have hLb : (portWordAt ws (addr p.1, !p.2)).length = Lw := hLf
      simp only [hLb]
      show Lw + Lw + (0 + m + 0) + (Lw + Lw + 0 + 0) = _
      omega
    simp only [htx, List.length_take, List.length_drop]; omega
  obtain ⟨lenx, Ax, Ex, Rx⟩ := Hx leaf fr (y.take n) tx hA' hR'
    (startPrem_rot e0 addr kx hSt) ltx cx
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρx x.1 (y.take n) tx [] with hF
  rw [dx] at lenx Ax Ex Rx
  have hlen : F.length = Lw + r := by rw [lenx, List.length_append, lB2, lR]
  obtain ⟨flen, fpos1, fpos2⟩ := LiftedLetters.snake_flowL T hreaders code act inProgram outP X ws letterCup couponOutL
    carries tabC tabF e0 addr hact1 (addr p.1) p.2 x.1 row ρ y t (n₁ := Lw) rfl hcap hm.symm hn.symm hr'.symm hin0
    hc' hlen
  set F' := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
    (rotateExpr (addr p.1, p.2) x.1 (idRow e0 addr row)) y t [] with hF'
  have hgoal : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (rotNode e0 addr p row x.1) y t [] =
      F' := rfl
  -- the diagonals of the decorated words of the cup and of the cap
  have dA : TurnDiag Lw (RT.posOf (A1 ++ A2)) := turnDiag_runPairL hD hS hPL ρ p Ws ev hWl Lw lA1
  have dB : TurnDiag Lw (RT.posOf (B1 ++ B2)) := turnDiag_runPairL hD hS hPL lamk p ms ev hms Lw lB1
  -- the key: a letter of the moved port, before and after
  have key : ∀ j < Lw, (R₀.posOf F' (r + j) = RT.posOf A2 j ↔ R₀.posOf F j = RT.posOf B2 j) := by
    intro j hj
    set g := topCL code act inProgram outP x.1 (y.take n) ρx with hg
    set c := (T.word ((portWordAt ws ((portAt addr p).1, !(portAt addr p).2)).map X.letterOf)
      (LiftedLetters.snakeMoveLift inProgram outP (portAt addr p) x.1 ρ))[Lw - 1 - j]? with hc
    have l1 : R₀.posOf F' (r + j) = slotVal t (Lw + j) := fpos2 j hj
    have l2 : slotVal t (Lw - 1 - j) = slotVal t (Lw + j) := by
      have := cupd (Lw - 1 - j) (by omega)
      rwa [show Lw + Lw - 1 - (Lw - 1 - j) = Lw + j by omega] at this
    have l3 := caprel (Lw - 1 - j) (by omega)
    have l4 : slotVal t (Lw + Lw + m + (Lw - 1 - j)) = slotVal t (Lw + Lw + m + (Lw + j)) := by
      have := capd (Lw - 1 - j) (by omega)
      rwa [show Lw + Lw - 1 - (Lw - 1 - j) = Lw + j by omega] at this
    have l5 := posrel hlen j hj
    have live : R₀.posOf F j = moveAtOpt g c (R₀.posOf F' (r + j)) := by
      rw [l1, ← l2]
      exact l5.symm.trans (l4.symm.trans l3)
    have e1 : RT.posOf A2 j = RT.posOf A1 (Lw - 1 - j) := posOf_diag_half A1 A2 lA1 dA hj
    have e2 : RT.posOf B2 j = RT.posOf B1 (Lw - 1 - j) := posOf_diag_half B1 B2 lB1 dB hj
    have den : RT.posOf B2 j = moveAtOpt g c (RT.posOf A2 j) := by
      rw [e2, e1]
      exact hmove ρ leaf fr p row x.1 (y.take n) ms ox hin0 hperm hA' hR' hms (Lw - 1 - j) (by omega)
    rw [den, live]
    exact (moveAtOpt g c).injective.eq_iff.symm
  have key' : ∀ k < r,
      (R₀.posOf F' k = RT.posOf Rr k ↔ R₀.posOf F (Lw + k) = RT.posOf (B2 ++ Rr) (Lw + k)) := by
    intro k hk
    rw [fpos1 k hk]
    have e := posOf_append_right B2 Rr k
    rw [lB2] at e
    rw [e]
    exact Iff.rfl
  have equiv : ∀ (ent' : ℕ × Bool → List Bool) (rr' : ℕ × Bool → ℕ → ℕ) (π : Bool × ℕ → Prop),
      AgreeOnD F' (Rr ++ A2) (rowTags P segs ent' rr' (row ++ [p])) π ↔
        AgreeOnD F (B2 ++ Rr) (rowTags P segs ent' rr' (p :: row)) π := by
    intro ent' rr' π
    rw [hTnew ent' rr', hTold ent' rr']
    refine agreeOnD_rotate (fun k hk => ?_) (fun j hj => ?_)
    · rw [lTr ent' rr'] at hk
      rw [lTp ent' rr', posOf_append_left _ _ (by omega)]
      exact key' k hk
    · rw [lTp ent' rr'] at hj
      rw [lTr ent' rr']
      have e := posOf_append_right Rr A2 j
      rw [lR] at e
      rw [e, posOf_append_left _ _ (by omega)]
      exact key j hj
  rw [rotNodeW_fst, hgoal, hmem, hden]
  refine ⟨?_, fun k h => (equiv ent rr _).mpr (Ax k ((equiv ent rr _).mp h)), fun h e he => ?_,
    (equiv (entRd ent rd) (fun _ _ => 0) _).mpr Rx⟩
  · rw [flen, List.length_append, lR, lA2]
  · exact hCrRot ρ p row x.1 y _ _ _ (Ex ((equiv ent rr _).mp h) e he)

end RotationL

end SymPlGH.Record.Direct
