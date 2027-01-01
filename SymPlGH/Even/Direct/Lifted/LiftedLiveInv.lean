module

public import SymPlGH.Even.Direct.Lifted.LiftedElimTensor
public import SymPlGH.Even.Direct.Replay.ReplayLiveInv

/-!
# The live invariant of the instrumented elimination at the lifts

Lemma 14.34, read in the labelled frame. The converse of `ElimStateOKL`: at the right lift of a
state and every turn tuple compatible
at that lift (not only at the tuple of the oracle), the carried positions at the letters of the ports of a state
follow the decorated words of its runs read from the lifts of the ports, rank by rank. Every letter of a port carries
the tag of its run, entering or leaving, and the rank of the run (`rowTags`). When the entering letters of rank below
`n` carry the positions of their runs, so do the leaving letters of rank at most `n`; when all entering letters do, the
carried positions of the state hold (`LiveStateOKL`).

Positions are compared letter by letter across two datums (`AgreeOnD`): the carried positions at the lifts are slots of
the letters of the untyped datum, the decorated words are read in the typed datum. The decorated words of the runs have
one letter per tag (`length_rowDenL_tags`). The tensor product keeps the invariant, the first factor at the left lift
of the output of the second (`liveOK_tensorWL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Agreement of two words of two datums at the tagged letters -/

section AgreeOnD

variable {R R' : RecordDatum L}

/-- **Two selected words, of two datums, carry the same positions at the letters whose tags satisfy `p`.** -/
def AgreeOnD (F : SelWord R) (G : SelWord R') (tags : List (Bool × ℕ)) (p : Bool × ℕ → Prop) : Prop :=
  ∀ k (h : k < tags.length), p tags[k] → R.posOf F k = R'.posOf G k

/-- Agreement on concatenated lists splits into agreement on the parts. -/
theorem agreeOnD_append {F₁ F₂ : SelWord R} {G₁ G₂ : SelWord R'} {t₁ t₂ : List (Bool × ℕ)} {p : Bool × ℕ → Prop}
    (hF : F₁.length = t₁.length) (hG : G₁.length = t₁.length) :
    AgreeOnD (F₁ ++ F₂) (G₁ ++ G₂) (t₁ ++ t₂) p ↔ AgreeOnD F₁ G₁ t₁ p ∧ AgreeOnD F₂ G₂ t₂ p := by
  constructor
  · intro h
    refine ⟨fun k hk hp => ?_, fun k hk hp => ?_⟩
    · have := h k (by simp; omega) (by rw [List.getElem_append_left hk]; exact hp)
      rwa [posOf_append_left _ _ (by omega), posOf_append_left _ _ (by omega)] at this
    · have := h (t₁.length + k) (by simp; omega) (by
        rw [List.getElem_append_right (by omega)]; simpa using hp)
      rwa [← hF, posOf_append_right, hF, ← hG, posOf_append_right] at this
  · rintro ⟨h₁, h₂⟩ k hk hp
    by_cases hk1 : k < t₁.length
    · rw [List.getElem_append_left hk1] at hp
      rw [posOf_append_left _ _ (by omega), posOf_append_left _ _ (by omega)]
      exact h₁ k hk1 hp
    · obtain ⟨j, rfl⟩ : ∃ j, k = t₁.length + j := ⟨k - t₁.length, by omega⟩
      rw [List.getElem_append_right (by omega)] at hp
      simp only [Nat.add_sub_cancel_left] at hp
      have hj : j < t₂.length := by simp at hk; omega
      have := h₂ j hj hp
      rw [← hF, posOf_append_right, hF, ← hG, posOf_append_right]
      exact this

/-- Agreement under `p` gives agreement under any stronger condition. -/
theorem agreeOnD_mono {F : SelWord R} {G : SelWord R'} {tags : List (Bool × ℕ)} {p p' : Bool × ℕ → Prop}
    (h : AgreeOnD F G tags p) (hp : ∀ τ, p' τ → p τ) : AgreeOnD F G tags p' :=
  fun k hk h' => h k hk (hp _ h')

/-- Agreement at entering tags is agreement before every bound. -/
theorem agreeOnD_entering {F : SelWord R} {G : SelWord R'} {tags : List (Bool × ℕ)} :
    AgreeOnD F G tags Entering ↔ ∀ n, AgreeOnD F G tags (EnterLt n) := by
  constructor
  · intro h n
    exact agreeOnD_mono h fun τ hτ => hτ.1
  · intro h k hk hp
    exact h (tags[k].2 + 1) k hk ⟨hp, by omega⟩

end AgreeOnD

/-! ## The decorated words of the runs at the lifts -/

section RowTags

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool))
  (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **The decorated word of a port read from a lift has one letter per tag of the port.** -/
theorem length_den_runSel_tagsL (l : mr.Lift) (q : ℕ × Bool) (ms : List AccTerm) (ev : AccTerm → mr.M)
    (hm : ms.length = (segs q.1).length) :
    (mr.den P l ((runSel segs q ms).map ev)).length = (portTags P segs ent rr q).length := by
  rw [runSel_map_any, MemberReading.den_runSel_reading, MemberReading.length_readTagged, runTags, segTags, portTags]
  exact length_flatten_zipWith _ _ (fun s _ _ => by simp) _ _ _ (by simp [hm, length_portSegsW]) (by simp)

/-- **The decorated word of a row read at a right lift has one letter per tag of the row.** -/
theorem length_rowDenL_tags (ρ : H) (ev : AccTerm → mr.M) :
    ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
      (rowDenL mr P outP addr pl segs ρ row mss ev).length = (rowTags P segs ent rr row).length
  | _, _, .nil => rfl
  | q :: row, ms :: mss, .cons h t => by
      simp only [rowDenL, rowTags_cons, List.length_append]
      rw [length_den_runSel_tagsL mr P segs ent rr _ q ms ev h, length_rowDenL_tags ρ ev t]

end RowTags

/-! ## The invariant at the lifts -/

section InvariantL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)

/-- **A state is live at the lifts** with the row `row` and the starts `mk` (as `LiveStateOK`; Lemma 14.34): one list of
runs per port, carried positions on its variables, starts in its expression, the output of its expression the word of
its row, and at its right lift `ρ`, every admissible value of the leaves and frames, every reading of its variables
(`Rd`), every compatible turn tuple at `ρ` at which the starts read their slots (`StartPrem` at the start reading `D₀`):
the carried word at the ports has the length of the decorated words of the runs read from the lifts of the ports; when
its entering letters of rank below `n` carry the positions of their runs, so do its leaving letters of rank at most `n`;
when all its entering letters do, its carried positions hold (`Cr`); and the letters entering at a read run (`rd`) carry
the positions of their runs. -/
def LiveStateOKL (ρ : H) (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (mk : StartMarks) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1 ∧ (∀ e ∈ x.2.2.2, e.2.2 < nVars x.1) ∧
  MarksOK X ws letterCup x.1 mk ∧ outP x.1 = rowPermL outP addr row ∧
  ∀ (leaf fr : ℕ → mr.M) (y t : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
    StartPrem X ws letterCup D₀ mk x.1 y t → t.length = nTurns X ws letterCup x.1 →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y t [] →
    (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t []).length =
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).length ∧
      (∀ n, AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t [])
          (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)) (rowTags P segs ent rr row)
          (EnterLt n) →
        AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t [])
          (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)) (rowTags P segs ent rr row)
          (LeaveLe n)) ∧
      (AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t [])
          (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)) (rowTags P segs ent rr row)
          Entering →
        ∀ e ∈ x.2.2.2, Cr ρ x.1 y e.2.1 e.2.2 (e.1.eval leaf fr)) ∧
      AgreeOnD (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t [])
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr))
        (rowTags P segs (entRd ent rd) (fun _ _ => 0) row) Entering

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent rd rr
  Rd Cr} in
/-- **The tensor product of two live states is live at the lifts** (Lemma 14.34): the first at the left lift of the
output of the second, when the output of a tensor product is the word of the output of the first followed by that of
the second, and admissibility, the readings of the variables and the carried positions pass to the two factors at
their lifts. -/
theorem liveOK_tensorWL
    (houtT : ∀ f g, outP (.tensor f g) = outP g * outP f)
    (hRd : ∀ ρ leaf f g y, Rd ρ leaf (.tensor f g) y →
      Rd (permLift (outP g) ρ) leaf f (y.take (nVars f)) ∧ Rd ρ (fun i => leaf (i + nVars f)) g (y.drop (nVars f)))
    (hCrL : ∀ ρ f g y j i h, i < nVars f → Cr (permLift (outP g) ρ) f (y.take (nVars f)) j i h →
      Cr ρ (.tensor f g) y j i h)
    (hCrR : ∀ ρ f g y j i h, Cr ρ g (y.drop (nVars f)) j i h → Cr ρ (.tensor f g) y j (i + nVars f) h)
    (hAdm : ∀ ρ f g leaf fr, Adm ρ (.tensor f g) leaf fr →
      Adm (permLift (outP g) ρ) f leaf fr ∧ Adm ρ g (fun i => leaf (i + nVars f)) fr)
    {ρ : H} {rowx rowy : List (ℕ × Bool)} {x y : NodeWG R₀.signature R₀} {mx my : StartMarks}
    (hx : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
      addr ent rd rr Rd Cr (permLift (rowPermL outP addr rowy) ρ) rowx x mx)
    (hy : LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs
      addr ent rd rr Rd Cr ρ rowy y my) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr
      ent rd rr Rd Cr ρ (rowx ++ rowy) (tensorW x y) (tensorMarks x.1 mx my) := by
  obtain ⟨lx, bx, kx, ox, Hx⟩ := hx
  obtain ⟨ly, by', ky, oy, Hy⟩ := hy
  refine ⟨forall₂_append' lx (forall₂_map_runs segs _ ly), fun e he => ?_, marksOK_tensor kx ky, ?_,
    fun leaf fr yy t hA hR hS ht hc => ?_⟩
  · simp only [tensorW, List.mem_append] at he
    simp only [tensorW, nVars, CExpr.varKinds, List.length_append]
    rcases he with he | he
    · have := bx e he; simp only [nVars] at this; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := by' e' he'; simp only [nVars] at this; simp only; omega
  · show outP (.tensor x.1 y.1) = _
    rw [houtT, rowPermL_append, ox, oy]
  set nv := nVars x.1 with hnv
  set m := nTurns X ws letterCup x.1 with hm
  set ρ' := permLift (outP y.1) ρ with hρ'
  obtain ⟨hAx, hAy⟩ := hAdm ρ x.1 y.1 leaf fr hA
  rw [← oy, ← hρ'] at Hx
  have hR' := hRd ρ leaf x.1 y.1 yy hR
  have ht' : t.length = m + nTurns X ws letterCup y.1 := by
    rw [ht]; exact nTurns_tensor X ws letterCup x.1 y.1
  have hc' := (compatCL_tensor_nil T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y.1
    yy t).mp hc
  have hS' := startPrem_tensor kx hS
  obtain ⟨Lx, Ax, Ex, Rx⟩ := Hx leaf fr _ (t.take m) hAx hR'.1 hS'.1 (by simp only [List.length_take]; omega)
    hc'.1
  obtain ⟨Ly, Ay, Ey, Ry⟩ := Hy (fun i => leaf (i + nv)) fr _ (t.drop m) hAy hR'.2 hS'.2
    (by simp only [List.length_drop]; omega) hc'.2
  set Fx := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ' x.1 (yy.take nv) (t.take m) []
    with hFx
  set Fy := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ y.1 (yy.drop nv) (t.drop m) []
    with hFy
  set Gx := rowDenL mr P outP addr pl segs ρ' rowx x.2.1 (AccTerm.eval leaf fr) with hGx
  set Gy := rowDenL mr P outP addr pl segs ρ rowy y.2.1 (AccTerm.eval (fun i => leaf (i + nv)) fr) with hGy
  have hflow : T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (tensorW x y).1 yy t [] =
      Fx ++ Fy :=
    flowCL_tensor_nil T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y.1 yy t
  have hden : rowDenL mr P outP addr pl segs ρ (rowx ++ rowy) (tensorW x y).2.1 (AccTerm.eval leaf fr) =
      Gx ++ Gy := by
    show rowDenL mr P outP addr pl segs ρ (rowx ++ rowy) (x.2.1 ++ y.2.1.map (List.map (AccTerm.shift nv))) _ = _
    rw [rowDenL_append mr P outP addr pl segs ρ rowy _ _ lx.length_eq,
      rowDenL_map mr P outP addr pl segs ρ _ _ _ (fun a => AccTerm.eval_shift leaf fr nv a), ← oy]
  have lGx : Gx.length = (rowTags P segs ent rr rowx).length :=
    length_rowDenL_tags mr P outP addr pl segs ent rr ρ' _ lx
  have lFx : Fx.length = (rowTags P segs ent rr rowx).length := by rw [Lx, lGx]
  have split : ∀ p : Bool × ℕ → Prop, AgreeOnD (Fx ++ Fy) (Gx ++ Gy) (rowTags P segs ent rr (rowx ++ rowy)) p ↔
      AgreeOnD Fx Gx (rowTags P segs ent rr rowx) p ∧ AgreeOnD Fy Gy (rowTags P segs ent rr rowy) p := by
    intro p
    rw [rowTags_append]
    exact agreeOnD_append lFx lGx
  have lGxr : Gx.length = (rowTags P segs (entRd ent rd) (fun _ _ => 0) rowx).length :=
    length_rowDenL_tags mr P outP addr pl segs (entRd ent rd) (fun _ _ => 0) ρ' _ lx
  have lFxr : Fx.length = (rowTags P segs (entRd ent rd) (fun _ _ => 0) rowx).length := by rw [Lx, lGxr]
  have splitR : AgreeOnD (Fx ++ Fy) (Gx ++ Gy) (rowTags P segs (entRd ent rd) (fun _ _ => 0) (rowx ++ rowy))
      Entering ↔ AgreeOnD Fx Gx (rowTags P segs (entRd ent rd) (fun _ _ => 0) rowx) Entering ∧
        AgreeOnD Fy Gy (rowTags P segs (entRd ent rd) (fun _ _ => 0) rowy) Entering := by
    rw [rowTags_append]
    exact agreeOnD_append lFxr lGxr
  rw [hflow, hden]
  refine ⟨?_, fun n h => ?_, fun h e he => ?_, splitR.mpr ⟨Rx, Ry⟩⟩
  · rw [List.length_append, List.length_append, Lx, Ly]
  · obtain ⟨h1, h2⟩ := (split _).mp h
    exact (split _).mpr ⟨Ax n h1, Ay n h2⟩
  · obtain ⟨h1, h2⟩ := (split _).mp h
    simp only [tensorW, List.mem_append] at he
    rcases he with he | he
    · exact hCrL ρ x.1 y.1 yy _ _ _ (bx e he) (Ex h1 e he)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := Ey h2 e' he'
      show Cr ρ (.tensor x.1 y.1) yy e'.2.1 (e'.2.2 + nv) ((AccTerm.shift nv e'.1).eval leaf fr)
      rw [AccTerm.eval_shift]
      exact hCrR ρ x.1 y.1 yy _ _ _ this

end InvariantL

end SymPlGH.Record.Direct
