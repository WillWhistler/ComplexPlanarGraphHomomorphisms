module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacFormsApplied
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormSteps
public import SymPlGH.Paper.Section14RecordPlusRunsSimTop
public import SymPlGH.Paper.Section14RecordPlusRunsFormNC
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeMarkLetters

/-!
# The form of a base vector: the gathering of its wire alone (Theorem 14.10, `The content`; Lemma 14.23)

The base vector `β_N` placed at the far side of the crossing carries, as its form, the gathering map of the kit on the
wire `N` alone, from the string of `N` to itself; its node is the base vector itself. On the expansions, the map is a
local tensor with a marker on each leg, `u` source legs and `v` target legs, and the node is a local tensor without
source legs and with the same target legs, each with its marker. The runs of the map follow those of the node
(`formRunsX_holdBase`): the letters of the source legs and of the inputs of the local tensor are new, each input run
ending at its source place and at its marker; the letters of the outputs and of the target legs go to those of the base
vector, leaf by leaf (`RunSim.boxE`), the markers of the target legs carrying the same leaf letter, start and auxiliary
flag on both sides. Neither carries an occurrence of a node of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Box

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **A completed map with its legs is simulated by its box with its legs**, with its explicit lift of letters and
new letters (as `RunSim.box`). -/
theorem RunSim.boxE {RA₀ RB₀ RA RB : CExpr S} (kA kB : Fin S.coupons) (hin : (S.input kB).length = 0)
    (hout : (S.output kA).length = (S.output kB).length) (hlab : eraseL RA = eraseL RB)
    (hBl : ∀ x, ¬ LetterAt W RB₀ 0 x) (hBj : ∀ x y, ¬ JoinsAt W RB₀ 0 x y)
    (hBs : runSrc W RB₀ 0 = []) (hBt : runTgt W RB₀ 0 = [])
    (huA : (runTgt W RA₀ 0).length = (S.input kA).length)
    (hvA : (runSrc W RA 0).length = (S.output kA).length) :
    RunSim W (.comp RA₀ (.comp (.occ kA) RA)) (.comp RB₀ (.comp (.occ kB) RB))
      (backC (leafCount RA₀) (leafCount RB₀) (fun _ => (0, 0)) (backC 1 1 (occBack (S.input kA).length) id))
      (newC (leafCount RA₀) (fun _ => True) (newC 1 (fun x => x.2 < (S.input kA).length) (fun _ => False)))
      (newC (leafCount RB₀) (fun _ => False) (newC 1 (fun _ => False) (fun _ => False))) := by
  have h2 := RunSim.comp (RunSim.occ (W := W) kA kB hin hout) (RunSim.of_erase (W := W) hlab) ?p1 ?p2
  case p1 =>
    rw [keepP_map_const true (fun vb hvb => ?_), keepP_map_const true (fun vb _ => by simp [keepP])]
    · simp [runTgt, hvA]
    · simp only [runTgt, List.mem_map, List.mem_range] at hvb
      obtain ⟨j, -, rfl⟩ := hvb
      simp [keepP]
  case p2 =>
    rw [keepP_map_const true (fun vb _ => by simp [keepP]), keepP_map_const true (fun vb _ => by simp [keepP])]
    have e : runSrc W RB 0 = runSrc W RA 0 := by rw [← runSrc_eraseL RB, ← hlab, runSrc_eraseL]
    simp [runTgt, e, hvA, hout]
  have h := RunSim.comp (RunSim.allNew (W := W) RA₀ hBl hBj hBs hBt) h2 ?q1 ?q2
  case q1 =>
    rw [keepP_map_const false (fun vb _ => by simp [keepP]), keepP_map_const false (fun vb hvb => ?_)]
    · simp [runSrc, lettersAt, huA]
    · simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hvb
      obtain ⟨i, hi, rfl⟩ := hvb
      simp [keepP, newC, leafCount, hi]
  case q2 =>
    rw [hBt]
    simp [runSrc, lettersAt, hin]
  exact h

end Box

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The port of a marker on a word is the dual leaf address of a letter of the word. -/
theorem markersOn_port {ws : WordProgram} (i : ℕ) : ∀ (v : Word) (off : ℕ) {e : ℕ × ℕ × (ℕ × Bool)},
    e ∈ markers (markersOn Cat ws i off v) → ∃ a ∈ v, e.2.2 = (Cat.leafAddr ws a, true)
  | [], off, e, he => by simp [markersOn, PlusCatalogue.readsAt, markers, leavesFrom] at he
  | a :: v, off, e, he => by
      rw [markers_markersOn_cons, List.mem_cons, List.mem_map] at he
      rcases he with rfl | ⟨e', he', rfl⟩
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, h⟩ := markersOn_port i v (off + 1) he'
        exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- **The runs of the gathering of a wire alone follow those of its base vector** (see the head of the file), when
the legs of the targets of the two local tensors carry the same leaf letters, starts and auxiliary flags. -/
theorem formRunsX_holdBase {r : Record} {i i' : ℕ} {kA kB : Fin P.R.signature.coupons} {u v : Word}
    {oO cO : ℕ → ℕ}
    (hG : GatherShape (Cat.plusProgram r.program) (Cat.wrapOcc r.program (Cat.legTag r.program i 0) kA u v)
      u.length v.length oO cO)
    (hinA : (P.R.signature.input kA).length = u.length) (houtA : (P.R.signature.output kA).length = v.length)
    (hin : (P.R.signature.input kB).length = 0) (hout : (P.R.signature.output kB).length = v.length)
    (hu : ∀ a ∈ u, a ∈ Cat.letters) (hv : ∀ a ∈ v, a ∈ Cat.letters)
    (hml : ∀ t < v.length, Record.legLeaf Cat r i' 0 t = Record.legLeaf Cat r i 0 (u.length + t))
    (hrs : ∀ t < v.length, Record.runStarts Cat K r i' 0 t = Record.runStarts Cat K r i 0 (u.length + t))
    (hma : ∀ t < v.length, Record.legAux Cat K r i' 0 t = Record.legAux Cat K r i 0 (u.length + t))
    (hpos : ∀ q < r.program.length, ¬ Record.SharedLeaf K r q →
      0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) :
    ∃ back fwd bB bF NM NC, FormRunsX Cat K r (Cat.wrapOcc r.program (Cat.legTag r.program i 0) kA u v)
      (Cat.wrapOcc r.program (Cat.legTag r.program i' 0) kB [] v) back fwd bB bF NM NC := by
  set ws := r.program with hws
  set W := Cat.plusProgram ws with hW
  set A₀ := Cat.readsAt ws (Cat.legTag ws i 0) 0 u with hA₀
  set A₁ := Cat.readsAt ws (Cat.legTag ws i 0) u.length v with hA₁
  set B₀ : CExpr P.R.signature := .identity (Cat.emptyAddr ws, false) with hB₀
  set B₁ := Cat.readsAt ws (Cat.legTag ws i' 0) 0 v with hB₁
  set Wm := Cat.wrapOcc ws (Cat.legTag ws i 0) kA u v with hWm
  set Wb := Cat.wrapOcc ws (Cat.legTag ws i' 0) kB [] v with hWb
  have eWm : Wm = .comp A₀ (.comp (.occ kA) A₁) := rfl
  have eWb : Wb = .comp B₀ (.comp (.occ kB) B₁) := rfl
  have l₀ : leafCount A₀ = u.length + 1 := leafCount_markersOn (Cat := Cat) (ws := ws) i 0 u
  have lB₀ : leafCount B₀ = 1 := rfl
  have hE : ∀ x, ¬ LetterAt W B₀ 0 x := by
    rintro x ⟨e, he, -, h⟩
    simp only [hB₀, leavesFrom, List.mem_singleton] at he
    subst he
    simp [runSrc, runTgt, lettersAt, portWordAt, W, Cat.word_emptyAddr ws] at h
  have S := RunSim.boxE (W := W) (RA₀ := A₀) (RB₀ := B₀) (RA := A₁) (RB := B₁) kA kB hin (by rw [houtA, hout])
    (eraseL_readsAt ws _ _ v _ _) hE (fun x y ⟨φ, h⟩ => h)
    (by simp [hB₀, runSrc, lettersAt, portWordAt, W, Cat.word_emptyAddr ws])
    (by simp [hB₀, runTgt, lettersAt, portWordAt, W, Cat.word_emptyAddr ws])
    (by rw [length_runTgt_readsAt ws _ u hu, hinA]) (by rw [length_runSrc_readsAt ws _ v hv, houtA])
  rw [← eWm, ← eWb, lB₀, l₀, hinA] at S
  set back := backC (u.length + 1) 1 (fun _ => (0, 0)) (backC 1 1 (occBack u.length) id) with hback
  set NA : ℕ × ℕ → Prop := newC (u.length + 1) (fun _ => True) (newC 1 (fun x => x.2 < u.length) (fun _ => False))
    with hNA
  set NB : ℕ × ℕ → Prop := newC 1 (fun _ => False) (newC 1 (fun _ => False) (fun _ => False)) with hNB
  have NBf : ∀ x, ¬ NB x := by
    intro x h
    simp only [hNB, newC] at h
    split_ifs at h
  -- the letters of the second part of the map
  have NAge : ∀ {x : ℕ × ℕ}, u.length + 2 ≤ x.1 → ¬ NA x := by
    intro x hx h
    have h1 : ¬ x.1 < u.length + 1 := by omega
    have h2 : ¬ (unshiftL (u.length + 1) x).1 < 1 := by simp only [unshiftL]; omega
    rw [hNA] at h
    unfold newC at h
    rw [if_neg h1] at h
    rw [if_neg h2] at h
    exact h
  have backGe : ∀ {x : ℕ × ℕ}, u.length + 2 ≤ x.1 → back x = (x.1 - u.length, x.2) := by
    intro x hx
    have h1 : ¬ x.1 < u.length + 1 := by omega
    have h2 : ¬ (unshiftL (u.length + 1) x).1 < 1 := by simp only [unshiftL]; omega
    rw [hback]
    unfold backC
    rw [if_neg h1]
    rw [if_neg h2]
    simp only [unshiftL, shiftL, id]
    ext <;> simp <;> omega
  -- the target letters
  have tgtGe : ∀ vb ∈ runTgt W Wm 0, u.length + 2 ≤ vb.1.1 := by
    intro vb hvb
    have := letterAt_range (runTgt_letter (ws := W) Wm 0 vb hvb)
    rw [eWm] at hvb
    simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb₁, -, rfl⟩ := List.mem_map.mp hvb
    simp only [shiftLB, shiftL, l₀, leafCount]; omega
  have hTgtM : ∀ vb ∈ runTgt W Wm 0, ¬ NA vb.1 := fun vb hvb => NAge (tgtGe vb hvb)
  -- the markers
  have portLen : ∀ a ∈ v, 0 < (portWordAt W (Cat.leafAddr ws a, true)).length := by
    intro a ha
    simp [W, portWordAt, Cat.word_leafAddr ws a (hv a ha), length_dualWord']
  have mkWm : ∀ {e : ℕ × ℕ × (ℕ × Bool)}, e ∈ markers Wm → ¬ NA (e.1, 0) →
      ∃ t < v.length, e.1 = u.length + 2 + t ∧ e.2.1 = legCode i 0 (u.length + t) ∧
        ∃ a ∈ v, e.2.2 = (Cat.leafAddr ws a, true) := by
    intro e he hn
    rw [eWm] at he
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · have := markers_lt he
      refine absurd ?_ hn
      rw [hNA]; unfold newC
      rw [if_pos (by simp only; omega)]
      trivial
    · rcases mem_markers_comp.mp he' with he'' | ⟨e'', he'', rfl⟩
      · simp [markers, leavesFrom] at he''
      · obtain ⟨t, ht, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) i v u.length he''
        obtain ⟨a, ha, h3⟩ := markersOn_port (Cat := Cat) (ws := ws) i v u.length he''
        refine ⟨t, ht, ?_, h2, a, ha, h3⟩
        simp only [h1, l₀, leafCount]; omega
  have mkWb : ∀ {e₀ : ℕ × ℕ × (ℕ × Bool)}, e₀ ∈ markers Wb →
      ∃ t < v.length, e₀.1 = 2 + t ∧ e₀.2.1 = legCode i' 0 t := by
    intro e₀ he
    rw [eWb] at he
    rcases mem_markers_comp.mp he with he | ⟨e', he', rfl⟩
    · simp [hB₀, markers, leavesFrom] at he
    · rcases mem_markers_comp.mp he' with he'' | ⟨e'', he'', rfl⟩
      · simp [markers, leavesFrom] at he''
      · obtain ⟨t, ht, h1, h2⟩ := mem_markers_markersOn (Cat := Cat) (ws := ws) i' v 0 he''
        refine ⟨t, ht, ?_, by rw [h2]; simp⟩
        simp only [h1, lB₀, leafCount]; omega
  have exWm : ∀ t < v.length, ∃ e ∈ markers Wm, e.1 = u.length + 2 + t ∧ e.2.1 = legCode i 0 (u.length + t) := by
    intro t ht
    obtain ⟨e, he, h1, h2⟩ := exists_markers_markersOn (Cat := Cat) (ws := ws) (i := i) v u.length ht
    refine ⟨(e.1 + 1 + leafCount A₀, e.2), ?_, by simp only [h1, l₀]; omega, h2⟩
    rw [eWm]
    exact mem_markers_comp.mpr (.inr ⟨(e.1 + 1, e.2), mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩), rfl⟩)
  have exWb : ∀ t < v.length, ∃ e₀ ∈ markers Wb, e₀.1 = 2 + t ∧ e₀.2.1 = legCode i' 0 t := by
    intro t ht
    obtain ⟨e, he, h1, h2⟩ := exists_markers_markersOn (Cat := Cat) (ws := ws) (i := i') v 0 ht
    refine ⟨(e.1 + 1 + leafCount B₀, e.2), ?_, by simp only [h1, lB₀]; omega, by rw [h2]; simp⟩
    rw [eWb]
    exact mem_markers_comp.mpr (.inr ⟨(e.1 + 1, e.2), mem_markers_comp.mpr (.inr ⟨e, he, rfl⟩), rfl⟩)
  -- the lift returning the letters of the second part
  set Pos : ℕ × ℕ → Prop := fun x => LetterAt W Wm 0 x ∧ u.length + 2 ≤ x.1 with hPos
  obtain ⟨fwd, hfj, hfb, hfr⟩ := S.exists_fwd Pos (fun x hx => ⟨hx.1, NAge hx.2⟩) (by
    intro x x' hx hx' he
    rw [backGe hx.2, backGe hx'.2] at he
    simp only [Prod.mk.injEq] at he
    ext <;> omega)
  -- the new letters lie on the input runs
  have toIn : ∀ x, LetterAt W Wm 0 x → NA x → ∃ j < u.length, LinkedAt W Wm 0 x (j, 0) := by
    intro x hx hn
    rcases hG.cover x hx with h | ⟨j, hj, h⟩
    · exact h
    · exfalso
      have hk : j < (runTgt W Wm 0).length := by rw [hG.tgtLen]; exact hj
      have := (S.closedA' h).mp hn
      exact hTgtM _ (List.mem_of_getElem? (getElem?_tgt (W := W) (E := Wm) hk)) this
  have hShape : RunsShape W Wm NA
      (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1 (legOfCode c).2.2) :=
    ⟨fun x hx hn => (hG.runsShapeIn (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1
        (legOfCode c).2.2)).ends x hx (toIn x hx hn),
      fun x hx hn => (hG.runsShapeIn (fun c => Record.runStarts Cat K r (legOfCode c).1 (legOfCode c).2.1
        (legOfCode c).2.2)).start x hx (toIn x hx hn)⟩
  have shLt : ∀ q, Record.SharedLeaf K r q → q < r.program.length := by
    rintro q ⟨⟨c, o, hco, -⟩, -⟩
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hco; cases hco
  refine ⟨back, fwd, fun _ β => β, fun _ β => β, NA, NB, formRunsX_of_sim (GB := fun q =>
    q < r.program.length ∧ 0 < ((Cat.plusProgram r.program).word (Cat.flatAddr r.program q)).length) S
    (OccSim.none _ _ _ _ _ _ _ _
      (fun q hq β hβ => by
        rcases hq with h | ⟨hq1, hq2⟩
        · exact h.elim
        · exact not_occAt_wrapOcc ws i kA u v hu hv (Cat.flatAddr_lt ws q hq1) hq2 β hβ)
      (fun q hq β hβ => by
        rcases hq with h | ⟨hq1, hq2⟩
        · exact h.elim
        · exact not_occAt_wrapOcc ws i' kB [] v (by simp) hv (Cat.flatAddr_lt ws q hq1) hq2 β hβ))
    (fun q p x hq _ hx => by
      obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff W _ _ p x).mp hx
      exact absurd hβ (not_occAt_wrapOcc ws i kA u v hu hv (Cat.flatAddr_lt ws q hq.1)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) β))
    (fun q hq hs => ⟨hq, hpos q hq hs⟩) hpos
    (fun c d h hc => hfj c d h hc) (fun x hx hn => hfb x hx hn)
    (fun x ⟨b, hb⟩ => by
      rw [eWm] at hb
      have := letterAt_range (runSrc_letter (ws := W) A₀ 0 _ hb)
      rw [hNA]; unfold newC; rw [if_pos (by simpa [l₀] using this.2)]; trivial)
    hTgtM (fun vb _ => NBf _)
    (fun vb hvb => hfr _ ⟨runTgt_letter (ws := W) Wm 0 vb hvb, tgtGe vb hvb⟩)
    hShape (fun e he hn => ?_) (fun e₀ he₀ _ => ?_) (fun q p x hq hx => ?_)⟩
  · obtain ⟨t, ht, h1, h2, a, ha, h3⟩ := mkWm he hn
    obtain ⟨e₀, he₀, g1, g2⟩ := exWb t ht
    have hge : u.length + 2 ≤ (e.1, 0).1 := by simp only; omega
    have hb : back (e.1, 0) = (e₀.1, 0) := by rw [backGe hge, g1, h1]; simp only [Prod.mk.injEq, and_true]; omega
    have hlet : LetterAt W Wm 0 (e.1, 0) := marker_letterAt he (by rw [h3]; exact portLen a ha)
    refine ⟨e₀, he₀, hb, by rw [← hb]; exact hfr _ ⟨hlet, hge⟩, ?_, ?_, ?_⟩
    · unfold Record.markerLeaf; rw [g2, h2, legOfCode_legCode, legOfCode_legCode]; exact hml t ht
    · rw [g2, h2, legOfCode_legCode, legOfCode_legCode]; exact hrs t ht
    · unfold Record.markerAux; rw [g2, h2, legOfCode_legCode, legOfCode_legCode]; exact hma t ht
  · obtain ⟨t, ht, g1, g2⟩ := mkWb he₀
    obtain ⟨e, he, h1, h2⟩ := exWm t ht
    have hge : u.length + 2 ≤ (e.1, 0).1 := by simp only; omega
    have hb : back (e.1, 0) = (e₀.1, 0) := by rw [backGe hge, g1, h1]; simp only [Prod.mk.injEq, and_true]; omega
    obtain ⟨-, -, -, -, a, ha, h3⟩ := mkWm he (NAge hge)
    have hlet : LetterAt W Wm 0 (e.1, 0) := marker_letterAt he (by rw [h3]; exact portLen a ha)
    exact ⟨e, he, NAge hge, hb, by rw [← hb]; exact hfr _ ⟨hlet, hge⟩⟩
  · obtain ⟨hp, β, hβ, -⟩ := (occLetter_iff W _ _ p x).mp hx
    exact not_occAt_wrapOcc ws i kA u v hu hv (Cat.flatAddr_lt ws q (shLt q hq))
      (Nat.lt_of_le_of_lt (Nat.zero_le _) hp) β hβ

end SymPlGH.Paper.Section14Record
