module

public import SymPlGH.Paper.Section14RecordProgramTreeTabs

/-!
# The test of a closed tree in polynomial time (proof of Lemma 14.22)

From the tokens of a tree, the program and a list of markers as long as the depths of the readouts of the tree, the
machine `treeTestP` computes the tables of the nodes of the program, folds the steps of the evaluation on the tokens,
and reads the answer at the line of the tree from a fixed table (`treeTestP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run)

namespace TreeEval

/-- The input of the test: the tokens of a tree, the program and the markers. -/
abbrev TIn := List ℕ × WordProgram × List Unit

/-- The encoding of the input of the test. -/
abbrev tinBits : BitEncoding TIn := prodBitEncoding LNB (prodBitEncoding programBits (listBitEncoding unitBitEncoding))

/-- **The fixed data of a side**: the tables of the letters, the line of the empty product, the table of an
equality tensor, the lines of the readouts, and the answer at a line; with a bound `K` on their numbers and `l` on
the lengths of the tables. -/
structure Side where
  Lt : Letters
  unitS : ℕ
  copyP : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB
  decP : Program ℕ ℕ NB NB
  outP : Program ℕ (Option ℕ) NB (optionBitEncoding NB)
  l : ℕ
  K : ℕ
  small : Lt.Small l K
  two : 2 ≤ K
  unit_le : unitS ≤ K
  copy_le : ∀ a b, copyP.run (a, b) ≤ K
  dec_le : ∀ k, decP.run k ≤ K

variable (S : Side)

/-- The fixed tables of the evaluation. -/
def Side.fixed : Fixed := ⟨S.Lt.idP, S.unitS, S.copyP, S.decP⟩

/-- The cap of the tables. -/
def Side.capT : ℕ := 2 * (6 * (S.l * (Nat.size S.K + 1) + 2) + 1) + 2

/-- The cap of the steps. -/
def Side.capL : ℕ := 400 * (Nat.size S.K + 3)

/-- The data of the evaluation at a program. -/
def Side.ctx (ws : WordProgram) : Ctx := S.fixed.ctx (gTabsFrom S.Lt [] ws, ws)

/-- **The answer of the test** at a tree and a program. -/
def Side.answer (t : RTree) (ws : WordProgram) : Option ℕ := S.outP.run (gEvalT (S.ctx ws) t)

/-- The program of the input. -/
abbrev wsT : Program TIn WordProgram tinBits programBits := (projectFirst _ _).comp (projectSecond LNB _)
/-- The tokens of the input. -/
abbrev codeT : Program TIn (List ℕ) tinBits LNB := projectFirst LNB _
/-- The markers of the input, as numbers. -/
def marksT : Program TIn (List ℕ) tinBits LNB :=
  (mapFramedList (constant unitBitEncoding NB 0)).comp ((projectSecond _ _).comp (projectSecond LNB _))

/-- The data of the evaluation. -/
def cdT : Program TIn CtxD tinBits ctxBits := ((tabsProgram S.Lt S.capT).comp wsT).fanout wsT

/-- The first state. -/
def s0T : Program TIn St tinBits stBits :=
  castP stBits (codeT.fanout ((constant _ (listBitEncoding frameBits) []).fanout ((natProgram 0).fanout ((natProgram 0).fanout
    ((natProgram 0).fanout ((natProgram 0).fanout ((constant _ LNB []).fanout ((constant _ (optionBitEncoding NB) none).fanout
      (constant _ (optionBitEncoding NB) none)))))))))
    (fun j => ⟨j.1, [], 0, 0, 0, 0, [], none, none⟩) fun _ => rfl

/-- The steps: four for every token and two for every marker, and one more. -/
def stepsT : Program TIn (List ℕ) tinBits LNB :=
  appP (appP (appP codeT codeT) (appP codeT codeT)) (appP (appP marksT marksT) (natProgram 0 |> fun z =>
    SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram z))

/-- **The machine of the test.** -/
def treeTestP : Program TIn (Option ℕ) tinBits (optionBitEncoding NB) :=
  S.outP.comp ((optionGetD NB 0).comp (resS ((loopP S.fixed S.capL).comp
    (s0T.fanout (mapWithProgram stepsT (inProgram (cdT S)))))))

/-! ## The machine computes the test -/

theorem le_two_pow_of_size {x S : ℕ} (h : NB.size x ≤ S) : x ≤ 2 ^ S := by
  rw [natBitEncoding_size_eq_natSize] at h
  exact (Nat.lt_size_self x).le.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem size_two_pow_add (S K : ℕ) : Nat.size (2 ^ S + K) ≤ S + Nat.size K + 1 := by
  rw [Nat.size_le]
  have hK : K < 2 ^ Nat.size K := Nat.lt_size_self K
  have h1 : 2 ^ S ≤ 2 ^ (S + Nat.size K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ Nat.size K ≤ 2 ^ (S + Nat.size K) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

theorem wordNode_fields_size (w : WordNode ℕ ℕ) :
    NB.size (SymPlGH.Record.Direct.wordNodeCode w).2.1 ≤ wordNodeBits.size w ∧
      NB.size (SymPlGH.Record.Direct.wordNodeCode w).2.2 ≤ wordNodeBits.size w := by
  change _ ≤ (prodBitEncoding NB (prodBitEncoding NB NB)).size (SymPlGH.Record.Direct.wordNodeCode w) ∧
    _ ≤ (prodBitEncoding NB (prodBitEncoding NB NB)).size (SymPlGH.Record.Direct.wordNodeCode w)
  simp only [prodBitEncoding_size]
  omega

/-- **The machine computes the answer of the test** at the tokens of a tree, with the markers of its readouts. -/
theorem treeTestP_run (t : RTree) (ws : WordProgram) :
    (treeTestP S).run (t.code, ws, List.replicate (depthSum t) ()) = S.answer t ws := by
  set x : TIn := (t.code, ws, List.replicate (depthSum t) ())
  set cd : CtxD := (gTabsFrom S.Lt [] ws, ws)
  have hcd : (cdT S).run x = cd := by
    simp only [cdT, Program.fanout_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run,
      tabsProgram_run S.Lt S.small S.capT le_rfl ws, x, cd]
  set j := 4 * t.code.length + 2 * depthSum t + 1
  have hsteps : (stepsT.run x).length = j := by
    simp only [stepsT, appP_run, marksT, Program.comp_run, Function.comp_apply, mapFramedList_run, codeT,
      projectFirst_run, projectSecond_run, List.length_append, List.length_map, List.length_replicate, x, j,
      SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run, List.length_singleton]
    omega
  have hent : (mapWithProgram stepsT (inProgram (cdT S))).run x = List.replicate j cd := by
    rw [mapWithProgram_run]
    simp only [inProgram_run, hcd]
    rw [List.map_const', hsteps]
  set s0 : St := ⟨t.code, [], 0, 0, 0, 0, [], none, none⟩
  have hs0 : s0T.run x = s0 := rfl
  obtain ⟨Sz, hSz⟩ : ∃ Sz, Sz = loopInBits.size (s0, List.replicate j cd) := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = 2 ^ Sz + S.K := ⟨_, rfl⟩
  have hloopSz : loopInBits.size (s0, List.replicate j cd) =
      2 * stBits.size s0 + 1 + (listBitEncoding ctxBits).size (List.replicate j cd) := prodBitEncoding_size _ _ _
  have hj : 1 ≤ j := by omega
  -- the parts of the input of the fold have at most `Sz` bits
  have hcdSz : ctxBits.size cd ≤ Sz := by
    have := elementSize_le_listBitEncodingSize ctxBits (List.mem_replicate.2 ⟨by omega, rfl⟩ :
      cd ∈ List.replicate j cd)
    omega
  have hcodeSz : LNB.size t.code ≤ Sz := by
    have : LNB.size t.code ≤ stBits.size s0 := by
      change _ ≤ stTBits.size s0.toT
      simp only [stTBits, prodBitEncoding_size, St.toT, s0]
      omega
    omega
  have hjSz : j ≤ Sz := by
    have := length_le_listBitEncodingSize ctxBits (List.replicate j cd)
    simp only [List.length_replicate] at this
    omega
  have hL : t.code.length ≤ Sz := (length_le_listBitEncodingSize natBitEncoding t.code).trans hcodeSz
  have hKM : S.K ≤ M := by rw [hMd]; exact Nat.le_add_left _ _
  have hPM : 2 ^ Sz ≤ M := by rw [hMd]; exact Nat.le_add_right _ _
  have hc : CtxBounded (S.fixed.ctx cd) M := by
    obtain ⟨hT, hD, hI⟩ := S.small
    have hsm := gTabsFrom_small S.Lt S.small ws [] (by simp)
    refine ⟨by have := S.two; omega, fun pr hpr => ?_, ?_, ?_, ?_, ?_, fun q => ?_⟩
    · obtain ⟨-, -, h3, h4⟩ := hsm pr hpr
      exact ⟨fun e he => (h3 e he).trans hKM, fun e he => (h4 e he).trans hKM⟩
    · exact ⟨fun e he => (hI.2.2.1 e he).trans hKM, fun e he => (hI.2.2.2 e he).trans hKM⟩
    · exact S.unit_le.trans hKM
    · exact fun a b => (S.copy_le a b).trans hKM
    · exact fun k => (S.dec_le k).trans hKM
    · change (SymPlGH.Record.Direct.wordNodeCode (nodeAt ws q)).2.1 ≤ M ∧
        (SymPlGH.Record.Direct.wordNodeCode (nodeAt ws q)).2.2 ≤ M
      unfold nodeAt
      rw [List.getD_eq_getElem?_getD]
      rcases e : ws[q]? with _ | w
      · simp [SymPlGH.Record.Direct.wordNodeCode]
      · obtain ⟨h1, h2⟩ := wordNode_fields_size w
        have hw := elementSize_le_listBitEncodingSize wordNodeBits (List.mem_of_getElem? e)
        have hws : programBits.size ws ≤ ctxBits.size cd := by
          simp only [ctxBits, prodBitEncoding_size, cd]; omega
        change wordNodeBits.size w ≤ programBits.size ws at hw
        simp only [Option.getD_some]
        exact ⟨(le_two_pow_of_size (h1.trans (hw.trans (hws.trans hcdSz)))).trans hPM,
          (le_two_pow_of_size (h2.trans (hw.trans (hws.trans hcdSz)))).trans hPM⟩
  have hg : Good M t.code.length 0 s0 := by
    refine ⟨fun e he => ?_, by simp [s0], by simp [s0], by simp [s0], by simp [s0], by simp [s0], by simp [s0],
      by simp [s0], by simp [s0], by simp [s0], by simp [s0]⟩
    have := elementSize_le_listBitEncodingSize natBitEncoding he
    change NB.size e ≤ LNB.size t.code at this
    exact (le_two_pow_of_size (this.trans hcodeSz)).trans hPM
  have hb : 100 * (t.code.length + j + 1) * (Nat.size M + 1) ≤ S.capL * (Sz + 1) ^ 3 := by
    have hM := size_two_pow_add Sz S.K
    rw [← hMd] at hM
    have h1 : 100 * (t.code.length + j + 1) * (Nat.size M + 1) ≤ 100 * (2 * Sz + 1) * (Sz + Nat.size S.K + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 100 * (2 * Sz + 1) * (Sz + Nat.size S.K + 2) ≤ S.capL * (Sz + 1) ^ 3 := by
      simp only [Side.capL]
      have a1 : 2 * Sz + 1 ≤ 2 * (Sz + 1) := by omega
      have a2 : Sz + Nat.size S.K + 2 ≤ (Nat.size S.K + 3) * (Sz + 1) := by nlinarith
      have a3 : 100 * (2 * Sz + 1) * (Sz + Nat.size S.K + 2) ≤ 100 * (2 * (Sz + 1)) * ((Nat.size S.K + 3) * (Sz + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ a1) a2
      have a4 : 1 ≤ Sz + 1 := by omega
      have a5 : 100 * (2 * (Sz + 1)) * ((Nat.size S.K + 3) * (Sz + 1)) ≤ 400 * (Nat.size S.K + 3) * (Sz + 1) ^ 3 := by
        have : (Sz + 1) ^ 2 ≤ (Sz + 1) ^ 3 := Nat.pow_le_pow_right a4 (by norm_num)
        calc _ = 200 * (Nat.size S.K + 3) * (Sz + 1) ^ 2 := by ring
          _ ≤ 200 * (Nat.size S.K + 3) * (Sz + 1) ^ 3 := Nat.mul_le_mul_left _ this
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      omega
    omega
  rw [hSz] at hb
  have hloop := loopP_run S.fixed S.capL s0 cd j M t.code.length hc hg hb
  have hres := iterate_code (S.fixed.ctx cd) t j (by omega)
  have e : (treeTestP S).run x = S.outP.run (((loopP S.fixed S.capL).run
      (s0T.run x, (mapWithProgram stepsT (inProgram (cdT S))).run x)).res.getD 0) := by
    simp only [treeTestP, Program.comp_run, Function.comp_apply, resS_run, Program.fanout_run, optionGetD_run]
  rw [e, hs0, hent, hloop, hres]
  rfl

end TreeEval

end SymPlGH.Paper.Section14Record
