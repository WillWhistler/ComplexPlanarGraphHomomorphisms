module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTrDirP
public import SymPlGH.Evaluation.Odd.Record.TransportDeco
public import SymPlGH.Even.Direct.Route.RouteTransportStrip

/-!
# The probe entry of the bent transport of the walk as letter updates

Lemma 14.37 (the stored values over the program).

At a transport node of the walk, on an environment holding the tables of the pass of the stored values, the probe
entry of the bent transport at a column (`tbStripEntryP`) is the letter updates through the travelling word read from
the right, from the identity of the inner current at the selected letter of the bounded read, the far selections the
genuine dual of the node without its first letter and the dual selections the selected travelling word read from the
right (`tbStripEntryP_run_stripE`): the stored values of the nest of the segments (`nestVals_eq`) give the letter
updates on their words (`applyVal_nestSegs`, `flatten_stripWord_trSegs`, `flatten_stripFar_trSegs`,
`flatten_stripDual_trSegs`). It is the entry of the strip that the bent transport reads off (`bentStripE`) at the
selected word made of the far selections, the selected letter of the bounded read and the dual selections read from the
end (`tbStripEntryP_run_bentStripE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode Letter dualLetter eraseDecorated)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {Gl : List ℕ} {d : ℕ} {Pt : ProbeTables M hsize Λ val}
  {clP : Program ℕ (Fin R.letters) NB (finBitEncoding R.letters)}
  {trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB}
  {gateEP : Program (Letter × ℕ × R.Perms) Pt.LEntry (prodBitEncoding letterBits (prodBitEncoding NB permsBits))
    (plBits Pt LB)}
  {idEP : Program ((Σ a : Fin R.letters, Fin (R.readerCount a)) × R.Perms × Fin M.blocks) Pt.Entry
    (prodBitEncoding slotBits (prodBitEncoding permsBits (finBitEncoding M.blocks))) (peBits Pt LB)}
  {s₀ : Σ a : Fin R.letters, Fin (R.readerCount a)} {WG WI : ℕ}
  {P : DecoProgram} {D : DecoReading R} {tr : Letter → ℕ → ℕ}
  {gateE : Letter → ℕ → R.Perms → Pt.LEntry}
  {idE : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → Pt.Entry}
  {lens : List ℕ} {vals : List R.Perms} {Ks : ℕ}

/-- **The probe entry of the bent transport of the walk is the letter updates over the travelling word**
(Lemma 14.37): on an environment holding the decorated program and its reading, the slots of its words,
the tables of the sums of the currents along its nodes and the programs of the transports of currents, the gates and
the identities of one letter, at the key `(i, g, fb)` of the decorated input word of the frame and the selected letter
`m` of the bounded read, for gates and identities of bounded weights and a list of currents closed under the
transports and holding the last currents of the nodes. -/
theorem tbStripEntryP_run_stripE (x : LIn T Gl d) (hCx : x.1.2.1.1.1 = (P, lens, vals))
    (hFits : DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, x.1.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hnodes : ∀ i, i < P.length → ntAt x.1.2.1.1.2.2.1 i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ a N, N ∈ Gl → tr a N ∈ Gl) (hlast : ∀ a, a < P.length → ∀ b, lastCur (pw (eraseDecorated P) a b) ∈ Gl)
    (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    {i : ℕ} {g : R.Perms} {fb : Bool} (hkey : (tbKeyProgram T LB Gl d).run x = some (i, g, fb))
    {m : Σ a : Fin R.letters, Fin (R.readerCount a)} (hM : (tbMP T LB Gl d clP s₀).run x = [m])
    (col : Fin M.blocks) :
    (tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI col).run x =
      stripE tr Pt gateE idE (fun c₁ => idE m 1 c₁) 1 ((pw (eraseDecorated P) i (!fb)).dropLast).reverse
        (lastCur (pw (eraseDecorated P) i (!fb))) (DecoSel.den P D (.ref i g (!fb))).tail
        ((DecoSel.den P D (.ref i g fb)).dropLast).reverse 1 col := by
  have hI : (tbIP T LB Gl d).run x = i := by simp [tbIP, hkey]
  have hBb : (tbBP T LB Gl d).run x = !fb := by simp [tbBP, hkey]
  have hHG : (tbHGP T LB Gl d).run x = g := by simp [tbHGP, tbGP, hkey]
  have hFits' : DCtx.Fits x.1.2.1.1.1 D := by rw [hCx]; exact hFits
  have hSl : ∀ j, x.1.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j) := hsl
  have hM1 : (tbM1Program T LB Gl d clP s₀).run x = m := by simp [tbM1Program, hM]
  have hSegs : (tbSegsProgram T LB Gl d).run x = trSegs P D i (!fb) g := by
    simp only [tbSegsProgram, Program.comp_run, Program.fanout_run, lC_run, hI, hHG, hBb, constant_run]
    rw [trSegsProgram_run D _ hFits', hCx]
  have hN : i < P.length → (tbNP T LB Gl d).run x = lastCur (pw (eraseDecorated P) i (!fb)) := by
    intro hi
    have e : lastCurOfTab (ntAt x.1.2.1.1.2.2.1 i) (!fb) = lastCur (pw (eraseDecorated P) i (!fb)) := by
      rw [lastCur_pw tr D P i (!fb), hnodes i hi]
      cases (!fb) <;> rfl
    simp only [tbNP, ifProgram_run, hBb, lRI_run, ntAtProgram_run, lastCurProgram_run, hI]
    cases fb <;> simpa using e
  have hTabs : (tbTabsProgram T LB Gl d Pt trProgram gateEP idEP WG WI).run x =
      stripTabs Pt P D tr (fun x => dualLetter x) id id gateE idE 1 Gl P.length := by
    simp only [tbTabsProgram, Program.comp_run, Program.fanout_run, lC_run, lSl_run, projectFirst_run]
    have e := stripPassProgram_run (PT := Pt) (LB := LB) (eα := letterBits) (eπ := NB) (ports := Gl) (tC := 1)
      (nextPortP := trProgram) (wlP := dualLetterProgram) (sFP := Program.identity slotBits) (sDP := Program.identity slotBits)
      (gateEP := gateEP) (idEP := idEP) (WG := WG) (WI := WI) (nextPort := tr) (wl := fun x => dualLetter x)
      (sF := id) (sD := id) (gateE := gateE) (idE := idE) htrP hgate hid (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      hG hGw hIw D hks (x.1.2.1.1.1, x.1.2.1.1.2.1) hFits' (by rw [hCx]; exact hSl)
    rw [e, hCx]
  have hNest : (tbNestProgram T LB Gl d Pt trProgram gateEP idEP WG WI).run x col =
      nestSegs Pt P D tr gateE idE (trSegs P D i (!fb) g).reverse (lastCur (pw (eraseDecorated P) i (!fb))) col := by
    simp only [tbNestProgram, Program.comp_run, Program.fanout_run, hTabs, reverseFramedList_run, hSegs]
    rw [nestPortsProgram_run, nestValsProgram_run]
    by_cases hi : i < P.length
    · rw [hN hi]
      exact nestVals_eq Pt P D tr gateE idE Gl hG _
        (fun k hk => trSegs_lt_length P D i (!fb) _ k (List.mem_reverse.mp hk)) _ (hlast i hi (!fb)) col
    · have e : trSegs P D i (!fb) g = [] := by
        rw [trSegs, show P.node i = .empty from List.getD_eq_default _ _ (by omega)]
      rw [e]
      rfl
  rw [tbStripEntryProgram_run, hNest, hM1]
  simp only [hid]
  rw [applyVal_nestSegs, flatten_stripWord_trSegs, flatten_stripFar_trSegs, flatten_stripDual_trSegs, Bool.not_not]

omit [CommGroup Λ] in
/-- The entry of the bent strip at a selected word made of far selections of the length of the travelling word, a
selected letter and dual selections is the letter updates at those selections. -/
theorem bentStripE_append {Λ' : Type} [CommGroup Λ'] {val' : Λ' →* L.Kˣ} (P' : ProbeTables M hsize Λ' val')
    (gateE' : Letter → ℕ → R.Perms → P'.LEntry)
    (idE' : (Σ a : Fin R.letters, Fin (R.readerCount a)) → R.Perms → Fin M.blocks → P'.Entry)
    (Y : SymPlGH.Record.Direct.Word) (N : ℕ) (ν rest : SelWord R) (m : Σ a : Fin R.letters, Fin (R.readerCount a))
    (hν : ν.length = Y.length) (col : Fin M.blocks) :
    bentStripE tr P' gateE' idE' Y N (ν ++ m :: rest) col =
      stripE tr P' gateE' idE' (fun c₁ => idE' m 1 c₁) 1 Y.reverse N ν rest.reverse 1 col := by
  unfold bentStripE
  rw [List.drop_append_of_le_length (by rw [hν]), List.drop_of_length_le (by rw [hν]), List.nil_append,
    List.take_append_of_le_length (by rw [hν]), List.take_of_length_le (by rw [hν]),
    show Y.length + 1 = ν.length + 1 by rw [hν], ← List.drop_drop, List.drop_left]
  rfl

/-- **The probe entry of the bent transport of the walk is the entry of the bent strip** (Lemma 14.37) at the
selected word of the genuine dual of the node without its first letter, the selected letter of the bounded read and the
selected travelling word, when the dual selection has the length of the travelling word. -/
theorem tbStripEntryP_run_bentStripE (x : LIn T Gl d) (hCx : x.1.2.1.1.1 = (P, lens, vals))
    (hFits : DCtx.Fits (P, lens, vals) D)
    (hsl : ∀ j, x.1.2.1.1.2.1.getD j emptySlots = wordSlots Ks D (P.word j)) (hks : 1 ≤ Ks)
    (hnodes : ∀ i, i < P.length → ntAt x.1.2.1.1.2.2.1 i = sumTab Gl (wordSum tr D (P.word i)))
    (hG : ∀ a N, N ∈ Gl → tr a N ∈ Gl) (hlast : ∀ a, a < P.length → ∀ b, lastCur (pw (eraseDecorated P) a b) ∈ Gl)
    (htrP : ∀ a N, trProgram.run (a, N) = tr a N)
    (hgate : ∀ a N h, gateEP.run (a, N, h) = gateE a N h) (hid : ∀ s t c, idEP.run (s, t, c) = idE s t c)
    (hGw : ∀ a N h, Pt.plw LB.wt (gateE a N h) ≤ WG) (hIw : ∀ s t c, Pt.pew LB.wt (idE s t c) ≤ WI)
    {i : ℕ} {g : R.Perms} {fb : Bool} (hkey : (tbKeyProgram T LB Gl d).run x = some (i, g, fb))
    {m : Σ a : Fin R.letters, Fin (R.readerCount a)} (hM : (tbMP T LB Gl d clP s₀).run x = [m])
    (hlen : (DecoSel.den P D (.ref i g (!fb))).tail.length = ((pw (eraseDecorated P) i (!fb)).dropLast).length)
    (col : Fin M.blocks) :
    (tbStripEntryP T LB Gl d Pt clP trProgram gateEP idEP s₀ WG WI col).run x =
      bentStripE tr Pt gateE idE (pw (eraseDecorated P) i (!fb)).dropLast (lastCur (pw (eraseDecorated P) i (!fb)))
        ((DecoSel.den P D (.ref i g (!fb))).tail ++ m :: (DecoSel.den P D (.ref i g fb)).dropLast) col := by
  rw [tbStripEntryP_run_stripE x hCx hFits hsl hks hnodes hG hlast htrP hgate hid hGw hIw hkey hM col,
    bentStripE_append Pt gateE idE _ _ _ _ m hlen col]

end SymPlGH.Evaluation.Odd.Record.EvenProg
