module

public import SymPlGH.Paper.Section14RecordPlusEntryValueProgramsRibbonP

/-!
# The tables of the ribbons as programs (Section 14.10, Lemma 14.47; Lemma 14.37)

The value of the ribbon of a node (`ribAtC`), one pass over the flattened nodes (`ribLayerC`) and the tables at fuel
`f` (`ribTableC`) are programs (`ribAtP`, `ribLayerP`, `ribTableP`); the pass keeps the table of the length of the
flattened nodes, so it grows by a bounded multiple of the context. At a record they are the tables of the ribbons
(`ribTableP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  subP subP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens natProgram natProgram_run mapWithProgram mapWithProgram_run inProgram inProgram_run entProgram entProgram_run takeP
  takeP_run lengthProgram lengthProgram_run idxsProgram idxsProgram_run)

/-- The last entry of a list of pairs, its second part, or `1`. -/
def lastSndP {I V : Type} {eI : BitEncoding I} [Group V] [Fintype V]
    (l : Program I (List (V × V)) eI (listBitEncoding (prodBitEncoding (valB V) (valB V)))) : Program I V eI (valB V) :=
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ 1) ((projectSecond _ _).comp (getDP (subP (lengthProgram l) (natProgram 1)) l (1, 1)))

theorem lastSndP_run {I V : Type} {eI : BitEncoding I} [Group V] [Fintype V]
    (l : Program I (List (V × V)) eI (listBitEncoding (prodBitEncoding (valB V) (valB V)))) (i : I) :
    (lastSndP l).run i = ((l.run i).getLast?.map Prod.snd).getD 1 := by
  simp only [lastSndP, ifProgram_run, isNatProgram_run, lengthProgram_run, constant_run, Program.comp_run, projectSecond_run, getDP_run,
    subP_run, natProgram_run]
  rcases List.eq_nil_or_concat (l.run i) with h | ⟨L, b, h⟩
  · simp [h]
  · rw [h]; simp [List.getD_eq_getElem]

section Layers

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {RT : RecordDatum P.L} {G : Type} [Group G] [Fintype G]
  (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (P.X.letterOf x).val)

local notation "VG" => RT.Perms ⋊[actHom hτ.act hτ.mul] G

/-- The encoding of the contexts of the values. -/
abbrev rcB (G V : Type) [Fintype G] [Fintype V] : BitEncoding (SVC G V × CCtx) := prodBitEncoding (svcB G V) CCtxB

/-- **One pass over the flattened nodes** (as many as the context has words, at most). -/
def ribLayerC (cx : SVC G VG) (cc : CCtx) (tab : List VG) : List VG :=
  (List.range (min cc.2.2.1 cc.1.length)).map (ribAtC TL hτ cx cc tab)

/-- **The table of the ribbons at fuel `f`**, from the contexts. -/
def ribTableC (cx : SVC G VG) (cc : CCtx) (f : ℕ) : List VG :=
  (ribLayerC TL hτ cx cc)^[f] ((List.range (min cc.2.2.1 cc.1.length)).map fun _ => 1)

theorem ribTableC_eq (r : Record) (y : List (Fin d)) (f : ℕ) :
    ribTableC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r) f =
      ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) f := by
  have hm : min (Record.cctx Cat K r).2.2.1 (Record.cctx Cat K r).1.length = Cat.n0 r.program :=
    Nat.min_eq_left (n0_le_tws Cat K r)
  unfold ribTableC ribTable
  rw [hm]
  congr 1
  funext tab
  unfold ribLayerC ribLayer
  rw [hm]
  apply List.map_congr_left
  intro X _
  exact ribAtC_eq Cat K TL hτ code r y tab X

/-- **The value of the ribbon of a node**, as a program. -/
def ribAtP : Program ((ℕ × List VG) × (SVC G VG × CCtx)) VG
    (prodBitEncoding (prodBitEncoding NB (listBitEncoding (valB VG))) (rcB G VG)) (valB VG) :=
  lastSndP (scanP TL hτ letterP letter_run)

theorem ribAtP_run (r : Record) (y : List (Fin d)) (cc : CCtx) (tab : List VG) (X : ℕ) :
    (ribAtP TL hτ letterP letter_run).run ((X, tab), (Record.valCtx Cat K TL hτ code r y, cc)) =
      ribAtC TL hτ (Record.valCtx Cat K TL hτ code r y) cc tab X := by
  rw [ribAtP, lastSndP_run, scanP_run Cat K TL hτ code letterP letter_run]
  rfl

/-- **One pass over the flattened nodes**, as a program on the table and the contexts. -/
def ribLayerP : Program (List VG × (SVC G VG × CCtx)) (List VG)
    (prodBitEncoding (listBitEncoding (valB VG)) (rcB G VG)) (listBitEncoding (valB VG)) :=
  let tab : Program _ (List VG) _ _ := projectFirst _ _
  let cx : Program _ (SVC G VG × CCtx) _ (rcB G VG) := projectSecond _ _
  let cc : Program _ CCtx _ CCtxB := (projectSecond _ _).comp cx
  let ws : Program _ WordProgram _ (listBitEncoding wordNodeBits) := (projectFirst _ _).comp cc
  let n0 : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cc))
  mapWithProgram ((idxsProgram wordNodeBits).comp (takeP n0 ws))
    ((ribAtP TL hτ letterP letter_run).comp (((entProgram _).fanout (inProgram tab)).fanout (inProgram cx)))

theorem ribLayerP_run (r : Record) (y : List (Fin d)) (cc : CCtx) (tab : List VG) :
    (ribLayerP TL hτ letterP letter_run).run (tab, (Record.valCtx Cat K TL hτ code r y, cc)) =
      ribLayerC TL hτ (Record.valCtx Cat K TL hτ code r y) cc tab := by
  simp only [ribLayerP, mapWithProgram_run, Program.comp_run, Program.fanout_run, idxsProgram_run, takeP_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, List.length_take, ribAtP_run Cat K TL hτ code letterP letter_run]
  rfl

theorem ribLayerP_size (s : List VG) (x : SVC G VG × CCtx) :
    (listBitEncoding (valB VG)).size ((ribLayerP TL hτ letterP letter_run).run (s, x)) ≤
      (listBitEncoding (valB VG)).size s + (2 * (valC VG + 1)) * (rcB G VG).size x + 2 := by
  have hb := listBitEncoding_size_le (valB VG) ((ribLayerP TL hτ letterP letter_run).run (s, x)) (valC VG)
    (fun v _ => finTypeBits_size_le _ v)
  have hl : ((ribLayerP TL hτ letterP letter_run).run (s, x)).length ≤ x.2.1.length := by
    simp only [ribLayerP, mapWithProgram_run, Program.comp_run, Program.fanout_run, idxsProgram_run, takeP_run, projectFirst_run,
      projectSecond_run, List.length_map, List.length_range, List.length_take]
    omega
  have hw := length_le_listBitEncodingSize wordNodeBits x.2.1
  obtain ⟨svc, ws, rest⟩ := x
  have hx : (rcB G VG).size (svc, ws, rest) = 2 * (svcB G VG).size svc + 1 +
      (2 * (listBitEncoding wordNodeBits).size ws + 1 + (prodBitEncoding (listBitEncoding NB)
        (prodBitEncoding NB TB)).size rest) := by
    simp only [rcB, CCtxB, programBits, prodBitEncoding_size]
  simp only at hl hw
  rw [hx]
  nlinarith

theorem foldl_map_constV {α β γ : Type} (g : α → γ → α) (x : γ) : ∀ (l : List β) (a : α),
    (l.map fun _ => x).foldl g a = (fun s => g s x)^[l.length] a
  | [], _ => rfl
  | _ :: l, a => by
      rw [List.map_cons, List.foldl_cons, foldl_map_constV g x l, List.length_cons, Function.iterate_succ_apply]

/-- **The table of the ribbons at fuel `n0` (or `n0 + 1`)**, as a program on the contexts. -/
def ribTableP (extra : Bool) : Program (SVC G VG × CCtx) (List VG) (rcB G VG) (listBitEncoding (valB VG)) :=
  let cc : Program _ CCtx _ CCtxB := projectSecond _ _
  let ws : Program _ WordProgram _ (listBitEncoding wordNodeBits) := (projectFirst _ _).comp cc
  let n0 : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp cc))
  let idxs : Program _ (List ℕ) _ (listBitEncoding NB) := (idxsProgram wordNodeBits).comp (takeP n0 ws)
  let init : Program _ (List VG) _ (listBitEncoding (valB VG)) := mapWithProgram idxs (constant _ _ 1)
  let fuel : Program _ (List ℕ) _ (listBitEncoding NB) := if extra then appP idxs (singleProgram (natProgram 0)) else idxs
  (linFold (listBitEncoding (valB VG)) (rcB G VG) (ribLayerP TL hτ letterP letter_run) _ _
    (ribLayerP_size TL hτ letterP letter_run)).comp (init.fanout (mapWithProgram fuel (inProgram (Program.identity _))))

theorem ribTableP_run (r : Record) (y : List (Fin d)) (extra : Bool) :
    (ribTableP TL hτ letterP letter_run extra).run (Record.valCtx Cat K TL hτ code r y, Record.cctx Cat K r) =
      ribTable Cat K r (Record.stepVal Cat K TL hτ code r y) (Cat.n0 r.program + if extra then 1 else 0) := by
  have hm : min (Record.cctx Cat K r).2.2.1 (Record.cctx Cat K r).1.length = Cat.n0 r.program :=
    Nat.min_eq_left (n0_le_tws Cat K r)
  rw [← ribTableC_eq Cat K TL hτ code r y]
  unfold ribTableP
  have hL : (fun s => (ribLayerP TL hτ letterP letter_run).run (s, (Record.valCtx Cat K TL hτ code r y,
      Record.cctx Cat K r))) = ribLayerC TL hτ (Record.valCtx Cat K TL hτ code r y) (Record.cctx Cat K r) :=
    funext fun s => ribLayerP_run Cat K TL hτ code letterP letter_run r y _ s
  have hlen : (List.take (Record.cctx Cat K r).2.2.1 (Record.cctx Cat K r).1).length = Cat.n0 r.program := by
    rw [List.length_take]; exact hm
  unfold ribTableC
  cases extra
  · simp only [Bool.false_eq_true, ite_false, Program.comp_run, Program.fanout_run, linFold_run,
      mapWithProgram_run, constant_run, inProgram_run, Program.identity_run, idxsProgram_run, takeP_run, projectFirst_run,
      projectSecond_run]
    rw [foldl_map_constV, hL, hlen, hm]
    simp
  · simp only [ite_true, Program.comp_run, Program.fanout_run, linFold_run,
      mapWithProgram_run, constant_run, inProgram_run, Program.identity_run, idxsProgram_run, takeP_run, projectFirst_run,
      projectSecond_run, appP_run, singleProgram_run]
    rw [foldl_map_constV, hL, hlen, hm]
    simp

end Layers

end SymPlGH.Paper.Section14Record
