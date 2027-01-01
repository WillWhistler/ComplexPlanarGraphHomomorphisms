module

public import SymPlGH.Paper.Section44WithinBoundsNumbers
public import SymPlGH.Decision.Compile.Bal.Graded.CheckTest

/-!
# The printed rows 13 to 26 as a test

`rowsB n ℓ s lay g` decides `PrintedRows13to26 n ℓ s lay g` (`rowsB_iff`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded

/-- (VB2) as a test. -/
def vb2B (size count : ℕ) : Bool :=
  decide ((if size = 0 then 0 else count) ≤ size ^ 2) && (!decide (size = 0) || decide (count ≤ 1))

theorem vb2B_iff (size count : ℕ) : vb2B size count = true ↔ vb2Slots size count := by
  unfold vb2B vb2Slots
  by_cases h : size = 0 <;> simp [h]

/-- The test of the recorded dimension of the wrap number `i`. -/
def wrapDimB (s : Shape) (g : GPart) (i : ℕ) : Bool :=
  (wrapDimIds s g i).all (fun e => memE e s.extra) && vb2B (wrapDim s g i) (g.wraps.getD i default).2.2.length &&
    decide (wrapDim s g i ≤ wrapSize s g (g.wraps.getD i default))

/-- **(VB2) at the recorded dimensions of the conjugates** as a test. -/
def wrapDimsB (s : Shape) (g : GPart) : Bool :=
  decide (g.wraps.length ≤ s.mats.length) && (List.range g.wraps.length).all (wrapDimB s g)

theorem wrapDimsB_iff (s : Shape) (g : GPart) : wrapDimsB s g = true ↔ WrapDimsVB2 s g := by
  unfold wrapDimsB wrapDimB WrapDimsVB2
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    refine ⟨h.1, fun i hi => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.2 i hi
    exact And.intro (fun e he => by simpa [memE] using h1 e he) (And.intro ((vb2B_iff _ _).1 h2) h3)
  · rintro ⟨h1, h2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨h1, fun i hi => ?_⟩
    obtain ⟨k1, k2, k3⟩ := h2 i hi
    exact ⟨⟨fun e he => by simpa [memE] using k1 e he, (vb2B_iff _ _).2 k2⟩, k3⟩

/-- The sum `Σ_{j ≤ λ} (2 d)^j` of (VB4), as a list sum. -/
def vb4Sum (d lam : ℕ) : ℕ := ((List.range (lam + 1)).map fun j => (2 * d) ^ j).sum

theorem vb4Sum_eq (d lam : ℕ) : vb4Sum d lam = ∑ j ∈ Finset.range (lam + 1), (2 * d) ^ j := by
  unfold vb4Sum
  induction lam with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ _ (k + 1)]
    simp

/-- **The printed rows 13 to 26 as a test**, at the length `L` of row 26b. -/
def rowsBL (n ℓ L : ℕ) (s : Shape) (lay : Cols.ColsLayout) (g : GPart) : Bool :=
  decide (s.kdim ≤ nuNum n) && decide (g.brg.length ≤ nuNum n) && decide (s.nrem ≤ nRem n) &&
  (List.range s.nrem).all (fun l => decide (s.dim (s.nsym + l) ≤ dRem n)) && decide (s.nsym ≤ 2) &&
  (List.range s.nsym).all (fun i => decide (s.dim i ≤ dEx n)) &&
  s.eblocks.all (fun row => row.all fun blk => blk.all fun t => decide (wires t.2.1 ≤ nCmp n)) &&
  s.eblocks.all (fun row => row.all fun blk => decide (blk.length ≤ 2 ^ (2 * nPrime n))) &&
  decide (lay.2.1.tail.length ≤ nRep n ℓ) && decide (g.fac.length ≤ nuNum n ^ 2) &&
  g.fac.all (fun o => decide (o ≤ lCut n ℓ ^ (nuNum n ^ 2))) &&
  g.wraps.all (fun wr => wr.2.2.all fun sm => decide (sm.1.length ≤ lCj n ℓ)) &&
  g.ans.all (fun a => decide (gradeLen a ≤ lGw n ℓ)) &&
  g.rules.all (fun r => (presWords r.2.1).all fun w => decide (w.length ≤ lRel n ℓ)) &&
  g.ans.all (fun a => (presWords a.2.2.1).all fun w => decide (w.length ≤ lRel n ℓ)) &&
  (fixMems s g).all (fun m => decide (memWiresOf m ≤ lFix n ℓ)) &&
  (decMems s g lay).all (fun m => decide (memWiresOf m ≤ lFix n ℓ)) &&
  (genMems s g).all (fun m => decide (memWiresOf m ≤ lCj n ℓ * (L + 2 * nCmp n + 6))) &&
  decide (s.bmaps.length ≤ nRk n) && s.bmaps.all (fun b => decide (wires b.2.2.1 ≤ L)) &&
  s.symGens.all (fun t => decide (wires t.1 + wires t.2.1 ≤ L)) &&
  decide ((s.symGens.drop 2).length ≤ s.kdim * vb4Sum (exDimOf s) (L)) &&
  wrapDimsB s g &&
  g.rules.all (fun r => vb2B (presSize s g r.2.1) r.2.1.2.length) &&
  g.ans.all (fun a => vb2B (presSize s g a.2.2.1) a.2.2.1.2.length)

/-- **The printed rows 13 to 26 as a test.** -/
def rowsB (n ℓ : ℕ) (s : Shape) (lay : Cols.ColsLayout) (g : GPart) : Bool :=
  rowsBL n ℓ (lenListed n ℓ) s lay g

theorem rowsB_iff (n ℓ : ℕ) (s : Shape) (lay : Cols.ColsLayout) (g : GPart) :
    rowsB n ℓ s lay g = true ↔ PrintedRows13to26 n ℓ s lay g := by
  simp only [rowsB, rowsBL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, vb2B_iff,
    vb4Sum_eq, wrapDimsB_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩,
      h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ⟨h16, h17, h18⟩, h19, h20, h21,
      h22, h23, h24, h25⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.kdim_le, h.components_le⟩, h.nrem_le⟩, h.remDim_le⟩, h.nsym_le⟩,
      h.exDim_le⟩, h.cmp_le⟩, h.cmpTerms_le⟩, h.reps_le⟩, h.factors_le⟩, h.order_le⟩, h.conj_le⟩,
      h.gradeWord_le⟩, h.rel_le⟩, h.carried_le⟩, h.mem_le.fix_le⟩, h.mem_le.dec_le⟩, h.mem_le.gen_le⟩,
      h.listed_le⟩, h.listedLen_le⟩, h.furtherLen_le⟩, h.further_le⟩, h.wrapDims⟩, h.ruleTerms_le⟩,
      h.ansTerms_le⟩


/-! ### The number of wires of a token list is primitive recursive -/

/-- One step of the reading of postfix word tokens, keeping only the numbers of letters of the words. -/
def wstepN : Option (List ℕ) → ℕ → Option (List ℕ)
  | some st, 0 => some (0 :: st)
  | some (v :: u :: st), 1 => some ((u + v) :: st)
  | some st, _ + 2 => some (1 :: st)
  | _, _ => none

theorem foldl_wstepN : ∀ (l : List ℕ) (st : Option (List (SymPlGH.Decision.Spaces.Word ℕ))),
    l.foldl wstepN (st.map (List.map SymPlGH.Decision.Spaces.Fibres.wlen)) =
      (l.foldl wstep st).map (List.map SymPlGH.Decision.Spaces.Fibres.wlen)
  | [], _ => rfl
  | c :: l, st => by
    simp only [List.foldl_cons]
    rw [← foldl_wstepN l (wstep st c)]
    congr 1
    rcases st with _ | st
    · rcases c with _ | _ | c <;> rfl
    · rcases c with _ | _ | c
      · rfl
      · rcases st with _ | ⟨v, _ | ⟨u, st⟩⟩ <;> rfl
      · rfl

/-- The number of wires of a token list, read on numbers. -/
def wiresN (l : List ℕ) : ℕ :=
  match l.foldl wstepN (some []) with
  | some [n] => n
  | _ => 0

theorem wires_eq_wiresN (l : List ℕ) : wires l = wiresN l := by
  have h := foldl_wstepN l (some [])
  simp only [Option.map_some, List.map_nil] at h
  unfold wires wiresN decW
  rw [h]
  rcases l.foldl wstep (some []) with _ | ⟨⟩ | ⟨w, ⟨⟩ | ⟨v, st⟩⟩ <;> rfl

theorem wstepN_primrec : Primrec₂ wstepN := by
  have e : ∀ (o : Option (List ℕ)) (c : ℕ), wstepN o c =
      o.bind fun st => if c = 0 then some (0 :: st) else if c = 1 then
        (if 2 ≤ st.length then some ((st.getD 1 0 + st.getD 0 0) :: st.drop 2) else none) else some (1 :: st) := by
    intro o c
    rcases o with _ | st
    · rcases c with _ | _ | c <;> rfl
    · rcases c with _ | _ | c
      · rfl
      · rcases st with _ | ⟨v, _ | ⟨u, st⟩⟩ <;> simp [wstepN]
      · simp [wstepN]
  have hb : Primrec₂ fun (p : Option (List ℕ) × ℕ) (st : List ℕ) => if p.2 = 0 then some (0 :: st) else
      if p.2 = 1 then (if 2 ≤ st.length then some ((st.getD 1 0 + st.getD 0 0) :: st.drop 2) else none)
      else some (1 :: st) := by
    have hc : Primrec fun x : (Option (List ℕ) × ℕ) × List ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
    have hs : Primrec fun x : (Option (List ℕ) × ℕ) × List ℕ => x.2 := Primrec.snd
    refine Primrec.ite (Primrec.eq.comp hc (Primrec.const 0))
      (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const 0) hs))
      (Primrec.ite (Primrec.eq.comp hc (Primrec.const 1))
        (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp hs))
          (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.nat_add.comp
            (Primrec.list_getD 0 |>.comp hs (Primrec.const 1)) (Primrec.list_getD 0 |>.comp hs (Primrec.const 0)))
            (Primrec.list_drop.comp (Primrec.const 2) hs))) (Primrec.const none))
        (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.const 1) hs)))
  exact (Primrec.option_bind Primrec.fst hb).of_eq fun p => (e p.1 p.2).symm

theorem wiresN_primrec : Primrec wiresN := by
  have hf : Primrec fun l : List ℕ => l.foldl wstepN (some []) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some [])) (wstepN_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  have e : ∀ o : Option (List ℕ), (match o with | some [n] => n | _ => 0) =
      o.elim 0 fun st => if st.length = 1 then st.getD 0 0 else 0 := by
    intro o; rcases o with _ | ⟨⟩ | ⟨n, ⟨⟩ | ⟨v, st⟩⟩ <;> simp
  have hg : Primrec fun o : Option (List ℕ) => o.elim 0 fun st => if st.length = 1 then st.getD 0 0 else 0 :=
    (Primrec.option_casesOn Primrec.id (Primrec.const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1))
        (Primrec.list_getD 0 |>.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)).to₂).of_eq
      fun o => by cases o <;> rfl
  exact (hg.comp hf).of_eq fun l => by unfold wiresN; exact (e _).symm

theorem wires_primrec : Primrec wires := wiresN_primrec.of_eq fun l => (wires_eq_wiresN l).symm


/-! ### The test is computable -/

section Comp

open Primrec

/-- The argument of the test: the integers `(n, ℓ)`, the shape with its grading part, and its layout. -/
abbrev RowArg := (ℕ × ℕ) × (Shape × GPart) × Cols.ColsLayout

variable {α : Type} [Primcodable α]

theorem pdle {f h : α → ℕ} (hf : Primrec f) (hh : Primrec h) : Primrec fun a => decide (f a ≤ h a) :=
  (Primrec.nat_le.comp hf hh).decide

theorem pdlt {f h : α → ℕ} (hf : Primrec f) (hh : Primrec h) : Primrec fun a => decide (f a < h a) :=
  (Primrec.nat_lt.comp hf hh).decide

theorem pr_shapeDim : Primrec₂ fun (s : Shape) (i : ℕ) => s.dim i :=
  ((list_getD 0).comp (Shape.dims_primrec.comp fst) snd).to₂

theorem pr_exDimOf : Primrec exDimOf :=
  (list_foldr (list_map (list_range.comp Shape.nsym_primrec) (pr_shapeDim.comp (fst) snd).to₂) (const 0)
    (Primrec.nat_max.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ => rfl

theorem pr_letterSize : Primrec fun x : (Shape × GPart) × ℕ => letterSize x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : (Shape × GPart) × ℕ => x.1.1 := fst.comp fst
  have hg : Primrec fun x : (Shape × GPart) × ℕ => x.1.2 := snd.comp fst
  have hc : Primrec fun x : (Shape × GPart) × ℕ => x.2 := snd
  exact (Primrec.ite (Primrec.nat_le.comp hc (list_length.comp (Shape.dims_primrec.comp hs)))
    (Shape.cdim_primrec.comp hs hc)
    (fst.comp ((list_getD (0, [], [])).comp (GPart.outer_primrec.comp hg)
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp hc (list_length.comp (Shape.dims_primrec.comp hs)))
        (const 1))))).of_eq fun _ => rfl

theorem pr_listSum : Primrec fun l : List ℕ => l.sum :=
  (list_foldr Primrec.id (const 0) (Primrec.nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun l => by
      show List.foldr (fun b s => b + s) 0 l = l.sum
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.foldr_cons, ih, List.sum_cons]

theorem pr_listProd : Primrec fun l : List ℕ => l.prod :=
  (list_foldr Primrec.id (const 1) (Primrec.nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun l => by
      show List.foldr (fun b s => b * s) 1 l = l.prod
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.foldr_cons, ih, List.prod_cons]

theorem pr_presSize : Primrec fun x : (Shape × GPart) × PresC => presSize x.1.1 x.1.2 x.2 :=
  (pr_listProd.comp (list_map (fst.comp snd) (pr_letterSize.comp (Primrec.pair (fst.comp fst) snd)).to₂)).of_eq
    fun _ => rfl

theorem pr_wrapSize : Primrec fun x : (Shape × GPart) × WrapC => wrapSize x.1.1 x.1.2 x.2 := by
  have hs : Primrec fun x : (Shape × GPart) × WrapC => x.1.1 := fst.comp fst
  have hg : Primrec fun x : (Shape × GPart) × WrapC => x.1.2 := snd.comp fst
  have hw : Primrec fun x : (Shape × GPart) × WrapC => x.2 := snd
  have hl : Primrec fun x : (Shape × GPart) × WrapC =>
      x.1.2.lets.getD x.2.1 ((0, false), (0, 0), (0, 0, 0), 0) :=
    (list_getD _).comp (GPart.lets_primrec.comp hg) (fst.comp hw)
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (pr_letterSize.comp (Primrec.pair fst (fst.comp (fst.comp (snd.comp hl)))))
    (Shape.cdim_primrec.comp hs (fst.comp (snd.comp hw))))
    (pr_letterSize.comp (Primrec.pair fst (snd.comp (fst.comp (snd.comp hl)))))).of_eq fun _ => rfl

theorem pr_gradeLen : Primrec gradeLen :=
  (SymPlGH.Paper.PrintedRows.pr_listSum.comp (list_map (fst.comp snd) (pr_natAbsI.comp snd).to₂)).of_eq
    fun _ => rfl

theorem fixMems_eq (s : Shape) (g : GPart) :
    fixMems s g = reqMems (s.withCats []) g ++ g.ans.flatMap (ansMems (ltabOf s g) g.lets g.wraps g.fac) := by
  simp only [fixMems, reqMems, List.append_assoc]
  rfl

theorem pr_fixMems : Primrec₂ fixMems := by
  have hs : Primrec fun x : Shape × GPart => x.1 := fst
  have hg : Primrec fun x : Shape × GPart => x.2 := snd
  have h1 : Primrec fun x : Shape × GPart => reqMems (x.1.withCats []) x.2 :=
    pr_reqMems.comp (withCats_primrec.comp hs (const [])) hg
  have h2 : Primrec₂ fun (x : Shape × GPart) (a : AnsC) => ansMems (ltabOf x.1 x.2) x.2.lets x.2.wraps x.2.fac a :=
    (pr_ansMems.comp (Primrec.pair (Primrec.pair (pr_ltabOf.comp (hs.comp fst) (hg.comp fst))
      (Primrec.pair (GPart.lets_primrec.comp (hg.comp fst)) (GPart.wraps_primrec.comp (hg.comp fst))))
      (Primrec.pair (GPart.fac_primrec.comp (hg.comp fst)) snd)) :).to₂
  exact (list_append.comp h1 (list_flatMap (GPart.ans_primrec.comp hg) h2)).to₂.of_eq fun s g => (fixMems_eq s g).symm

theorem pr_decMems : Primrec fun x : (Shape × GPart) × Cols.ColsLayout => decMems x.1.1 x.1.2 x.2 :=
  (list_flatMap ansTestsAll_primrec (fst.comp snd).to₂).of_eq fun _ => rfl

theorem pr_genMems : Primrec₂ genMems := by
  have hs : Primrec fun x : Shape × GPart => x.1 := fst
  have hg : Primrec fun x : Shape × GPart => x.2 := snd
  have inner : Primrec₂ fun (y : (Shape × GPart) × ℕ) (e : List ℕ × List ℕ × ℕ) =>
      memsOf (wpj (ltabOf y.1.1 y.1.2) (y.1.2.lets.getD y.2 default) y.1.2.wraps y.2 e.1)
        (wpj (ltabOf y.1.1 y.1.2) (y.1.2.lets.getD y.2 default) y.1.2.wraps y.2 e.2.1)
        (fmT (ltabOf y.1.1 y.1.2) (y.1.2.lets.getD y.2 default) (LTab.tslot e.1 e.2.1 e.2.2)) := by
    have V : Primrec fun z : ((Shape × GPart) × ℕ) × (List ℕ × List ℕ × ℕ) => ltabOf z.1.1.1 z.1.1.2 :=
      pr_ltabOf.comp (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
    have ℓ : Primrec fun z : ((Shape × GPart) × ℕ) × (List ℕ × List ℕ × ℕ) => z.1.1.2.lets.getD z.1.2 default :=
      (list_getD default).comp (GPart.lets_primrec.comp (snd.comp (fst.comp fst))) (snd.comp fst)
    have W : Primrec fun z : ((Shape × GPart) × ℕ) × (List ℕ × List ℕ × ℕ) => z.1.1.2.wraps :=
      GPart.wraps_primrec.comp (snd.comp (fst.comp fst))
    have li : Primrec fun z : ((Shape × GPart) × ℕ) × (List ℕ × List ℕ × ℕ) => z.1.2 := snd.comp fst
    exact (c_memsOf (c_wpj V ℓ W li (fst.comp snd)) (c_wpj V ℓ W li (fst.comp (snd.comp snd)))
      (c_fmT V ℓ (pr_tslot.comp snd))).to₂
  have outer : Primrec₂ fun (x : Shape × GPart) (li : ℕ) => x.1.catGens.flatMap fun e =>
      memsOf (wpj (ltabOf x.1 x.2) (x.2.lets.getD li default) x.2.wraps li e.1)
        (wpj (ltabOf x.1 x.2) (x.2.lets.getD li default) x.2.wraps li e.2.1)
        (fmT (ltabOf x.1 x.2) (x.2.lets.getD li default) (LTab.tslot e.1 e.2.1 e.2.2)) :=
    (list_flatMap (Shape.catGens_primrec.comp (hs.comp fst)) inner).to₂
  exact (list_flatMap (list_range.comp (list_length.comp (GPart.lets_primrec.comp hg))) outer).to₂.of_eq
    fun _ _ => rfl

theorem pr_vb2B : Primrec₂ vb2B :=
  (Primrec.and.comp (pdle (Primrec.ite (Primrec.eq.comp fst (const 0)) (const 0) snd)
      (Primrec.nat_pow.comp fst (const 2)))
    (Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp fst (const 0)).decide) (pdle snd (const 1)))).to₂.of_eq
    fun _ _ => rfl

/-- The identities of the recorded dimension of a wrap are computed primitively recursively. -/
theorem pr_wrapDimIds : Primrec fun y : (Shape × GPart) × ℕ => wrapDimIds y.1.1 y.1.2 y.2 := by
  have hs : Primrec fun y : (Shape × GPart) × ℕ => y.1.1 := fst.comp fst
  have hg : Primrec fun y : (Shape × GPart) × ℕ => y.1.2 := snd.comp fst
  have hW : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.wraps := GPart.wraps_primrec.comp hg
  have hk : Primrec fun y : (Shape × GPart) × ℕ => wrapDimSlot y.1.1 y.1.2 y.2 :=
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (list_length.comp (Shape.mats_primrec.comp hs))
      (list_length.comp hW)) snd).of_eq fun _ => rfl
  have hM : Primrec fun y : (Shape × GPart) × ℕ => wrapDim y.1.1 y.1.2 y.2 :=
    (fst.comp (snd.comp ((list_getD (0, 0, none)).comp (Shape.mats_primrec.comp hs) hk))).of_eq fun _ => rfl
  have hwr : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.wraps.getD y.2 default := (list_getD default).comp hW snd
  have hlet : Primrec fun y : (Shape × GPart) × ℕ =>
      y.1.2.lets.getD (y.1.2.wraps.getD y.2 default).1 ((0, false), (0, 0), (0, 0, 0), 0) :=
    (list_getD ((0, false), (0, 0), (0, 0, 0), 0)).comp (GPart.lets_primrec.comp hg) (fst.comp hwr)
  have hX : Primrec fun y : (Shape × GPart) × ℕ => wrapLets y.1.2 (y.1.2.wraps.getD y.2 default) :=
    (list_append.comp (list_append.comp (list_cons.comp (fst.comp (fst.comp (snd.comp hlet))) (const []))
      (list_cons.comp (fst.comp (snd.comp hwr)) (const [])))
      (list_cons.comp (snd.comp (fst.comp (snd.comp hlet))) (const []))).of_eq fun _ => rfl
  have hP : Primrec fun y : (Shape × GPart) × ℕ =>
      ((ltabOf y.1.1 y.1.2).tid (wrapLets y.1.2 (y.1.2.wraps.getD y.2 default))).2.2 :=
    snd.comp (snd.comp (pr_tid.comp (pr_ltabOf.comp hs hg) hX))
  have hsl : Primrec fun y : (Shape × GPart) × ℕ => ((0 : ℕ), wrapDimSlot y.1.1 y.1.2 y.2, (0 : ℕ)) :=
    Primrec.pair (const 0) (Primrec.pair hk (const 0))
  have hc : ∀ n : ℕ, Primrec fun _ : (Shape × GPart) × ℕ => ((n, 0, 0) : MTok) := fun n => const _
  exact (list_cons.comp (Primrec.pair
      (list_cons.comp hsl (list_cons.comp (hc 4) (list_cons.comp hsl (list_cons.comp (hc 2) (const [])))))
      (list_cons.comp (Primrec.pair (const 1) (Primrec.pair hM (const 0))) (const [])))
      (list_cons.comp (Primrec.pair
        (list_cons.comp hsl (list_cons.comp hsl (list_cons.comp (hc 4) (list_cons.comp (hc 2) (const [])))))
        hP) (const []))).of_eq fun _ => rfl

theorem pr_wrapDimB_mem : Primrec fun y : (Shape × GPart) × ℕ => (wrapDimIds y.1.1 y.1.2 y.2).all fun e =>
    memE e y.1.1.extra := by
  have hm : Primrec fun p : ((Shape × GPart) × ℕ) × (List MTok × List MTok) => memE p.2 p.1.1.1.extra :=
    primrec_memE snd (Shape.extra_primrec.comp (fst.comp (fst.comp fst)))
  exact primrec_all pr_wrapDimIds hm.to₂

theorem pr_wrapDimB_dim : Primrec fun y : (Shape × GPart) × ℕ => wrapDim y.1.1 y.1.2 y.2 := by
  have hk : Primrec fun y : (Shape × GPart) × ℕ => wrapDimSlot y.1.1 y.1.2 y.2 :=
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (list_length.comp (Shape.mats_primrec.comp (fst.comp fst)))
      (list_length.comp (GPart.wraps_primrec.comp (snd.comp fst)))) snd).of_eq fun _ => rfl
  exact (fst.comp (snd.comp ((list_getD (0, 0, none)).comp (Shape.mats_primrec.comp (fst.comp fst)) hk))).of_eq
    fun _ => rfl

theorem pr_wrapDimB_wr : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.wraps.getD y.2 default :=
  (list_getD default).comp (GPart.wraps_primrec.comp (snd.comp fst)) snd

theorem pr_wrapDimB_vb2 : Primrec fun y : (Shape × GPart) × ℕ => vb2B (wrapDim y.1.1 y.1.2 y.2)
    (y.1.2.wraps.getD y.2 default).2.2.length :=
  pr_vb2B.comp pr_wrapDimB_dim (list_length.comp (snd.comp (snd.comp pr_wrapDimB_wr)))

theorem pr_wrapDimB_ws : Primrec fun y : (Shape × GPart) × ℕ => wrapSize y.1.1 y.1.2 (y.1.2.wraps.getD y.2 default) :=
  (pr_wrapSize.comp (Primrec.pair fst pr_wrapDimB_wr)).of_eq fun _ => rfl

theorem pr_wrapDimB_size : Primrec fun y : (Shape × GPart) × ℕ =>
    decide (wrapDim y.1.1 y.1.2 y.2 ≤ wrapSize y.1.1 y.1.2 (y.1.2.wraps.getD y.2 default)) :=
  pdle pr_wrapDimB_dim pr_wrapDimB_ws

/-- The test of the recorded dimension of a wrap is primitive recursive. -/
theorem pr_wrapDimB : Primrec fun y : (Shape × GPart) × ℕ => wrapDimB y.1.1 y.1.2 y.2 :=
  (Primrec.and.comp (Primrec.and.comp pr_wrapDimB_mem pr_wrapDimB_vb2) pr_wrapDimB_size).of_eq fun _ => rfl

/-- The test of the recorded dimensions is primitive recursive. -/
theorem pr_wrapDimsB : Primrec fun x : Shape × GPart => wrapDimsB x.1 x.2 := by
  have h0 : Primrec fun x : Shape × GPart => decide (x.2.wraps.length ≤ x.1.mats.length) :=
    pdle (list_length.comp (GPart.wraps_primrec.comp snd)) (list_length.comp (Shape.mats_primrec.comp fst))
  have h1 : Primrec fun x : Shape × GPart => (List.range x.2.wraps.length).all (wrapDimB x.1 x.2) :=
    primrec_all (list_range.comp (list_length.comp (GPart.wraps_primrec.comp snd))) pr_wrapDimB.to₂
  exact (Primrec.and.comp h0 h1).of_eq fun _ => rfl

theorem pr_vb4Sum : Primrec₂ vb4Sum :=
  (pr_listSum.comp (list_map (list_range.comp (Primrec.succ.comp snd))
    (Primrec.nat_pow.comp (Primrec.nat_mul.comp (const 2) (fst.comp fst)) snd).to₂)).to₂.of_eq fun _ _ => rfl

theorem pr_memWiresOf : Primrec memWiresOf :=
  (Primrec.nat_add.comp (list_length.comp fst) (list_length.comp (fst.comp snd))).of_eq fun _ => rfl

theorem pr_presWords : Primrec presWords := (list_map snd (fst.comp snd).to₂).of_eq fun _ => rfl

/-- The argument of `rowsBL`. -/
abbrev RowLArg := (ℕ × ℕ × ℕ) × (Shape × GPart) × Cols.ColsLayout

set_option maxHeartbeats 2000000 in
theorem rowsBL_primrec : Primrec fun x : RowLArg => rowsBL x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.2 x.2.1.2 := by
  have hn : Primrec fun x : RowLArg => x.1.1 := fst.comp fst
  have hl : Primrec fun x : RowLArg => x.1.2.1 := fst.comp (snd.comp fst)
  have hL : Primrec fun x : RowLArg => x.1.2.2 := snd.comp (snd.comp fst)
  have hs : Primrec fun x : RowLArg => x.2.1.1 := fst.comp (fst.comp snd)
  have hg : Primrec fun x : RowLArg => x.2.1.2 := snd.comp (fst.comp snd)
  have hsg : Primrec fun x : RowLArg => x.2.1 := fst.comp snd
  have hlay : Primrec fun x : RowLArg => x.2.2 := snd.comp snd
  have nu := nuNum_primrec.comp hn
  -- the fields
  have f1 : Primrec fun x : RowLArg => decide (x.2.1.1.kdim ≤ nuNum x.1.1) := pdle (Shape.kdim_primrec.comp hs) nu
  have f2 : Primrec fun x : RowLArg => decide (x.2.1.2.brg.length ≤ nuNum x.1.1) := pdle (list_length.comp (GPart.brg_primrec.comp hg)) nu
  have f3 : Primrec fun x : RowLArg => decide (x.2.1.1.nrem ≤ nRem x.1.1) := pdle (Shape.nrem_primrec.comp hs) (nRem_primrec.comp hn)
  have f4 : Primrec fun x : RowLArg => (List.range x.2.1.1.nrem).all fun l =>
      decide (x.2.1.1.dim (x.2.1.1.nsym + l) ≤ dRem x.1.1) :=
    primrec_all (list_range.comp (Shape.nrem_primrec.comp hs))
      (pdle (pr_shapeDim.comp (hs.comp fst) (Primrec.nat_add.comp (Shape.nsym_primrec.comp (hs.comp fst)) snd))
        (dRem_primrec.comp (hn.comp fst))).to₂
  have f5 : Primrec fun x : RowLArg => decide (x.2.1.1.nsym ≤ 2) := pdle (Shape.nsym_primrec.comp hs) (const 2)
  have f6 : Primrec fun x : RowLArg => (List.range x.2.1.1.nsym).all fun i => decide (x.2.1.1.dim i ≤ dEx x.1.1) :=
    primrec_all (list_range.comp (Shape.nsym_primrec.comp hs))
      (pdle (pr_shapeDim.comp (hs.comp fst) snd) (dEx_primrec.comp (hn.comp fst))).to₂
  have f7 : Primrec fun x : RowLArg => x.2.1.1.eblocks.all fun row => row.all fun blk => blk.all fun t =>
      decide (wires t.2.1 ≤ nCmp x.1.1) :=
    primrec_all (Shape.eblocks_primrec.comp hs) (primrec_all snd (primrec_all snd
      (pdle (wires_primrec.comp (fst.comp (snd.comp snd))) (nCmp_primrec.comp (hn.comp (fst.comp (fst.comp fst))))).to₂).to₂).to₂
  have f8 : Primrec fun x : RowLArg => x.2.1.1.eblocks.all fun row => row.all fun blk =>
      decide (blk.length ≤ 2 ^ (2 * nPrime x.1.1)) :=
    primrec_all (Shape.eblocks_primrec.comp hs) (primrec_all snd
      (pdle (list_length.comp snd) (Primrec.nat_pow.comp (const 2) (Primrec.nat_mul.comp (const 2)
        (nPrime_primrec.comp (hn.comp (fst.comp fst)))))).to₂).to₂
  have f9 : Primrec fun x : RowLArg => decide (x.2.2.2.1.tail.length ≤ nRep x.1.1 x.1.2.1) := pdle (list_length.comp (list_tail.comp (fst.comp (snd.comp hlay)))) (nRep_primrec.comp hn hl)
  have f10 : Primrec fun x : RowLArg => decide (x.2.1.2.fac.length ≤ nuNum x.1.1 ^ 2) := pdle (list_length.comp (GPart.fac_primrec.comp hg)) (Primrec.nat_pow.comp nu (const 2))
  have f11 : Primrec fun x : RowLArg => x.2.1.2.fac.all fun o => decide (o ≤ lCut x.1.1 x.1.2.1 ^ (nuNum x.1.1 ^ 2)) :=
    primrec_all (GPart.fac_primrec.comp hg) (pdle snd (Primrec.nat_pow.comp (lCut_primrec.comp (hn.comp fst)
      (hl.comp fst)) (Primrec.nat_pow.comp (nu.comp fst) (const 2)))).to₂
  have f12 : Primrec fun x : RowLArg => x.2.1.2.wraps.all fun wr => wr.2.2.all fun sm =>
      decide (sm.1.length ≤ lCj x.1.1 x.1.2.1) :=
    primrec_all (GPart.wraps_primrec.comp hg) (primrec_all (snd.comp (snd.comp snd))
      (pdle (list_length.comp (fst.comp snd)) (lCj_primrec.comp (hn.comp (fst.comp fst)) (hl.comp (fst.comp fst)))).to₂).to₂
  have f13 : Primrec fun x : RowLArg => x.2.1.2.ans.all fun a => decide (gradeLen a ≤ lGw x.1.1 x.1.2.1) := by
    have q : Primrec₂ fun (x : RowLArg) (a : AnsC) => decide (gradeLen a ≤ lGw x.1.1 x.1.2.1) :=
      (pdle (pr_gradeLen.comp (snd : Primrec fun z : RowLArg × AnsC => z.2))
        (lGw_primrec.comp (hn.comp fst) (hl.comp fst))).to₂
    exact primrec_all (GPart.ans_primrec.comp hg) q
  have f14 : Primrec fun x : RowLArg => x.2.1.2.rules.all fun r => (presWords r.2.1).all fun w =>
      decide (w.length ≤ lRel x.1.1 x.1.2.1) := by
    have q' : Primrec₂ fun (z : RowLArg × RulC) (w : List ℕ) => decide (w.length ≤ lRel z.1.1.1 z.1.1.2.1) :=
      (pdle (list_length.comp snd) (lRel_primrec.comp (hn.comp (fst.comp fst)) (hl.comp (fst.comp fst)))).to₂
    have q : Primrec₂ fun (x : RowLArg) (r : RulC) => (presWords r.2.1).all fun w =>
        decide (w.length ≤ lRel x.1.1 x.1.2.1) :=
      (primrec_all (pr_presWords.comp (fst.comp (snd.comp (snd : Primrec fun z : RowLArg × RulC => z.2)))) q').to₂
    exact primrec_all (GPart.rules_primrec.comp hg) q
  have f15 : Primrec fun x : RowLArg => x.2.1.2.ans.all fun a => (presWords a.2.2.1).all fun w =>
      decide (w.length ≤ lRel x.1.1 x.1.2.1) := by
    have q' : Primrec₂ fun (z : RowLArg × AnsC) (w : List ℕ) => decide (w.length ≤ lRel z.1.1.1 z.1.1.2.1) :=
      (pdle (list_length.comp snd) (lRel_primrec.comp (hn.comp (fst.comp fst)) (hl.comp (fst.comp fst)))).to₂
    have q : Primrec₂ fun (x : RowLArg) (a : AnsC) => (presWords a.2.2.1).all fun w =>
        decide (w.length ≤ lRel x.1.1 x.1.2.1) :=
      (primrec_all (pr_presWords.comp (fst.comp (snd.comp (snd.comp
        (snd : Primrec fun z : RowLArg × AnsC => z.2))))) q').to₂
    exact primrec_all (GPart.ans_primrec.comp hg) q
  have f16 : Primrec fun x : RowLArg => (fixMems x.2.1.1 x.2.1.2).all fun m =>
      decide (memWiresOf m ≤ lFix x.1.1 x.1.2.1) :=
    primrec_all (pr_fixMems.comp hs hg) (pdle (pr_memWiresOf.comp snd) (lFix_primrec.comp (hn.comp fst)
      (hl.comp fst))).to₂
  have f17 : Primrec fun x : RowLArg => (decMems x.2.1.1 x.2.1.2 x.2.2).all fun m =>
      decide (memWiresOf m ≤ lFix x.1.1 x.1.2.1) :=
    primrec_all (pr_decMems.comp snd) (pdle (pr_memWiresOf.comp snd) (lFix_primrec.comp (hn.comp fst)
      (hl.comp fst))).to₂
  have f18 : Primrec fun x : RowLArg => (genMems x.2.1.1 x.2.1.2).all fun m =>
      decide (memWiresOf m ≤ lCj x.1.1 x.1.2.1 * (x.1.2.2 + 2 * nCmp x.1.1 + 6)) :=
    primrec_all (pr_genMems.comp hs hg) (pdle (pr_memWiresOf.comp snd)
      (Primrec.nat_mul.comp (lCj_primrec.comp (hn.comp fst) (hl.comp fst)) (Primrec.nat_add.comp
        (Primrec.nat_add.comp (hL.comp fst) (Primrec.nat_mul.comp (const 2) (nCmp_primrec.comp (hn.comp fst))))
        (const 6)))).to₂
  have f19 : Primrec fun x : RowLArg => decide (x.2.1.1.bmaps.length ≤ nRk x.1.1) := pdle (list_length.comp (Shape.bmaps_primrec.comp hs)) (nRk_primrec.comp hn)
  have f20 : Primrec fun x : RowLArg => x.2.1.1.bmaps.all fun b => decide (wires b.2.2.1 ≤ x.1.2.2) :=
    primrec_all (Shape.bmaps_primrec.comp hs) (pdle (wires_primrec.comp (fst.comp (snd.comp (snd.comp snd))))
      (hL.comp fst)).to₂
  have f21 : Primrec fun x : RowLArg => x.2.1.1.symGens.all fun t => decide (wires t.1 + wires t.2.1 ≤ x.1.2.2) :=
    primrec_all (shape_symGens_primrec.comp hs) (pdle (Primrec.nat_add.comp (wires_primrec.comp (fst.comp snd))
      (wires_primrec.comp (fst.comp (snd.comp snd)))) (hL.comp fst)).to₂
  have f22 : Primrec fun x : RowLArg => decide ((x.2.1.1.symGens.drop 2).length ≤
      x.2.1.1.kdim * vb4Sum (exDimOf x.2.1.1) x.1.2.2) := pdle (list_length.comp (list_drop.comp (const 2) (shape_symGens_primrec.comp hs)))
    (Primrec.nat_mul.comp (Shape.kdim_primrec.comp hs) (pr_vb4Sum.comp (pr_exDimOf.comp hs) hL))
  have f23 : Primrec fun x : RowLArg => wrapDimsB x.2.1.1 x.2.1.2 := pr_wrapDimsB.comp hsg
  have f24 : Primrec fun x : RowLArg => x.2.1.2.rules.all fun r =>
      vb2B (presSize x.2.1.1 x.2.1.2 r.2.1) r.2.1.2.length :=
    primrec_all (GPart.rules_primrec.comp hg) (pr_vb2B.comp (pr_presSize.comp (Primrec.pair (hsg.comp fst)
      (fst.comp (snd.comp snd)))) (list_length.comp (snd.comp (fst.comp (snd.comp snd))))).to₂
  have f25 : Primrec fun x : RowLArg => x.2.1.2.ans.all fun a =>
      vb2B (presSize x.2.1.1 x.2.1.2 a.2.2.1) a.2.2.1.2.length :=
    primrec_all (GPart.ans_primrec.comp hg) (pr_vb2B.comp (pr_presSize.comp (Primrec.pair (hsg.comp fst)
      (fst.comp (snd.comp (snd.comp snd))))) (list_length.comp (snd.comp (fst.comp (snd.comp (snd.comp snd)))))).to₂
  have A := Primrec.and
  exact (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp
    (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp (A.comp f1 f2) f3) f4) f5) f6) f7)
    f8) f9) f10) f11) f12) f13) f14) f15) f16) f17) f18) f19) f20) f21) f22) f23) f24) f25).of_eq fun _ => rfl

theorem rowsB_computable :
    Computable fun x : (ℕ × ℕ) × (Shape × GPart) × Cols.ColsLayout => rowsB x.1.1 x.1.2 x.2.1.1 x.2.2 x.2.1.2 := by
  have hL : Computable fun x : (ℕ × ℕ) × (Shape × GPart) × Cols.ColsLayout => lenListed x.1.1 x.1.2 :=
    lenListed_computable.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)
  exact (rowsBL_primrec.to_comp.comp (Computable.pair (Computable.pair (Computable.fst.comp Computable.fst)
    (Computable.pair (Computable.snd.comp Computable.fst) hL)) Computable.snd)).of_eq fun _ => rfl

end Comp

end SymPlGH.Paper.PrintedRows
