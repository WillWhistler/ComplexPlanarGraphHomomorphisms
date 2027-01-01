module

public import SymPlGH.Even.Direct.Compile.CompileProgramCuts

/-!
# The prefix bound of the cuts and the cut program

See Section 14. Along the cuts at the strand
starts the depth bound grows by at most three per start and the program by at most
`4 (H + 3j) + 12` nodes per start, every number keeping at most `16 n² + 40 n + 40` bits (`cutsFold_props`);
hence a prefix bound of degree four (`cuts_prefixBound`) and the cut program `cutsProgram`, whose run is
`cutStarts` (`cutsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The numbers of the triples have at most `m` bits. -/
def TOK (m : ℕ) (acc : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ acc, natBitEncoding.size t.1 ≤ m ∧ natBitEncoding.size t.2.1 ≤ m ∧ natBitEncoding.size t.2.2 ≤ m

/-- The numbers of an entry have at most `m` bits. -/
def EOK (m : ℕ) (e : StrandStart × (ℕ × List (ℕ × ℕ))) : Prop :=
  natBitEncoding.size e.2.1 ≤ m ∧ (∀ v ∈ e.2.2, natBitEncoding.size v.2 ≤ m) ∧ natBitEncoding.size (e.1.2 + 1) ≤ m

/-- The table address of a table with bounded entries is bounded. -/
theorem tableAddr_ok {m : ℕ} {tbl : List (ℕ × ℕ)} (h : ∀ v ∈ tbl, natBitEncoding.size v.2 ≤ m) (e : ℕ) :
    natBitEncoding.size (tableAddr tbl e) ≤ m := by
  unfold tableAddr
  cases hl : tbl.lookup e with
  | none => exact (nsz_le_self 0).trans (Nat.zero_le _)
  | some v =>
    obtain ⟨a,ha⟩ : ∃ a, (a,v) ∈ tbl := by
      induction tbl with
      | nil => simp at hl
      | cons x tbl ih =>
        unfold List.lookup at hl
        split at hl
        · simp only [Option.some.injEq] at hl; subst hl; exact ⟨x.1,by simp⟩
        · obtain ⟨a,ha⟩ := ih (fun w hw => h w (by simp [hw])) hl; exact ⟨a,by simp [ha]⟩
    exact h (a,v) ha

/-- Folding the cut step keeps the depth, number and table bounds. -/
theorem cutsFold_props {m : ℕ} : ∀ (cs : List (StrandStart × (ℕ × List (ℕ × ℕ)))) (st : DecoProgram × List (ℕ × ℕ × ℕ))
    (H : ℕ), DepthLE st.1 H → FOK m st.1 → TOK m st.2 → (∀ e ∈ cs, EOK m e) →
    st.1.length + cs.length * (4 * (H + 3 * cs.length) + 12) + 4 * (H + 3 * cs.length) + 20 ≤ m →
    DepthLE (cs.foldl cutStepT st).1 (H + 3 * cs.length) ∧ FOK m (cs.foldl cutStepT st).1 ∧ TOK m (cs.foldl cutStepT st).2 ∧
      (cs.foldl cutStepT st).1.length ≤ st.1.length + cs.length * (4 * (H + 3 * cs.length) + 12) ∧
      (cs.foldl cutStepT st).2.length = st.2.length + cs.length
  | [], st, H, hH, hF, hT, _, _ => ⟨by simpa using hH,hF,hT,by simp,by simp⟩
  | e :: cs, st, H, hH, hF, hT, hE, hm => by
    obtain ⟨hz,htb,hk⟩ := hE e (by simp)
    have hk' : natBitEncoding.size e.1.2 ≤ m := (natBitEncoding_size_mono (Nat.le_succ _)).trans hk
    simp only [List.length_cons] at hm
    generalize hX : 4 * (H + 3 * (cs.length + 1)) + 12 = X at hm
    have hX' : 4 * (H + 3 + 3 * cs.length) + 12 = X := by rw [← hX]; ring
    have hXge : 4 * H + 12 ≤ X := by omega
    generalize hY : (cs.length + 1) * X = Y at hm
    have hcX : cs.length * X + X = Y := by rw [← hY]; ring
    obtain ⟨⟨extra,hx,hl⟩,hH1,hF1,t1,t2,t3⟩ :=
      cutStart_props e.2.1 st.1 (tableAddr e.2.2 e.1.1) e.1.2 hH hF (by omega) hz (tableAddr_ok htb _) hk
    have hlen : (cutStepT st e).1.length ≤ st.1.length + 4 * H + 12 := by
      simp only [cutStepT, hx, List.length_append]; omega
    have hT1 : TOK m (cutStepT st e).2 := by
      intro t ht
      simp only [cutStepT, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact hT t ht
      · have hL : (cutStart e.2.1 st.1 (tableAddr e.2.2 e.1.1) e.1.2).1.length ≤ m := by
          rw [hx, List.length_append]; omega
        exact ⟨(nsz_le_self _).trans (by omega),(nsz_le_self _).trans (by omega),(nsz_le_self _).trans (by omega)⟩
    obtain ⟨g1,g2,g3,g4,g5⟩ := cutsFold_props cs (cutStepT st e) (H + 3) hH1 hF1 hT1
      (fun e' he' => hE e' (by simp [he'])) (by rw [hX']; omega)
    rw [List.foldl_cons]
    have h3 : H + 3 * (cs.length + 1) = H + 3 + 3 * cs.length := by ring
    simp only [List.length_cons]
    rw [h3]
    rw [hX'] at g4
    refine ⟨g1,g2,g3,by omega,?_⟩
    rw [g5]; simp [cutStepT]; omega

/-- The tag of a decorated node code is at most four. -/
theorem decoTag_le (x : DecoNode) : (decoNodeCode x).1 ≤ 4 := by
  rcases x with _ | ⟨⟨_,_⟩,⟨_,_⟩⟩ | ⟨_,_⟩ | _ | ⟨_,_⟩ <;> simp [decoNodeCode]

/-- The constant of the prefix bound of the cuts. -/
def cutsConstant : ℕ := 400000

/-- The intermediate states of the cut fold are bounded by a monomial in the input size. -/
theorem cuts_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound cStB cEntB (fun x => cutStepT x.1 x.2) (monomialMajorant cutsConstant 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding cStB cEntB).size (st,entries) =
      2 * cStB.size st + 1 + (listBitEncoding cEntB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding cStB cEntB).size (st,entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => cutStepT x.1 x.2) st consumed = consumed.foldl cutStepT st :=
    rfl
  rw [run]
  have hst : cStB.size st = 2 * decoProgramBits.size st.1 + 1 + (listBitEncoding CodeB).size st.2 :=
    prodBitEncoding_size _ _ _
  set m := 16 * n ^ 2 + 40 * n + 40 with hmdef
  have hnm : n ≤ m := by nlinarith
  have hL0 : st.1.length ≤ n := by
    have : st.1.length ≤ decoProgramBits.size st.1 := length_le_listBitEncodingSize decoNodeBits st.1
    omega
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize cEntB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hF : FOK m st.1 := by
    intro x hx
    have h1 : decoNodeBits.size x ≤ decoProgramBits.size st.1 := elementSize_le_listBitEncodingSize decoNodeBits hx
    have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
    have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
        (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
      simp only [prodBitEncoding_size]
    omega
  have hT : TOK m st.2 := by
    intro t ht
    have h1 : CodeB.size t ≤ (listBitEncoding CodeB).size st.2 := elementSize_le_listBitEncodingSize CodeB ht
    have e3 : CodeB.size t = 2 * natBitEncoding.size t.1 + 1 + (2 * natBitEncoding.size t.2.1 + 1 +
        natBitEncoding.size t.2.2) := by simp only [prodBitEncoding_size]
    omega
  have hE : ∀ e ∈ consumed, EOK m e := by
    intro e he
    have he' : e ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have h1 : cEntB.size e ≤ (listBitEncoding cEntB).size entries := elementSize_le_listBitEncodingSize cEntB he'
    have e3 : cEntB.size e = 2 * (2 * natBitEncoding.size e.1.1 + 1 + natBitEncoding.size e.1.2) + 1 +
        (2 * natBitEncoding.size e.2.1 + 1 + tableB.size e.2.2) := by simp only [prodBitEncoding_size]
    refine ⟨by omega,fun v hv => ?_,?_⟩
    · have : (prodBitEncoding NB NB).size v ≤ tableB.size e.2.2 := elementSize_le_listBitEncodingSize _ hv
      have e4 : (prodBitEncoding NB NB).size v = 2 * natBitEncoding.size v.1 + 1 + natBitEncoding.size v.2 :=
        prodBitEncoding_size _ _ _
      omega
    · have := size_le_of_lt_two_pow (m := natBitEncoding.size e.1.2 + 1) (v := e.1.2 + 1) (by
        have := lt_two_pow_of_size (le_refl (natBitEncoding.size e.1.2)); rw [pow_succ]; omega)
      omega
  have hbig : st.1.length + consumed.length * (4 * (st.1.length + 3 * consumed.length) + 12) +
      4 * (st.1.length + 3 * consumed.length) + 20 ≤ m := by
    have : consumed.length * (4 * (st.1.length + 3 * consumed.length) + 12) ≤ n * (16 * n + 12) :=
      Nat.mul_le_mul hc (by omega)
    nlinarith
  obtain ⟨_,g2,g3,g4,g5⟩ := cutsFold_props consumed st st.1.length (depthLE_length _) hF hT hE hbig
  set fin := consumed.foldl cutStepT st
  have hLf : fin.1.length ≤ m := by omega
  have hTf : fin.2.length ≤ m := by
    have : st.2.length ≤ (listBitEncoding CodeB).size st.2 := length_le_listBitEncodingSize _ _
    omega
  have p1 : decoProgramBits.size fin.1 ≤ 2 * (fin.1.length * (6 * m + 12 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun x hx => by
      obtain ⟨a,b,c⟩ := g2 x hx
      have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
      have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
            (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
        simp only [prodBitEncoding_size]
      have t4 : natBitEncoding.size (decoNodeCode x).1 ≤ 3 :=
        (natBitEncoding_size_mono (decoTag_le x)).trans (size_le_of_lt_two_pow (by norm_num))
      have hb : boolBitEncoding.size (decoNodeCode x).2.2.2.2 = 1 := rfl
      omega
  have p2 : (listBitEncoding CodeB).size fin.2 ≤ 2 * (fin.2.length * (5 * m + 2 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun t ht => by
      obtain ⟨a,b,c⟩ := g3 t ht
      have e3 : CodeB.size t = 2 * natBitEncoding.size t.1 + 1 + (2 * natBitEncoding.size t.2.1 + 1 +
          natBitEncoding.size t.2.2) := by simp only [prodBitEncoding_size]
      omega
  have hfin : cStB.size fin = 2 * decoProgramBits.size fin.1 + 1 + (listBitEncoding CodeB).size fin.2 :=
    prodBitEncoding_size _ _ _
  have q1 : fin.1.length * (6 * m + 12 + 1) ≤ m * (6 * m + 13) := Nat.mul_le_mul hLf (le_refl _)
  have q2 : fin.2.length * (5 * m + 2 + 1) ≤ m * (5 * m + 3) := Nat.mul_le_mul hTf (le_refl _)
  have q3 : 4 * (m * (6 * m + 13)) + 2 * (m * (5 * m + 3)) + 7 ≤ 40 * (m + 1) ^ 2 := by nlinarith
  have q4 : m + 1 ≤ 97 * (n + 1) ^ 2 := by rw [hmdef]; nlinarith
  have q5 : 40 * (m + 1) ^ 2 ≤ 400000 * (n + 1) ^ 4 := by
    have := Nat.pow_le_pow_left q4 2
    have e : (97 * (n + 1) ^ 2) ^ 2 = 9409 * (n + 1) ^ 4 := by ring
    omega
  calc cStB.size fin ≤ 40 * (m + 1) ^ 2 := by omega
    _ ≤ 400000 * (n + 1) ^ 4 := q5
    _ = (monomialMajorant cutsConstant 4).eval n := by rw [monomialMajorant_eval, cutsConstant]

/-- The client of the cut fold with the step of `cutStepT`. -/
def cutStepClient : Program ((DecoProgram × List (ℕ × ℕ × ℕ)) × (StrandStart × (ℕ × List (ℕ × ℕ))))
    (DecoProgram × List (ℕ × ℕ × ℕ)) (prodBitEncoding cStB cEntB) cStB :=
  cutStepProgram.transport (fun x => cutStepT x.1 x.2) fun x => cutStepProgram_run x.1 x.2

/-- **The cuts at the strand starts**, input `(ps, (table, (starts, z)))` (`cutStarts`). -/
def cutsProgram : Program (DecoProgram × (List (ℕ × ℕ) × (List StrandStart × ℕ))) (DecoProgram × List (ℕ × ℕ × ℕ))
    cutInB cutOutB :=
  let I := cutInB
  let ps : Program _ DecoProgram I decoProgramBits := projectFirst _ _
  let tbl : Program _ (List (ℕ × ℕ)) I tableB := (projectFirst _ _).comp (projectSecond _ _)
  let sts : Program _ (List StrandStart) I (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _))
  let z : Program _ ℕ I NB := (projectSecond _ NB).comp ((projectSecond _ _).comp (projectSecond _ _))
  let entries : Program _ (List (StrandStart × (ℕ × List (ℕ × ℕ)))) I (listBitEncoding cEntB) :=
    (attachRetainedToFramedList (prodBitEncoding NB NB) (prodBitEncoding NB tableB)).comp (sts.fanout (z.fanout tbl))
  (threadedListFold cStB cEntB cutStepClient cutsConstant 4 cuts_prefixBound).comp
    ((ps.fanout (constant I (listBitEncoding CodeB) [])).fanout entries)

/-- Running the program `cutsProgram` on `(ps,(tbl,(sts,z)))` returns `cutStarts z (tableAddr tbl)
ps sts`. -/
theorem cutsProgram_run (ps : DecoProgram) (tbl : List (ℕ × ℕ)) (sts : List StrandStart) (z : ℕ) :
    cutsProgram.run (ps,(tbl,(sts,z))) = cutStarts z (tableAddr tbl) ps sts := by
  have h := cutStepT_fold z tbl sts ps []
  simp only [List.nil_append] at h
  simp only [cutsProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, constant_run,
    attachRetainedToFramedList_run]
  exact h

end SymPlGH.Record.Direct.CompileProg
