module

public import SymPlGH.Even.Direct.Compile.CompileProgramDescent

/-!
# The prefix bound of the descent of a cut

See Lemma 14.34. Every state of the descent fold has numbers of at most `n + 3` bits and
at most one wrap per step (`dfold_ok`), so its size is quadratic in the size `n` of the input
(`descent_prefixBound`). `descentFold` is the fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- A descent step keeps the state bounded and adds at most one wrap. -/
theorem dstep_ok {m : ℕ} {ps : DecoProgram} {lens : List ℕ} (hc : CtxOKd m ps lens) {st : DState} (h : DOK m st) :
    DOK m (dstep ps (fun j => lens.getD j 0) st) ∧
      (dstep ps (fun j => lens.getD j 0) st).2.2.2.length ≤ st.2.2.2.length + 1 := by
  obtain ⟨d,⟨e,a⟩,⟨i,k,fr⟩,acc⟩ := st
  obtain ⟨ha,hi,hk,hacc⟩ := h
  obtain ⟨s1,s2,s3,s4⟩ := stepProgram_ok hc (fr := fr) hi hk
  unfold dstep
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ⟨⟨s1,hi,hk,hacc⟩,by simp⟩
    · refine ⟨⟨ha,s2,s3,fun w hw => ?_⟩,?_⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact hacc w hw
        · exact s4 w hw
      · simp only [List.length_append]
        have : (stepP ps (fun j => lens.getD j 0) i k fr).2.2.2.toList.length ≤ 1 := by
          cases (stepP ps (fun j => lens.getD j 0) i k fr).2.2.2 <;> simp
        omega
  · exact ⟨⟨ha,hi,hk,hacc⟩,by simp⟩

/-- Folding the descent step keeps the state bounded. -/
theorem dfoldl_ok {m : ℕ} : ∀ (cs : List (DecoProgram × List ℕ)) (st : DState), (∀ c ∈ cs, CtxOKd m c.1 c.2) →
    DOK m st →
    DOK m (cs.foldl (fun st c => dstep c.1 (fun j => c.2.getD j 0) st) st) ∧
      (cs.foldl (fun st c => dstep c.1 (fun j => c.2.getD j 0) st) st).2.2.2.length ≤ st.2.2.2.length + cs.length
  | [], st, _, h => ⟨h,by simp⟩
  | c :: cs, st, hc, h => by
    obtain ⟨h1,h2⟩ := dstep_ok (hc c (by simp)) h
    obtain ⟨g1,g2⟩ := dfoldl_ok cs _ (fun c' hc' => hc c' (by simp [hc'])) h1
    refine ⟨g1,?_⟩
    rw [List.foldl_cons, List.length_cons]
    omega

/-- A bounded descent state has size linear in the number of wraps. -/
theorem dstateSize_le {m : ℕ} {st : DState} (h : DOK m st) : DSB.size st ≤ 20 * (m + 1) * (st.2.2.2.length + 1) := by
  obtain ⟨d,⟨e,a⟩,⟨i,k,fr⟩,acc⟩ := st
  obtain ⟨ha,hi,hk,hacc⟩ := h
  have hl : (listBitEncoding WrapB).size acc ≤ 2 * (acc.length * (3 * m + 1 + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun w hw => by
      have := hacc w hw
      have e : WrapB.size w = 2 * natBitEncoding.size w.1 + 1 + natBitEncoding.size w.2 := prodBitEncoding_size _ _ _
      omega
  have e1 : DSB.size (d,(e,a),(i,k,fr),acc) = 2 * 1 + 1 + (2 * (2 * 1 + 1 + natBitEncoding.size a) + 1 +
      (2 * (2 * natBitEncoding.size i + 1 + (2 * natBitEncoding.size k + 1 + 1)) + 1 +
        (listBitEncoding WrapB).size acc)) := by
    simp only [prodBitEncoding_size, boolBitEncoding_size]
  simp only at ha hi hk
  rw [e1]
  simp only
  have : acc.length * (3 * m + 1 + 1) ≤ acc.length * (3 * m + 2) := le_refl _
  nlinarith

/-- The constant of the prefix bound of the descent. -/
def descentConstant : ℕ := 160

/-- The intermediate states of the descent fold are bounded by a monomial in the input size. -/
theorem descent_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound DSB PLB
      (fun x => dstep x.2.1 (fun j => x.2.2.getD j 0) x.1) (monomialMajorant descentConstant 2) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding DSB PLB).size (st,entries) =
      2 * DSB.size st + 1 + (listBitEncoding PLB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding DSB PLB).size (st,entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => dstep x.2.1 (fun j => x.2.2.getD j 0) x.1) st consumed =
      consumed.foldl (fun st c => dstep c.1 (fun j => c.2.getD j 0) st) st := rfl
  rw [run]
  have h3 : natBitEncoding.size 3 ≤ n + 3 := size_le_of_lt_two_pow (by
    calc 3 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hst : DOK (n + 3) st := by
    obtain ⟨d,⟨e,a⟩,⟨i,k,fr⟩,acc⟩ := st
    have e1 : DSB.size (d,(e,a),(i,k,fr),acc) = 2 * 1 + 1 + (2 * (2 * 1 + 1 + natBitEncoding.size a) + 1 +
        (2 * (2 * natBitEncoding.size i + 1 + (2 * natBitEncoding.size k + 1 + 1)) + 1 +
          (listBitEncoding WrapB).size acc)) := by
      simp only [prodBitEncoding_size, boolBitEncoding_size]
    refine ⟨by simp only; omega,by simp only; omega,by simp only; omega,fun w hw => ?_⟩
    have : WrapB.size w ≤ (listBitEncoding WrapB).size acc := elementSize_le_listBitEncodingSize WrapB hw
    have e2 : WrapB.size w = 2 * natBitEncoding.size w.1 + 1 + natBitEncoding.size w.2 := prodBitEncoding_size _ _ _
    omega
  have hc : ∀ c ∈ consumed, CtxOKd (n + 3) c.1 c.2 := by
    intro c hc
    have hc' : c ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hc
    have h1 : PLB.size c ≤ (listBitEncoding PLB).size entries := elementSize_le_listBitEncodingSize PLB hc'
    have e1 : PLB.size c = 2 * decoProgramBits.size c.1 + 1 + LNB.size c.2 := prodBitEncoding_size _ _ _
    refine ⟨h3,fun x hx => ?_,fun v hv => ?_⟩
    · have h2 : decoNodeBits.size x ≤ decoProgramBits.size c.1 := elementSize_le_listBitEncodingSize decoNodeBits hx
      have e2 : decoNodeBits.size x = dCB.size (decoNodeCode x) := rfl
      have e3 : dCB.size (decoNodeCode x) = 2 * natBitEncoding.size (decoNodeCode x).1 + 1 +
          (2 * natBitEncoding.size (decoNodeCode x).2.1 + 1 + (2 * natBitEncoding.size (decoNodeCode x).2.2.1 + 1 +
            (2 * natBitEncoding.size (decoNodeCode x).2.2.2.1 + 1 + boolBitEncoding.size (decoNodeCode x).2.2.2.2))) := by
        simp only [prodBitEncoding_size]
      omega
    · have : natBitEncoding.size v ≤ LNB.size c.2 := elementSize_le_listBitEncodingSize NB hv
      omega
  obtain ⟨g1,g2⟩ := dfoldl_ok consumed st hc hst
  have hsz := dstateSize_le g1
  have hl : st.2.2.2.length + consumed.length ≤ n := by
    have : st.2.2.2.length ≤ (listBitEncoding WrapB).size st.2.2.2 := length_le_listBitEncodingSize _ _
    have e1 : DSB.size st = 2 * 1 + 1 + (2 * (2 * 1 + 1 + natBitEncoding.size st.2.1.2) + 1 +
        (2 * (2 * natBitEncoding.size st.2.2.1.1 + 1 + (2 * natBitEncoding.size st.2.2.1.2.1 + 1 + 1)) + 1 +
          (listBitEncoding WrapB).size st.2.2.2)) := by
      simp only [prodBitEncoding_size, boolBitEncoding_size]
    have : entries.length ≤ (listBitEncoding PLB).size entries := length_le_listBitEncodingSize _ entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have k1 : 20 * (n + 3 + 1) * ((consumed.foldl (fun st c => dstep c.1 (fun j => c.2.getD j 0) st) st).2.2.2.length + 1) ≤
      20 * (n + 4) * (n + 1) := Nat.mul_le_mul (le_refl _) (by omega)
  have k2 : 20 * (n + 4) * (n + 1) ≤ 160 * (n + 1) ^ 2 := by nlinarith
  calc DSB.size (consumed.foldl (fun st c => dstep c.1 (fun j => c.2.getD j 0) st) st)
      ≤ 160 * (n + 1) ^ 2 := le_trans hsz (k1.trans k2)
    _ = (monomialMajorant descentConstant 2).eval n := by rw [monomialMajorant_eval, descentConstant]

/-- The client of the descent fold with the step of `dstep`. -/
def dstepClient : Program (DState × (DecoProgram × List ℕ)) DState (prodBitEncoding DSB PLB) DSB :=
  dstepProgram.transport (fun x => dstep x.2.1 (fun j => x.2.2.getD j 0) x.1) fun x => by
    obtain ⟨st,ps,lens⟩ := x
    exact dstepProgram_run st ps lens

/-- **The descent fold.** -/
def descentFold : Program (DState × List (DecoProgram × List ℕ)) DState
    (TM2ThreadedListFold.inputEncoding DSB PLB) DSB :=
  threadedListFold DSB PLB dstepClient descentConstant 2 descent_prefixBound

/-- Folding the descent client over `f` copies of the context is the descent fold. -/
theorem foldl_replicate_dstep (ps : DecoProgram) (lens : List ℕ) : ∀ (f : ℕ) (st : DState),
    (List.replicate f (ps,lens)).foldl (fun st x => dstepClient.run (st,x)) st = dfold ps (fun j => lens.getD j 0) f st
  | 0, _ => rfl
  | f + 1, st => by
    rw [List.replicate_succ, List.foldl_cons, foldl_replicate_dstep ps lens f]
    unfold dfold
    rw [Function.iterate_succ_apply]
    rfl

/-- Running the program `descentFold` on `(st,List.replicate f (ps,lens))` returns `dfold ps (fun j
=> lens.getD j 0) f st`. -/
theorem descentFold_run (ps : DecoProgram) (lens : List ℕ) (f : ℕ) (st : DState) :
    descentFold.run (st,List.replicate f (ps,lens)) = dfold ps (fun j => lens.getD j 0) f st := by
  exact foldl_replicate_dstep ps lens f st

end SymPlGH.Record.Direct.CompileProg
