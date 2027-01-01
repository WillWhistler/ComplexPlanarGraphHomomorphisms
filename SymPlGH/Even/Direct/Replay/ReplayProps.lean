module

public import SymPlGH.Even.Direct.Compile.CompileProgramCutsFold
public import SymPlGH.Even.Direct.Replay.ReplayStepFlat

/-!
# The size of the table replay along a record

See Lemma 14.34. A frozen piece of a program of depth at most `H` adds at most `H + 2` nodes,
raises the depth by one and writes numbers below the length of the new program (`pieceFrozen_props`); a slice, a write
and every event of the record keep these bounds with the depth raised by a constant per interval
(`sliceT_props`, `writeT_props`, `piecesStep_props`, `stepT_props`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The numbers of an address table have at most `m` bits. -/
def AddrTabOK (m : ℕ) (tbl : List (ℕ × ℕ)) : Prop :=
  ∀ v ∈ tbl, natBitEncoding.size v.1 ≤ m ∧ natBitEncoding.size v.2 ≤ m

/-- A number at most `m` has bit size at most `m`. -/
theorem size_le_of_le {v m : ℕ} (h : v ≤ m) : natBitEncoding.size v ≤ m := (nsz_le_self v).trans h

/-- The number bound of a program holds for every larger bound. -/
theorem fOK_mono {m m' : ℕ} {ps : DecoProgram} (h : FOK m ps) (hm : m ≤ m') : FOK m' ps :=
  fun x hx => ⟨(h x hx).1.trans hm,(h x hx).2.1.trans hm,(h x hx).2.2.trans hm⟩

/-- The address table bound holds for every larger bound. -/
theorem addrTabOK_mono {m m' : ℕ} {tbl : List (ℕ × ℕ)} (h : AddrTabOK m tbl) (hm : m ≤ m') : AddrTabOK m' tbl :=
  fun v hv => ⟨(h v hv).1.trans hm,(h v hv).2.trans hm⟩

/-- **A frozen piece of a program of bounded depth and bounded numbers.** -/
theorem pieceFrozen_props (ps : DecoProgram) (i k : ℕ) (fr : Bool) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + H + 4 ≤ m) (hi : natBitEncoding.size i ≤ m) (hk : natBitEncoding.size k ≤ m) :
    (∃ extra, (pieceFrozen ps i k fr).1 = ps ++ extra ∧ extra.length ≤ H + 2) ∧
      DepthLE (pieceFrozen ps i k fr).1 (H + 1) ∧ FOK m (pieceFrozen ps i k fr).1 ∧
      (pieceFrozen ps i k fr).2 < (pieceFrozen ps i k fr).1.length := by
  obtain ⟨⟨extra,hx,hl⟩,hD,-,hF1,ha⟩ := piece_props ps i k fr hH hF (by omega) hi hk
  have h0 : natBitEncoding.size 0 ≤ m := size_le_of_le (Nat.zero_le _)
  obtain ⟨e1,e2,hD2,hF2⟩ := pushCopy_props (piece ps i k fr).1 0 (piece ps i k fr).2 hD hF1 h0 ha h0
  have hpf : pieceFrozen ps i k fr = pushCopy (piece ps i k fr).1 0 (piece ps i k fr).2 := rfl
  rw [hpf, e1, e2]
  refine ⟨⟨extra ++ [.cat (piece ps i k fr).2 0],by rw [hx, List.append_assoc],by simp; omega⟩,?_,?_,by simp⟩
  · rw [← e1]; exact hD2
  · rw [← e1]; exact hF2

/-- The table address of a bounded table is bounded. -/
theorem tableAddr'_ok {m : ℕ} {tbl : List (ℕ × ℕ)} (h : AddrTabOK m tbl) (e : ℕ) :
    natBitEncoding.size (tableAddr' tbl e) ≤ m :=
  tableAddr_ok (fun v hv => (h v hv).2) e

/-- **The slice of a ribbon of a table state.** -/
theorem sliceT_props (ts : TableState) (iv : WiringInterval) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (hm : ts.1.length + 2 * H + 8 ≤ m) (h1 : natBitEncoding.size iv.2.1 ≤ m)
    (h2 : natBitEncoding.size iv.2.2 ≤ m) :
    (∃ extra, (sliceD ts.toState iv).1 = ts.1 ++ extra ∧ extra.length ≤ 2 * H + 5) ∧
      DepthLE (sliceD ts.toState iv).1 (H + 2) ∧ FOK m (sliceD ts.toState iv).1 ∧
      (sliceD ts.toState iv).2 < (sliceD ts.toState iv).1.length := by
  have ha : natBitEncoding.size (ts.toState.2 iv.1) ≤ m := tableAddr'_ok hT iv.1
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,a1⟩ := pieceFrozen_props ts.1 (ts.toState.2 iv.1) iv.2.1 false hH hF (by omega) ha h1
  have hl1 : (pieceFrozen ts.1 (ts.toState.2 iv.1) iv.2.1 false).1.length ≤ ts.1.length + H + 2 := by
    rw [e1, List.length_append]; omega
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,a2⟩ := pieceFrozen_props _ (pieceFrozen ts.1 (ts.toState.2 iv.1) iv.2.1 false).2 iv.2.2 true
    D1 F1 (by omega) (size_le_of_le (by omega)) h2
  refine ⟨⟨x1 ++ x2,?_,by simp; omega⟩,?_,F2,a2⟩
  · show (pieceFrozen (pieceFrozen ts.1 (ts.toState.2 iv.1) iv.2.1 false).1
      (pieceFrozen ts.1 (ts.toState.2 iv.1) iv.2.1 false).2 iv.2.2 true).1 = _
    rw [e2, e1, List.append_assoc]
  · exact D2.mono (by omega)

/-- **A write over an interval of a table state.** -/
theorem writeT_props (ts : TableState) (pc : DecoProgram × ℕ) (iv : WiringInterval) {P m : ℕ}
    (hP : DepthLE pc.1 P) (hF : FOK m pc.1) (hT : AddrTabOK m ts.2) (hpc : natBitEncoding.size pc.2 ≤ m)
    (hm : pc.1.length + 2 * P + 10 ≤ m) (h0 : natBitEncoding.size iv.1 ≤ m) (h1 : natBitEncoding.size iv.2.1 ≤ m)
    (h12 : natBitEncoding.size (iv.2.1 + iv.2.2) ≤ m) :
    (∃ extra, (writeT ts pc iv).1 = pc.1 ++ extra ∧ extra.length ≤ 2 * P + 7) ∧
      DepthLE (writeT ts pc iv).1 (P + 4) ∧ FOK m (writeT ts pc iv).1 ∧ AddrTabOK m (writeT ts pc iv).2 ∧
      (writeT ts pc iv).2.length = ts.2.length + 1 := by
  have ha : natBitEncoding.size (ts.toState.2 iv.1) ≤ m := tableAddr'_ok hT iv.1
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,a1⟩ := pieceFrozen_props pc.1 (ts.toState.2 iv.1) iv.2.1 true hP hF (by omega) ha h1
  have hl1 : (pieceFrozen pc.1 (ts.toState.2 iv.1) iv.2.1 true).1.length ≤ pc.1.length + P + 2 := by
    rw [e1, List.length_append]; omega
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,a2⟩ := pieceFrozen_props _ (ts.toState.2 iv.1) (iv.2.1 + iv.2.2) false D1 F1
    (by omega) ha h12
  have hl2 : (pieceFrozen (pieceFrozen pc.1 (ts.toState.2 iv.1) iv.2.1 true).1 (ts.toState.2 iv.1)
      (iv.2.1 + iv.2.2) false).1.length ≤ pc.1.length + 2 * P + 5 := by
    rw [e2, List.length_append]; omega
  set pre := pieceFrozen pc.1 (ts.toState.2 iv.1) iv.2.1 true with hpre
  set post := pieceFrozen pre.1 (ts.toState.2 iv.1) (iv.2.1 + iv.2.2) false with hpost
  have h0' : natBitEncoding.size 0 ≤ m := size_le_of_le (Nat.zero_le _)
  have spre : natBitEncoding.size pre.2 ≤ m := size_le_of_le (by omega)
  obtain ⟨m1,m2,D3,F3⟩ := pushCopy_props post.1 pc.2 pre.2 D2 F2 hpc spre h0'
  have smid : natBitEncoding.size (pushCopy post.1 pc.2 pre.2).2 ≤ m := by rw [m2]; exact size_le_of_le (by omega)
  have spost : natBitEncoding.size post.2 ≤ m := size_le_of_le (by omega)
  obtain ⟨n1,n2,D4,F4⟩ := pushCopy_props (pushCopy post.1 pc.2 pre.2).1 post.2 (pushCopy post.1 pc.2 pre.2).2 D3 F3
    spost smid h0'
  have eW : writeT ts pc iv = ((pushCopy (pushCopy post.1 pc.2 pre.2).1 post.2 (pushCopy post.1 pc.2 pre.2).2).1,
      (iv.1,(pushCopy (pushCopy post.1 pc.2 pre.2).1 post.2 (pushCopy post.1 pc.2 pre.2).2).2) :: ts.2) := by
    simp only [writeT, writeD, Function.update_self, pushCopy]
    rfl
  rw [eW]
  refine ⟨⟨x1 ++ x2 ++ [.cat pre.2 pc.2] ++ [.cat (pushCopy post.1 pc.2 pre.2).2 post.2],?_,?_⟩,D4.mono (by omega),F4,
    ?_,by simp⟩
  · rw [n1, m1, e2, e1]; simp [List.append_assoc]
  · simp; omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨h0,?_⟩
      rw [n2, m1]
      exact size_le_of_le (by simp; omega)
    · exact hT v hv

/-- The numbers of an interval have at most `m` bits. -/
def IvOK (m : ℕ) (iv : WiringInterval) : Prop :=
  natBitEncoding.size iv.1 ≤ m ∧ natBitEncoding.size iv.2.1 ≤ m ∧ natBitEncoding.size iv.2.2 ≤ m ∧
    natBitEncoding.size (iv.2.1 + iv.2.2) ≤ m

/-- The interval bound holds for every larger bound. -/
theorem ivOK_mono {m m' : ℕ} {iv : WiringInterval} (h : IvOK m iv) (hm : m ≤ m') : IvOK m' iv :=
  ⟨h.1.trans hm,h.2.1.trans hm,h.2.2.1.trans hm,h.2.2.2.trans hm⟩

/-- **One output of a subdivision.** -/
theorem piecesStep_props (st : TableState × ℕ) (o : WiringInterval) {H m : ℕ} (hH : DepthLE st.1.1 H)
    (hF : FOK m st.1.1) (hT : AddrTabOK m st.1.2) (hr : natBitEncoding.size st.2 ≤ m) (ho : IvOK m o)
    (hm : st.1.1.length + 4 * H + 30 ≤ m) :
    (∃ extra, (piecesStep st o).1.1 = st.1.1 ++ extra ∧ extra.length ≤ 4 * H + 18) ∧
      DepthLE (piecesStep st o).1.1 (H + 6) ∧ FOK m (piecesStep st o).1.1 ∧ AddrTabOK m (piecesStep st o).1.2 ∧
      (piecesStep st o).1.2.length = st.1.2.length + 1 ∧ (piecesStep st o).2 < (piecesStep st o).1.1.length := by
  obtain ⟨o0,o1,o2,o12⟩ := ho
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,a1⟩ := pieceFrozen_props st.1.1 st.2 o.2.2 true hH hF (by omega) hr o2
  have hl1 : (pieceFrozen st.1.1 st.2 o.2.2 true).1.length ≤ st.1.1.length + H + 2 := by
    rw [e1, List.length_append]; omega
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,T2,len2⟩ := writeT_props st.1 (pieceFrozen st.1.1 st.2 o.2.2 true) o D1 F1 hT
    (size_le_of_le (by omega)) (by omega) o0 o1 o12
  have hl2 : (writeT st.1 (pieceFrozen st.1.1 st.2 o.2.2 true) o).1.length ≤ st.1.1.length + 3 * H + 11 := by
    rw [e2, List.length_append]; omega
  obtain ⟨⟨x3,e3,l3⟩,D3,F3,a3⟩ := pieceFrozen_props (writeT st.1 (pieceFrozen st.1.1 st.2 o.2.2 true) o).1 st.2 o.2.2
    false D2 F2 (by omega) hr o2
  refine ⟨⟨x1 ++ x2 ++ x3,?_,by simp; omega⟩,D3.mono (by omega),F3,T2,len2,a3⟩
  show (pieceFrozen (writeT st.1 (pieceFrozen st.1.1 st.2 o.2.2 true) o).1 st.2 o.2.2 false).1 = _
  rw [e3, e2, e1]
  simp only [List.append_assoc]

/-- **The outputs of a subdivision**: along `j` outputs the depth bound grows by `6 j` and the program by at most
`j (4 (H + 6 j) + 18)` nodes. -/
theorem piecesFold_props {m : ℕ} : ∀ (outs : List WiringInterval) (st : TableState × ℕ) (H : ℕ),
    DepthLE st.1.1 H → FOK m st.1.1 → AddrTabOK m st.1.2 → natBitEncoding.size st.2 ≤ m → (∀ o ∈ outs, IvOK m o) →
    st.1.1.length + outs.length * (4 * (H + 6 * outs.length) + 18) + 4 * (H + 6 * outs.length) + 30 ≤ m →
    DepthLE (outs.foldl piecesStep st).1.1 (H + 6 * outs.length) ∧ FOK m (outs.foldl piecesStep st).1.1 ∧
      AddrTabOK m (outs.foldl piecesStep st).1.2 ∧ natBitEncoding.size (outs.foldl piecesStep st).2 ≤ m ∧
      (∃ extra, (outs.foldl piecesStep st).1.1 = st.1.1 ++ extra ∧
        extra.length ≤ outs.length * (4 * (H + 6 * outs.length) + 18)) ∧
      (outs.foldl piecesStep st).1.2.length = st.1.2.length + outs.length
  | [], st, H, hH, hF, hT, hr, _, _ => ⟨by simpa using hH,hF,hT,hr,⟨[],by simp,by simp⟩,by simp⟩
  | o :: outs, st, H, hH, hF, hT, hr, ho, hm => by
      simp only [List.length_cons] at hm
      obtain ⟨⟨x1,e1,l1⟩,D1,F1,T1,len1,a1⟩ := piecesStep_props st o hH hF hT hr (ho o List.mem_cons_self) (by nlinarith)
      have hl1 : (piecesStep st o).1.1.length ≤ st.1.1.length + 4 * H + 18 := by rw [e1, List.length_append]; omega
      have hr1 : natBitEncoding.size (piecesStep st o).2 ≤ m := size_le_of_le (by nlinarith)
      obtain ⟨g1,g2,g3,g4,⟨x2,e2,l2⟩,g6⟩ := piecesFold_props outs (piecesStep st o) (H + 6) D1 F1 T1 hr1
        (fun o' ho' => ho o' (List.mem_cons_of_mem _ ho')) (by nlinarith)
      rw [List.foldl_cons]
      refine ⟨g1.mono (by simp only [List.length_cons]; omega),g2,g3,g4,⟨x1 ++ x2,by rw [e2, e1, List.append_assoc],?_⟩,
        by rw [g6, len1]; simp only [List.length_cons]; omega⟩
      simp only [List.length_append, List.length_cons]
      nlinarith

/-- **The bounds of one event on a table state**: the program grows by at most `E H k` nodes, the depth bound by
`12 + 6 k`, the table by at most `k + 2` entries, with `k` the number of intervals of the event. -/
def evBound (H k : ℕ) : ℕ := (k + 1) * (8 * (H + 6 * k) + 60)

/-- The bounds of one event. -/
structure EvProps (m H k : ℕ) (ts ts' : TableState) : Prop where
  ext : ∃ extra, ts'.1 = ts.1 ++ extra ∧ extra.length ≤ evBound H k
  depth : DepthLE ts'.1 (H + 12 + 6 * k)
  fok : FOK m ts'.1
  tab : AddrTabOK m ts'.2
  tabLen : ts'.2.length ≤ ts.2.length + k + 2

/-- Every bounded table state satisfies the event properties with itself. -/
theorem EvProps.refl {m H k : ℕ} {ts : TableState} (hH : DepthLE ts.1 H) (hF : FOK m ts.1) (hT : AddrTabOK m ts.2) :
    EvProps m H k ts ts :=
  ⟨⟨[],by simp,by simp⟩,hH.mono (by omega),hF,hT,by omega⟩

/-- **The continuation event.** -/
theorem contT_props (ts : TableState) (a b : WiringInterval) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (ha : IvOK m a) (hb : IvOK m b) (hm : ts.1.length + 6 * H + 40 ≤ m) :
    EvProps m H 2 ts (contT ts a b) := by
  obtain ⟨-,a1,a2,-⟩ := ha
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,s1⟩ := sliceT_props ts a hH hF hT (by omega) a1 a2
  have hl1 : (sliceD ts.toState a).1.length ≤ ts.1.length + 2 * H + 5 := by rw [e1, List.length_append]; omega
  obtain ⟨b0,b1,-,b12⟩ := hb
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,T2,len2⟩ := writeT_props ts (sliceD ts.toState a) b D1 F1 hT (size_le_of_le (by omega))
    (by omega) b0 b1 b12
  refine ⟨⟨x1 ++ x2,by show (writeT ts (sliceD ts.toState a) b).1 = _; rw [e2, e1, List.append_assoc],?_⟩,
    D2.mono (by omega),F2,T2,by show (writeT ts (sliceD ts.toState a) b).2.length ≤ _; omega⟩
  simp only [List.length_append, evBound]
  nlinarith

/-- **The turn event.** -/
theorem turnT_props (ts : TableState) (a b : WiringInterval) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (ha : IvOK m a) (hb : IvOK m b) (hm : ts.1.length + 6 * H + 40 ≤ m) :
    EvProps m H 2 ts (turnT ts a b) := by
  obtain ⟨-,a1,a2,-⟩ := ha
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,s1⟩ := sliceT_props ts a hH hF hT (by omega) a1 a2
  have hl1 : (sliceD ts.toState a).1.length ≤ ts.1.length + 2 * H + 5 := by rw [e1, List.length_append]; omega
  have h0 : natBitEncoding.size 0 ≤ m := size_le_of_le (Nat.zero_le _)
  have hd : (push (sliceD ts.toState a).1 (.dual (sliceD ts.toState a).2)).1 =
      (sliceD ts.toState a).1 ++ [.dual (sliceD ts.toState a).2] := rfl
  have Dp : DepthLE (push (sliceD ts.toState a).1 (.dual (sliceD ts.toState a).2)).1 (H + 3) :=
    depthLE_push D1 _
  have Fp : FOK m (push (sliceD ts.toState a).1 (.dual (sliceD ts.toState a).2)).1 := by
    rw [hd]
    refine F1.append fun x hx => ?_
    rw [List.mem_singleton.mp hx]
    simp only [decoNodeCode]
    exact ⟨size_le_of_le (by omega),h0,h0⟩
  obtain ⟨b0,b1,-,b12⟩ := hb
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,T2,len2⟩ := writeT_props ts (push (sliceD ts.toState a).1 (.dual (sliceD ts.toState a).2)) b
    Dp Fp hT (size_le_of_le (by simp [push]; omega)) (by rw [hd]; simp; omega) b0 b1 b12
  refine ⟨⟨x1 ++ [.dual (sliceD ts.toState a).2] ++ x2,?_,?_⟩,D2.mono (by omega),F2,T2,?_⟩
  · show (writeT ts (push (sliceD ts.toState a).1 (.dual (sliceD ts.toState a).2)) b).1 = _
    rw [e2, hd, e1]; simp [List.append_assoc]
  · simp only [List.length_append, List.length_singleton, evBound]
    nlinarith
  · show (writeT ts _ b).2.length ≤ _
    omega

/-- **The join event.** -/
theorem joinT_props (ts : TableState) (a b c : WiringInterval) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (ha : IvOK m a) (hb : IvOK m b) (hc : IvOK m c) (hm : ts.1.length + 8 * H + 60 ≤ m) :
    EvProps m H 3 ts (joinT ts a b c) := by
  obtain ⟨-,a1,a2,-⟩ := ha
  obtain ⟨-,b1,b2,-⟩ := hb
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,s1⟩ := sliceT_props ts a hH hF hT (by omega) a1 a2
  have hl1 : (sliceD ts.toState a).1.length ≤ ts.1.length + 2 * H + 5 := by rw [e1, List.length_append]; omega
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,s2⟩ := sliceT_props ((sliceD ts.toState a).1,ts.2) b D1 F1 hT (by simp; omega) b1 b2
  have hsb : sliceD ((sliceD ts.toState a).1,ts.toState.2) b = sliceD (TableState.toState
      ((sliceD ts.toState a).1,ts.2)) b :=
    rfl
  rw [← hsb] at e2 D2 F2 s2
  have hl2 : (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).1.length ≤ ts.1.length + 4 * H + 14 := by
    rw [e2, List.length_append]; simp only at l2 ⊢; omega
  have h0 : natBitEncoding.size 0 ≤ m := size_le_of_le (Nat.zero_le _)
  have sa : natBitEncoding.size (sliceD ts.toState a).2 ≤ m := size_le_of_le (by omega)
  have sb : natBitEncoding.size (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2 ≤ m := size_le_of_le (by omega)
  obtain ⟨p1,p2,Dp,Fp⟩ := pushCopy_props (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).1
    (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2 (sliceD ts.toState a).2 D2 F2 sb sa h0
  obtain ⟨c0,c1,-,c12⟩ := hc
  have hpush : DecoProgram.push (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).1
      (.cat (sliceD ts.toState a).2 (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2) =
      pushCopy (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).1 (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2
        (sliceD ts.toState a).2 := rfl
  obtain ⟨⟨x3,e3,l3⟩,D3,F3,T3,len3⟩ := writeT_props ts (pushCopy (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).1
    (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2 (sliceD ts.toState a).2) c Dp Fp hT
    (by rw [p2]; exact size_le_of_le (by omega)) (by rw [p1]; simp; omega) c0 c1 c12
  refine ⟨⟨x1 ++ x2 ++ [.cat (sliceD ts.toState a).2 (sliceD ((sliceD ts.toState a).1,ts.toState.2) b).2] ++ x3,?_,?_⟩,
    D3.mono (by omega),F3,T3,?_⟩
  · show (writeT ts (DecoProgram.push _ _) c).1 = _
    rw [hpush, e3, p1, e2, e1]; simp [List.append_assoc]
  · simp only [List.length_append, List.length_singleton, evBound]
    nlinarith
  · show (writeT ts _ c).2.length ≤ _
    rw [hpush]; omega

/-- **The cut event.** -/
theorem cutT_props (ts : TableState) (a b c : WiringInterval) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (ha : IvOK m a) (hb : IvOK m b) (hc : IvOK m c) (hm : ts.1.length + 10 * H + 80 ≤ m) :
    EvProps m H 3 ts (cutT ts a b c) := by
  obtain ⟨-,a1,a2,-⟩ := ha
  obtain ⟨b0,b1,b2,b12⟩ := hb
  obtain ⟨c0,c1,-,c12⟩ := hc
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,s1⟩ := sliceT_props ts a hH hF hT (by omega) a1 a2
  set sl := sliceD ts.toState a with hsl
  have hl1 : sl.1.length ≤ ts.1.length + 2 * H + 5 := by rw [e1, List.length_append]; omega
  have ssl : natBitEncoding.size sl.2 ≤ m := size_le_of_le (by omega)
  obtain ⟨⟨x2,e2,l2⟩,D2,F2,a2'⟩ := pieceFrozen_props sl.1 sl.2 b.2.2 true D1 F1 (by omega) ssl b2
  set t₁ := pieceFrozen sl.1 sl.2 b.2.2 true with ht₁
  have hl2 : t₁.1.length ≤ ts.1.length + 3 * H + 9 := by rw [e2, List.length_append]; omega
  obtain ⟨⟨x3,e3,l3⟩,D3,F3,T3,len3⟩ := writeT_props ts t₁ b D2 F2 hT (size_le_of_le (by omega)) (by omega) b0 b1 b12
  set ts₁ := writeT ts t₁ b with hts₁
  have hl3 : ts₁.1.length ≤ ts.1.length + 5 * H + 22 := by rw [e3, List.length_append]; omega
  obtain ⟨⟨x4,e4,l4⟩,D4,F4,a4⟩ := pieceFrozen_props ts₁.1 sl.2 b.2.2 false D3 F3 (by omega) ssl b2
  set t₂ := pieceFrozen ts₁.1 sl.2 b.2.2 false with ht₂
  have hl4 : t₂.1.length ≤ ts.1.length + 6 * H + 31 := by rw [e4, List.length_append]; omega
  obtain ⟨⟨x5,e5,l5⟩,D5,F5,T5,len5⟩ := writeT_props ts₁ t₂ c D4 F4 T3 (size_le_of_le (by omega)) (by omega) c0 c1 c12
  have eq : cutT ts a b c = writeT ts₁ t₂ c := rfl
  rw [eq]
  refine ⟨⟨x1 ++ x2 ++ x3 ++ x4 ++ x5,by rw [e5, e4, e3, e2, e1]; simp [List.append_assoc],?_⟩,D5.mono (by omega),F5,T5,
    by omega⟩
  simp only [List.length_append, evBound]
  nlinarith

/-- **The subdivision event.** -/
theorem subT_props (ts : TableState) (a : WiringInterval) (outs : List WiringInterval) {H m : ℕ}
    (hH : DepthLE ts.1 H) (hF : FOK m ts.1) (hT : AddrTabOK m ts.2) (ha : IvOK m a) (ho : ∀ o ∈ outs, IvOK m o)
    (hm : ts.1.length + 2 * H + 5 + outs.length * (4 * (H + 2 + 6 * outs.length) + 18) + 4 * (H + 2 + 6 * outs.length)
      + 40 ≤ m) :
    EvProps m H (outs.length + 1) ts (subT ts a outs) := by
  obtain ⟨-,a1,a2,-⟩ := ha
  obtain ⟨⟨x1,e1,l1⟩,D1,F1,s1⟩ := sliceT_props ts a hH hF hT (by nlinarith) a1 a2
  have hl1 : (sliceD ts.toState a).1.length ≤ ts.1.length + 2 * H + 5 := by rw [e1, List.length_append]; omega
  obtain ⟨g1,g2,g3,-,⟨x2,e2,l2⟩,g6⟩ := piecesFold_props outs (((sliceD ts.toState a).1,ts.2),(sliceD ts.toState a).2)
    (H + 2) D1 F1 hT (size_le_of_le (by omega)) ho (by simp only; nlinarith)
  have eq : subT ts a outs = (outs.foldl piecesStep (((sliceD ts.toState a).1,ts.2),(sliceD ts.toState a).2)).1 := by
    unfold subT; exact writePiecesT_fold outs _ _
  have h2 : (((sliceD ts.toState a).1,ts.2),(sliceD ts.toState a).2).1.2.length = ts.2.length := rfl
  rw [h2] at g6
  rw [eq]
  refine ⟨⟨x1 ++ x2,by rw [e2]; simp only; rw [e1, List.append_assoc],?_⟩,g1.mono (by omega),g2,g3,by rw [g6]; omega⟩
  simp only [List.length_append, evBound]
  nlinarith

/-- **The bound of an event at its own number of intervals.** -/
def evNeed (H k : ℕ) : ℕ := 2 * H + 5 + k * (4 * (H + 2 + 6 * k) + 18) + 4 * (H + 2 + 6 * k) + 10 * H + 80

/-- **One event of the record on a table state.** -/
theorem stepT_props (ts : TableState) (ev : WiringEvent) {H m : ℕ} (hH : DepthLE ts.1 H) (hF : FOK m ts.1)
    (hT : AddrTabOK m ts.2) (hiv : ∀ iv ∈ ev.2, IvOK m iv) (hm : ts.1.length + evNeed H ev.2.length ≤ m) :
    EvProps m H ev.2.length ts (stepT ts ev) := by
  rw [← stepFlat_eq]
  obtain ⟨k,l⟩ := ev
  simp only at hiv hm ⊢
  unfold stepFlat
  dsimp only
  unfold evNeed at hm
  split_ifs with h1 h2 h3 h4 h5
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    match l, h1.2, hiv with
    | [a,b,c], _, hiv =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil]
      exact cutT_props ts a b c hH hF hT (hiv a (by simp)) (hiv b (by simp)) (hiv c (by simp)) (by simp at hm; omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    match l, h2.2, hiv with
    | [a,b,c], _, hiv =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil]
      exact joinT_props ts a b c hH hF hT (hiv a (by simp)) (hiv b (by simp)) (hiv c (by simp)) (by simp at hm; omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    match l, h3.2, hiv with
    | [a,b], _, hiv =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil]
      exact turnT_props ts a b hH hF hT (hiv a (by simp)) (hiv b (by simp)) (by simp at hm; omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    match l, h4.2, hiv with
    | a :: outs, _, hiv =>
      simp only [List.getD_cons_zero, List.drop_one, List.tail_cons, List.length_cons]
      exact subT_props ts a outs hH hF hT (hiv a (by simp)) (fun o ho => hiv o (List.mem_cons_of_mem _ ho))
        (by simp only [List.length_cons] at hm; nlinarith)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    match l, h5.2, hiv with
    | [a,b], _, hiv =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil]
      exact contT_props ts a b hH hF hT (hiv a (by simp)) (hiv b (by simp)) (by simp at hm; omega)
  · exact EvProps.refl hH hF hT

/-- The event bound is monotone. -/
theorem evBound_mono {H H' k k' : ℕ} (hH : H ≤ H') (hk : k ≤ k') : evBound H k ≤ evBound H' k' := by
  unfold evBound
  exact Nat.mul_le_mul (by omega) (by omega)

/-- The event requirement is monotone. -/
theorem evNeed_mono {H H' k k' : ℕ} (hH : H ≤ H') (hk : k ≤ k') : evNeed H k ≤ evNeed H' k' := by
  unfold evNeed
  have : k * (4 * (H + 2 + 6 * k) + 18) ≤ k' * (4 * (H' + 2 + 6 * k') + 18) := Nat.mul_le_mul hk (by omega)
  omega

/-- The size of a record: one more than the number of intervals, summed over its events. -/
def recordSize (evs : List WiringEvent) : ℕ := (evs.map fun ev => ev.2.length + 1).sum

/-- **The table replay of a record**: along a record of size at most `K` from a program of depth at most `H`, the depth
bound grows by at most `18` per unit of size and the program by at most `evBound (H + 18 K) K` nodes per unit. -/
theorem replayFold_props {m : ℕ} (K : ℕ) : ∀ (evs : List WiringEvent) (ts : TableState) (H : ℕ),
    recordSize evs ≤ K → DepthLE ts.1 (H + 18 * (K - recordSize evs)) → FOK m ts.1 → AddrTabOK m ts.2 →
    (∀ ev ∈ evs, ∀ iv ∈ ev.2, IvOK m iv) →
    ts.1.length + recordSize evs * evBound (H + 18 * K) K + evNeed (H + 18 * K) K ≤ m →
    DepthLE (evs.foldl stepT ts).1 (H + 18 * K) ∧ FOK m (evs.foldl stepT ts).1 ∧ AddrTabOK m (evs.foldl stepT ts).2 ∧
      (evs.foldl stepT ts).1.length ≤ ts.1.length + recordSize evs * evBound (H + 18 * K) K ∧
      (evs.foldl stepT ts).2.length ≤ ts.2.length + 2 * recordSize evs
  | [], ts, H, _, hH, hF, hT, _, _ => ⟨hH.mono (by omega),hF,hT,by simp [recordSize],by simp⟩
  | ev :: evs, ts, H, hK, hH, hF, hT, hiv, hm => by
      have hs : recordSize (ev :: evs) = ev.2.length + 1 + recordSize evs := by simp [recordSize]
      rw [hs] at hK hm
      have hD : H + 18 * (K - (ev.2.length + 1 + recordSize evs)) ≤ H + 18 * K := by omega
      have hk : ev.2.length ≤ K := by omega
      obtain ⟨⟨x,e,l⟩,D1,F1,T1,len1⟩ := stepT_props ts ev (H := H + 18 * (K - (ev.2.length + 1 + recordSize evs)))
        (by rw [hs] at hH; exact hH) hF hT (hiv ev List.mem_cons_self)
        (by have := evNeed_mono hD hk; nlinarith)
      have hb : evBound (H + 18 * (K - (ev.2.length + 1 + recordSize evs))) ev.2.length ≤ evBound (H + 18 * K) K :=
        evBound_mono hD hk
      have hl : (stepT ts ev).1.length ≤ ts.1.length + evBound (H + 18 * K) K := by
        rw [e, List.length_append]; omega
      obtain ⟨g1,g2,g3,g4,g5⟩ := replayFold_props K evs (stepT ts ev) H (by omega)
        (D1.mono (by omega)) F1 T1 (fun ev' hev' => hiv ev' (List.mem_cons_of_mem _ hev')) (by nlinarith)
      rw [List.foldl_cons, hs]
      refine ⟨g1,g2,g3,?_,?_⟩
      · nlinarith
      · omega

end SymPlGH.Record.Direct.CompileProg
