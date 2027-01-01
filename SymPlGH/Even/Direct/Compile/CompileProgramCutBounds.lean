module

public import SymPlGH.Even.Direct.Compile.CompileProgramPiece
public import SymPlGH.Even.Direct.DecoProgramDepth

/-!
# The size of the cuts at the strand starts

See Section 12. A cut of a program of depth at
most `H` (`DecoProgram.DepthLE`) writes at most `H + 1` nodes (`DecoProgram.length_piece`), keeps the
depth bound and returns an address of depth at most `H` (`DecoProgram.depth_piece`), and every number
it writes is a number of the program, an input number or an address of the new program
(`piece_props`, from the closed form of the pushes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.Record.Direct SymPlGH.Record.Direct.DecoProgram

/-- The fields of all nodes have at most `m` bits. -/
def FOK (m : ℕ) (ps : DecoProgram) : Prop :=
  ∀ x ∈ ps, natBitEncoding.size (decoNodeCode x).2.1 ≤ m ∧ natBitEncoding.size (decoNodeCode x).2.2.1 ≤ m ∧
    natBitEncoding.size (decoNodeCode x).2.2.2.1 ≤ m

/-- The bit size of a number is at most the number. -/
theorem nsz_le_self (v : ℕ) : natBitEncoding.size v ≤ v := size_le_of_lt_two_pow Nat.lt_two_pow_self

/-- The bit size of `3` is at most two. -/
theorem nsz_three : natBitEncoding.size 3 ≤ 2 := size_le_of_lt_two_pow (by norm_num)

/-- Number bounds of two programs give the bound for their concatenation. -/
theorem FOK.append {m : ℕ} {ps qs : DecoProgram} (h : FOK m ps) (h' : FOK m qs) : FOK m (ps ++ qs) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- Every length of a program of length `n` is below `2 ^ n`. -/
theorem lensOf_lt (ps : DecoProgram) : ∀ v ∈ lensOf ps, v < 2 ^ ps.length := by
  have := (lensFold_bound ps [] 0 (by simp)).1
  simpa [lensOf] using this

/-- A wrap node with bounded fields has bounded codes. -/
theorem wrapNode_fields {m : ℕ} {w : Wrap} {a : ℕ} (hw : natBitEncoding.size w.2 ≤ m) (ha : natBitEncoding.size a ≤ m)
    (z : natBitEncoding.size 0 ≤ m) :
    natBitEncoding.size (decoNodeCode (wrapNode w a)).2.1 ≤ m ∧ natBitEncoding.size (decoNodeCode (wrapNode w a)).2.2.1 ≤ m ∧
      natBitEncoding.size (decoNodeCode (wrapNode w a)).2.2.2.1 ≤ m := by
  unfold wrapNode
  split_ifs <;> simp only [decoNodeCode] <;> exact ⟨by assumption,by assumption,z⟩

/-- **A cut of a program of bounded depth and bounded numbers.** -/
theorem piece_props (ps : DecoProgram) (i k : ℕ) (fr : Bool) {H m : ℕ} (hH : DepthLE ps H) (hF : FOK m ps)
    (hm : ps.length + H + 2 ≤ m) (hi : natBitEncoding.size i ≤ m) (hk : natBitEncoding.size k ≤ m) :
    (∃ extra, (piece ps i k fr).1 = ps ++ extra ∧ extra.length ≤ H + 1) ∧ DepthLE (piece ps i k fr).1 H ∧
      depth (piece ps i k fr).1 (piece ps i k fr).2 ≤ H ∧ FOK m (piece ps i k fr).1 ∧
      natBitEncoding.size (piece ps i k fr).2 ≤ m := by
  have e := piece_eq_finish ps (ps.length + 1) i k fr (by omega) (by omega)
  obtain ⟨⟨extra,hx⟩,_⟩ := piece_spec ps i k fr
  have hl' : extra.length ≤ H + 1 := by
    have h0 := length_piece ps i k fr
    rw [hx, List.length_append] at h0
    have := hH i
    omega
  obtain ⟨hD,ha⟩ := depth_piece ps hH i k fr
  refine ⟨⟨extra,hx,hl'⟩,hD,ha.trans (hH i),?_⟩
  -- the numbers, from the descent
  have z : natBitEncoding.size 0 ≤ m := (natBitEncoding_size_mono (Nat.zero_le _)).trans (nsz_le_self 0 |>.trans (by omega))
  have hc : CtxOKd m ps (lensOf ps) := by
    refine ⟨nsz_three.trans (by omega),fun x hx => ⟨(hF x hx).1,(hF x hx).2.1⟩,fun v hv => ?_⟩
    exact (size_le_of_lt_two_pow (lensOf_lt ps v hv)).trans (by omega)
  set st := dfold ps (fun j => (lensOf ps).getD j 0) (ps.length + 1) (false,(false,0),(i,k,fr),[]) with hst
  have hok : DOK m st := by
    rw [hst, ← foldl_replicate_dstep]
    exact (dfoldl_ok _ _ (fun c hc' => by rw [List.eq_of_mem_replicate hc']; exact hc)
      ⟨z,hi,hk,fun w hw => by simp at hw⟩).1
  have hl2 : (fun j => (lensOf ps).getD j 0) = len ps := funext (lensOf_getD ps)
  have hr := dresult_dfold ps (fun j => (lensOf ps).getD j 0) (ps.length + 1) i k fr (false,0) []
  rw [← hst, hl2] at hr
  simp only [List.nil_append] at hr
  obtain ⟨_,hb,_,hw⟩ := hok
  have hbase : natBitEncoding.size (pieceF ps (len ps) (ps.length + 1) i k fr).2.1 ≤ m := by
    have := congrArg (fun r : PRes => r.2.1) hr
    simp only at this
    rw [← this]
    unfold dresult
    split_ifs
    · exact ‹natBitEncoding.size st.2.1.2 ≤ m›
    · exact hb
  have hws : ∀ w ∈ (pieceF ps (len ps) (ps.length + 1) i k fr).2.2, natBitEncoding.size w.2 ≤ m := by
    have := congrArg (fun r : PRes => r.2.2) hr
    simp only at this
    rw [← this]
    unfold dresult
    split_ifs <;> exact fun w h => (hw w h).2
  rcases hP : pieceF ps (len ps) (ps.length + 1) i k fr with ⟨ee,aa,ws⟩
  rw [hP] at e hbase hws
  rw [e, finish_eq] at hx ⊢
  simp only at hx ⊢
  simp only [List.append_cancel_left_eq] at hx
  have hlen : (newNodes ps (ee,aa,ws)).length ≤ H + 1 := by
    rw [hx]; exact hl'
  have hb' : natBitEncoding.size (baseAddr ps (ee,aa,ws)) ≤ m := by
    unfold baseAddr
    split_ifs
    · exact (nsz_le_self _).trans (by omega)
    · exact hbase
  have hlw : ws.length ≤ H + 1 := by
    have : (newNodes ps (ee,aa,ws)).length = nbot (ee,aa,ws) + ws.length := by
      unfold newNodes nbot; split_ifs <;> simp [Nat.add_comm]
    omega
  refine ⟨hF.append fun x hx => ?_,?_⟩
  · unfold newNodes at hx
    rcases List.mem_append.mp hx with hx | hx
    · split_ifs at hx
      · rw [List.mem_singleton.mp hx]; exact ⟨z,z,z⟩
      · simp at hx
    · obtain ⟨j,hj,rfl⟩ := List.mem_mapIdx.mp hx
      simp only [List.length_reverse] at hj
      refine wrapNode_fields (hws _ (List.mem_reverse.mp (List.getElem_mem _))) ?_ z
      split_ifs
      · exact hb'
      · exact (nsz_le_self _).trans (by unfold nbot; split_ifs <;> omega)
  · unfold finAddr
    dsimp only
    split_ifs
    · exact hb'
    · refine (nsz_le_self _).trans ?_
      unfold nbot
      dsimp only
      split_ifs <;> omega

end SymPlGH.Record.Direct.CompileProg
