module

public import SymPlGH.Even.Direct.OrbitKeysProgFold

/-!
# The bound of the states of the fold of the records

See Lemma 14.34.

Along the fold of the records with their lengths read off the entries, the new nodes stay at most fourteen for every
bit of the records, their numbers stay below one bound `2 ^ (A + M)` with `M` quadratic in the size `A` of the input,
and the intervals of copies stay inside the blocks (`foldl_recStepE_inv`); so the states are cubic in the input
(`rec_prefixBound`), and the fold is a program (`recFoldProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.Algorithm.Bands
open SymPlGH.Record.Direct.KeyRuns
open SymPlGH.Record.Direct.CompileProg (NB BB crecBits recBitsOKF_of_size lt_two_pow_of_size size_le_of_lt_two_pow
  listBitEncoding_size_eq_sum)

/-! ## The numbers of a record -/

/-- Record number bounds hold for every larger bound. -/
theorem recNumsLT_mono {V V' : ℕ} (h : V ≤ V') : ∀ {r : CRecord ℕ}, RecNumsLT V r → RecNumsLT V' r
  | .iso _ _ _, hr => by simp only [RecNumsLT] at hr ⊢; omega
  | .move _ _ _ _, hr => by simp only [RecNumsLT] at hr ⊢; omega
  | .batch _ _ sl _, hr => by
      simp only [RecNumsLT] at hr ⊢
      exact ⟨by omega, fun x hx => ⟨by have := (hr.2 x hx).1; omega, by have := (hr.2 x hx).2; omega⟩⟩

/-- **The numbers of a record are below two to its bits**, and it writes at most fourteen nodes for every bit. -/
theorem recNums_of_size (r : CRecord ℕ) :
    RecNumsLT (2 ^ crecBits.size r) r ∧ recW r < 2 ^ crecBits.size r ∧ recCount r ≤ 14 + 10 * crecBits.size r := by
  have hr := recBitsOKF_of_size r (le_refl _)
  generalize crecBits.size r = S at hr ⊢
  have hpos : 0 < 2 ^ S := Nat.two_pow_pos S
  cases r with
  | iso w ρ f =>
      obtain ⟨hw, -⟩ := hr
      have := lt_two_pow_of_size (nsz_bits hw)
      exact ⟨this, this, by simp only [recCount]; omega⟩
  | move l s ρ f =>
      obtain ⟨hl, hs, -⟩ := hr
      exact ⟨⟨lt_two_pow_of_size hl, lt_two_pow_of_size hs⟩, by simp only [recW]; omega, by simp only [recCount]; omega⟩
  | batch k t sl img =>
      obtain ⟨hk, hsl, -, hx, hsum⟩ := hr
      refine ⟨⟨lt_two_pow_of_size hsum, fun x hxs => ⟨lt_two_pow_of_size (hx x hxs).1,
        lt_two_pow_of_size (hx x hxs).2.1⟩⟩, by simp only [recW]; omega, by simp only [recCount]; omega⟩

/-- The repetition length of entries below `B` is at most the length times `B`. -/
theorem repLen_le_mul {B : ℕ} {l : List (ℕ × ℕ × ℕ)} (h : ∀ x ∈ l, x.2.2 < B) : repLen l ≤ l.length * B := by
  have := sum_le_length_mul (l := l.map fun r => r.2.2) (m := B) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (h y hy).le)
  simpa [repLen] using this

/-! ## The invariant of the fold -/

/-- **The invariant of the fold of the records**: new nodes after the first ones, with numbers below `V`, at most
`recCount` for every record; new intervals after the first ones, at most one for every block and record, with numbers
below `B`; the pair below `V`. -/
theorem foldl_recStepE_inv {V B n R pb L : ℕ} (blocks : List (ℕ × ℕ × ℕ)) (bits : ℕ → Bool) (d0 : List KNode)
    (rl0 : List (ℕ × ℕ × ℕ)) (hV : 4 ≤ V) (hblk : (blocks.map fun b => b.2.2).sum < V)
    (hblkB : ∀ b ∈ blocks, b.1 < B ∧ b.2.2 < B) :
    ∀ (cs : List (CRecord ℕ × ℕ)) (st : ESt) (e : List KNode) (es : List (ℕ × ℕ × ℕ)),
      st.1 = d0 ++ e → (∀ z ∈ e, KnodeLT V z) → st.2.1 = rl0 ++ es → (∀ x ∈ es, x.1 < B ∧ x.2.1 < B ∧ x.2.2 < B) →
      st.2.2.1 < V → st.2.2.2 < V → (∀ c ∈ cs, pb + c.2 < V ∧ RecNumsLT V c.1 ∧ c.2 + recW c.1 < B) →
      n + d0.length + e.length + (cs.map fun c => recCount c.1).sum ≤ V →
      R + repLen rl0 + (es.length + cs.length * blocks.length) * B < V →
      ∃ e' es', (cs.foldl (recStepE n R pb L blocks bits) st).1 = d0 ++ e' ∧
        e'.length ≤ e.length + (cs.map fun c => recCount c.1).sum ∧ (∀ z ∈ e', KnodeLT V z) ∧
        (cs.foldl (recStepE n R pb L blocks bits) st).2.1 = rl0 ++ es' ∧
        es'.length ≤ es.length + cs.length * blocks.length ∧ (∀ x ∈ es', x.1 < B ∧ x.2.1 < B ∧ x.2.2 < B) ∧
        (cs.foldl (recStepE n R pb L blocks bits) st).2.2.1 < V ∧
        (cs.foldl (recStepE n R pb L blocks bits) st).2.2.2 < V
  | [], st, e, es, h1, h2, h3, h4, h5, h6, _, _, _ => ⟨e, es, h1, by simp, h2, h3, by simp, h4, h5, h6⟩
  | ⟨r, len⟩ :: cs, st, e, es, h1, h2, h3, h4, h5, h6, hc, hroom, hR => by
      obtain ⟨hpc, hrc, hwc⟩ := hc (r, len) List.mem_cons_self
      simp only at hpc hrc hwc
      have hlen : st.1.length = d0.length + e.length := by rw [h1, List.length_append]
      have hrep : repLen st.2.1 ≤ repLen rl0 + es.length * B := by
        rw [h3, repLen_append]
        have := repLen_le_mul (fun x hx => (h4 x hx).2.2)
        omega
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hroom hR
      have hsm : (cs.length + 1) * blocks.length = cs.length * blocks.length + blocks.length := Nat.succ_mul _ _
      have hm1 : es.length * B ≤ (es.length + (cs.length + 1) * blocks.length) * B := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨e1, es1, g1, g2, g3, g4, g5, g6, g7, g8⟩ := recStepE_grow (n := n) (R := R) (pb := pb) (L := L) blocks
        bits st r len hV h5 h6 (by omega) hpc (by omega) hblk hrc
      have hes1 : ∀ x ∈ es ++ es1, x.1 < B ∧ x.2.1 < B ∧ x.2.2 < B := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h4 x hx
        · obtain ⟨b, hb, k1, k2, k3⟩ := g6 x hx
          have := hblkB b hb
          exact ⟨by omega, by omega, by omega⟩
      have hm2 : ((es ++ es1).length + cs.length * blocks.length) * B ≤
          (es.length + (cs.length + 1) * blocks.length) * B := Nat.mul_le_mul_right _ (by simp; omega)
      obtain ⟨e', es', f1, f2, f3, f4, f5, f6, f7, f8⟩ := foldl_recStepE_inv (n := n) (R := R) (pb := pb) (L := L)
        blocks bits d0 rl0 hV hblk hblkB cs
        (recStepE n R pb L blocks bits st (r, len)) (e ++ e1) (es ++ es1) (by rw [g1, h1, List.append_assoc])
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact h2 z hz
          · exact g3 z hz) (by rw [g4, h3, List.append_assoc]) hes1 g7 g8
        (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) (by simp only [List.length_append]; omega) (by omega)
      refine ⟨e', es', f1, ?_, f3, f4, ?_, f6, f7, f8⟩
      · simp only [List.length_append] at f2
        simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.length_append] at f5
        simp only [List.length_cons]
        omega

/-! ## The bound of the states -/

/-- `2 ^ A * x` is below `2 ^ (A + x)`. -/
theorem two_pow_mul_lt (A x : ℕ) : 2 ^ A * x < 2 ^ (A + x) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos A)

/-- `2 * 2 ^ A` is at most `2 ^ (A + M)` for `M ≥ 1`. -/
theorem two_mul_two_pow_le {A M : ℕ} (h : 1 ≤ M) : 2 * 2 ^ A ≤ 2 ^ (A + M) := by
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show A + 1 ≤ A + M by omega)
  rw [Nat.pow_succ] at this
  omega

/-- The constant of the bound of the states of the fold of the records. -/
def recConstant : ℕ := 20000

/-- **The numbers of a list of intervals are below two to its bits.** -/
theorem reps_lt_of_size {A : ℕ} {l : List (ℕ × ℕ × ℕ)} (hl : RepsB.size l ≤ A) :
    ∀ x ∈ l, x.1 < 2 ^ A ∧ x.2.1 < 2 ^ A ∧ x.2.2 < 2 ^ A := by
  intro x hx
  have h1 : (prodBitEncoding NB (prodBitEncoding NB NB)).size x ≤ RepsB.size l :=
    elementSize_le_listBitEncodingSize _ hx
  have e3 : (prodBitEncoding NB (prodBitEncoding NB NB)).size x = 2 * natBitEncoding.size x.1 + 1 +
      (2 * natBitEncoding.size x.2.1 + 1 + natBitEncoding.size x.2.2) := by
    simp only [prodBitEncoding_size, NB]
  exact ⟨lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega)⟩

/-- **The fixed data and the first state of the fold are below the bits of the input.** -/
theorem fst_bounds {A : ℕ} (prm : Prm) (st : ESt) (h : fStB.size (prm, st) ≤ A) :
    prm.1.1.1 < 2 ^ A ∧ prm.1.1.2 < 2 ^ A ∧ prm.1.2.1 < 2 ^ A ∧ st.2.2.1 < 2 ^ A ∧ st.2.2.2 < 2 ^ A ∧
      st.1.length ≤ A ∧ prm.2.1.length ≤ A ∧ st.2.1.length ≤ A ∧
      (∀ b ∈ prm.2.1, b.1 < 2 ^ A ∧ b.2.1 < 2 ^ A ∧ b.2.2 < 2 ^ A) ∧
      (∀ x ∈ st.2.1, x.1 < 2 ^ A ∧ x.2.1 < 2 ^ A ∧ x.2.2 < 2 ^ A) := by
  obtain ⟨⟨⟨⟨n, R⟩, ⟨pb, L⟩⟩, ⟨blocks, bl⟩⟩, ⟨d0, rl0, q0⟩⟩ := prm, st
  have hst : fStB.size ((((n, R), (pb, L)), (blocks, bl)), (d0, rl0, q0)) =
      2 * (2 * (2 * (2 * natBitEncoding.size n + 1 + natBitEncoding.size R) + 1 + (2 * natBitEncoding.size pb + 1 +
        natBitEncoding.size L)) + 1 + (2 * RepsB.size blocks + 1 + (listBitEncoding BB).size bl)) + 1 +
        (2 * kNsB.size d0 + 1 + (2 * RepsB.size rl0 + 1 + (2 * natBitEncoding.size q0.1 + 1 +
          natBitEncoding.size q0.2))) := by
    simp only [prodBitEncoding_size]
  have h1 : d0.length ≤ kNsB.size d0 := length_le_listBitEncodingSize knodeBits d0
  have h2 : blocks.length ≤ RepsB.size blocks := length_le_listBitEncodingSize _ blocks
  have h3 : rl0.length ≤ RepsB.size rl0 := length_le_listBitEncodingSize _ rl0
  simp only
  exact ⟨lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega),
    lt_two_pow_of_size (by omega), lt_two_pow_of_size (by omega), by omega, by omega, by omega,
    reps_lt_of_size (by omega), reps_lt_of_size (by omega)⟩

/-- **The records consumed write at most fourteen nodes for every bit of the entries**, and are at most as many. -/
theorem consumed_bounds {A : ℕ} {entries consumed remaining : List (CRecord ℕ × ℕ)}
    (hsplit : entries = consumed ++ remaining) (h : (listBitEncoding fEntB).size entries ≤ A) :
    (consumed.map fun c => recCount c.1).sum ≤ 14 * A ∧ consumed.length ≤ A ∧ ∀ c ∈ consumed, fEntB.size c ≤ A := by
  have hcs : (consumed.map fun c => fEntB.size c + 1).sum ≤ A := by
    have e1 := listBitEncoding_size_eq_sum fEntB entries
    have e2 : (consumed.map fun c => fEntB.size c + 1).sum ≤ (entries.map fun c => fEntB.size c + 1).sum := by
      rw [hsplit, List.map_append, List.sum_append]
      omega
    omega
  refine ⟨?_, ?_, fun c hc => ?_⟩
  · have h1 : (consumed.map fun c => recCount c.1).sum ≤ (consumed.map fun c => 14 * (fEntB.size c + 1)).sum :=
      List.sum_le_sum fun c _ => by
        have := (recNums_of_size c.1).2.2
        have e : fEntB.size c = 2 * crecBits.size c.1 + 1 + natBitEncoding.size c.2 := prodBitEncoding_size _ _ _
        omega
    rw [List.sum_map_mul_left] at h1
    omega
  · have := length_le_listBitEncodingSize fEntB entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  · have hc' : c ∈ entries := by rw [hsplit]; exact List.mem_append_left _ hc
    have := elementSize_le_listBitEncodingSize fEntB hc'
    omega

/-- A polynomial bound used for the record fold. -/
theorem rec_poly (A : ℕ) : 4 * ((14 * A) * (5 * (A + (2 * A * A + 16 * A + 2)) + 10 + 1) + 1) +
    4 * ((A * A) * (5 * (A + 1) + 2 + 1) + 1) + 3 * (A + (2 * A * A + 16 * A + 2)) + 1 + A + 10 ≤
      20000 * (A + 1) ^ 3 := by
  nlinarith

/-- **The size of a final state**: the first state with at most `14 A` new nodes with numbers below `2 ^ (A + M)` and
at most `A ^ 2` new intervals with numbers below `2 ^ (A + 1)`. -/
theorem final_size {A : ℕ} (prm : Prm) (d0 e' : List KNode) (rl0 es' : List (ℕ × ℕ × ℕ)) (q0 q' : ℕ × ℕ)
    (hA : 2 * fStB.size (prm, (d0, rl0, q0)) ≤ A) (he : e'.length ≤ 14 * A)
    (hlt : ∀ z ∈ e', KnodeLT (2 ^ (A + (2 * A * A + 16 * A + 2))) z) (hes : es'.length ≤ A * A)
    (hx : ∀ x ∈ es', x.1 < 2 * 2 ^ A ∧ x.2.1 < 2 * 2 ^ A ∧ x.2.2 < 2 * 2 ^ A)
    (hq1 : q'.1 < 2 ^ (A + (2 * A * A + 16 * A + 2))) (hq2 : q'.2 < 2 ^ (A + (2 * A * A + 16 * A + 2))) :
    fStB.size (prm, (d0 ++ e', rl0 ++ es', q')) ≤ 20000 * (A + 1) ^ 3 := by
  have hst : fStB.size (prm, (d0, rl0, q0)) = 2 * prmB.size prm + 1 + (2 * kNsB.size d0 + 1 + (2 * RepsB.size rl0 + 1 +
      prB.size q0)) := by
    simp only [prodBitEncoding_size]
  have hfin : fStB.size (prm, (d0 ++ e', rl0 ++ es', q')) = 2 * prmB.size prm + 1 + (2 * kNsB.size (d0 ++ e') + 1 +
      (2 * RepsB.size (rl0 ++ es') + 1 + prB.size q')) := by
    simp only [prodBitEncoding_size]
  have happ1 : kNsB.size (d0 ++ e') + 2 = kNsB.size d0 + kNsB.size e' := listBitEncoding_size_append knodeBits d0 e'
  have happ2 : RepsB.size (rl0 ++ es') + 2 = RepsB.size rl0 + RepsB.size es' :=
    listBitEncoding_size_append _ rl0 es'
  have hke := knsB_size_le hlt
  have hre : RepsB.size es' ≤ 2 * (es'.length * (5 * (A + 1) + 2 + 1) + 1) :=
    listBitEncoding_size_le _ es' (5 * (A + 1) + 2) fun x hx' => by
      obtain ⟨x1, x2, x3⟩ := hx x hx'
      have hp : 2 * 2 ^ A = 2 ^ (A + 1) := by rw [Nat.pow_succ]; ring
      have s1 := size_le_of_lt_two_pow (show x.1 < 2 ^ (A + 1) by omega)
      have s2 := size_le_of_lt_two_pow (show x.2.1 < 2 ^ (A + 1) by omega)
      have s3 := size_le_of_lt_two_pow (show x.2.2 < 2 ^ (A + 1) by omega)
      have e3 : (prodBitEncoding NB (prodBitEncoding NB NB)).size x = 2 * natBitEncoding.size x.1 + 1 +
          (2 * natBitEncoding.size x.2.1 + 1 + natBitEncoding.size x.2.2) := by
        simp only [prodBitEncoding_size, NB]
      omega
  have hpq := prB_size_le hq1 hq2
  have k1 : e'.length * (5 * (A + (2 * A * A + 16 * A + 2)) + 10 + 1) ≤
      (14 * A) * (5 * (A + (2 * A * A + 16 * A + 2)) + 10 + 1) := Nat.mul_le_mul_right _ he
  have k2 : es'.length * (5 * (A + 1) + 2 + 1) ≤ (A * A) * (5 * (A + 1) + 2 + 1) := Nat.mul_le_mul_right _ hes
  have k3 := rec_poly A
  omega

/-- **The bound of the room of the fold**: the numbers of nodes, the copies and the blocks fit `2 ^ (A + M)`. -/
theorem fold_room {A n d c R rp cb sb : ℕ} (hn : n < 2 ^ A) (hd : d ≤ A) (hc : c ≤ 14 * A) (hR : R < 2 ^ A)
    (hrp : rp ≤ A * 2 ^ A) (hcb : cb ≤ A * A) (hsb : sb ≤ A * 2 ^ A) :
    n + d + 0 + c ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) ∧
      R + rp + cb * (2 * 2 ^ A) < 2 ^ (A + (2 * A * A + 16 * A + 2)) ∧ sb < 2 ^ (A + (2 * A * A + 16 * A + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := pow_add_room A (15 * A)
    have h2 : 2 ^ (A + 15 * A) ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  · have h1 : cb * (2 * 2 ^ A) ≤ A * A * (2 * 2 ^ A) := Nat.mul_le_mul_right _ hcb
    have h2 := two_pow_mul_lt A (1 + A + 2 * A * A)
    have h3 : 2 ^ (A + (1 + A + 2 * A * A)) ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h4 : 2 ^ A * (1 + A + 2 * A * A) = 2 ^ A + A * 2 ^ A + A * A * (2 * 2 ^ A) := by ring
    omega
  · have h1 := two_pow_mul_lt A A
    have h2 : 2 ^ (A + A) ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h3 : A * 2 ^ A = 2 ^ A * A := Nat.mul_comm _ _
    omega

/-- The intermediate states of the record fold are bounded by a monomial in the input size. -/
theorem rec_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound fStB fEntB recStepF (monomialMajorant recConstant 3) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding fStB fEntB).size (st, entries) =
      2 * fStB.size st + 1 + (listBitEncoding fEntB).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding fStB fEntB).size (st, entries) = A at hin ⊢
  obtain ⟨prm, ⟨d0, rl0, q0⟩⟩ := st
  have run : TM2ThreadedListFold.stateAfter recStepF (prm, (d0, rl0, q0)) consumed =
      (prm, consumed.foldl (recStepE prm.1.1.1 prm.1.1.2 prm.1.2.1 prm.1.2.2 prm.2.1 (fun f => prm.2.2.getD f false))
        (d0, rl0, q0)) := foldl_recStepF _ consumed _
  rw [run]
  obtain ⟨hn, hR, hpb, hq1, hq2, hd0, hbl, hrl, hblkA, hrlA⟩ := fst_bounds (A := A) prm (d0, rl0, q0) (by omega)
  simp only at hq1 hq2 hd0 hrl hrlA
  obtain ⟨hcount, hcl, hent⟩ := consumed_bounds (A := A) hsplit (by omega)
  have hrep0 : repLen rl0 ≤ A * 2 ^ A :=
    (repLen_le_mul fun x hx => (hrlA x hx).2.2).trans (Nat.mul_le_mul_right _ hrl)
  have hsumb : (prm.2.1.map fun b => b.2.2).sum ≤ A * 2 ^ A := by
    have := sum_le_length_mul (l := prm.2.1.map fun b => b.2.2) (m := 2 ^ A) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hblkA y hy).2.2.le)
    rw [List.length_map] at this
    exact this.trans (Nat.mul_le_mul_right _ hbl)
  obtain ⟨hroom, hRV, hblkV⟩ := fold_room hn hd0 hcount hR hrep0 (Nat.mul_le_mul hcl hbl) hsumb
  have hAV : 2 ^ A ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV4 : 4 ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ A + (2 * A * A + 16 * A + 2) by omega)
    simpa using this
  have hBV : 2 * 2 ^ A ≤ 2 ^ (A + (2 * A * A + 16 * A + 2)) := two_mul_two_pow_le (by omega)
  have hentV : ∀ c ∈ consumed, prm.1.2.1 + c.2 < 2 ^ (A + (2 * A * A + 16 * A + 2)) ∧
      RecNumsLT (2 ^ (A + (2 * A * A + 16 * A + 2))) c.1 ∧ c.2 + recW c.1 < 2 * 2 ^ A := by
    intro c hc
    have h1 := hent c hc
    have e : fEntB.size c = 2 * crecBits.size c.1 + 1 + natBitEncoding.size c.2 := prodBitEncoding_size _ _ _
    have hc2 : c.2 < 2 ^ A := lt_two_pow_of_size (by omega)
    obtain ⟨g1, g2, -⟩ := recNums_of_size c.1
    have hS : 2 ^ crecBits.size c.1 ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, recNumsLT_mono (by omega) g1, by omega⟩
  obtain ⟨e', es', f1, f2, f3, f4, f5, f6, f7, f8⟩ := foldl_recStepE_inv (V := 2 ^ (A + (2 * A * A + 16 * A + 2)))
    (B := 2 * 2 ^ A) (n := prm.1.1.1) (R := prm.1.1.2) (pb := prm.1.2.1) (L := prm.1.2.2) prm.2.1
    (fun f => prm.2.2.getD f false) d0 rl0 hV4 hblkV
    (fun b hb => ⟨by have := (hblkA b hb).1; omega, by have := (hblkA b hb).2.2; omega⟩) consumed (d0, rl0, q0) [] []
    (by simp) (by simp) (by simp) (by simp) (by simp only; omega) (by simp only; omega) hentV (by simpa using hroom)
    (by simpa using hRV)
  generalize consumed.foldl (recStepE prm.1.1.1 prm.1.1.2 prm.1.2.1 prm.1.2.2 prm.2.1
    (fun f => prm.2.2.getD f false)) (d0, rl0, q0) = fin at f1 f4 f7 f8 ⊢
  obtain ⟨d', rl', q'⟩ := fin
  simp only at f1 f4 f7 f8
  subst f1 f4
  simp only [List.length_nil, Nat.zero_add] at f2 f5
  rw [monomialMajorant_eval, recConstant]
  exact final_size prm d0 e' rl0 es' q0 q' (by omega) (by omega) f3 (f5.trans (Nat.mul_le_mul hcl hbl)) f6 f7 f8

/-- **The fold of the records with their lengths**, as a program (input: the fixed data with the first state, and the
records with the lengths before them). -/
def recFoldProgram : Program ((Prm × ESt) × List (CRecord ℕ × ℕ)) (Prm × ESt)
    (TM2ThreadedListFold.inputEncoding fStB fEntB) fStB :=
  threadedListFold fStB fEntB recClient recConstant 3 rec_prefixBound

/-- Running the record fold program folds the record step over the records. -/
theorem recFoldProgram_run (prm : Prm) (st : ESt) (cs : List (CRecord ℕ × ℕ)) :
    recFoldProgram.run ((prm, st), cs) = (prm, cs.foldl (recStepE prm.1.1.1 prm.1.1.2 prm.1.2.1 prm.1.2.2 prm.2.1
      (fun f => prm.2.2.getD f false)) st) := by
  show cs.foldl (fun s c => recStepF (s, c)) (prm, st) = _
  exact foldl_recStepF prm cs st

end SymPlGH.Record.Direct.OrbitKeys
