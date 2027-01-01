module

public import SymPlGH.Decision.Even.Exist.CompletedBasis
public import SymPlGH.Even.Support.Assoc

/-!
# The blocks of every pair and the shortest paths of the names

Theorem 42.2 (native unitary decompositions; bounding the simple support), for the
frame of the construction at FRT.

* `card_le_of_coblocks`: a family of coisometries onto nonzero spaces whose squares sum to the identity has at most
  as many members as the dimension of its source (the trace of the identity).
* `RemData.no_unit_block`: no native coisometry maps the word of the unit and a name onto the unit (the name is not
  equivalent to the unit).
* `RemData.exists_pairBlocks`: every pair of a code and a remainder has native coisometric blocks onto names or the
  unit, at most as many as the dimension of the pair, none onto the unit when the pair is the unit and a name.
* `RemData.blockSysOf`: the block system of these blocks at the pairs of a name or the unit and a whole letter.
* `BlockSys.exists_shortPath`, `BlockSys.exists_namePaths`: every name is reached by a path from the unit of at most
  as many steps as there are names (a shortest path visits distinct codes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Even.Support SymPlGH.Even.Support.NativeObject SymPlGH.TwoSorted SymPlGH.Record.Direct Matrix
open SymPlGH.NativeOwner SymPlGH.Decision.Compile SymPlGH.Decision.Even.Cert
open scoped Matrix Kronecker BigOperators

/-- **Coisometries onto nonzero spaces with squares summing to the identity are at most the dimension of their
source**: the trace of the identity is the sum of the traces of the squares, each the dimension of its target. -/
theorem card_le_of_coblocks {X : Type} [Fintype X] [DecidableEq X] {m : ℕ} {Y : Fin m → Type}
    [∀ k, Fintype (Y k)] [∀ k, DecidableEq (Y k)] (e : ∀ k, Matrix (Y k) X ℂ)
    (hsum : ∑ k, (e k)ᴴ * e k = 1) (hco : ∀ k, e k * (e k)ᴴ = 1) (hpos : ∀ k, 0 < Fintype.card (Y k)) :
    m ≤ Fintype.card X := by
  have h1 : Matrix.trace (∑ k, (e k)ᴴ * e k) = Matrix.trace (1 : Matrix X X ℂ) := by rw [hsum]
  rw [Matrix.trace_sum, Matrix.trace_one] at h1
  have h2 : ∀ k, Matrix.trace ((e k)ᴴ * e k) = (Fintype.card (Y k) : ℂ) := fun k => by
    rw [Matrix.trace_mul_comm, hco k, Matrix.trace_one]
  simp only [h2] at h1
  have h3 : (∑ k, Fintype.card (Y k) : ℕ) = Fintype.card X := by exact_mod_cast h1
  calc m = ∑ _k : Fin m, 1 := by simp
    _ ≤ ∑ k, Fintype.card (Y k) := Finset.sum_le_sum fun k _ => hpos k
    _ = Fintype.card X := h3

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {E : EvenTableLetters D DL DR C}

namespace RemData

variable (Q : RemData E) (K : KindObjs D.residuePalette)

/-- The one-letter word of the unit or a name is not zero. -/
theorem card_one_pos {nN : ℕ} (hN : Q.Names nN) {c : ℕ} (hc : c ≤ nN) :
    0 < Fintype.card (wordObj (Q.family K).obj [ELtr.rem c]).X := by
  refine Fintype.card_pos_iff.mpr ?_
  rcases c with _ | r
  · exact ⟨((), ())⟩
  · exact ⟨(⟨0, Q.name_sz_pos hN (by omega)⟩, ())⟩

/-- **No block of the unit and a name ends at the unit**: a native map from the word of the unit and a name onto the
unit vanishes (Schur), so it is no coisometry. -/
theorem no_unit_block (Mi : MirrorData D.residuePalette) {nN : ℕ} (hN : Q.Names nN) {l : ℕ} (hl : l < nN)
    (e : Matrix (wordObj (Q.family K).obj [ELtr.rem 0]).X
      (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]).X ℂ)
    (he : e ∈ (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]).Hom
      (wordObj (Q.family K).obj [ELtr.rem 0])) : e * eᴴ ≠ 1 := by
  intro h1
  let u : Matrix (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]).X
      (wordObj (Q.family K).obj [ELtr.rem (l + 1)]).X ℂ := lunit (wordObj (Q.family K).obj [ELtr.rem (l + 1)])
  have hu : u ∈ (wordObj (Q.family K).obj [ELtr.rem (l + 1)]).Hom
      (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]) := lunit_mem _
  have hu' : u * uᴴ = 1 := lunit_coiso _
  have hg : e * u ∈ (wordObj (Q.family K).obj [ELtr.rem (l + 1)]).Hom (wordObj (Q.family K).obj [ELtr.rem 0]) :=
    comp_mem hu he
  have h0 := Q.word_hom_ne K Mi hN (c := l + 1) (c' := 0) (by omega) (Nat.zero_le _) (by omega) hg
  have he0 : e = 0 := by
    calc e = e * (u * uᴴ) := by rw [hu', Matrix.mul_one]
      _ = (e * u) * uᴴ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  rw [he0, Matrix.zero_mul] at h1
  have : Nonempty (wordObj (Q.family K).obj [ELtr.rem 0]).X := ⟨((), ())⟩
  exact zero_ne_one h1

/-- **The blocks of a pair** (Section 42 and Theorem 42.2): native coisometries from the word of a code and a remainder
onto names
or the unit, indexed by all numbers (zero after the last), whose squares sum to the identity when the pair is a
pair of the remainders, at most as many as the dimension of the pair, and none onto the unit when the pair is the
unit and a name. -/
theorem exists_pairBlocks (Mi : MirrorData D.residuePalette) {wl : ℕ → Word} {nN n : ℕ} (hN : Q.Names nN)
    (hL : Q.Letters wl nN n) (hC : Q.Complete wl nN n) (c l : ℕ) :
    ∃ (m : ℕ) (code : ℕ → ℕ) (e : ∀ k, Matrix (wordObj (Q.family K).obj [ELtr.rem (code k)]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ),
      (∀ k, code k ≤ nN) ∧
      (∀ k, e k ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
        (wordObj (Q.family K).obj [ELtr.rem (code k)])) ∧
      (c ≤ nN + 2 * n → l < nN + 2 * n → ∑ k : Fin m, (e k)ᴴ * e k = 1) ∧
      (c ≤ nN + 2 * n → l < nN + 2 * n → ∀ k < m, e k * (e k)ᴴ = 1) ∧
      m ≤ (Q.family K).sz (ELtr.rem c) * (Q.family K).sz (ELtr.rem (l + 1)) ∧
      (c = 0 → l < nN → ∀ k < m, code k ≠ 0) := by
  classical
  by_cases h : c ≤ nN + 2 * n ∧ l < nN + 2 * n
  · obtain ⟨m, code, e, hcode, hmem, hsum, hco⟩ := Q.exists_coblocks K Mi hN hL hC [c, l + 1] (by
      intro c' hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl <;> omega)
    let S : ℕ → Σ r : ℕ, Matrix (wordObj (Q.family K).obj [ELtr.rem r]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ :=
      fun k => if hk : k < m then ⟨code ⟨k, hk⟩, e ⟨k, hk⟩⟩ else ⟨0, 0⟩
    have hS : ∀ k (hk : k < m), S k = ⟨code ⟨k, hk⟩, e ⟨k, hk⟩⟩ := fun k hk => dite_eq_left hk
    have hS' : ∀ k, ¬ k < m → S k = ⟨0, 0⟩ := fun k hk => dite_eq_right hk
    have key : ∀ (r : ℕ) (f : Matrix (wordObj (Q.family K).obj [ELtr.rem r]).X
        (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]).X ℂ),
        f ∈ (wordObj (Q.family K).obj [ELtr.rem 0, ELtr.rem (l + 1)]).Hom (wordObj (Q.family K).obj [ELtr.rem r]) →
        f * fᴴ = 1 → l < nN → r ≠ 0 := by
      intro r f hf hff hl hr
      subst hr
      exact Q.no_unit_block K Mi hN hl f hf hff
    have hgen : ∀ (k : ℕ) (hk : k < m) (Pr : (Σ r : ℕ, Matrix (wordObj (Q.family K).obj [ELtr.rem r]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ) → Prop),
        Pr ⟨code ⟨k, hk⟩, e ⟨k, hk⟩⟩ → Pr (S k) := fun k hk Pr h => by rw [hS k hk]; exact h
    have hgen' : ∀ (k : ℕ), ¬ k < m → ∀ (Pr : (Σ r : ℕ, Matrix (wordObj (Q.family K).obj [ELtr.rem r]).X
        (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ) → Prop),
        Pr ⟨0, 0⟩ → Pr (S k) := fun k hk Pr h => by rw [hS' k hk]; exact h
    refine ⟨m, fun k => (S k).1, fun k => (S k).2, fun k => ?_, fun k => ?_, fun _ _ => ?_, fun _ _ k hk => ?_, ?_,
      fun hc0 hl k hk => ?_⟩
    · by_cases hk : k < m
      · exact hgen k hk (fun s => s.1 ≤ nN) (hcode _)
      · exact hgen' k hk (fun s => s.1 ≤ nN) (Nat.zero_le _)
    · by_cases hk : k < m
      · exact hgen k hk (fun s => s.2 ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
          (wordObj (Q.family K).obj [ELtr.rem s.1])) (hmem _)
      · exact hgen' k hk (fun s => s.2 ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
          (wordObj (Q.family K).obj [ELtr.rem s.1])) (Submodule.zero_mem _)
    · refine (Finset.sum_congr rfl fun k _ => ?_).trans hsum
      exact hgen k.val k.isLt (fun s => s.2ᴴ * s.2 = (e k)ᴴ * e k) rfl
    · exact hgen k hk (fun s => s.2 * s.2ᴴ = 1) (hco _)
    · have hb := card_le_of_coblocks e hsum hco (fun k => Q.card_one_pos K hN (hcode k))
      rw [Fintype.card_congr ((Q.family K).wordEqv ([c, l + 1].map ELtr.rem)), Fintype.card_fin] at hb
      simpa [eszL] using hb
    · subst hc0
      exact hgen k hk (fun s => s.1 ≠ 0) (key _ (e ⟨k, hk⟩) (hmem _) (hco _) hl)
  · exact ⟨0, fun _ => 0, fun _ => 0, fun _ => Nat.zero_le _, fun _ => Submodule.zero_mem _,
      fun hc hl => absurd ⟨hc, hl⟩ h, fun hc hl => absurd ⟨hc, hl⟩ h, Nat.zero_le _,
      fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩

variable {K} in
/-- **The block system of the blocks of every pair**, at the pairs of a name or the unit and a whole letter. -/
def blockSysOf {nN n : ℕ} (m : ℕ → ℕ → ℕ) (code : ℕ → ℕ → ℕ → ℕ)
    (e : ∀ c l k, Matrix (wordObj (Q.family K).obj [ELtr.rem (code c l k)]).X
      (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).X ℂ)
    (hcode : ∀ c l k, code c l k ≤ nN)
    (hmem : ∀ c l k, e c l k ∈ (wordObj (Q.family K).obj [ELtr.rem c, ELtr.rem (l + 1)]).Hom
      (wordObj (Q.family K).obj [ELtr.rem (code c l k)]))
    (hsum : ∀ c ≤ nN + 2 * n, ∀ l < nN + 2 * n, ∑ k : Fin (m c l), (e c l k)ᴴ * e c l k = 1)
    (hco : ∀ c ≤ nN + 2 * n, ∀ l < nN + 2 * n, ∀ k < m c l, e c l k * (e c l k)ᴴ = 1) :
    BlockSys Q K nN n where
  m c y := m c (pieceRem nN y)
  code c y k := code c (pieceRem nN y) k
  e c y k := e c (pieceRem nN y) k
  code_le c y k := hcode _ _ _
  mem c y k := hmem _ _ _
  sum c hc y hy := hsum c (by omega) _ (by unfold pieceRem; split_ifs <;> omega)
  coiso c hc y hy k := hco c (by omega) _ (by unfold pieceRem; split_ifs <;> omega) k k.isLt

end RemData

namespace BlockSys

variable {Q : RemData E} {K : KindObjs D.residuePalette} {nN n : ℕ} (bs : BlockSys Q K nN n)

/-- A path check on an append holds exactly when it holds on the first part and on the second from
    the reached code. -/
theorem pathOK_append_iff : ∀ (A B : List (Letter × ℕ)) (c : ℕ),
    bs.PathOK c (A ++ B) ↔ bs.PathOK c A ∧ bs.PathOK (A.foldl bs.step c) B
  | [], B, c => by simp [PathOK]
  | p :: A, B, c => by
    simp only [List.cons_append, PathOK, List.foldl_cons]
    rw [pathOK_append_iff A B (bs.step c p)]
    tauto

/-- Every step of a well-formed path is a block at a name or the unit. -/
theorem pathOK_idx : ∀ (ps : List (Letter × ℕ)) (c : ℕ), c ≤ nN → bs.PathOK c ps →
    ∀ a ∈ ps, ∃ c' ≤ nN, a.2 < bs.m c' a.1
  | [], _, _, _, a, ha => absurd ha List.not_mem_nil
  | p :: ps, c, hc, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨c, hc, h.2.1⟩
    · exact pathOK_idx ps _ (bs.step_le p) h.2.2 a ha

/-- **A code reached by a path is reached by a path of at most as many steps as there are names** (Section 42): a
shortest path visits distinct codes, so a repeated code would give a shorter path. -/
theorem exists_shortPath {r : ℕ} (h : ∃ ps, bs.PathOK 0 ps ∧ bs.endCode ps = r) :
    ∃ ps, bs.PathOK 0 ps ∧ bs.endCode ps = r ∧ ps.length ≤ nN := by
  classical
  have hex : ∃ ℓ, ∃ ps : List (Letter × ℕ), bs.PathOK 0 ps ∧ bs.endCode ps = r ∧ ps.length = ℓ := by
    obtain ⟨ps, h1, h2⟩ := h
    exact ⟨_, ps, h1, h2, rfl⟩
  obtain ⟨ps, h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨ps, h1, h2, ?_⟩
  by_contra hlen
  push Not at hlen
  let f : Fin (ps.length + 1) → Fin (nN + 1) := fun i =>
    ⟨(ps.take i).foldl bs.step 0, Nat.lt_succ_of_le (bs.foldl_le _ 0 (Nat.zero_le _))⟩
  have hcard : Fintype.card (Fin (nN + 1)) < Fintype.card (Fin (ps.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have key : ∀ i j : Fin (ps.length + 1), i.val < j.val → f i = f j → False := by
    intro i j hlt hfe
    have hfe' : (ps.take i).foldl bs.step 0 = (ps.take j).foldl bs.step 0 := congrArg Fin.val hfe
    have hsi : ps.take i ++ ps.drop i = ps := List.take_append_drop _ _
    have hsj : ps.take j ++ ps.drop j = ps := List.take_append_drop _ _
    have hok_i := (bs.pathOK_append_iff (ps.take i) (ps.drop i) 0).1 (by rw [hsi]; exact h1)
    have hok_j := (bs.pathOK_append_iff (ps.take j) (ps.drop j) 0).1 (by rw [hsj]; exact h1)
    have hok' : bs.PathOK 0 (ps.take i ++ ps.drop j) :=
      (bs.pathOK_append_iff _ _ 0).2 ⟨hok_i.1, by rw [hfe']; exact hok_j.2⟩
    have hend' : bs.endCode (ps.take i ++ ps.drop j) = r := by
      unfold endCode at h2 ⊢
      rw [List.foldl_append, hfe', ← List.foldl_append, hsj]
      exact h2
    have hlen' : (ps.take i ++ ps.drop j).length < Nat.find hex := by
      rw [← h3]
      simp only [List.length_append, List.length_take, List.length_drop]
      have := i.isLt
      have := j.isLt
      omega
    exact Nat.find_min hex hlen' ⟨_, hok', hend', rfl⟩
  rcases Nat.lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with hlt | hlt
  · exact key i j hlt hf
  · exact key j i hlt hf.symm

/-- **The paths of the names** (Section 42 and Theorem 42.2): the empty path of the unit and, for
every name, a path from
the
unit reaching it of at most as many steps as there are names. -/
theorem exists_namePaths (Mi : MirrorData D.residuePalette) {wl : ℕ → Word} (hN : Q.Names nN)
    (hL : Q.Letters wl nN n) (hC : Q.Complete wl nN n) :
    ∃ path : ℕ → List (Letter × ℕ), path 0 = [] ∧
      ∀ k ≤ nN, bs.PathOK 0 (path k) ∧ bs.endCode (path k) = k ∧ (path k).length ≤ nN := by
  have h : ∀ r, ∃ ps : List (Letter × ℕ), r < nN → bs.PathOK 0 ps ∧ bs.endCode ps = r + 1 ∧ ps.length ≤ nN := by
    intro r
    by_cases hr : r < nN
    · obtain ⟨ps, h1, h2, h3⟩ := bs.exists_shortPath (bs.exists_path Mi hN hL hC hr)
      exact ⟨ps, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => absurd h hr⟩
  choose ps hps using h
  refine ⟨fun k => match k with | 0 => [] | r + 1 => ps r, rfl, fun k hk => ?_⟩
  rcases k with _ | r
  · exact ⟨trivial, rfl, Nat.zero_le _⟩
  · exact hps r (by omega)

end BlockSys

end SymPlGH.Decision.Even.Exist
