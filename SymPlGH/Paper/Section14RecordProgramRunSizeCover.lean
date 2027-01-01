module

public import SymPlGH.Paper.Section14RecordProgramRunSize
public import SymPlGH.Paper.Section14RecordRunFoldCoverNodeShape

/-!
# The records of the run are small, with the cover of the faces

The bounds of `Section14RecordProgramRunSize` on the width, the numbers and the fixed scalars of the records of the run,
for moves that keep the invariant of the expansion together with the cover of the faces (`MoveSpecPlusCoverN`) from an
entrance that covers its faces: `recordRun_size_cover`, `recordRun_scalars_cover`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured

section RunCover

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}

/-- **The moves keep the records small**: from a record of the run after `k` moves and `j` steps, of width at most
`W + j a (|G| + 1)²` and numbers below `2 ^ (b₀ + j a (|G| + 1))`, every record written after `f` further steps has
width at most `W + (j + f) a (|G| + 1)²` and numbers below `2 ^ (b₀ + (j + f) a (|G| + 1))`, when `b₀` bounds the
program and expression nodes of the records of the run. -/
theorem runMoves_size_cover (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    {a : ℕ} (hs : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) a) (x : Input D) (W b₀ : ℕ)
    (hb : a * (gsize D x + 1) ^ 2 ≤ b₀)
    (hp : 18 * edges D x + gsize D x * (83 * gsize D x + 32) ≤ b₀)
    (he : 33 * gsize D x + gsize D x * (7 * (36 * gsize D x + 20)) ≤ b₀) :
    ∀ (f k j : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      r.width ≤ W + j * (a * (gsize D x + 1) ^ 2) → (∀ t ∈ r.tokens, t < 2 ^ (b₀ + j * (a * (gsize D x + 1)))) →
      ∀ r' ∈ (runMoves select ops f r).1, r'.width ≤ W + (j + f) * (a * (gsize D x + 1) ^ 2) ∧
        ∀ t ∈ r'.tokens, t < 2 ^ (b₀ + (j + f) * (a * (gsize D x + 1))) := by
  intro f
  induction f with
  | zero => intro k j r _ _ _; simp [runMoves]
  | succ f ih =>
      intro k j r hst hw ht
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hd kind) hc (hmr kind) ha hop
          obtain ⟨hw', ht'⟩ := hs kind x r r' d hst.1.1 ha hop
          have hw2 : r'.width ≤ W + (j + 1) * (a * (gsize D x + 1) ^ 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          obtain ⟨-, -, hcount, hprog, hexpr, -⟩ := hst.1
          have hEg : edges D x ≤ gsize D x := by simp [gsize]
          have hk : k ≤ gsize D x := by omega
          have hp' : r.programNodes ≤ b₀ + j * (a * (gsize D x + 1)) := by
            have : k * (83 * gsize D x + 32) ≤ gsize D x * (83 * gsize D x + 32) := Nat.mul_le_mul_right _ hk
            omega
          have he' : r.exprNodes ≤ b₀ + j * (a * (gsize D x + 1)) := by
            have : k * (7 * (36 * gsize D x + 20)) ≤ gsize D x * (7 * (36 * gsize D x + 20)) :=
              Nat.mul_le_mul_right _ hk
            omega
          have ht2 := ht' _ (by omega) hp' he' ht
          have ht3 : ∀ t ∈ r'.tokens, t < 2 ^ (b₀ + (j + 1) * (a * (gsize D x + 1))) := by
            intro t htm; rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact ht2 t htm
          have i1 := ih (k + 1) (j + 1) r' hst' hw2 ht3
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · refine ⟨hw2.trans ?_, fun t htm => (ht3 t htm).trans_le ?_⟩
            · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
            · exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
          · obtain ⟨h1, h2⟩ := i1 r'' hr''
            rw [show j + (f + 1) = j + 1 + f by omega]
            exact ⟨h1, h2⟩

/-- **The moves write no fixed scalar beyond the first `M`.** -/
theorem runMoves_scalars_cover (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    {M : ℕ} (hs : ∀ kind, MoveSpecScalars D K Kt letters decs PM kind (ops kind) M) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      (∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < M) →
      ∀ r' ∈ (runMoves select ops f r).1, ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → c < M := by
  intro f
  induction f with
  | zero => intro k r _ _; simp [runMoves]
  | succ f ih =>
      intro k r hst hsc
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hd kind) hc (hmr kind) ha hop
          have hsc' : ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → c < M := by
            intro e he c' a' hea
            rcases hs kind x r r' d hst.1.1 ha hop e he c' a' hea with h' | h'
            · exact hsc e h' c' a' hea
            · exact h'
          have i1 := ih (k + 1) r' hst' hsc'
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hsc'
          · exact i1 r'' hr''

theorem runStateCover_of_entranceSpec {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs) (x : Input D) :
    RunStateCoverN D K Kt letters decs PM Cat x 0 (entrance x) := by
  obtain ⟨hH, hq, hcount, hp, he, hplus⟩ := hent x
  have := edges_pos x
  exact ⟨⟨hH, by omega, by omega, by omega, by omega, fun h => by omega, hplus, hentT x⟩, (hentc x).1, (hentc x).2.1, (hentc x).2.2.1,
    (hentc x).2.2.2⟩

/-! ## Along the run -/

/-- **Every record of the run is small**: its width is at most the width of the entrance and `|G| a (|G| + 1)²`, and
its numbers are below `2 ^ (b₀ + |G| a (|G| + 1))` for a number `b₀` of bits of the numbers of the entrance that
bounds `a (|G| + 1)²` and the program and expression nodes of the run. -/
theorem recordRun_small_cover {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    {a : ℕ} (ha : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) a) (x : Input D) (b₀ : ℕ)
    (hb : a * (gsize D x + 1) ^ 2 ≤ b₀)
    (hp : 18 * edges D x + gsize D x * (83 * gsize D x + 32) ≤ b₀)
    (he : 33 * gsize D x + gsize D x * (7 * (36 * gsize D x + 20)) ≤ b₀)
    (h0 : ∀ t ∈ (entrance x).tokens, t < 2 ^ b₀) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      r.width ≤ (entrance x).width + gsize D x * (a * (gsize D x + 1) ^ 2) ∧
        ∀ t ∈ r.tokens, t < 2 ^ (b₀ + gsize D x * (a * (gsize D x + 1))) := by
  intro r hr
  have hE : edges D x / 2 ≤ gsize D x := (Nat.div_le_self _ _).trans (by simp [gsize])
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨Nat.le_add_right _ _, fun t ht => (h0 t ht).trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_add_right _ _))⟩
  · obtain ⟨h1, h2⟩ := runMoves_size_cover (selectMove_spec D K Kt letters decs PM) hm hmp hd hc hmr ha x
      (entrance x).width b₀ hb hp he (edges D x / 2) 0 0 (entrance x) (runStateCover_of_entranceSpec hent hentc hentT x)
      (by simp) (by simpa using h0) r hr
    refine ⟨h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), fun t htm =>
      (h2 t htm).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _))⟩

/-- **The records of the run have polynomially many bits** in the size of the input, when the entrance is written
by a machine and `|G|` is at most the width of the entrance. -/
theorem recordRun_size_cover {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, ∃ a, MoveSpecSize D K Kt letters decs PM kind (ops kind) a)
    (entProgram : Program (Input D) Record (InputBits D) recordData) (entProgram_run : ∀ x, entProgram.run x = entrance x)
    (hG : ∀ x, gsize D x ≤ (entrance x).width) :
    ∃ c e, ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      recordData.size r ≤ c * ((InputBits D).size x + 1) ^ e := by
  obtain ⟨a₁, ha₁⟩ := exists_moveSpecSize hs
  have ha : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) (a₁ + 500) :=
    fun kind => (ha₁ kind).mono (Nat.le_add_right _ _)
  obtain ⟨cW, hcW⟩ : ∃ cW, ∀ r : Record, r.width ≤ cW * (recordData.size r + 1) := ⟨1, width_le_size⟩
  obtain ⟨Kr, hKr⟩ := recordData_size_le
  obtain ⟨c0, e0, h0⟩ := entProgram.outputSize
  refine ⟨Kr * (8 * cW + 8 * (2 * (a₁ + 500)) + 16) * (2 * (a₁ + 500) + 6) * (c0 + 2) ^ 5, 5 * e0,
    fun x r hr => ?_⟩
  have hEg : edges D x ≤ gsize D x := by simp [gsize]
  have hS : recordData.size (entrance x) ≤ c0 * ((InputBits D).size x + 1) ^ e0 := by
    rw [← entProgram_run x]; exact h0 x
  have hwE := hcW (entrance x)
  have hGx := (hG x).trans (width_le_size (entrance x))
  have hT0 := token_lt_two_pow_size (entrance x)
  have hrun := recordRun_small_cover (b₀ := recordData.size (entrance x) + (a₁ + 500) * (gsize D x + 1) ^ 2)
    hent hentc hentT hm hmp hd hc hmr ha x (Nat.le_add_left _ _)
  generalize gsize D x = g at *
  generalize recordData.size (entrance x) = S at *
  set a := a₁ + 500
  have hu : 500 * (g + 1) ^ 2 ≤ a * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hp : 18 * edges D x + g * (83 * g + 32) ≤ S + a * (g + 1) ^ 2 := by nlinarith
  have he : 33 * g + g * (7 * (36 * g + 20)) ≤ S + a * (g + 1) ^ 2 := by nlinarith
  obtain ⟨hw, ht⟩ := hrun hp he
    (fun t htm => (hT0 t htm).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))) r hr
  have hbits : S + a * (g + 1) ^ 2 + g * (a * (g + 1)) ≤ S + 2 * a * (g + 1) ^ 2 := by
    have : g * (a * (g + 1)) ≤ a * (g + 1) ^ 2 := by nlinarith
    nlinarith
  have hsz := hKr r (2 ^ (S + a * (g + 1) ^ 2 + g * (a * (g + 1))) + 0 + 4) (Nat.le_add_left _ _)
    fun t htm => ((ht t htm).le).trans (by omega)
  have hN : Nat.size (2 ^ (S + a * (g + 1) ^ 2 + g * (a * (g + 1))) + 0 + 4) ≤ S + 2 * a * (g + 1) ^ 2 + 4 :=
    (Nat.size_le.2 (lt_two_pow_add _ 0)).trans (by omega)
  have hw' : r.width ≤ cW * (S + 1) + g * (2 * a * (g + 1) ^ 2) := by
    have : g * (a * (g + 1) ^ 2) ≤ g * (2 * a * (g + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  exact size_arith Kr cW (2 * a) c0 e0 _ g S r.width r.tokens.length _ _ hS
    (hGx.trans (by omega)) hw'
    r.tokens_length_le hN hsz

/-- **The fixed scalars of the records of the run are among the first `M`.** -/
theorem recordRun_scalars_cover {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentc : EntranceCoverSpecN D K Cat entrance) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hmr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hs : ∀ kind, ∃ m, MoveSpecScalars D K Kt letters decs PM kind (ops kind) m)
    (hE : ∃ m, ∀ x, ∀ e ∈ (entrance x).exprs, ∀ c a, e = .scalar c a → c < m) :
    ∃ M, ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records, ∀ e ∈ r.exprs, ∀ c a,
      e = .scalar c a → c < M := by
  obtain ⟨m, hm'⟩ := exists_moveSpecScalars hs
  obtain ⟨m0, hm0⟩ := hE
  have hs' : ∀ kind, MoveSpecScalars D K Kt letters decs PM kind (ops kind) (m + m0) :=
    fun kind => (hm' kind).mono (by omega)
  have h0 : ∀ x, ∀ e ∈ (entrance x).exprs, ∀ c a, e = .scalar c a → c < m + m0 :=
    fun x e he c a hea => (hm0 x e he c a hea).trans_le (by omega)
  refine ⟨m + m0, fun x r hr => ?_⟩
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h0 x
  · exact runMoves_scalars_cover (selectMove_spec D K Kt letters decs PM) hm hmp hd hc hmr hs' x (edges D x / 2) 0
      (entrance x) (runStateCover_of_entranceSpec hent hentc hentT x) (h0 x) r hr

end RunCover

end SymPlGH.Paper.Section14Record
