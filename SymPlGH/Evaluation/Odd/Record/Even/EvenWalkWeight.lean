module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTrace

/-!
# The weights of the columns along the walk

Lemma 14.37: a composite step and a tensor step add at most two to the
largest weight of the entries of a column (`ew_compE`, `ew_tensE`). Hence the column of the walk at a subterm, at any
states of the frames, has weight at most a bound of the columns of the blocks and island cores at the frames inside its
run and of the tables of the steps (`ColW`), and two per token of the subterm (`cw_run`). A subterm lies inside the
tokens, the variables and the word nodes of the term (`SubAt.bounds`), and a term has at most as many word nodes as
tokens (`nWord_le_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

section Sub

variable {n : ℕ} {S : CouponSignature n}

/-- **A term has at most as many word nodes as tokens.** -/
theorem nWord_le_tokens : ∀ c : CExpr S, nWord c ≤ c.tokens.length
  | .comp f g => by
      have := tokens_length_comp f g
      have := nWord_le_tokens f
      have := nWord_le_tokens g
      simp only [nWord]
      omega
  | .tensor f g => by
      have := tokens_length_tensor f g
      have := nWord_le_tokens f
      have := nWord_le_tokens g
      simp only [nWord]
      omega
  | .occ _ => by simp [nWord]
  | .read _ => by simp [nWord]
  | .select _ => by simp [nWord]
  | .table _ _ _ => by simp [nWord, CExpr.tokens]
  | .identity _ => by simp [nWord, CExpr.tokens]
  | .cup _ => by simp [nWord, CExpr.tokens]
  | .cap _ => by simp [nWord, CExpr.tokens]

/-- **A subterm lies inside the term**: its tokens, its variables and its word nodes. -/
theorem SubAt.bounds {c : CExpr S} {q v : ℕ} :
    ∀ {s : CExpr S} {q' v' : ℕ}, SubAt c q v s q' v' →
      q ≤ q' ∧ q' + s.tokens.length ≤ q + c.tokens.length ∧ v ≤ v' ∧ v' + nVars s ≤ v + nVars c ∧
        nWord s ≤ nWord c := by
  intro s q' v' h
  induction h with
  | refl => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | @compL f g q'' v'' _ ih =>
      have := tokens_length_comp f g
      have := nVars_comp f g
      have ht : nWord (CExpr.comp f g) = nWord f + nWord g := rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨h1, by omega, h3, by omega, by omega⟩
  | @compR f g q'' v'' _ ih =>
      have := tokens_length_comp f g
      have := nVars_comp f g
      have ht : nWord (CExpr.comp f g) = nWord f + nWord g := rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  | @tens_l f g q'' v'' _ ih =>
      have := tokens_length_tensor f g
      have := nVars_tensor f g
      have ht : nWord (CExpr.tensor f g) = nWord f + nWord g := rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨h1, by omega, h3, by omega, by omega⟩
  | @tens_r f g q'' v'' _ ih =>
      have := tokens_length_tensor f g
      have := nVars_tensor f g
      have ht : nWord (CExpr.tensor f g) = nWord f + nWord g := rfl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

end Sub

section Weights

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) {n : ℕ} {S : CouponSignature n} {G Sel St : Type}
  (leafR : ℕ → ℕ → ℕ → G → St → (Fin M.blocks → T.Entry) × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → G → St → St → Fin M.blocks → T.Entry) (c : CExpr S) (enc : Sel → St)
  (Inv Q : Sel → Prop) (sz : Sel → ℕ) (Kn : ℕ)

/-- **The weights of the columns of the blocks and island cores and of the tables of the steps**: at the frame of the
root of a subterm of `c` holding a term with the invariant and `Q` whose size with `Kn` per token of the subterm is at
most `B`, at an offset whose sum with the number of word nodes of the subterm is at most `Ob`, the leaf function and
the island column on an output with `Q` of size at most `B` return columns of weight at most `W`, and so do the
tables of the composite and tensor steps. -/
structure ColW (B Ob W : ℕ) : Prop where
  comp : compW T LB ≤ W
  tens : tensW T LB ≤ W
  leaf : ∀ s q v, SubAt c 0 0 s q v → ∀ off h σ, Inv σ → Q σ → sz σ + Kn * s.tokens.length ≤ B →
    off + nWord s ≤ Ob → cw T LB (leafR (rootAt q s) v off h (enc σ)).1 ≤ W
  isl : ∀ s q v, SubAt c 0 0 s q v → ∀ off h σ τ, Inv σ → Q σ → sz σ + Kn * s.tokens.length ≤ B →
    off + nWord s ≤ Ob → Q τ → sz τ ≤ B → cw T LB (islandCol (rootAt q s) v off h (enc σ) (enc τ)) ≤ W

variable {T LB leafR islandCol c enc Inv Q sz Kn} {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ}
  {tenL compR tenO : ℕ → G → G} {mvI mvO : ℕ → G → St → St} {island occR : ℕ → Bool}
  {leafO : ℕ → ℕ → ℕ → G → St → (Fin M.blocks → T.Entry) × St × ℕ} {tk dr : St → ℕ → St} {ct : St → St → St}
  {isIslandC : CExpr S → Bool} {carries : Fin S.coupons → Bool}
  {fCol : CExpr S → ℕ → ℕ → G → Sel → Fin M.blocks → T.Entry} {oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel}
  {FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop}

/-- **The column of the walk at a subterm has weight at most `W` and two per token** when the columns of the blocks
and island cores at the frames inside its run and the tables of the steps have weight at most `W`. -/
theorem cw_run (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct (compCol T)
      (tensCol T) (noneCol T) isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF)
    {B Ob W : ℕ} (cwH : ColW T LB leafR islandCol c enc Inv Q sz Kn B Ob W) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : G) (σ : Sel), Inv σ → Q σ →
      sz σ + Kn * s.tokens.length ≤ B → off + nWord s ≤ Ob → FlowF s v off h σ →
      cw T LB (fCol s v off h σ) ≤ W + 2 * s.tokens.length := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro q v hs off h σ hσ hq hB hO hfl
    have hf := SubAt.compL hs
    have hg := SubAt.compR hs
    have hlen := tokens_length_comp f g
    have htl : nWord (CExpr.comp f g) = nWord f + nWord g := rfl
    by_cases hI : isIslandC (CExpr.comp f g) = true
    · obtain ⟨τ, eτ, hτ, hqτ, hszτ, hflO⟩ := arms.island f g q v hs hI off h σ hσ hq hfl
      obtain ⟨-, hqo, hszo⟩ := arms.out_small _ q v hs off _ τ hτ hqτ hflO
      rw [fCol_island roots runs hs hI eτ hσ hτ hfl hflO]
      exact le_trans (cwH.isl _ q v hs off h σ _ hσ hq hB hO hqo (by omega)) (Nat.le_add_right _ _)
    · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
      by_cases hOc : occReadNode carries f g = true
      · rw [fCol_block runs hs (by simp [stepsF, hI', hOc])
          (fun _ => ⟨by rw [roots.island_comp f g q v hs]; exact hI', by rw [roots.occ_comp f g q v hs]; exact hOc⟩)
          (by rw [roots.tag_comp f g q v hs]; decide) hσ hfl]
        exact le_trans (cwH.leaf _ q v hs off h σ hσ hq hB hO) (Nat.le_add_right _ _)
      · have hO' : occReadNode carries f g = false := by simpa using hOc
        obtain ⟨hfl1, hfl2⟩ := arms.compF f g q v hs hI' hO' off h σ hfl
        obtain ⟨hσg, hqg, hszg⟩ := arms.full_small f q v hf off h σ hσ hq hfl1
        have hKf : Kn * (CExpr.comp f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
          rw [hlen]; ring
        have h1 := ihf q v hf off h σ hσ hq (by omega) (by omega) hfl1
        have h2 := ihg _ _ hg (off + nWord f) _ _ hσg hqg (by omega) (by omega) hfl2
        rw [fCol_comp roots runs arms hs hI' hO' hσ hq hfl]
        refine cw_le T LB fun col => ?_
        have h3 := ew_compE T LB (fCol f v off h σ col)
          (fCol g (v + nVars f) (off + nWord f) (compR (rootAt q (CExpr.comp f g)) h) (fOut f v off h σ))
        have h4 := ew_le_cw T LB (fCol f v off h σ) col
        have h5 := cwH.comp
        show ew T LB (T.compE (fCol f v off h σ col)
          (fCol g (v + nVars f) (off + nWord f) (compR (rootAt q (CExpr.comp f g)) h) (fOut f v off h σ))) ≤ _
        omega
  case tensor f g ihf ihg =>
    intro q v hs off h σ hσ hq hB hO hfl
    have hf := SubAt.tens_l hs
    have hg := SubAt.tens_r hs
    have hlen := tokens_length_tensor f g
    have htl : nWord (CExpr.tensor f g) = nWord f + nWord g := rfl
    have hposg := tokens_length_pos g
    have hKg : Kn ≤ Kn * g.tokens.length := Nat.le_mul_of_pos_right _ hposg
    have hKf : Kn * (CExpr.tensor f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
      rw [hlen]; ring
    obtain ⟨σ₁, σ₂, eσ₁, eσ₂, hσ1, hq1, hsz1, hσ2, hq2, hsz2, hfl1, hfl2⟩ :=
      arms.tensF f g q v hs off h σ hσ hq hfl
    have h1 := ihf q v hf off _ _ hσ1 hq1 (by omega) (by omega) hfl1
    have h2 := ihg _ _ hg (off + nWord f) _ _ hσ2 hq2 (by omega) (by omega) hfl2
    rw [fCol_tensor roots runs hs eσ₁ eσ₂ hσ hσ1 hσ2 hfl hfl1 hfl2]
    refine cw_le T LB fun col => ?_
    have h3 := ew_tensE T LB (fCol f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁)
      (fCol g (v + nVars f) (off + nWord f) h σ₂ col)
    have h4 := ew_le_cw T LB (fCol g (v + nVars f) (off + nWord f) h σ₂) col
    have h5 := cwH.tens
    show ew T LB (T.tensE (fCol f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁)
      (fCol g (v + nVars f) (off + nWord f) h σ₂ col)) ≤ _
    omega
  all_goals
    intro q v hs off h σ hσ hq hB hO hfl
    obtain ⟨h8, h9⟩ := roots.tag_leaf _ q v hs trivial
    rw [fCol_block runs hs rfl (fun e => absurd e h8) h9 hσ hfl]
    exact le_trans (cwH.leaf _ q v hs off h σ hσ hq hB hO) (Nat.le_add_right _ _)

end Weights

end SymPlGH.Evaluation.Odd.Record.EvenProg
