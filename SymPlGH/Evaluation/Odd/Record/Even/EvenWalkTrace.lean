module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSize

/-!
# The states of the walk along its run

Lemma 14.37: the run of the walk is polynomial because every state it
passes through is small. This holds for the walk at any states of the frames (`wStepG`). The walk is given by the data
of the subterms at the tokens of their roots (`WalkRoots`), by its runs on the subterms of a term `c`, which replace the
frame of a subterm by its result after `stepsO` or `stepsF` steps (`WalkRuns`), and by the terms it passes to the arms
of the composites and tensor products with their sizes and flow conditions (`TraceArms`). Along the run of the walk of a
subterm, the state is then the stack below the subterm with a part of at most two frames and one result per token of
the subterm on top (`trace_out`, `trace_full`). Every frame on top holds a term with the property `Q` of size at most
the size of the input of the subterm and `K` per token of the subterm, the position of a token of the subterm, an offset
of variables and an offset in the oracle inside those of the subterm (`FrIn`); every result is the result of a subterm
at an input with the property `Q`, whose size with `K` per token of that subterm is within the same bound, along which
the flow conditions hold (`ResIn`). The runs also give the column of a composite or tensor product from the columns of
its arms (`fCol_comp`, `fCol_tensor`), of an island core from its output (`fCol_island`) and of a block from the leaf
function (`fCol_block`).

The walk of the evaluator (`wStep`) is an instance (`WalkLayout.roots`, `walk_runs`, `trace_arms`). There `Q` passes
along the outputs of the subterms where it passes along the outputs of the blocks (`q_outO_out`, `q_outO_full`), and
the output of a subterm has at most `K` more tokens per token of the subterm than its input, for every `K` bounding the
additional tokens of the outputs of its blocks and of the cuts (`sz_outO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion CToken readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The number of tokens of the outputs -/

section OutSize

variable {d : ℕ} (code : R.Perms ↪ Fin d) (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel) {St : Type} (enc : A.Sel → St) (Inv : A.Sel → Prop)
  (tk dr : St → ℕ → St) (mv : R.Perms → St → St) (ct : St → St → St)

variable {code ws A couponOut HoutO enc Inv tk dr mv ct}

/-- **The output of a subterm has at most `K` tokens more per token of the subterm than its input**, for a size of
the selected words that counts one for an explicit word, adds up along concatenations, is kept by moves, grows by at
most `Cs` along a cut and by at most `Kh` along the output of a word node, when `K` is at least `Cs + 1` and `Kh`. -/
theorem sz_outO (ops : WalkOps A HoutO enc Inv tk dr mv ct) (sz : A.Sel → ℕ) (Cs Kh K : ℕ)
    (hlit : ∀ w, sz (A.lit w) ≤ 1) (hcat : ∀ a b, sz (A.cat a b) ≤ sz a + sz b + 1)
    (hmove : ∀ h a, sz (A.move h a) = sz a)
    (hcut : ∀ n a, Inv a → sz (A.take n a) + sz (A.drop n a) ≤ sz a + Cs)
    (hout : ∀ c' off a, IsWordNode c' → Inv a → sz (HoutO c' off a) ≤ sz a + Kh)
    (hK : Cs + 1 ≤ K) (hKh : Kh ≤ K) (hK1 : 1 ≤ K) :
    ∀ (s : CExpr R.signature) (y : List (Fin d)) (off : ℕ) (τ : A.Sel), Inv τ →
      sz (outO code ws A couponOut HoutO s y off τ) ≤ sz τ + K * s.tokens.length
  | .occ _, _, _, τ, _ => by
      simp only [outO, CExpr.tokens, List.length_singleton]
      exact le_trans (hlit _) (by omega)
  | .read a, y, _, τ, _ => by
      simp only [outO, CExpr.tokens, List.length_singleton]
      split
      · split
        · exact le_trans (hlit _) (by omega)
        · exact le_trans (hlit _) (by omega)
      · exact le_trans (hlit _) (by omega)
  | .select ls, y, _, τ, _ => by
      simp only [outO]
      have hpos := tokens_length_pos (CExpr.select (S := R.signature) ls)
      have : K ≤ K * (CExpr.select (S := R.signature) ls).tokens.length := Nat.le_mul_of_pos_right _ hpos
      split
      · exact le_trans (hlit _) (by omega)
      · exact le_trans (hlit _) (by omega)
  | .comp f g, y, off, τ, hτ => by
      simp only [outO]
      have h1 := sz_outO ops sz Cs Kh K hlit hcat hmove hcut hout hK hKh hK1 f (y.take (nVars f)) off τ hτ
      have h2 := sz_outO ops sz Cs Kh K hlit hcat hmove hcut hout hK hKh hK1 g (y.drop (nVars f))
        (off + nWord f) (outO code ws A couponOut HoutO f (y.take (nVars f)) off τ)
        (inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops f (y.take (nVars f)) off τ hτ)
      rw [tokens_length_comp]
      have e : K * (f.tokens.length + g.tokens.length + 1) =
          K * f.tokens.length + K * g.tokens.length + K := by ring
      omega
  | .tensor f g, y, off, τ, hτ => by
      simp only [outO]
      have hτ1 := ops.inv_move (topC code g (y.drop (nVars f))) _ (ops.inv_take (inLen ws f) τ hτ)
      have hτ2 := ops.inv_drop (inLen ws f) τ hτ
      have h1 := sz_outO ops sz Cs Kh K hlit hcat hmove hcut hout hK hKh hK1 f (y.take (nVars f)) off _ hτ1
      have h2 := sz_outO ops sz Cs Kh K hlit hcat hmove hcut hout hK hKh hK1 g (y.drop (nVars f))
        (off + nWord f) _ hτ2
      have h3 := hcat (outO code ws A couponOut HoutO f (y.take (nVars f)) off
        (A.move (topC code g (y.drop (nVars f))) (A.take (inLen ws f) τ)))
        (outO code ws A couponOut HoutO g (y.drop (nVars f)) (off + nWord f) (A.drop (inLen ws f) τ))
      have h4 := hcut (inLen ws f) τ hτ
      rw [hmove] at h1
      rw [tokens_length_tensor]
      have e : K * (f.tokens.length + g.tokens.length + 1) =
          K * f.tokens.length + K * g.tokens.length + K := by ring
      omega
  | .table l s t, _, off, τ, hτ => by
      have := hout (.table l s t) off τ trivial hτ
      simp only [outO, CExpr.tokens, List.length_singleton]
      omega
  | .identity w, _, off, τ, hτ => by
      have := hout (.identity w) off τ trivial hτ
      simp only [outO, CExpr.tokens, List.length_singleton]
      omega
  | .cup w, _, off, τ, hτ => by
      have := hout (.cup w) off τ trivial hτ
      simp only [outO, CExpr.tokens, List.length_singleton]
      omega
  | .cap w, _, off, τ, hτ => by
      have := hout (.cap w) off τ trivial hτ
      simp only [outO, CExpr.tokens, List.length_singleton]
      omega

end OutSize

/-! ## Frames and results inside a run -/

section Frames

variable {n : ℕ} {S : CouponSignature n} {G Sel St Col : Type}

/-- **A frame inside the run of a subterm**: it holds a term with the invariant and the property `Q` of size at most
`B`, a kind of the walk, a position below `Pb`, an offset of variables at most `Vb` and an offset in the oracle at
most `Ob`. -/
def FrIn (enc : Sel → St) (Inv Q : Sel → Prop) (sz : Sel → ℕ) (B Pb Vb Ob : ℕ) (fr : WFrame G St) : Prop :=
  (∃ σ, fr.2.2.2.2.2 = enc σ ∧ Inv σ ∧ Q σ ∧ sz σ ≤ B) ∧ fr.1 ≤ 10 ∧ fr.2.1 < Pb ∧ fr.2.2.1 ≤ Vb ∧
    fr.2.2.2.1 ≤ Ob

/-- **A result inside the run of a subterm**: the result of the walk (the column `fCol` and the output `fOut`) or of
the output-only walk (no entries `noneC` and the output `oOut`) of a subterm of `c` at a state and an input with the
invariant and the property `Q` whose size, with `Kn` per token of the subterm, is at most `B`, at an offset in the
oracle whose sum with the number of word nodes of the subterm is at most `Ob`, along which the flow conditions of the
walk (`FlowF`, `FlowO`) hold. -/
def ResIn (c : CExpr S) (enc : Sel → St) (fCol : CExpr S → ℕ → ℕ → G → Sel → Col) (noneC : Col)
    (oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel) (FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop)
    (Inv Q : Sel → Prop) (sz : Sel → ℕ) (Kn B Ob : ℕ) (r : WRes Col St) : Prop :=
  ∃ (s : CExpr S) (q v off : ℕ) (h : G) (σ : Sel), SubAt c 0 0 s q v ∧ Inv σ ∧ Q σ ∧
    sz σ + Kn * s.tokens.length ≤ B ∧ off + nWord s ≤ Ob ∧
    ((r = (fCol s v off h σ, enc (fOut s v off h σ), nWord s) ∧ FlowF s v off h σ) ∨
      (r = (noneC, enc (oOut s v off h σ), nWord s) ∧ FlowO s v off h σ))

variable {c : CExpr S} {enc : Sel → St} {fCol : CExpr S → ℕ → ℕ → G → Sel → Col} {noneC : Col}
  {oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel} {FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop}
  {Inv Q : Sel → Prop} {sz : Sel → ℕ} {Kn : ℕ}

/-- The frame invariant is monotone in its bounds. -/
theorem FrIn.mono {B Pb Vb Ob B' Pb' Vb' Ob' : ℕ} {fr : WFrame G St} (h : FrIn enc Inv Q sz B Pb Vb Ob fr)
    (hB : B ≤ B') (hP : Pb ≤ Pb') (hV : Vb ≤ Vb') (hO : Ob ≤ Ob') : FrIn enc Inv Q sz B' Pb' Vb' Ob' fr := by
  obtain ⟨⟨σ, e, hσ, hq, hs⟩, h1, h2, h3, h4⟩ := h
  exact ⟨⟨σ, e, hσ, hq, by omega⟩, h1, by omega, by omega, by omega⟩

/-- The result invariant is monotone in its bounds. -/
theorem ResIn.mono {B B' Ob Ob' : ℕ} {r : WRes Col St}
    (h : ResIn c enc fCol noneC oOut fOut FlowO FlowF Inv Q sz Kn B Ob r) (hB : B ≤ B') (hO : Ob ≤ Ob') :
    ResIn c enc fCol noneC oOut fOut FlowO FlowF Inv Q sz Kn B' Ob' r := by
  obtain ⟨s, q, v, off, h, σ, hs, hσ, hq, hb, ho, e⟩ := h
  exact ⟨s, q, v, off, h, σ, hs, hσ, hq, by omega, by omega, e⟩

/-- The iterate of a map in two phases. -/
theorem iterate_phase {α : Type} (F : α → α) (a k : ℕ) (x : α) (hk : a ≤ k) : F^[k] x = F^[k - a] (F^[a] x) := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]

end Frames

/-! ## The walk at a state of the frames -/

section Walk

variable {n : ℕ} {S : CouponSignature n} {G Sel St Col : Type}
  (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (tenL compR tenO : ℕ → G → G) (mvI mvO : ℕ → G → St → St)
  (island occR : ℕ → Bool) (leafR leafO : ℕ → ℕ → ℕ → G → St → Col × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → G → St → St → Col) (tk dr : St → ℕ → St) (ct : St → St → St)
  (compC tensC : Col → Col → Col) (noneC : Col)
  (isIslandC : CExpr S → Bool) (carries : Fin S.coupons → Bool) (c : CExpr S)
  (enc : Sel → St) (Inv Q : Sel → Prop) (sz : Sel → ℕ) (Kn : ℕ)
  (fCol : CExpr S → ℕ → ℕ → G → Sel → Col) (oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel)
  (FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop)

/-- **The data of the subterms of `c` at the tokens of their roots** read by the walk: the kinds of the composites,
tensor products and nodes read by a handle, the first tokens and the numbers of variables of the second arms, the
island cores and the occurrences read at their output. -/
structure WalkRoots : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  island_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → island (rootAt q (.comp f g)) = isIslandC (.comp f g)
  occ_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → occR (rootAt q (.comp f g)) = occReadNode carries f g

/-- **The runs of the walk on the subterms of `c`**: after `stepsO` steps from the frame of the output-only walk of a
subterm, at an input with the invariant along which `FlowO` holds, the walk has replaced the frame by no entries, the
output `oOut` and the number of word nodes; after `stepsF` steps from the frame of the walk, at an input along which
`FlowF` holds, by the column `fCol`, the output `fOut` and the number of word nodes. -/
structure WalkRuns : Prop where
  out : ∀ s q v, SubAt c 0 0 s q v → ∀ off h τ (K : List (WFrame G St)) (Rs : List (WRes Col St)), Inv τ →
    FlowO s v off h τ →
    (wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC)^[stepsO s] ((5, rootAt q s, v, off, h, enc τ) :: K, Rs) =
      (K, (noneC, enc (oOut s v off h τ), nWord s) :: Rs)
  full : ∀ s q v, SubAt c 0 0 s q v → ∀ off h σ (K : List (WFrame G St)) (Rs : List (WRes Col St)), Inv σ →
    FlowF s v off h σ →
    (wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC)^[stepsF isIslandC carries s] ((0, rootAt q s, v, off, h, enc σ) :: K, Rs) =
      (K, (fCol s v off h σ, enc (fOut s v off h σ), nWord s) :: Rs)

/-- **The terms passed to the arms of the composites and tensor products** of `c`: the outputs keep the invariant and
`Q` and add at most `Kn` per token of the subterm to the size; at a composite the flow conditions pass to the first arm
at the input and to the second arm at the output of the first (in the walk at the state `compR` of the token of the
composite); at a tensor product the first arm is visited at the state `tenL` (`tenO` in the output-only walk) on the
first part of the input cut by `tk` (and moved by `mvO` in the output-only walk), the second arm on the rest cut by
`dr`, terms with the invariant and `Q` of size at most `Kn` more than the input, along which the flow conditions hold;
the output-only walk of an island core is visited at the state `compR` on the input moved by `mvI`. -/
structure TraceArms : Prop where
  out_small : ∀ s q v, SubAt c 0 0 s q v → ∀ off h τ, Inv τ → Q τ → FlowO s v off h τ →
    Inv (oOut s v off h τ) ∧ Q (oOut s v off h τ) ∧ sz (oOut s v off h τ) ≤ sz τ + Kn * s.tokens.length
  full_small : ∀ s q v, SubAt c 0 0 s q v → ∀ off h σ, Inv σ → Q σ → FlowF s v off h σ →
    Inv (fOut s v off h σ) ∧ Q (fOut s v off h σ) ∧ sz (fOut s v off h σ) ≤ sz σ + Kn * s.tokens.length
  compO : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → ∀ off h τ, FlowO (.comp f g) v off h τ →
    FlowO f v off h τ ∧ FlowO g (v + nVars f) (off + nWord f) h (oOut f v off h τ)
  tensO : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ off h τ, Inv τ → Q τ → FlowO (.tensor f g) v off h τ →
    ∃ τ₁ τ₂, mvO (rootAt q (.tensor f g)) h (tk (enc τ) (iL (rootAt q f))) = enc τ₁ ∧
      dr (enc τ) (iL (rootAt q f)) = enc τ₂ ∧ Inv τ₁ ∧ Q τ₁ ∧ sz τ₁ ≤ sz τ + Kn ∧ Inv τ₂ ∧ Q τ₂ ∧
      sz τ₂ ≤ sz τ + Kn ∧ FlowO f v off (tenO (rootAt q (.tensor f g)) h) τ₁ ∧
      FlowO g (v + nVars f) (off + nWord f) h τ₂
  island : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true → ∀ off h σ, Inv σ → Q σ →
    FlowF (.comp f g) v off h σ → ∃ τ, mvI (rootAt q (.comp f g)) h (enc σ) = enc τ ∧ Inv τ ∧ Q τ ∧
      sz τ ≤ sz σ ∧ FlowO (.comp f g) v off (compR (rootAt q (.comp f g)) h) τ
  compF : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = false →
    occReadNode carries f g = false → ∀ off h σ, FlowF (.comp f g) v off h σ →
    FlowF f v off h σ ∧ FlowF g (v + nVars f) (off + nWord f) (compR (rootAt q (.comp f g)) h) (fOut f v off h σ)
  tensF : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ off h σ, Inv σ → Q σ → FlowF (.tensor f g) v off h σ →
    ∃ σ₁ σ₂, tk (enc σ) (iL (rootAt q f)) = enc σ₁ ∧ dr (enc σ) (iL (rootAt q f)) = enc σ₂ ∧ Inv σ₁ ∧ Q σ₁ ∧
      sz σ₁ ≤ sz σ + Kn ∧ Inv σ₂ ∧ Q σ₂ ∧ sz σ₂ ≤ sz σ + Kn ∧ FlowF f v off (tenL (rootAt q (.tensor f g)) h) σ₁ ∧
      FlowF g (v + nVars f) (off + nWord f) h σ₂

variable {tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC noneC
  isIslandC carries c enc Inv Q sz Kn fCol oOut fOut FlowO FlowF}

/-- The walk step at a state of the frames with all its data. -/
local notation "WG" => wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC
  tensC noneC

/-- The frames inside a run. -/
local notation "FI" => FrIn enc Inv Q sz

/-- The results inside a run. -/
local notation "RI" => ResIn c enc fCol noneC oOut fOut FlowO FlowF Inv Q sz Kn

/-- **A run of one step**: the visit frame, then the result. -/
theorem trace_one {s : CExpr S} {q v off : ℕ} {h₀ : G} {τ : Sel} {K : List (WFrame G St)}
    {Rs : List (WRes Col St)} (hτ : Inv τ) (hq : Q τ) (kind : ℕ) (hkind : kind ≤ 10) (r : WRes Col St)
    (hres : RI (sz τ + Kn * s.tokens.length) (off + nWord s) r)
    (hstep : WG ((kind, rootAt q s, v, off, h₀, enc τ) :: K, Rs) = (K, r :: Rs)) :
    ∀ k, k ≤ 1 → ∃ Kf Rf, WG^[k] ((kind, rootAt q s, v, off, h₀, enc τ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
      Kf.length ≤ 2 * s.tokens.length ∧ Rf.length ≤ s.tokens.length ∧
      (∀ fr ∈ Kf, FI (sz τ + Kn * s.tokens.length) (q + s.tokens.length) (v + nVars s) (off + nWord s) fr) ∧
      (∀ r ∈ Rf, RI (sz τ + Kn * s.tokens.length) (off + nWord s) r) := by
  have hpos := tokens_length_pos s
  intro k hk
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · have : k = 0 := by omega
    subst this
    refine ⟨[(kind, rootAt q s, v, off, h₀, enc τ)], [], rfl, by simp; omega, by simp, ?_, by simp⟩
    intro fr hfr
    simp only [List.mem_singleton] at hfr
    subst hfr
    exact ⟨⟨τ, rfl, hτ, hq, by omega⟩, hkind, by simp only [rootAt]; omega, by dsimp only; omega,
      by dsimp only; omega⟩
  · have : k = 1 := by omega
    subst this
    refine ⟨[], [r], by rw [Function.iterate_one, hstep]; rfl, by simp, by simp; omega, by simp, ?_⟩
    intro r' hr'
    simp only [List.mem_singleton] at hr'
    subst hr'
    exact hres

/-- **Along the run of the output-only walk of a subterm the states are small.** -/
theorem trace_out (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h₀ : G) (τ : Sel) (K : List (WFrame G St))
      (Rs : List (WRes Col St)), Inv τ → Q τ → FlowO s v off h₀ τ → ∀ k, k ≤ stepsO s →
      ∃ Kf Rf, WG^[k] ((5, rootAt q s, v, off, h₀, enc τ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
        Kf.length ≤ 2 * s.tokens.length ∧ Rf.length ≤ s.tokens.length ∧
        (∀ fr ∈ Kf, FI (sz τ + Kn * s.tokens.length) (q + s.tokens.length) (v + nVars s) (off + nWord s) fr) ∧
        (∀ r ∈ Rf, RI (sz τ + Kn * s.tokens.length) (off + nWord s) r) := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro q v hs off h₀ τ K Rs hτ hq hfl k hk
    have hf := SubAt.compL hs
    have hg := SubAt.compR hs
    obtain ⟨hfl1, hfl2⟩ := arms.compO f g q v hs off h₀ τ hfl
    obtain ⟨hτg, hqg, hszg⟩ := arms.out_small f q v hf off h₀ τ hτ hq hfl1
    have hlen := tokens_length_comp f g
    have hnv := nVars_comp f g
    have htl : nWord (CExpr.comp f g) = nWord f + nWord g := rfl
    have hposf := tokens_length_pos f
    have hposg := tokens_length_pos g
    have hst : stepsO (CExpr.comp f g) = stepsO f + stepsO g + 3 := rfl
    have hKf : Kn * (CExpr.comp f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
      rw [hlen]; ring
    have e1 : WG^[1] ((5, rootAt q (CExpr.comp f g), v, off, h₀, enc τ) :: K, Rs) =
        ((5, rootAt q f, v, off, h₀, enc τ) :: (6, rootAt q (CExpr.comp f g), v, off, h₀, enc τ) :: K, Rs) := by
      rw [Function.iterate_one, stepG_visitO_comp (roots.tag_comp f g q v hs), roots.start_comp f g q v hs]
      rfl
    have e2 : WG^[1 + stepsO f + 1] ((5, rootAt q (CExpr.comp f g), v, off, h₀, enc τ) :: K, Rs) =
        ((5, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, h₀, enc (oOut f v off h₀ τ)) ::
          (7, rootAt q (CExpr.comp f g), v, off, h₀, enc τ) :: K,
          (noneC, enc (oOut f v off h₀ τ), nWord f) :: Rs) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, e1,
        runs.out f q v hf off h₀ τ _ Rs hτ hfl1, Function.iterate_one, stepG_compMidO,
        roots.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, roots.nV_comp f g q v hs,
        ← rootAt_comp_g]
    have frT : ∀ t, t ≤ 10 → FI (sz τ + Kn * (CExpr.comp f g).tokens.length)
        (q + (CExpr.comp f g).tokens.length) (v + nVars (CExpr.comp f g)) (off + nWord (CExpr.comp f g))
        (t, rootAt q (CExpr.comp f g), v, off, h₀, enc τ) := fun t ht =>
      ⟨⟨τ, rfl, hτ, hq, by omega⟩, ht, by simp only [rootAt]; omega, by dsimp only; omega, by dsimp only; omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(5, rootAt q (CExpr.comp f g), v, off, h₀, enc τ)], [], rfl, by simp; omega, by simp, ?_, by simp⟩
      intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact frT 5 (by decide)
    by_cases hkf : k ≤ 1 + stepsO f
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihf q v hf off h₀ τ _ Rs hτ hq hfl1 (k - 1) (by omega)
      refine ⟨Kf ++ [(6, rootAt q (CExpr.comp f g), v, off, h₀, enc τ)], Rf, ?_, by simp; omega, by omega,
        ?_, fun r hr => (hres r hr).mono (by omega) (by rw [htl]; omega)⟩
      · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 6 (by decide)
    by_cases hkg : k ≤ 1 + stepsO f + 1 + stepsO g
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihg (q + f.tokens.length) (v + nVars f) hg
        (off + nWord f) h₀ _ _ _ hτg hqg hfl2 (k - (1 + stepsO f + 1)) (by omega)
      refine ⟨Kf ++ [(7, rootAt q (CExpr.comp f g), v, off, h₀, enc τ)],
        Rf ++ [(noneC, enc (oOut f v off h₀ τ), nWord f)], ?_, by simp; omega, by simp; omega, ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsO f + 1) k _ (by omega), e2, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 7 (by decide)
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (hres r hr).mono (by omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨f, q, v, off, h₀, τ, hf, hτ, hq, by omega, by rw [htl]; omega, Or.inr ⟨rfl, hfl1⟩⟩
    · have hk' : k = stepsO (CExpr.comp f g) := by omega
      subst hk'
      refine ⟨[], [(noneC, enc (oOut (CExpr.comp f g) v off h₀ τ), nWord (CExpr.comp f g))], ?_, by simp,
        by simp; omega, by simp, ?_⟩
      · rw [runs.out (CExpr.comp f g) q v hs off h₀ τ K Rs hτ hfl]
        rfl
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨CExpr.comp f g, q, v, off, h₀, τ, hs, hτ, hq, le_rfl, le_rfl, Or.inr ⟨rfl, hfl⟩⟩
  case tensor f g ihf ihg =>
    intro q v hs off h₀ τ K Rs hτ hq hfl k hk
    have hf := SubAt.tens_l hs
    have hg := SubAt.tens_r hs
    obtain ⟨τ₁, τ₂, eτ₁, eτ₂, hτ1, hq1, hsz1, hτ2, hq2, hsz2, hfl1, hfl2⟩ :=
      arms.tensO f g q v hs off h₀ τ hτ hq hfl
    have hlen := tokens_length_tensor f g
    have hnv := nVars_tensor f g
    have htl : nWord (CExpr.tensor f g) = nWord f + nWord g := rfl
    have hposf := tokens_length_pos f
    have hposg := tokens_length_pos g
    have hst : stepsO (CExpr.tensor f g) = stepsO f + stepsO g + 3 := rfl
    have hKf : Kn * (CExpr.tensor f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
      rw [hlen]; ring
    have hKg : Kn ≤ Kn * g.tokens.length := Nat.le_mul_of_pos_right _ hposg
    have e1 : WG^[1] ((5, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ) :: K, Rs) =
        ((5, rootAt q f, v, off, tenO (rootAt q (CExpr.tensor f g)) h₀, enc τ₁) ::
          (8, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ) :: K, Rs) := by
      rw [Function.iterate_one, stepG_visitO_tensor (roots.tag_tensor f g q v hs), roots.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, eτ₁]
    have e2 : WG^[1 + stepsO f + 1] ((5, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ) :: K, Rs) =
        ((5, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, h₀, enc τ₂) ::
          (9, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ) :: K,
          (noneC, enc (oOut f v off (tenO (rootAt q (CExpr.tensor f g)) h₀) τ₁), nWord f) :: Rs) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, e1,
        runs.out f q v hf off _ τ₁ _ Rs hτ1 hfl1, Function.iterate_one, stepG_tensMidO,
        roots.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, roots.nV_tensor f g q v hs,
        ← rootAt_tensor_g, eτ₂]
    have frT : ∀ t, t ≤ 10 → FI (sz τ + Kn * (CExpr.tensor f g).tokens.length)
        (q + (CExpr.tensor f g).tokens.length) (v + nVars (CExpr.tensor f g)) (off + nWord (CExpr.tensor f g))
        (t, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ) := fun t ht =>
      ⟨⟨τ, rfl, hτ, hq, by omega⟩, ht, by simp only [rootAt]; omega, by dsimp only; omega, by dsimp only; omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(5, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ)], [], rfl, by simp; omega, by simp, ?_,
        by simp⟩
      intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact frT 5 (by decide)
    by_cases hkf : k ≤ 1 + stepsO f
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihf q v hf off _ τ₁ _ Rs hτ1 hq1 hfl1 (k - 1) (by omega)
      refine ⟨Kf ++ [(8, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ)], Rf, ?_, by simp; omega, by omega,
        ?_, fun r hr => (hres r hr).mono (by omega) (by rw [htl]; omega)⟩
      · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 8 (by decide)
    by_cases hkg : k ≤ 1 + stepsO f + 1 + stepsO g
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihg (q + f.tokens.length) (v + nVars f) hg
        (off + nWord f) h₀ _ _ _ hτ2 hq2 hfl2 (k - (1 + stepsO f + 1)) (by omega)
      refine ⟨Kf ++ [(9, rootAt q (CExpr.tensor f g), v, off, h₀, enc τ)],
        Rf ++ [(noneC, enc (oOut f v off (tenO (rootAt q (CExpr.tensor f g)) h₀) τ₁), nWord f)], ?_,
        by simp; omega, by simp; omega, ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsO f + 1) k _ (by omega), e2, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 9 (by decide)
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (hres r hr).mono (by omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨f, q, v, off, _, τ₁, hf, hτ1, hq1, by omega, by rw [htl]; omega, Or.inr ⟨rfl, hfl1⟩⟩
    · have hk' : k = stepsO (CExpr.tensor f g) := by omega
      subst hk'
      refine ⟨[], [(noneC, enc (oOut (CExpr.tensor f g) v off h₀ τ), nWord (CExpr.tensor f g))], ?_, by simp,
        by simp; omega, by simp, ?_⟩
      · rw [runs.out (CExpr.tensor f g) q v hs off h₀ τ K Rs hτ hfl]
        rfl
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨CExpr.tensor f g, q, v, off, h₀, τ, hs, hτ, hq, le_rfl, le_rfl, Or.inr ⟨rfl, hfl⟩⟩
  all_goals
    intro q v hs off h₀ τ K Rs hτ hq hfl k hk
    have e := runs.out _ q v hs off h₀ τ K Rs hτ hfl
    simp only [stepsO, Function.iterate_one] at e
    exact trace_one hτ hq 5 (by decide) _ ⟨_, q, v, off, h₀, τ, hs, hτ, hq, le_rfl, le_rfl, Or.inr ⟨rfl, hfl⟩⟩ e k hk

/-- **Along the run of the walk of a subterm the states are small.** -/
theorem trace_full (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : G) (σ : Sel) (K : List (WFrame G St))
      (Rs : List (WRes Col St)), Inv σ → Q σ → FlowF s v off h σ → ∀ k, k ≤ stepsF isIslandC carries s →
      ∃ Kf Rf, WG^[k] ((0, rootAt q s, v, off, h, enc σ) :: K, Rs) = (Kf ++ K, Rf ++ Rs) ∧
        Kf.length ≤ 2 * s.tokens.length + 2 ∧ Rf.length ≤ s.tokens.length ∧
        (∀ fr ∈ Kf, FI (sz σ + Kn * s.tokens.length) (q + s.tokens.length) (v + nVars s) (off + nWord s) fr) ∧
        (∀ r ∈ Rf, RI (sz σ + Kn * s.tokens.length) (off + nWord s) r) := by
  intro s
  induction s
  case comp f g ihf ihg =>
    intro q v hs off h σ K Rs hσ hq hfl k hk
    have hf := SubAt.compL hs
    have hg := SubAt.compR hs
    have h8 := roots.tag_comp f g q v hs
    have hlen := tokens_length_comp f g
    have hnv := nVars_comp f g
    have htl : nWord (CExpr.comp f g) = nWord f + nWord g := rfl
    have hposf := tokens_length_pos f
    have hposg := tokens_length_pos g
    have hKf : Kn * (CExpr.comp f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
      rw [hlen]; ring
    have frT : ∀ t, t ≤ 10 → FI (sz σ + Kn * (CExpr.comp f g).tokens.length)
        (q + (CExpr.comp f g).tokens.length) (v + nVars (CExpr.comp f g)) (off + nWord (CExpr.comp f g))
        (t, rootAt q (CExpr.comp f g), v, off, h, enc σ) := fun t ht =>
      ⟨⟨σ, rfl, hσ, hq, by omega⟩, ht, by simp only [rootAt]; omega, by dsimp only; omega, by dsimp only; omega⟩
    have hself : RI (sz σ + Kn * (CExpr.comp f g).tokens.length) (off + nWord (CExpr.comp f g))
        (fCol (CExpr.comp f g) v off h σ, enc (fOut (CExpr.comp f g) v off h σ), nWord (CExpr.comp f g)) :=
      ⟨_, q, v, off, h, σ, hs, hσ, hq, le_rfl, le_rfl, Or.inl ⟨rfl, hfl⟩⟩
    have hfin : WG^[stepsF isIslandC carries (CExpr.comp f g)] ((0, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K,
        Rs) = ([] ++ K, [(fCol (CExpr.comp f g) v off h σ, enc (fOut (CExpr.comp f g) v off h σ),
          nWord (CExpr.comp f g))] ++ Rs) := by
      rw [runs.full (CExpr.comp f g) q v hs off h σ K Rs hσ hfl]
      rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(0, rootAt q (CExpr.comp f g), v, off, h, enc σ)], [], rfl, by simp, by simp, ?_, by simp⟩
      intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact frT 0 (by decide)
    by_cases hI : isIslandC (CExpr.comp f g) = true
    · obtain ⟨τ, eτ, hτ, hqτ, hszτ, hflO⟩ := arms.island f g q v hs hI off h σ hσ hq hfl
      have hst : stepsF isIslandC carries (CExpr.comp f g) = 1 + stepsO (CExpr.comp f g) + 1 := by
        simp only [stepsF, hI, ↓reduceIte]
        omega
      have e1 : WG^[1] ((0, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K, Rs) =
          ((5, rootAt q (CExpr.comp f g), v, off, compR (rootAt q (CExpr.comp f g)) h, enc τ) ::
            (10, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K, Rs) := by
        rw [Function.iterate_one, stepG_visit_island h8 (by rw [roots.island_comp f g q v hs]; exact hI), eτ]
      by_cases hkO : k ≤ 1 + stepsO (CExpr.comp f g)
      · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := trace_out roots runs arms
          (CExpr.comp f g) q v hs off _ τ _ Rs hτ hqτ hflO (k - 1) (by omega)
        refine ⟨Kf ++ [(10, rootAt q (CExpr.comp f g), v, off, h, enc σ)], Rf, ?_, by simp; omega, hl2, ?_,
          fun r hr => (hres r hr).mono (by omega) le_rfl⟩
        · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
          simp
        · intro fr hfr
          rcases List.mem_append.mp hfr with hfr | hfr
          · exact (hfrK fr hfr).mono (by omega) le_rfl le_rfl le_rfl
          · simp only [List.mem_singleton] at hfr
            subst hfr
            exact frT 10 le_rfl
      · have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
        subst hk'
        exact ⟨[], _, hfin, by simp, by simp; omega, by simp, fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact hself⟩
    · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
      by_cases hO : occReadNode carries f g = true
      · have hst : stepsF isIslandC carries (CExpr.comp f g) = 1 := by simp [stepsF, hI', hO]
        have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
        subst hk'
        exact ⟨[], _, hfin, by simp, by simp; omega, by simp, fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr; exact hself⟩
      · have hO' : occReadNode carries f g = false := by simpa using hO
        obtain ⟨hfl1, hfl2⟩ := arms.compF f g q v hs hI' hO' off h σ hfl
        obtain ⟨hσg, hqg, hszg⟩ := arms.full_small f q v hf off h σ hσ hq hfl1
        have hst : stepsF isIslandC carries (CExpr.comp f g) =
            stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := by
          simp only [stepsF, hI', hO', Bool.false_eq_true, ↓reduceIte]
        have e1 : WG^[1] ((0, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K, Rs) =
            ((0, rootAt q f, v, off, h, enc σ) :: (1, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K, Rs) := by
          rw [Function.iterate_one, stepG_visit_comp h8 (by rw [roots.island_comp f g q v hs]; exact hI')
            (by rw [roots.occ_comp f g q v hs]; exact hO'), roots.start_comp f g q v hs]
          rfl
        have e2 : WG^[1 + stepsF isIslandC carries f + 1] ((0, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K,
            Rs) =
            ((0, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, compR (rootAt q (CExpr.comp f g)) h,
                enc (fOut f v off h σ)) :: (2, rootAt q (CExpr.comp f g), v, off, h, enc σ) :: K,
              (fCol f v off h σ, enc (fOut f v off h σ), nWord f) :: Rs) := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, e1,
            runs.full f q v hf off h σ _ Rs hσ hfl1, Function.iterate_one, stepG_compMid,
            roots.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
            roots.nV_comp f g q v hs, ← rootAt_comp_g]
        by_cases hkf : k ≤ 1 + stepsF isIslandC carries f
        · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihf q v hf off h σ _ Rs hσ hq hfl1 (k - 1) (by omega)
          refine ⟨Kf ++ [(1, rootAt q (CExpr.comp f g), v, off, h, enc σ)], Rf, ?_, by simp; omega, by omega,
            ?_, fun r hr => (hres r hr).mono (by omega) (by rw [htl]; omega)⟩
          · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
            simp
          · intro fr hfr
            rcases List.mem_append.mp hfr with hfr | hfr
            · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
            · simp only [List.mem_singleton] at hfr
              subst hfr
              exact frT 1 (by decide)
        by_cases hkg : k ≤ 1 + stepsF isIslandC carries f + 1 + stepsF isIslandC carries g
        · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihg (q + f.tokens.length) (v + nVars f) hg
            (off + nWord f) _ _ _ _ hσg hqg hfl2 (k - (1 + stepsF isIslandC carries f + 1)) (by omega)
          refine ⟨Kf ++ [(2, rootAt q (CExpr.comp f g), v, off, h, enc σ)],
            Rf ++ [(fCol f v off h σ, enc (fOut f v off h σ), nWord f)], ?_, by simp; omega, by simp; omega, ?_, ?_⟩
          · rw [iterate_phase _ (1 + stepsF isIslandC carries f + 1) k _ (by omega), e2, heq]
            simp
          · intro fr hfr
            rcases List.mem_append.mp hfr with hfr | hfr
            · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
            · simp only [List.mem_singleton] at hfr
              subst hfr
              exact frT 2 (by decide)
          · intro r hr
            rcases List.mem_append.mp hr with hr | hr
            · exact (hres r hr).mono (by omega) (by rw [htl]; omega)
            · simp only [List.mem_singleton] at hr
              subst hr
              exact ⟨f, q, v, off, h, σ, hf, hσ, hq, by omega, by rw [htl]; omega, Or.inl ⟨rfl, hfl1⟩⟩
        · have hk' : k = stepsF isIslandC carries (CExpr.comp f g) := by omega
          subst hk'
          exact ⟨[], _, hfin, by simp, by simp; omega, by simp, fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr; exact hself⟩
  case tensor f g ihf ihg =>
    intro q v hs off h σ K Rs hσ hq hfl k hk
    have hf := SubAt.tens_l hs
    have hg := SubAt.tens_r hs
    obtain ⟨σ₁, σ₂, eσ₁, eσ₂, hσ1, hq1, hsz1, hσ2, hq2, hsz2, hfl1, hfl2⟩ :=
      arms.tensF f g q v hs off h σ hσ hq hfl
    have hlen := tokens_length_tensor f g
    have hnv := nVars_tensor f g
    have htl : nWord (CExpr.tensor f g) = nWord f + nWord g := rfl
    have hposf := tokens_length_pos f
    have hposg := tokens_length_pos g
    have hst : stepsF isIslandC carries (CExpr.tensor f g) =
        stepsF isIslandC carries f + stepsF isIslandC carries g + 3 := rfl
    have hKf : Kn * (CExpr.tensor f g).tokens.length = Kn * f.tokens.length + Kn * g.tokens.length + Kn := by
      rw [hlen]; ring
    have hKg : Kn ≤ Kn * g.tokens.length := Nat.le_mul_of_pos_right _ hposg
    have e1 : WG^[1] ((0, rootAt q (CExpr.tensor f g), v, off, h, enc σ) :: K, Rs) =
        ((0, rootAt q f, v, off, tenL (rootAt q (CExpr.tensor f g)) h, enc σ₁) ::
          (3, rootAt q (CExpr.tensor f g), v, off, h, enc σ) :: K, Rs) := by
      rw [Function.iterate_one, stepG_visit_tensor (roots.tag_tensor f g q v hs), roots.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, eσ₁]
    have e2 : WG^[1 + stepsF isIslandC carries f + 1] ((0, rootAt q (CExpr.tensor f g), v, off, h, enc σ) :: K,
        Rs) =
        ((0, rootAt (q + f.tokens.length) g, v + nVars f, off + nWord f, h, enc σ₂) ::
          (4, rootAt q (CExpr.tensor f g), v, off, h, enc σ) :: K,
          (fCol f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁,
            enc (fOut f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁), nWord f) :: Rs) := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, e1,
        runs.full f q v hf off _ σ₁ _ Rs hσ1 hfl1, Function.iterate_one, stepG_tensMid,
        roots.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, roots.nV_tensor f g q v hs,
        ← rootAt_tensor_g, eσ₂]
    have frT : ∀ t, t ≤ 10 → FI (sz σ + Kn * (CExpr.tensor f g).tokens.length)
        (q + (CExpr.tensor f g).tokens.length) (v + nVars (CExpr.tensor f g)) (off + nWord (CExpr.tensor f g))
        (t, rootAt q (CExpr.tensor f g), v, off, h, enc σ) := fun t ht =>
      ⟨⟨σ, rfl, hσ, hq, by omega⟩, ht, by simp only [rootAt]; omega, by dsimp only; omega, by dsimp only; omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨[(0, rootAt q (CExpr.tensor f g), v, off, h, enc σ)], [], rfl, by simp, by simp, ?_, by simp⟩
      intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact frT 0 (by decide)
    by_cases hkf : k ≤ 1 + stepsF isIslandC carries f
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihf q v hf off _ σ₁ _ Rs hσ1 hq1 hfl1 (k - 1) (by omega)
      refine ⟨Kf ++ [(3, rootAt q (CExpr.tensor f g), v, off, h, enc σ)], Rf, ?_, by simp; omega, by omega,
        ?_, fun r hr => (hres r hr).mono (by omega) (by rw [htl]; omega)⟩
      · rw [iterate_phase _ 1 k _ (by omega), e1, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 3 (by decide)
    by_cases hkg : k ≤ 1 + stepsF isIslandC carries f + 1 + stepsF isIslandC carries g
    · obtain ⟨Kf, Rf, heq, hl1, hl2, hfrK, hres⟩ := ihg (q + f.tokens.length) (v + nVars f) hg
        (off + nWord f) h _ _ _ hσ2 hq2 hfl2 (k - (1 + stepsF isIslandC carries f + 1)) (by omega)
      refine ⟨Kf ++ [(4, rootAt q (CExpr.tensor f g), v, off, h, enc σ)],
        Rf ++ [(fCol f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁,
          enc (fOut f v off (tenL (rootAt q (CExpr.tensor f g)) h) σ₁), nWord f)], ?_,
        by simp; omega, by simp; omega, ?_, ?_⟩
      · rw [iterate_phase _ (1 + stepsF isIslandC carries f + 1) k _ (by omega), e2, heq]
        simp
      · intro fr hfr
        rcases List.mem_append.mp hfr with hfr | hfr
        · exact (hfrK fr hfr).mono (by omega) (by omega) (by rw [hnv]; omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hfr
          subst hfr
          exact frT 4 (by decide)
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact (hres r hr).mono (by omega) (by rw [htl]; omega)
        · simp only [List.mem_singleton] at hr
          subst hr
          exact ⟨f, q, v, off, _, σ₁, hf, hσ1, hq1, by omega, by rw [htl]; omega, Or.inl ⟨rfl, hfl1⟩⟩
    · have hk' : k = stepsF isIslandC carries (CExpr.tensor f g) := by omega
      subst hk'
      refine ⟨[], [(fCol (CExpr.tensor f g) v off h σ, enc (fOut (CExpr.tensor f g) v off h σ),
        nWord (CExpr.tensor f g))], ?_, by simp, by simp; omega, by simp, ?_⟩
      · rw [runs.full (CExpr.tensor f g) q v hs off h σ K Rs hσ hfl]
        rfl
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨CExpr.tensor f g, q, v, off, h, σ, hs, hσ, hq, le_rfl, le_rfl, Or.inl ⟨rfl, hfl⟩⟩
  all_goals
    intro q v hs off h σ K Rs hσ hq hfl k hk
    have e0 := runs.full _ q v hs off h σ K Rs hσ hfl
    simp only [stepsF, Function.iterate_one] at e0
    obtain ⟨K1, R1, e, h1, h2, h3, h4⟩ := trace_one hσ hq 0 (by decide) _
      ⟨_, q, v, off, h, σ, hs, hσ, hq, le_rfl, le_rfl, Or.inl ⟨rfl, hfl⟩⟩ e0 k hk
    exact ⟨K1, R1, e, by omega, h2, h3, h4⟩

/-! ## The columns of the runs -/

/-- **The column of a block** is the column of the leaf function at the frame of its root. -/
theorem fCol_block
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    {s : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 s q v) (hst : stepsF isIslandC carries s = 1)
    (h8 : tag (rootAt q s) = 8 → island (rootAt q s) = false ∧ occR (rootAt q s) = true)
    (h9 : tag (rootAt q s) ≠ 9) {off : ℕ} {h : G} {σ : Sel} (hσ : Inv σ) (hfl : FlowF s v off h σ) :
    fCol s v off h σ = (leafR (rootAt q s) v off h (enc σ)).1 := by
  have e := runs.full s q v hs off h σ [] [] hσ hfl
  rw [hst, Function.iterate_one, stepG_visit_block h8 h9] at e
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
  rw [e]

/-- **The column of an island core** is the island column at its root on the output of its output-only walk. -/
theorem fCol_island (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    {f g : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 (.comp f g) q v) (hI : isIslandC (.comp f g) = true) {off : ℕ}
    {h : G} {σ τ : Sel} (eτ : mvI (rootAt q (.comp f g)) h (enc σ) = enc τ) (hσ : Inv σ) (hτ : Inv τ)
    (hfl : FlowF (.comp f g) v off h σ) (hflO : FlowO (.comp f g) v off (compR (rootAt q (.comp f g)) h) τ) :
    fCol (.comp f g) v off h σ = islandCol (rootAt q (.comp f g)) v off h (enc σ)
      (enc (oOut (.comp f g) v off (compR (rootAt q (.comp f g)) h) τ)) := by
  have e := runs.full (.comp f g) q v hs off h σ [] [] hσ hfl
  have hst : stepsF isIslandC carries (CExpr.comp f g) = 1 + (stepsO (CExpr.comp f g) + 1) := by
    simp only [stepsF, hI, ↓reduceIte]
    omega
  rw [hst, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
    stepG_visit_island (roots.tag_comp f g q v hs) (by rw [roots.island_comp f g q v hs]; exact hI), eτ,
    runs.out (.comp f g) q v hs off _ τ _ [] hτ hflO, stepG_islandEnd] at e
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
  exact e.1.symm

/-- **The column of a composite** is the composite column of the columns of its arms. -/
theorem fCol_comp (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF)
    {f g : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 (.comp f g) q v) (hI : isIslandC (.comp f g) = false)
    (hO : occReadNode carries f g = false) {off : ℕ} {h : G} {σ : Sel} (hσ : Inv σ) (hq : Q σ)
    (hfl : FlowF (.comp f g) v off h σ) :
    fCol (.comp f g) v off h σ = compC (fCol f v off h σ)
      (fCol g (v + nVars f) (off + nWord f) (compR (rootAt q (.comp f g)) h) (fOut f v off h σ)) := by
  have hf := SubAt.compL hs
  have hg := SubAt.compR hs
  obtain ⟨hfl1, hfl2⟩ := arms.compF f g q v hs hI hO off h σ hfl
  obtain ⟨hσg, -, -⟩ := arms.full_small f q v hf off h σ hσ hq hfl1
  have e := runs.full (.comp f g) q v hs off h σ [] [] hσ hfl
  have hst : stepsF isIslandC carries (CExpr.comp f g) =
      1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
    simp only [stepsF, hI, hO, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [hst, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_one,
    stepG_visit_comp (roots.tag_comp f g q v hs) (by rw [roots.island_comp f g q v hs]; exact hI)
      (by rw [roots.occ_comp f g q v hs]; exact hO), roots.start_comp f g q v hs,
    show q + f.tokens.length - 1 = rootAt q f from rfl, runs.full f q v hf off h σ _ [] hσ hfl1, stepG_compMid,
    roots.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, roots.nV_comp f g q v hs,
    ← rootAt_comp_g] at e
  rw [runs.full g _ _ hg _ _ _ _ _ hσg hfl2, stepG_compEnd] at e
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
  exact e.1.symm

/-- **The column of a tensor product** is the tensor column of the columns of its arms. -/
theorem fCol_tensor (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct compC tensC
      noneC isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    {f g : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 (.tensor f g) q v) {off : ℕ} {h : G} {σ σ₁ σ₂ : Sel}
    (eσ₁ : tk (enc σ) (iL (rootAt q f)) = enc σ₁) (eσ₂ : dr (enc σ) (iL (rootAt q f)) = enc σ₂) (hσ : Inv σ)
    (hσ1 : Inv σ₁) (hσ2 : Inv σ₂) (hfl : FlowF (.tensor f g) v off h σ)
    (hfl1 : FlowF f v off (tenL (rootAt q (.tensor f g)) h) σ₁) (hfl2 : FlowF g (v + nVars f) (off + nWord f) h σ₂) :
    fCol (.tensor f g) v off h σ =
      tensC (fCol f v off (tenL (rootAt q (.tensor f g)) h) σ₁) (fCol g (v + nVars f) (off + nWord f) h σ₂) := by
  have hf := SubAt.tens_l hs
  have hg := SubAt.tens_r hs
  have e := runs.full (.tensor f g) q v hs off h σ [] [] hσ hfl
  have hst : stepsF isIslandC carries (CExpr.tensor f g) =
      1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
    simp only [stepsF]
    omega
  rw [hst, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_one,
    stepG_visit_tensor (roots.tag_tensor f g q v hs), roots.start_tensor f g q v hs,
    show q + f.tokens.length - 1 = rootAt q f from rfl, eσ₁, runs.full f q v hf off _ σ₁ _ [] hσ1 hfl1,
    stepG_tensMid, roots.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
    roots.nV_tensor f g q v hs, ← rootAt_tensor_g, eσ₂] at e
  rw [runs.full g _ _ hg _ _ _ _ _ hσ2 hfl2, stepG_tensEnd] at e
  simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and] at e
  exact e.1.symm

end Walk

/-! ## The walk of the evaluator -/

section Evaluator

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)
  (ws : SymPlGH.Record.Direct.WordProgram) (A : SelAlg R)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (HoutO : CExpr R.signature → ℕ → A.Sel → A.Sel)
  (T : EvenTables M hsize Λ val)
  (leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry)
  (HO : CExpr R.signature → ℕ → R.Perms → A.Sel → Fin M.blocks → T.Entry)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
  (isIslandC : CExpr R.signature → Bool)
  (islandH : CExpr R.signature → List (Fin d) → ℕ → A.Sel → A.Sel → Fin M.blocks → T.Entry)
  {St : Type} (enc : A.Sel → St) (Inv Q : A.Sel → Prop) (y : List (Fin d))
  (c : CExpr R.signature) (sz : A.Sel → ℕ) (Kn : ℕ)
  (C : CExpr R.signature → List (Fin d) → ℕ → R.Perms → A.Sel → Prop)
  (C' : CExpr R.signature → List (Fin d) → ℕ → A.Sel → Prop)

/-- **The sizes and the property `Q` of the terms along the walk**: the size grows by at most `Kn` per token along an
output, by at most `Kn` along a cut, is kept by moves; `Q` passes along cuts and moves, and along the outputs of the
subterms of `c` where the flow conditions hold. -/
structure TraceOps : Prop where
  sz_out : ∀ (s : CExpr R.signature) (y' : List (Fin d)) (off' : ℕ) (τ' : A.Sel), Inv τ' →
    sz (outO code ws A couponOut HoutO s y' off' τ') ≤ sz τ' + Kn * s.tokens.length
  sz_take : ∀ n a, Inv a → sz (A.take n a) ≤ sz a + Kn
  sz_drop : ∀ n a, Inv a → sz (A.drop n a) ≤ sz a + Kn
  sz_move : ∀ h a, sz (A.move h a) = sz a
  q_take : ∀ n a, Inv a → Q a → Q (A.take n a)
  q_drop : ∀ n a, Inv a → Q a → Q (A.drop n a)
  q_move : ∀ h a, Q a → Q (A.move h a)
  q_out : ∀ s q v, SubAt c 0 0 s q v → ∀ off τ, Inv τ → Q τ →
    FlowOut code ws A couponOut HoutO C' s (yseg y v s) off τ →
    Q (outO code ws A couponOut HoutO s (yseg y v s) off τ)
  q_full : ∀ s q v, SubAt c 0 0 s q v → ∀ off h σ, Inv σ → Q σ →
    FlowI code ws A couponOut HoutO carries isIslandC C' C s (yseg y v s) off h σ →
    Q (outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ))

variable {code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc Inv Q y c sz Kn C C'}

/-! ### The property `Q` along the outputs -/

section Outputs

variable {tk dr : St → ℕ → St} {mv : R.Perms → St → St} {ct : St → St → St}

/-- **`Q` passes along the outputs of the output-only walk** where it passes along cuts, moves, concatenations and
the outputs of the blocks under the condition `C'`. -/
theorem q_outO_out (ops : WalkOps A HoutO enc Inv tk dr mv ct)
    (q_take : ∀ n a, Inv a → Q a → Q (A.take n a)) (q_drop : ∀ n a, Inv a → Q a → Q (A.drop n a))
    (q_move : ∀ h a, Q a → Q (A.move h a)) (q_cat : ∀ a b, Q a → Q b → Q (A.cat a b))
    (hblk : ∀ s q v, SubAt c 0 0 s q v → LeafO s → ∀ off τ, Inv τ → Q τ → C' s (yseg y v s) off τ →
      Q (outO code ws A couponOut HoutO s (yseg y v s) off τ)) :
    ∀ (s : CExpr R.signature) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (τ : A.Sel), Inv τ → Q τ →
      FlowOut code ws A couponOut HoutO C' s (yseg y v s) off τ →
      Q (outO code ws A couponOut HoutO s (yseg y v s) off τ) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off τ hτ hq hfl
      have hfl' : FlowOut code ws A couponOut HoutO C' f (yseg y v f) off τ ∧
          FlowOut code ws A couponOut HoutO C' g (yseg y (v + nVars f) g) (off + nWord f)
            (outO code ws A couponOut HoutO f (yseg y v f) off τ) := by
        have := hfl
        simp only [FlowOut] at this
        rwa [yseg_comp_left, yseg_comp_right] at this
      have h1 := ihf q v (SubAt.compL hs) off τ hτ hq hfl'.1
      have h2 := ihg _ _ (SubAt.compR hs) _ _
        (inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops f _ _ _ hτ) h1 hfl'.2
      simp only [outO]
      rw [yseg_comp_left, yseg_comp_right]
      exact h2
  | tensor f g ihf ihg =>
      intro q v hs off τ hτ hq hfl
      have hfl' : FlowOut code ws A couponOut HoutO C' f (yseg y v f) off
            (A.move (topC code g (yseg y (v + nVars f) g)) (A.take (inLen ws f) τ)) ∧
          FlowOut code ws A couponOut HoutO C' g (yseg y (v + nVars f) g) (off + nWord f)
            (A.drop (inLen ws f) τ) := by
        have := hfl
        simp only [FlowOut] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have h1 := ihf q v (SubAt.tens_l hs) off _ (ops.inv_move _ _ (ops.inv_take _ _ hτ))
        (q_move _ _ (q_take _ _ hτ hq)) hfl'.1
      have h2 := ihg _ _ (SubAt.tens_r hs) _ _ (ops.inv_drop _ _ hτ) (q_drop _ _ hτ hq) hfl'.2
      simp only [outO]
      rw [yseg_tensor_left, yseg_tensor_right]
      exact q_cat _ _ h1 h2
  | occ k => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | read a => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | table l s t => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | identity w => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | cup w => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | cap w => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl
  | select ls => exact fun q v hs off τ hτ hq hfl => hblk _ q v hs trivial off τ hτ hq hfl

/-- **`Q` passes along the outputs of the walk** where it passes along cuts, moves, concatenations, the outputs of
the blocks of the output-only walk under `C'` and the outputs of the blocks of the walk under `C`. -/
theorem q_outO_full (ops : WalkOps A HoutO enc Inv tk dr mv ct)
    (q_take : ∀ n a, Inv a → Q a → Q (A.take n a)) (q_drop : ∀ n a, Inv a → Q a → Q (A.drop n a))
    (q_move : ∀ h a, Q a → Q (A.move h a)) (q_cat : ∀ a b, Q a → Q b → Q (A.cat a b))
    (hblkO : ∀ s q v, SubAt c 0 0 s q v → LeafO s → ∀ off τ, Inv τ → Q τ → C' s (yseg y v s) off τ →
      Q (outO code ws A couponOut HoutO s (yseg y v s) off τ))
    (hblkF : ∀ s q v, SubAt c 0 0 s q v → BlockF carries isIslandC s → ∀ off h σ, Inv σ → Q σ →
      C s (yseg y v s) off h σ → Q (outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ))) :
    ∀ (s : CExpr R.signature) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (h : R.Perms) (σ : A.Sel), Inv σ → Q σ →
      FlowI code ws A couponOut HoutO carries isIslandC C' C s (yseg y v s) off h σ →
      Q (outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ)) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off h σ hσ hq hfl
      by_cases hI : isIslandC (CExpr.comp f g) = true
      · have hflO : FlowOut code ws A couponOut HoutO C' (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off
            (A.move h σ) := by
          have := hfl
          simp only [FlowI, hI, ↓reduceIte] at this
          exact this
        exact q_outO_out ops q_take q_drop q_move q_cat hblkO _ q v hs off _ (ops.inv_move h σ hσ) (q_move h σ hq)
          hflO
      · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
        by_cases hO : occReadNode carries f g = true
        · have hC : C (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off h σ := by
            have := hfl
            simp only [FlowI, hI', hO, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          exact hblkF _ q v hs ⟨hI', hO⟩ off h σ hσ hq hC
        · have hO' : occReadNode carries f g = false := by simpa using hO
          have hfl' : FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off h σ ∧
              FlowI code ws A couponOut HoutO carries isIslandC C' C g (yseg y (v + nVars f) g)
                (off + nWord f) 1 (outO code ws A couponOut HoutO f (yseg y v f) off (A.move h σ)) := by
            have := hfl
            simp only [FlowI, hI', hO', Bool.false_eq_true, ↓reduceIte] at this
            rwa [yseg_comp_left, yseg_comp_right] at this
          have h1 := ihf q v (SubAt.compL hs) off h σ hσ hq hfl'.1
          have h2 := ihg _ _ (SubAt.compR hs) _ 1 _
            (inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops f _ _ _
              (ops.inv_move h σ hσ)) h1 hfl'.2
          rw [ops.move_one] at h2
          simp only [outO]
          rw [yseg_comp_left, yseg_comp_right]
          exact h2
  | tensor f g ihf ihg =>
      intro q v hs off h σ hσ hq hfl
      have hfl' : FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off
            (topC code g (yseg y (v + nVars f) g) * h) (A.take (inLen ws f) σ) ∧
          FlowI code ws A couponOut HoutO carries isIslandC C' C g (yseg y (v + nVars f) g) (off + nWord f) h
            (A.drop (inLen ws f) σ) := by
        have := hfl
        simp only [FlowI] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have h1 := ihf q v (SubAt.tens_l hs) off _ _ (ops.inv_take _ _ hσ) (q_take _ _ hσ hq) hfl'.1
      have h2 := ihg _ _ (SubAt.tens_r hs) _ _ _ (ops.inv_drop _ _ hσ) (q_drop _ _ hσ hq) hfl'.2
      simp only [outO]
      rw [yseg_tensor_left, yseg_tensor_right, ops.take_move, ops.move_move, ops.drop_move]
      exact q_cat _ _ h1 h2
  | occ k => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | read a => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | table l s t => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | identity w => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | cup w => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | cap w => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl
  | select ls => exact fun q v hs off h σ hσ hq hfl => hblkF _ q v hs trivial off h σ hσ hq hfl

end Outputs

/-! ### The walk of the evaluator is an instance -/

variable {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ} {topR : ℕ → R.Perms} {island occR : ℕ → Bool}
  {leafR : ℕ → ℕ → ℕ → R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {leafO : ℕ → ℕ → ℕ → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {islandCol : ℕ → ℕ → ℕ → R.Perms → St → St → Fin M.blocks → T.Entry}
  {tk dr : St → ℕ → St} {mv : R.Perms → St → St} {ct : St → St → St}

/-- The data of the subterms at the tokens of their roots read by the walk of the evaluator. -/
theorem WalkLayout.roots (lay : WalkLayout code ws carries isIslandC y tag start nV iL topR island occR c) :
    WalkRoots tag start nV island occR isIslandC carries c :=
  ⟨lay.tag_comp, lay.tag_tensor,
    fun s q v hs hl => lay.tag_leaf s q v hs (by cases s <;> simp_all [IsLeafC, LeafO]),
    lay.start_comp, lay.start_tensor, lay.nV_comp, lay.nV_tensor, lay.island_comp, lay.occ_comp⟩

/-- **The runs of the walk of the evaluator** (`walk_out`, `walk_full`). -/
theorem walk_runs (lay : WalkLayout code ws carries isIslandC y tag start nV iL topR island occR c)
    (lv : WalkLeaves code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH enc Inv y leafR leafO
      islandCol c C C')
    (ops : WalkOps A HoutO enc Inv tk dr mv ct) :
    WalkRuns tag start nV iL (fun p h => topR (p - 1) * h) (fun _ _ => 1) (fun _ h => h) (fun _ h σ => mv h σ)
      (fun p _ σ => mv (topR (p - 1)) σ) island occR leafR (fun p yv off _ σ => leafO p yv off σ) islandCol tk dr
      ct (compCol T) (tensCol T) (noneCol T) isIslandC carries c enc Inv
      (fun s v off h σ col => evalOI code hr ws A couponOut HoutO T leaf HO X carries isIslandC islandH s
        (yseg y v s) off h σ col)
      (fun s v off _ τ => outO code ws A couponOut HoutO s (yseg y v s) off τ)
      (fun s v off h σ => outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ))
      (fun s v off _ τ => FlowOut code ws A couponOut HoutO C' s (yseg y v s) off τ)
      (fun s v off h σ => FlowI code ws A couponOut HoutO carries isIslandC C' C s (yseg y v s) off h σ) :=
  ⟨walk_out lay lv ops, walk_full lay lv ops⟩

/-- **The terms passed to the arms in the walk of the evaluator.** -/
theorem trace_arms (lay : WalkLayout code ws carries isIslandC y tag start nV iL topR island occR c)
    (ops : WalkOps A HoutO enc Inv tk dr mv ct)
    (so : TraceOps code ws A couponOut HoutO carries isIslandC Inv Q y c sz Kn C C') :
    TraceArms iL (fun p h => topR (p - 1) * h) (fun _ _ => 1) (fun _ h => h) (fun _ h σ => mv h σ)
      (fun p _ σ => mv (topR (p - 1)) σ) tk dr isIslandC carries c enc Inv Q sz Kn
      (fun s v off _ τ => outO code ws A couponOut HoutO s (yseg y v s) off τ)
      (fun s v off h σ => outO code ws A couponOut HoutO s (yseg y v s) off (A.move h σ))
      (fun s v off _ τ => FlowOut code ws A couponOut HoutO C' s (yseg y v s) off τ)
      (fun s v off h σ => FlowI code ws A couponOut HoutO carries isIslandC C' C s (yseg y v s) off h σ) where
  out_small s q v hs off _ τ hτ hq hfl :=
    ⟨inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops s _ _ _ hτ, so.q_out s q v hs off τ hτ hq hfl,
      so.sz_out s _ off τ hτ⟩
  full_small s q v hs off h σ hσ hq hfl := by
    refine ⟨inv_outO (code := code) (ws := ws) (couponOut := couponOut) ops s _ _ _ (ops.inv_move h σ hσ),
      so.q_full s q v hs off h σ hσ hq hfl, ?_⟩
    have := so.sz_out s (yseg y v s) off (A.move h σ) (ops.inv_move h σ hσ)
    rwa [so.sz_move] at this
  compO f g q v hs off _ τ hfl := by
    have := hfl
    simp only [FlowOut] at this
    rwa [yseg_comp_left, yseg_comp_right] at this
  tensO f g q v hs off h τ hτ hq hfl := by
    have hfl' : FlowOut code ws A couponOut HoutO C' f (yseg y v f) off
          (A.move (topC code g (yseg y (v + nVars f) g)) (A.take (inLen ws f) τ)) ∧
        FlowOut code ws A couponOut HoutO C' g (yseg y (v + nVars f) g) (off + nWord f)
          (A.drop (inLen ws f) τ) := by
      have := hfl
      simp only [FlowOut] at this
      rwa [yseg_tensor_left, yseg_tensor_right] at this
    refine ⟨A.move (topC code g (yseg y (v + nVars f) g)) (A.take (inLen ws f) τ), A.drop (inLen ws f) τ, ?_, ?_,
      ops.inv_move _ _ (ops.inv_take _ _ hτ), so.q_move _ _ (so.q_take _ _ hτ hq), ?_, ops.inv_drop _ _ hτ,
      so.q_drop _ _ hτ hq, so.sz_drop _ _ hτ, hfl'.1, hfl'.2⟩
    · show mv (topR (rootAt q (CExpr.tensor f g) - 1)) (tk (enc τ) (iL (rootAt q f))) = _
      rw [lay.top_tensor f g q v hs, lay.iL_tensor f g q v hs, ops.tk_enc τ _ hτ,
        ops.mv_enc _ _ (ops.inv_take _ _ hτ)]
    · rw [lay.iL_tensor f g q v hs, ops.dr_enc τ _ hτ]
    · rw [so.sz_move]
      exact so.sz_take _ _ hτ
  island f g q v hs hI off h σ hσ hq hfl := by
    refine ⟨A.move h σ, ops.mv_enc h σ hσ, ops.inv_move h σ hσ, so.q_move h σ hq, (so.sz_move h σ).le, ?_⟩
    have := hfl
    simp only [FlowI, hI, ↓reduceIte] at this
    exact this
  compF f g q v hs hI hO off h σ hfl := by
    have := hfl
    simp only [FlowI, hI, hO, Bool.false_eq_true, ↓reduceIte] at this
    rwa [yseg_comp_left, yseg_comp_right] at this
  tensF f g q v hs off h σ hσ hq hfl := by
    have hfl' : FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off
          (topC code g (yseg y (v + nVars f) g) * h) (A.take (inLen ws f) σ) ∧
        FlowI code ws A couponOut HoutO carries isIslandC C' C g (yseg y (v + nVars f) g) (off + nWord f) h
          (A.drop (inLen ws f) σ) := by
      have := hfl
      simp only [FlowI] at this
      rwa [yseg_tensor_left, yseg_tensor_right] at this
    refine ⟨A.take (inLen ws f) σ, A.drop (inLen ws f) σ, ?_, ?_, ops.inv_take _ _ hσ, so.q_take _ _ hσ hq,
      so.sz_take _ _ hσ, ops.inv_drop _ _ hσ, so.q_drop _ _ hσ hq, so.sz_drop _ _ hσ, ?_, hfl'.2⟩
    · rw [lay.iL_tensor f g q v hs, ops.tk_enc σ _ hσ]
    · rw [lay.iL_tensor f g q v hs, ops.dr_enc σ _ hσ]
    · show FlowI code ws A couponOut HoutO carries isIslandC C' C f (yseg y v f) off
        (topR (rootAt q (CExpr.tensor f g) - 1) * h) (A.take (inLen ws f) σ)
      rw [lay.top_tensor f g q v hs]
      exact hfl'.1

end Evaluator

end SymPlGH.Evaluation.Odd.Record.EvenProg
