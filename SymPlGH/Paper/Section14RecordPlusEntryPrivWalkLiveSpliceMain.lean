module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveSplice

/-!
# Chains of the first filling are chains with share steps of the second (Section 14.10, Lemma 14.47; proof of
Lemma 14.23)

Along the public flow a context matches its two fillings. When every chain inside a hole between two boundary letters
has a chain with share steps inside the second site between the boundary letters at the same places with the same
move up to the moves by the sites at the two ends (`hseg`), every chain of letters of the first filling from a letter
of a common subterm, or from a boundary letter of a hole, to a letter of a common subterm or to a letter of the target
of a hole is a chain with share steps of the second filling between the corresponding letters with the same move, up
to the move by the site at a boundary start (`letterChain_splice`): off the holes step by step (`stepJoins_moves_corr`),
at a band entering or leaving a hole by the corresponding band (`band_ctx`), inside a hole by `hseg`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Splice

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {y y' t t' : List (Fin d)} {passes passes' : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {sm : Fin R₀.letters → Bool} {tabTurns' : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {K : SiteCtx R₀.signature} {ρ : H} {σ : TSel R₀.readerCount}

set_option hygiene false in
local notation "𝐓𝐩" => chainTransport T code act (inPC T X ws) (outPC T X ws) X ws ρ K.fillL y
set_option hygiene false in
local notation "𝐓𝐪" => chainTransportS T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρ K.fillR y'
set_option hygiene false in
local notation "𝐋𝐒" => LetterChainS sm X' ws' letterCup' passes' tabTurns' K.fillR
set_option hygiene false in
local notation "𝐋𝐎" => LetterChainOK ws passes K.fillL
set_option hygiene false in
local notation "𝛍" => fun (x : ℕ × ℕ) => (K.offMap 0 0 x.1, x.2)

/-- **Corresponding ends**: a letter of a common subterm and its letter in the second filling, or a letter of the
target of a hole and the letter at the same place of the target of its second site. -/
def EndCorr (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
    (K : SiteCtx R₀.signature) (ρ : H) (z z' : ℕ × ℕ) : Prop :=
  (K.OffAt 0 z.1 ∧ z' = (K.offMap 0 0 z.1, z.2)) ∨
    ∃ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' j : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' ∧ holeBnd ws e oE false j = some z ∧
        holeBnd ws' e' oE' false j = some z'

theorem holeCorr_true (T : LiftedLetters RT R₀.letters H) (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) (ρE : H) (e : CExpr R₀.signature) (vbE : ℕ)
    (y : List (Fin d)) (j : ℕ) :
    holeCorr T code act X ws ρE e vbE y true j =
      movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y j) := rfl

theorem holeCorr_false (T : LiftedLetters RT R₀.letters H) (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) (ρE : H) (e : CExpr R₀.signature) (vbE : ℕ)
    (y : List (Fin d)) (j : ℕ) : holeCorr T code act X ws ρE e vbE y false j = 1 := rfl

variable (hlo : X'.letterOf = X.letterOf)
  (hM : CtxMatch T hreaders code act couponOutL carries X X' ws ws' letterCup letterCup' tabF tabF' y y' t t' K
    0 0 0 0 ρ σ)
  (hcross : ∀ (o : ℕ) (l : ℕ) (s t : ℕ × Bool) (j : ℕ), (o, CExpr.table l s t) ∈ leavesFrom K.fillL 0 →
    PortsEq ws ws' (CExpr.table l s t : CExpr R₀.signature) → passes l s t j →
    passes' l s t j ∧ tableCont ws' s (portWordAt ws' s).length j = tableCont ws s (portWordAt ws s).length j)
  (hfree : ∀ (z : ℕ × ℕ) (a : Fin R₀.letters), K.OffAt 0 z.1 → (z.1, CExpr.select [a]) ∈ freeSelects K.fillL 0 →
    (K.offMap 0 0 z.1, CExpr.select [a]) ∈ freeSelects K.fillR 0)
  (hseg : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
    CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
    ∀ (bu bv : Bool) (ju jv : ℕ) (u v u' v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
      holeBnd ws e oE bu ju = some u → holeBnd ws e oE bv jv = some v →
      holeBnd ws' e' oE' bu ju = some u' → holeBnd ws' e' oE' bv jv = some v' →
      LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
      ∃ s', 𝐋𝐒 u' s' v' ∧
        (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' bu ju =
          (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y bu ju)

include hlo hM hcross hfree hseg

omit hlo hM hcross hfree hseg in
theorem letterChainIn_last {In : ℕ × ℕ → Prop} {c : CExpr R₀.signature} :
    ∀ (s : List (FlowStep × Bool)) (u v : ℕ × ℕ), In u → LetterChainIn (ws := ws) (passes := passes) In c u s v → In v
  | [], u, v, hu, h => (show u = v from h) ▸ hu
  | (st, true) :: rest, u, v, _, h => by
      obtain ⟨z, hz, -, hr⟩ := h
      exact letterChainIn_last rest z v hz hr
  | (st, false) :: rest, u, v, _, h => by
      obtain ⟨z, hz, -, hr⟩ := h
      exact letterChainIn_last rest z v hz hr

omit hcross hfree in
/-- **A chain inside a hole to a corresponding end** is a chain with share steps of the second site with the same
move, up to the move by the site at its boundary start. -/
theorem inside_end {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE') {b : Bool} {j : ℕ} {x x' z z' : ℕ × ℕ}
    {s : List (FlowStep × Bool)} (hb : holeBnd ws e oE b j = some x) (hb' : holeBnd ws' e' oE' b j = some x')
    (hin : LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL x s z)
    (hz : EndCorr T X ws ws' K ρ z z') :
    ∃ s', 𝐋𝐒 x' s' z' ∧
      𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' b j = 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y b j := by
  have hzin := letterChainIn_last s x z (holeBnd_range hb) hin
  rcases hz with ⟨hzo, -⟩ | ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', jz, hH₂, hbz, hbz'⟩
  · exact (offAt_not_ctxHole hH hzo hzin.1 hzin.2).elim
  · obtain ⟨he, he', -, -, -, ho, ho'⟩ :=
      ctxHole_unique hH hH₂ hzin.1 hzin.2 (holeBnd_range hbz).1 (holeBnd_range hbz).2
    rw [he, ho] at hbz
    rw [he', ho'] at hbz'
    obtain ⟨s', hs', hE⟩ := hseg e e' vbE vbE' ρE oE oE' hH b false j jz x z x' z' s hb hbz hb' hbz' hin
    simp only [holeCorr_false, inv_one, one_mul] at hE
    exact ⟨s', hs', hE⟩

/-- **Chains of the first filling are chains with share steps of the second** with the same move (Lemma
14.47): from a letter of a common subterm, or from a boundary letter of a hole up to the move by its site,
to corresponding ends. -/
theorem letterChain_splice : ∀ (n : ℕ) (s : List (FlowStep × Bool)) (x z z' : ℕ × ℕ), s.length ≤ n → 𝐋𝐎 x s z →
    EndCorr T X ws ws' K ρ z z' →
    (K.OffAt 0 x.1 → ∃ s', 𝐋𝐒 (𝛍 x) s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s) ∧
    (∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' → ∀ (b : Bool) (j : ℕ) (x' : ℕ × ℕ),
      holeBnd ws e oE b j = some x → holeBnd ws' e' oE' b j = some x' →
      ∃ s', 𝐋𝐒 x' s' z' ∧
        𝐓𝐪 s' * holeCorr T code act X' ws' ρE e' vbE' y' b j = 𝐓𝐩 s * holeCorr T code act X ws ρE e vbE y b j) := by
  intro n
  induction n with
  | zero =>
      intro s x z z' hs h hz
      obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      have e : x = z := h
      subst e
      refine ⟨fun hx => ?_, fun e e' vbE vbE' ρE oE oE' hH b j x' hb hb' => ?_⟩
      · rcases hz with ⟨-, rfl⟩ | ⟨e, e', vbE, vbE', ρE, oE, oE', j, hH, hb, -⟩
        · exact ⟨[], rfl, rfl⟩
        · exact (offAt_not_ctxHole hH hx (holeBnd_range hb).1 (holeBnd_range hb).2).elim
      · exact inside_end hlo hM hseg hH hb hb' rfl hz
  | succ n ih =>
      intro s x z z' hs h hz
      refine ⟨fun hx => ?_, fun e e' vbE vbE' ρE oE oE' hH b j x' hb hb' => ?_⟩
      · -- from a letter of a common subterm
        rcases s with _ | ⟨⟨st, dir⟩, rest⟩
        · have e : x = z := h
          subst e
          rcases hz with ⟨-, rfl⟩ | ⟨e, e', vbE, vbE', ρE, oE, oE', j, hH, hb, -⟩
          · exact ⟨[], rfl, rfl⟩
          · exact (offAt_not_ctxHole hH hx (holeBnd_range hb).1 (holeBnd_range hb).2).elim
        have hlen : rest.length ≤ n := by simp only [List.length_cons] at hs; omega
        have hxL := leafIn_of_ctxMatch hM (o := 0) (o' := 0) hx
        obtain ⟨u, hs1, hr⟩ : ∃ u, (bif dir then StepJoins ws passes K.fillL st x u
            else StepJoins ws passes K.fillL st u x) ∧ 𝐋𝐎 u rest z := by
          cases dir with
          | true => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2⟩
          | false => obtain ⟨u, h1, h2⟩ := h; exact ⟨u, h1, h2⟩
        have hur : u.1 < leafCount K.fillL := by
          cases dir with
          | true => exact (stepJoins_range hs1).2
          | false => exact (stepJoins_range hs1).1
        by_cases hu : K.OffAt 0 u.1
        · have huL := leafIn_of_ctxMatch hM (o := 0) (o' := 0) hu
          obtain ⟨s', hs', ht⟩ := (ih rest u z z' hlen hr hz).1 hu
          cases dir with
          | true =>
              obtain ⟨st', hst', hm⟩ := stepJoins_moves_corr hlo hcross hxL huL (hfree u · hu) hs1
              exact ⟨(some st', true) :: s', ⟨_, hst', hs'⟩, by
                simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, hm, ht]⟩
          | false =>
              obtain ⟨st', hst', hm⟩ := stepJoins_moves_corr hlo hcross huL hxL (hfree x · hx) hs1
              exact ⟨(some st', false) :: s', ⟨_, hst', hs'⟩, by
                simp only [chainTransportS, chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte, hm, ht]⟩
        obtain ⟨e, e', vbE, vbE', ρE, oE, oE', hH, h1, h2⟩ :=
          (offAt_or_ctxHole K 0 0 ρ 0 0 u.1 (Nat.zero_le _) (by simpa using hur)).resolve_left hu
        have hband : ∃ i k, st = .band i k := by
          cases st with
          | band i k => exact ⟨i, k, rfl⟩
          | cross o jj =>
              cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
                have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
                exact (offAt_not_ctxHole hH hx (by omega) (by omega)).elim
          | read o =>
              cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
                have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
                exact (offAt_not_ctxHole hH hx (by omega) (by omega)).elim
        obtain ⟨i, k, rfl⟩ := hband
        cases dir with
        | true =>
            obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
            obtain ⟨i', Tl', Sr', x'', z'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k x u hi hT hS
              (fun e₃ e₃' a b c d f hH₃ hh => offAt_not_ctxHole hH₃ hx hh.1 hh.2.1)
            have hxx := htc.1 hx
            obtain ⟨jj, A, hbu, hbu', hA, hA'⟩ := hsc.2 e e' vbE vbE' ρE oE oE' hH h1 h2
            obtain ⟨s', hs', ht⟩ := (ih rest u z z' hlen hr hz).2 e e' vbE vbE' ρE oE oE' hH true jj z'' hbu hbu'
            refine ⟨(some (.band i' k), true) :: s', ⟨z'', ⟨Tl', Sr', b1, by beta_reduce; rw [← hxx]; exact b2, b3⟩, hs'⟩, ?_⟩
            simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves]
            rw [hA', hA, movesPerm_append, movesPerm_append, ← mul_assoc, ← mul_assoc]
            simp only [holeCorr_true] at ht
            rw [ht]
        | false =>
            obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
            obtain ⟨i', Tl', Sr', x'', z'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k u x hi hT hS
              (fun e₃ e₃' a b c d f hH₃ hh => offAt_not_ctxHole hH₃ hx hh.2.2.1 hh.2.2.2)
            obtain ⟨jj, hbu, hbu'⟩ := htc.2 e e' vbE vbE' ρE oE oE' hH h1 h2
            obtain ⟨hzz, hmm⟩ := hsc.1 hx
            obtain ⟨s', hs', ht⟩ := (ih rest u z z' hlen hr hz).2 e e' vbE vbE' ρE oE oE' hH false jj x'' hbu hbu'
            refine ⟨(some (.band i' k), false) :: s', ⟨x'', ⟨Tl', Sr', b1, b2, by beta_reduce; rw [← hzz]; exact b3⟩, hs'⟩, ?_⟩
            simp only [holeCorr_false, mul_one] at ht
            simp only [chainTransportS, chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte, stepMoves,
              bandMoves, hmm, ht]
      · -- from a boundary letter of a hole
        have hxin := holeBnd_range hb
        rcases chainSplitRun' (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) s x z hxin h with
          hin | ⟨s₁, v, st, dir, w, s₂, rfl, hv, hin, hst, hw, hs₂⟩
        · exact inside_end hlo hM hseg hH hb hb' hin hz
        have hlen : s₂.length ≤ n := by simp only [List.length_append, List.length_cons] at hs; omega
        obtain ⟨w₀, hs1, hw₀⟩ : ∃ w₀, (bif dir then StepJoins ws passes K.fillL st v w₀
            else StepJoins ws passes K.fillL st w₀ v) ∧ w₀ = w := by
          cases dir with
          | true => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
          | false => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
        subst hw₀
        have hwr : w₀.1 < leafCount K.fillL := by
          cases dir with
          | true => exact (stepJoins_range hs1).2
          | false => exact (stepJoins_range hs1).1
        have hband : ∃ i k, st = .band i k := by
          cases st with
          | band i k => exact ⟨i, k, rfl⟩
          | cross o jj =>
              cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
                have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
                exact (hw ⟨by omega, by omega⟩).elim
          | read o =>
              cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
                have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
                exact (hw ⟨by omega, by omega⟩).elim
        obtain ⟨i, k, rfl⟩ := hband
        have hNI : ∀ (a b : ℕ × ℕ), (a = v ∧ b = w₀ ∨ a = w₀ ∧ b = v) →
            ∀ (e₃ e₃' : CExpr R₀.signature) (vb₃ vb₃' : ℕ) (ρ₃ : H) (o₃ o₃' : ℕ),
            CtxHole T X ws K 0 0 ρ 0 0 e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' →
            ¬ (o₃ ≤ a.1 ∧ a.1 < o₃ + leafCount e₃ ∧ o₃ ≤ b.1 ∧ b.1 < o₃ + leafCount e₃) := by
          intro a b hab e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' hH₃ hh
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.1 hh.2.1
            exact hw ⟨hh.2.2.1, hh.2.2.2⟩
          · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.2.2.1 hh.2.2.2
            exact hw ⟨hh.1, hh.2.1⟩
        cases dir with
        | true =>
            obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
            obtain ⟨i', Tl', Sr', v'', w'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k v w₀ hi hT hS
              (hNI v w₀ (Or.inl ⟨rfl, rfl⟩))
            obtain ⟨jv, hbv, hbv'⟩ := htc.2 e e' vbE vbE' ρE oE oE' hH hv.1 hv.2
            obtain ⟨s₁', hs₁', hE⟩ := hseg e e' vbE vbE' ρE oE oE' hH b false j jv x v x' v'' s₁ hb hbv hb' hbv' hin
            simp only [holeCorr_false, inv_one, one_mul] at hE
            have hX : 𝐓𝐪 s₁' = 𝐓𝐩 s₁ * holeCorr T code act X ws ρE e vbE y b j *
                (holeCorr T code act X' ws' ρE e' vbE' y' b j)⁻¹ := by
              rw [← hE]; group
            by_cases hwo : K.OffAt 0 w₀.1
            · obtain ⟨hww, hmm⟩ := hsc.1 hwo
              obtain ⟨s₂', hs₂', ht₂⟩ := (ih s₂ w₀ z z' hlen hs₂ hz).1 hwo
              refine ⟨s₁' ++ (some (.band i' k), true) :: s₂', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
                ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, by rw [hww]; exact hs₂'⟩, ?_⟩
              rw [chainTransportS_append, chainTransport_append]
              simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves, hmm, ht₂, hX]
              group
            · obtain ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', hH₂, h1, h2⟩ :=
                (offAt_or_ctxHole K 0 0 ρ 0 0 w₀.1 (Nat.zero_le _) (by simpa using hwr)).resolve_left hwo
              obtain ⟨jw, A, hbw, hbw', hA, hA'⟩ := hsc.2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ h1 h2
              obtain ⟨s₂', hs₂', ht₂⟩ := (ih s₂ w₀ z z' hlen hs₂ hz).2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ true jw w'' hbw
                hbw'
              simp only [holeCorr_true] at ht₂
              have hY := eq_mul_inv_of_mul_eq ht₂
              refine ⟨s₁' ++ (some (.band i' k), true) :: s₂', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
                ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, hs₂'⟩, ?_⟩
              rw [chainTransportS_append, chainTransport_append]
              simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves]
              rw [hA, hA', movesPerm_append, movesPerm_append, hY, hX]
              group
        | false =>
            obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
            obtain ⟨i', Tl', Sr', w'', v'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k w₀ v hi hT hS
              (hNI w₀ v (Or.inr ⟨rfl, rfl⟩))
            obtain ⟨jv, A, hbv, hbv', hA, hA'⟩ := hsc.2 e e' vbE vbE' ρE oE oE' hH hv.1 hv.2
            obtain ⟨s₁', hs₁', hE⟩ := hseg e e' vbE vbE' ρE oE oE' hH b true j jv x v x' v'' s₁ hb hbv hb' hbv' hin
            simp only [holeCorr_true] at hE
            have hX : 𝐓𝐪 s₁' = movesPerm (srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρE e' vbE' y' jv) *
                ((movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y jv))⁻¹ * 𝐓𝐩 s₁ *
                  holeCorr T code act X ws ρE e vbE y b j) * (holeCorr T code act X' ws' ρE e' vbE' y' b j)⁻¹ := by
              rw [← hE]; group
            have hcont : ∃ s₂', 𝐋𝐒 w'' s₂' z' ∧ 𝐓𝐪 s₂' = 𝐓𝐩 s₂ := by
              by_cases hwo : K.OffAt 0 w₀.1
              · obtain ⟨s₂', hs₂', ht₂⟩ := (ih s₂ w₀ z z' hlen hs₂ hz).1 hwo
                exact ⟨s₂', by rw [htc.1 hwo]; exact hs₂', ht₂⟩
              · obtain ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', hH₂, h1, h2⟩ :=
                  (offAt_or_ctxHole K 0 0 ρ 0 0 w₀.1 (Nat.zero_le _) (by simpa using hwr)).resolve_left hwo
                obtain ⟨jw, hbw, hbw'⟩ := htc.2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ h1 h2
                obtain ⟨s₂', hs₂', ht₂⟩ := (ih s₂ w₀ z z' hlen hs₂ hz).2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ false jw w''
                  hbw hbw'
                simp only [holeCorr_false, mul_one] at ht₂
                exact ⟨s₂', hs₂', ht₂⟩
            obtain ⟨s₂', hs₂', ht₂⟩ := hcont
            refine ⟨s₁' ++ (some (.band i' k), false) :: s₂', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
              ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, hs₂'⟩, ?_⟩
            rw [chainTransportS_append, chainTransport_append]
            simp only [chainTransportS, chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte, stepMoves,
              bandMoves]
            rw [hA, hA', movesPerm_append, movesPerm_append, ht₂, hX]
            group


/-- **Chains of the first filling from a letter inside a hole are chains with share steps of the second**: from a
letter of a hole whose runs inside the hole to a boundary letter have chains with share steps of the second site from
a corresponding start with the same move up to the move by the site at the end (`hsegS`), to corresponding ends. -/
theorem letterChain_splice_start (StartCorr : ℕ × ℕ → ℕ × ℕ → Prop)
    (hsegS : ∀ (e e' : CExpr R₀.signature) (vbE vbE' : ℕ) (ρE : H) (oE oE' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE' →
      ∀ (u : ℕ × ℕ) (bv : Bool) (jv : ℕ) (v v' : ℕ × ℕ) (s : List (FlowStep × Bool)),
        oE ≤ u.1 → u.1 < oE + leafCount e → holeBnd ws e oE bv jv = some v → holeBnd ws' e' oE' bv jv = some v' →
        LetterChainIn (ws := ws) (passes := passes) (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) K.fillL u s v →
        ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' v' ∧
          (holeCorr T code act X' ws' ρE e' vbE' y' bv jv)⁻¹ * 𝐓𝐪 s' =
            (holeCorr T code act X ws ρE e vbE y bv jv)⁻¹ * 𝐓𝐩 s)
    {e e' : CExpr R₀.signature} {vbE vbE' : ℕ} {ρE : H} {oE oE' : ℕ}
    (hH : CtxHole T X ws K 0 0 ρ 0 0 e e' vbE vbE' ρE oE oE') (u : ℕ × ℕ)
    (hu : oE ≤ u.1 ∧ u.1 < oE + leafCount e) (s : List (FlowStep × Bool)) (z z' : ℕ × ℕ) (h : 𝐋𝐎 u s z)
    (hz : EndCorr T X ws ws' K ρ z z') :
    ∃ u' s', StartCorr u u' ∧ 𝐋𝐒 u' s' z' ∧ 𝐓𝐪 s' = 𝐓𝐩 s := by
  rcases chainSplitRun' (fun z => oE ≤ z.1 ∧ z.1 < oE + leafCount e) s u z hu h with
    hin | ⟨s₁, v, st, dir, w, s₂, rfl, hv, hin, hst, hw, hs₂⟩
  · have hzin := letterChainIn_last s u z hu hin
    rcases hz with ⟨hzo, -⟩ | ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', jz, hH₂, hbz, hbz'⟩
    · exact (offAt_not_ctxHole hH hzo hzin.1 hzin.2).elim
    · obtain ⟨he, he', -, -, -, ho, ho'⟩ :=
        ctxHole_unique hH hH₂ hzin.1 hzin.2 (holeBnd_range hbz).1 (holeBnd_range hbz).2
      rw [he, ho] at hbz
      rw [he', ho'] at hbz'
      obtain ⟨u', s', hu', hs', hE⟩ := hsegS e e' vbE vbE' ρE oE oE' hH u false jz z z' s hu.1 hu.2 hbz hbz' hin
      simp only [holeCorr_false, inv_one, one_mul] at hE
      exact ⟨u', s', hu', hs', hE⟩
  obtain ⟨w₀, hs1, hw₀⟩ : ∃ w₀, (bif dir then StepJoins ws passes K.fillL st v w₀
      else StepJoins ws passes K.fillL st w₀ v) ∧ w₀ = w := by
    cases dir with
    | true => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
    | false => obtain ⟨w₀, h1, h2⟩ := hst; exact ⟨w₀, h1, h2⟩
  subst hw₀
  have hwr : w₀.1 < leafCount K.fillL := by
    cases dir with
    | true => exact (stepJoins_range hs1).2
    | false => exact (stepJoins_range hs1).1
  have hband : ∃ i k, st = .band i k := by
    cases st with
    | band i k => exact ⟨i, k, rfl⟩
    | cross o jj =>
        cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
          have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
          exact (hw ⟨by omega, by omega⟩).elim
    | read o =>
        cases dir <;> simp only [cond_true, cond_false] at hs1 <;>
          have := stepJoins_fst_of_not_band hs1 (fun _ _ h => by cases h) <;>
          exact (hw ⟨by omega, by omega⟩).elim
  obtain ⟨i, k, rfl⟩ := hband
  have hNI : ∀ (a b : ℕ × ℕ), (a = v ∧ b = w₀ ∨ a = w₀ ∧ b = v) →
      ∀ (e₃ e₃' : CExpr R₀.signature) (vb₃ vb₃' : ℕ) (ρ₃ : H) (o₃ o₃' : ℕ),
      CtxHole T X ws K 0 0 ρ 0 0 e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' →
      ¬ (o₃ ≤ a.1 ∧ a.1 < o₃ + leafCount e₃ ∧ o₃ ≤ b.1 ∧ b.1 < o₃ + leafCount e₃) := by
    intro a b hab e₃ e₃' vb₃ vb₃' ρ₃ o₃ o₃' hH₃ hh
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.1 hh.2.1
      exact hw ⟨hh.2.2.1, hh.2.2.2⟩
    · obtain ⟨rfl, -, -, -, -, rfl, -⟩ := ctxHole_unique hH hH₃ hv.1 hv.2 hh.2.2.1 hh.2.2.2
      exact hw ⟨hh.1, hh.2.1⟩
  cases dir with
  | true =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
      obtain ⟨i', Tl', Sr', v'', w'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k v w₀ hi hT hS
        (hNI v w₀ (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨jv, hbv, hbv'⟩ := htc.2 e e' vbE vbE' ρE oE oE' hH hv.1 hv.2
      obtain ⟨u', s₁', hu', hs₁', hE⟩ := hsegS e e' vbE vbE' ρE oE oE' hH u false jv v v'' s₁ hu.1 hu.2 hbv hbv' hin
      simp only [holeCorr_false, inv_one, one_mul] at hE
      have hX : 𝐓𝐪 s₁' = 𝐓𝐩 s₁ := hE
      by_cases hwo : K.OffAt 0 w₀.1
      · obtain ⟨hww, hmm⟩ := hsc.1 hwo
        obtain ⟨s₂', hs₂', ht₂⟩ := (letterChain_splice hlo hM hcross hfree hseg s₂.length s₂ w₀ z z' le_rfl hs₂ hz).1 hwo
        refine ⟨u', s₁' ++ (some (.band i' k), true) :: s₂', hu', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
          ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, by rw [hww]; exact hs₂'⟩, ?_⟩
        rw [chainTransportS_append, chainTransport_append]
        simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves, hmm, ht₂, hX]
      · obtain ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', hH₂, h1, h2⟩ :=
          (offAt_or_ctxHole K 0 0 ρ 0 0 w₀.1 (Nat.zero_le _) (by simpa using hwr)).resolve_left hwo
        obtain ⟨jw, A, hbw, hbw', hA, hA'⟩ := hsc.2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ h1 h2
        obtain ⟨s₂', hs₂', ht₂⟩ := (letterChain_splice hlo hM hcross hfree hseg s₂.length s₂ w₀ z z' le_rfl hs₂ hz).2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ true jw w'' hbw
          hbw'
        simp only [holeCorr_true] at ht₂
        have hY := eq_mul_inv_of_mul_eq ht₂
        refine ⟨u', s₁' ++ (some (.band i' k), true) :: s₂', hu', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
          ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, hs₂'⟩, ?_⟩
        rw [chainTransportS_append, chainTransport_append]
        simp only [chainTransportS, chainTransport, stepPerm, ↓reduceIte, stepMoves, bandMoves]
        rw [hA, hA', movesPerm_append, movesPerm_append, hY, hX]
        group
  | false =>
      obtain ⟨Tl, Sr, hi, hT, hS⟩ := hs1
      obtain ⟨i', Tl', Sr', w'', v'', b1, b2, b3, htc, hsc⟩ := band_ctx hlo hM 0 0 i Tl Sr k w₀ v hi hT hS
        (hNI w₀ v (Or.inr ⟨rfl, rfl⟩))
      obtain ⟨jv, A, hbv, hbv', hA, hA'⟩ := hsc.2 e e' vbE vbE' ρE oE oE' hH hv.1 hv.2
      obtain ⟨u', s₁', hu', hs₁', hE⟩ := hsegS e e' vbE vbE' ρE oE oE' hH u true jv v v'' s₁ hu.1 hu.2 hbv hbv' hin
      simp only [holeCorr_true] at hE
      have hX : 𝐓𝐪 s₁' = movesPerm (srcMoves T code act (inPC T X' ws') (outPC T X' ws') X' ws' ρE e' vbE' y' jv) *
          ((movesPerm (srcMoves T code act (inPC T X ws) (outPC T X ws) X ws ρE e vbE y jv))⁻¹ * 𝐓𝐩 s₁) := by
        rw [← hE]; group
      have hcont : ∃ s₂', 𝐋𝐒 w'' s₂' z' ∧ 𝐓𝐪 s₂' = 𝐓𝐩 s₂ := by
        by_cases hwo : K.OffAt 0 w₀.1
        · obtain ⟨s₂', hs₂', ht₂⟩ := (letterChain_splice hlo hM hcross hfree hseg s₂.length s₂ w₀ z z' le_rfl hs₂ hz).1 hwo
          exact ⟨s₂', by rw [htc.1 hwo]; exact hs₂', ht₂⟩
        · obtain ⟨e₂, e₂', vb₂, vb₂', ρ₂, o₂, o₂', hH₂, h1, h2⟩ :=
            (offAt_or_ctxHole K 0 0 ρ 0 0 w₀.1 (Nat.zero_le _) (by simpa using hwr)).resolve_left hwo
          obtain ⟨jw, hbw, hbw'⟩ := htc.2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ h1 h2
          obtain ⟨s₂', hs₂', ht₂⟩ := (letterChain_splice hlo hM hcross hfree hseg s₂.length s₂ w₀ z z' le_rfl hs₂ hz).2 e₂ e₂' vb₂ vb₂' ρ₂ o₂ o₂' hH₂ false jw w''
            hbw hbw'
          simp only [holeCorr_false, mul_one] at ht₂
          exact ⟨s₂', hs₂', ht₂⟩
      obtain ⟨s₂', hs₂', ht₂⟩ := hcont
      refine ⟨u', s₁' ++ (some (.band i' k), false) :: s₂', hu', letterChainS_append sm X' ws' letterCup' passes' tabTurns' K.fillR _ _ _ _ _ hs₁'
        ⟨w'', ⟨Tl', Sr', b1, b2, b3⟩, hs₂'⟩, ?_⟩
      rw [chainTransportS_append, chainTransport_append]
      simp only [chainTransportS, chainTransport, stepPerm, Bool.false_eq_true, ↓reduceIte, stepMoves,
        bandMoves]
      rw [hA, hA', movesPerm_append, movesPerm_append, ht₂, hX]
      group



/-- **A public chain following a value gives a private chain with share steps following it** (Lemma 14.47):
from a letter of a common subterm to a corresponding end. -/
theorem letterChain_follows {s : List (FlowStep × Bool)} {x₀ x x' : ℕ × ℕ} (hs : 𝐋𝐎 x₀ s x)
    (hx₀ : K.OffAt 0 x₀.1) (hx : EndCorr T X ws ws' K ρ x x') {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))}
    {a a' : Fin RT.letters} (hf : Follows (𝐓𝐩 s) Φ a a') :
    ∃ s', 𝐋𝐒 (𝛍 x₀) s' x' ∧ Follows (𝐓𝐪 s') Φ a a' := by
  obtain ⟨s', hs', ht⟩ := (letterChain_splice hlo hM hcross hfree hseg s.length s x₀ x x' le_rfl hs hx).1 hx₀
  exact ⟨s', hs', by rw [ht]; exact hf⟩

end Splice

end SymPlGH.Paper.Section14Record
