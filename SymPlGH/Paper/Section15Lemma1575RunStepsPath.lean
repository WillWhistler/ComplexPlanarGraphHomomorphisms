module

public import SymPlGH.Paper.Section15Lemma1575RunSteps
public import SymPlGH.Paper.Section15PiecesChartClosePathGram
public import SymPlGH.Paper.Section15PiecesT2_1572DualLetter

/-!
# Lemma 15.75 (T2e): the induction over the letters along a path of chosen pairs

The cuts of the setting of (T2) carry a path of chosen pairs (the active pair, its projection and its Gram identity
at each cut letter). The path splits at the first letter at the cut reached, and the induction over the letters of a
string carries the pairs read together with the cut reached and the composite of the readings through the letters,
so that the physical and the signed assembly use the same pairs.

* `oneLetterCut_of_t2Setting`, `chartClosePath_cons_split`, `chartClosePath_of_t2Setting`;
* `pathPairs`, `pathPairs_eq_ofFn`, `t2Setting_path_induction`.

Paper: Lemma 15.75 (T2e); Lemma 15.74 (T1).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MinR" => MinimalRealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cut" => printedCuts M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => IsCProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NCU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer
  (partCFamily M xfer roots conj keep positive d hpc) R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R


set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

/-- **The cut reached through the first letter in the setting of (T2) along one letter** (Lemma 15.74 (T1)). -/
theorem oneLetterCut_of_t2Setting (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) {k₀ k₁ c c₁ : Fin k → ℂ}
    (h : TSe O [(x, k₁)] k₀ c c₁) : OneLetterCut M xfer roots conj keep positive d lxfer hpc R x c c₁ := by
  obtain ⟨-, e₁, h1, h2⟩ := honChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O [(x, k₁)] h
  change c₁ = e₁ at h2
  subst h2
  exact h1

/-- **A path of chosen pairs through the first letter**: a path of pairs along `x xs` from `e` continues from the cut
`e₁` reached through `x` (the cut reached being unique) with the remaining pairs, and its first pair is a path through
`x` from `e` to `e₁`. -/
theorem chartClosePath_cons_split (O : OuterOpening (shoreFamily M)) (x : Cs.X pieceSort) (xs : List (Cs.X pieceSort))
    {e e₁ f : Fin k → ℂ} {p : Fin (x :: xs).length → PA} (hp : PathG O (x :: xs) e f p)
    (h1 : OneLetterCut M xfer roots conj keep positive d lxfer hpc R x e e₁) :
    PathG O [x] e e₁ (fun _ => p 0) ∧ PathG O xs e₁ f (fun t => p t.succ) := by
  rw [ChartClosePath] at hp
  obtain ⟨g, hg, hsp, heq, hc, hG, hn, ha, hP, hgr, ht⟩ := hp
  have hge : g = e₁ := oneLetterCut_unique M xfer roots conj keep positive d lxfer hpc R ⟨hg, hsp, heq⟩ h1
  subst hge
  refine ⟨?_, ht⟩
  rw [ChartClosePath]
  exact ⟨g, hg, hsp, heq, hc, hG, hn, ha, hP, hgr, rfl⟩

/-- **A path of chosen pairs in the setting of (T2)**: with the closures of the pieces from the right `d L_(sp)`,
`d ≠ 0`, and an active pair with its projection and Gram identities at every nonzero cut letter, the chain of the cuts
of the setting of (T2) carries a path of chosen pairs. -/
theorem chartClosePath_of_t2Setting (O : OuterOpening (shoreFamily M)) (L : List (Cs.X pieceSort × (Fin k → ℂ)))
    {k₀ e f : Fin k → ℂ} (h : TSe O L k₀ e f)
    (hletter : ChartGramActiveLetters M xfer roots conj keep positive d lxfer hpc R O) :
    ∃ p, PathG O (L.map Prod.fst) e f p := by
  have hw := wordChain_of_setting M xfer roots conj keep positive d lxfer hpc hper R O L h
  obtain ⟨-, -, ⟨dd, hdd, hcl⟩, -⟩ := h
  exact chart_close_path_choose M xfer roots conj keep positive d lxfer hpc R O _ hdd (fun x => (hcl x).1) hletter hw

/-- **The pairs of a path**, in the order of the letters. -/
def pathPairs {α β : Type} : (xs : List α) → (Fin xs.length → β) → List β
  | [], _ => []
  | _ :: xs, p => p 0 :: pathPairs xs (fun t => p t.succ)

theorem pathPairs_eq_ofFn {α β : Type} : ∀ (xs : List α) (p : Fin xs.length → β), pathPairs xs p = List.ofFn p
  | [], p => by simp [pathPairs]
  | _ :: xs, p => by simp only [pathPairs, pathPairs_eq_ofFn xs, List.ofFn_succ]

/-- **Induction over the letters of a string along a path of chosen pairs, carrying the composite reading**
(Lemma 15.75 (T2e), letter by letter, with the same pairs for the physical and the signed assembly): fix the cut `e`
at the start. A property `P pre ps kk c σ` of the letters `pre` and the pairs `ps` read, the projection `kk` and the
cut `c` reached and a reading `σ` of the calculus at `c` in that at `e`, kept by every letter step `x` from `c` to
`c₁` with its pair `pr` (a path through `x` from `c` to `c₁`) for every reading `τ` of the calculus at `c₁` in that at
`c` inverse to the transport through `x`, with `σ` replaced by `σ ∘ τ`, holds after the whole string, with all the
pairs of the given path, for some reading at the cut reached. -/
theorem t2Setting_path_induction (O : OuterOpening (shoreFamily M))
    (hone : OnePieceAll M xfer roots conj keep positive d lxfer hpc hper R O)
    (hsurj : OnePieceOnto M xfer roots conj keep positive d lxfer hpc hper R O)
    (hlaws : ∀ (x : Cs.X pieceSort) (k₁ kk c c₁ : Fin k → ℂ), TSe O [(x, k₁)] kk c c₁ →
      StrRelWProdLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      StrRelWCrossLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ ∧
      SingleTransportLaw M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁)
    (e : Fin k → ℂ)
    (P : List (Cs.X pieceSort × (Fin k → ℂ)) → List PA → (Fin k → ℂ) → (c : Fin k → ℂ) →
      CalcReading (CL e) (CL c) → Prop)
    (step : ∀ (pre : List (Cs.X pieceSort × (Fin k → ℂ))) (ps : List PA) (x : Cs.X pieceSort) (pr : PA)
      (k₁ kk c c₁ : Fin k → ℂ) (σ : CalcReading (CL e) (CL c)) (τ : CalcReading (CL c) (CL c₁)),
      TSe O [(x, k₁)] kk c c₁ → PathG O [x] c c₁ (fun _ => pr) →
      InvTransport M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      InvTransportW M xfer roots conj keep positive d lxfer hpc hper R [x] c c₁ τ.τ →
      (∀ (U U' : List (LiftObj M xfer roots conj keep positive d hpc))
        (g : Matrix (liftL M xfer roots conj keep positive d hpc k U') (liftL M xfer roots conj keep positive d hpc k U) ℂ),
        IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g →
        PassesPieces M xfer roots conj keep positive d lxfer hpc R g →
        τ.τ U U' (wordLeft M xfer roots conj keep positive d lxfer hpc R U' c₁ * g) =
          wordLeft M xfer roots conj keep positive d lxfer hpc R U' c * g) →
      P pre ps kk c σ → P (pre ++ [(x, k₁)]) (ps ++ [pr]) k₁ c₁ (σ.trans τ)) :
    ∀ (L pre : List (Cs.X pieceSort × (Fin k → ℂ))) (ps : List PA) (kk c f : Fin k → ℂ)
      (p : Fin (L.map Prod.fst).length → PA) (σ : CalcReading (CL e) (CL c)),
      TSe O L kk c f → PathG O (L.map Prod.fst) c f p → P pre ps kk c σ →
      ∃ ρ : CalcReading (CL e) (CL f),
        P (pre ++ L) (ps ++ pathPairs (L.map Prod.fst) p) (CutAlgebra.stringEnd kk (L.map fun p => (GG p.1, p.2))) f ρ
  | [], pre, ps, kk, c, f, p, σ, h, _, hP => by
    have hr := stringReach_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O [] h
    change c = f at hr
    subst hr
    change ∃ ρ, P (pre ++ []) (ps ++ []) kk c ρ
    rw [List.append_nil, List.append_nil]
    exact ⟨σ, hP⟩
  | (x, k₁) :: L, pre, ps, kk, c, f, p, σ, h, hp, hP => by
    have hp' : PathG O (x :: L.map Prod.fst) c f p := hp
    obtain ⟨c₁, h1, h2⟩ := t2Setting_cons_split M xfer roots conj keep positive d lxfer hpc hper R O x k₁ L h
    obtain ⟨hp1, hp2⟩ := chartClosePath_cons_split M xfer roots conj keep positive d lxfer hpc R O x (L.map Prod.fst)
      hp' (oneLetterCut_of_t2Setting M xfer roots conj keep positive d lxfer hpc hper R O x h1)
    obtain ⟨hprod, hcross, hsingle⟩ := hlaws x k₁ kk c c₁ h1
    obtain ⟨τ, hinv, hinvW, hlift⟩ := transportReading_of_step M xfer roots conj keep positive d lxfer hpc hper R O x h1
      hone hsurj hprod hcross hsingle
    obtain ⟨ρ, hρ⟩ := t2Setting_path_induction O hone hsurj hlaws e P step L (pre ++ [(x, k₁)])
      (ps ++ [p (0 : Fin (x :: L.map Prod.fst).length)]) k₁ c₁ f (fun t => p t.succ) (σ.trans τ) h2 hp2
      (step pre ps x _ k₁ kk c c₁ σ τ h1 hp1 hinv hinvW hlift hP)
    have e1 : pre ++ [(x, k₁)] ++ L = pre ++ (x, k₁) :: L := by simp
    have e2 : ps ++ [p (0 : Fin (x :: L.map Prod.fst).length)] ++ pathPairs (L.map Prod.fst) (fun t => p t.succ) =
        ps ++ pathPairs (((x, k₁) :: L).map Prod.fst) p := by
      rw [List.append_assoc]; rfl
    rw [e1, e2] at hρ
    exact ⟨ρ, hρ⟩

end SymPlGH.Paper.Section15Steps
