module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandHook
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeLifted
public import SymPlGH.Evaluation.Odd.Record.Row.RowIdentities
public import SymPlGH.Even.Direct.RouteCore.RouteCorePlaces

/-!
# The hook of the island cores of the walk at the lifts of the route

Lemma 14.37 (the core of an island owner read as one block by the probe evaluator on its enlarged ports), read in the
labelled frame of Lemma 14.24: in a probe the two extra physical rails have identity permutation, so the enlarged port
has the same lift change as its middle port.

The walk at the lifts reaches an island core at the label and the twist `1` and reads it by its hook. The hook of the
island cores (`routeIHL`) is the island hook of the probe evaluator at the lifts (`islandHPL`) on the core itself, at
the right lift of the frame: the probe evaluator reads every node of the core at a right lift, a label and a twist by
the propagation of Lemma 13.25, the first arm of a tensor product at the left lift of the output of the second arm, at
the label `top g · act t h` and the twist `t s`, `t` the twist of the second arm, so a core with twisted parts is read
with no untwisted hypothesis. The input selected word is the selected word of the walk, of one letter; the output
selected word is the output of the walk at the core.

* `routeIHL_rep`: **the hook represents the row at the lifts of a core** at the label and the twist `1`
  (Section 14): the probe rows at the lifts satisfy the laws of the probe evaluator (`liftedProbeLaws_lift`), so under
  the hypotheses of the probe evaluator at the lifts (`ProbeHypsL`) the island hook at the lifts represents the full row
  at the lifts of the core (`islandHPL_spec`), the read-off of the probe row at the input lines of the typed selected
  letter of the input.
* `CoreFactsL`, `routeHL_islL`: **the facts of an island core** are an expansion with one input letter, the form of an
  island core and the probe words of the core; at a core with these facts, a consistent labelling at the lift agreeing
  with the tuple and with the turns read from the oracle, line letters on its port words, and the output of the walk
  the output at the lifts of the core on the input of the walk, the hook represents the row at the lifts of the core:
  the hypothesis of the island cores of the leaf hypothesis of the evaluator at the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Hook

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {R₀ : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)
  (AL : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)

/-- **The hook of the island cores of the walk at the lifts** (Lemma 14.37 at the lifts; Lemma 14.24): the
island hook of the probe evaluator at the lifts (`islandHPL`) on the core at the right lift `ρ`, over the word program
`ws`, with the permutations `inProgram`, `outP` of the input and output words of the subterms, the selected words of the
lifted letters and the handles `LH`, `SH`, `PH` of the local maps, the word subdivisions and the leaves at the lifts,
at
the input selected word `σ` and the output selected word `sv` of the walk. -/
def routeIHL (closeL localL stripL : ℕ → Bool)
    (LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry)
    (SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry)
    (PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → AL.Sel → Fin M.blocks → Pt.Entry)
    (J : CExpr R₀.signature) (ys : List (Fin d)) (off : ℕ) (ρ : H) (σ sv : AL.Sel) (col : Fin M.blocks) : Tb.Entry :=
  islandHPL code act inProgram outP ws T.σ AL Pt Rd (T.selWord readers hreaders) closeL localL stripL LH SH PH J ys off ρ σ
    sv col

variable {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K}

/-- **The hook of the island cores represents the row at the lifts of a core** (Lemma 14.37 at the
lifts; Lemma 14.24), at
the label and the twist `1`, with no untwisted hypothesis: at an island core with the probe words
of its word subdivisions, a consistent labelling at the right lift agreeing with the tuple and with the turns read
from the oracle at its word coordinates, the input selected word of one letter of a line letter at its left lift, and
the output selected word the output at the lifts of the core on that letter, of line letters at its left lift, the hook
represents the full row at the lifts of the core. The probe rows at the lifts satisfy the laws of the probe evaluator
(`liftedProbeLaws_lift`), so this is `islandHPL_spec` under the hypotheses `ProbeHypsL` of the probe evaluator at the
lifts, when `inProgram` and `outP` read the permutations of the input and output words of the expansions and the leaves
other than occurrences have the top label `1` at their consistent labellings. -/
theorem routeIHL_rep (W : WordLines M) (ML : MultLines M hsize) (hA : TwistLaws RT A act)
    (hT : TwistsLetters A T laws) (hS : T.ActsOnSorts readers hreaders act)
    (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {X : CompressedExpansion R₀.signature} {hr : ∀ a, RT.readerCount a ≤ d} (hrL : ∀ a, readers a ≤ d)
    {wp : CExpr R₀.signature → List ℕ} {Asel : SelAlg RT} {O : ℕ → Asel.Sel} {Q : CExpr R₀.signature → Asel.Sel → Prop}
    {closeL localL stripL leafL : ℕ → Bool} {K : ℕ}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → AL.Sel → Fin M.blocks → Pt.Entry}
    (HP : ProbeHypsL code hr hrL outP ws wp Asel T.σ AL Pt (isLocalC closeL localL) (isStripC stripL)
      (isLeafC leafL) LH SH PH X O Q K
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hK : 1 ≤ K) (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (z : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pt.n),
      InLines Tb.rep (M.readRow hsize [z] rfl c' (Pt.rep r))) :
    ∀ (J : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws J = some (E, ps) →
      ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2) (ys : List (Fin d)) (off : ℕ),
      IslandCoreC closeL localL stripL leafL J → ProbeWords ws (isLocalC closeL localL) (isStripC stripL) J →
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ →
      Agrees code hrL E.2.2 ℓ ps ys → OracleFits wp Asel O Q J off →
      Agrees code hrL E.2.2 ℓ (wordCoords ws X wp J) (oracleTurns hr Asel O J off) →
      ∀ (σ : AL.Sel) (x : Σ a : Fin R₀.letters, Fin (readers a)), AL.den σ = [x] →
      M.isLine (T.lo (leftLift T.σ E.1 ρ) x.1) →
      ∀ (eu : [x].map Sigma.fst = E.1) (sv : AL.Sel) (tv : TSel readers), AL.den sv = tv →
      ∀ (ev : tv.map Sigma.fst = E.2.1),
      (∀ x' ∈ T.selWord readers hreaders tv (leftLift T.σ E.2.1 ρ), M.isLine x'.1) →
      tv = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (T.moveSel readers hreaders 1 (leftLift T.σ E.1 ρ) [x]) →
      ∀ (col : Fin M.blocks),
        Tb.Represents (routeIHL Tb T readers hreaders act code inProgram outP ws AL Pt Rd closeL localL stripL LH SH PH J ys
            off ρ σ sv col)
          (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 [x] tv eu ev col) := by
  intro J E ps hE ρ ℓ ys off hJ hpw hc hy hfit hw σ x hσ hx eu sv tv hsv ev hl hgh col
  exact islandHPL_spec (LiftedLetters.liftedProbeLaws_lift T readers hreaders mat couponOutL ML W hA hT hS
      couponLetters) HP hinP houtP htop hK Rd hdisj hreadT J hJ hpw hE ρ ℓ ys off hc hy hfit hw σ x hσ
    ⟨T.lo (leftLift T.σ E.1 ρ) x.1, finCongr (hreaders _ x.1).symm x.2⟩ rfl hx eu sv tv hsv ev hl hgh col

end Hook

/-! ## The facts of an island core and the island branch of the leaves -/

section Facts

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The facts of an island core** (Lemmas 14.22 and 14.37): an island core expands with one input letter, it has the
form of an island core with independent leg addresses (the closure, then the enlarged root, Lemma 14.37, the identity
after a decoder and the cap closing its leg at two ports), and its word subdivisions have their outer words around
their source words and its enlarged leaves leg words of one length at those two ports (`ProbeWords`). These are facts
of the core itself, at every lift: no condition on the twists of its parts. -/
def CoreFactsL (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isIslandC : CExpr R₀.signature → Bool)
    (closeL localL stripL leafL : ℕ → Bool) (c : CExpr R₀.signature) : Prop :=
  isIslandC c = true →
    (∀ {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      E.1.length = 1) ∧
    IslandCoreCK closeL localL stripL leafL c ∧ ProbeWords ws (isLocalC closeL localL) (isStripC stripL) c

end Facts

section Island

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  {R₀ : RecordDatum L} {H : Type} [Group H] {d : ℕ}
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (act : H → RT.Perms → RT.Perms)
  (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)
  (AL : LiftSelAlg R₀.letters readers RT.Perms H (T.moveSel readers hreaders))
  (Pt : ProbeTables M hsize Λ val) (Rd : ReadTables Pt Tb)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K}

/-- **The hook represents the row at the lifts of an island core with the facts of an island core** (Lemma 14.37 at the
lifts; the hypothesis of the island cores of the leaf hypothesis of the evaluator at the lifts), at the label and the
twist `1`: at a core with the facts of an island core (`CoreFactsL`), a consistent labelling at the lift agreeing with
the tuple and with the turns read from the oracle at its word coordinates, line letters on its port words at every
lift, and the output of the walk the output at the lifts of the core on the input of the walk. The input of the core is
one letter (`routeIHL_rep`); no condition on the twists of the parts of the core. -/
theorem routeHL_islL (W : WordLines M) (ML : MultLines M hsize) (hA : TwistLaws RT A act)
    (hT : TwistsLetters A T laws) (hS : T.ActsOnSorts readers hreaders act)
    (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel readers → TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = R₀.signature.input k →
      (couponOutL ρ k g tu).letters = R₀.signature.output k)
    {X : CompressedExpansion R₀.signature} {hr : ∀ a, RT.readerCount a ≤ d} (hrL : ∀ a, readers a ≤ d)
    {wp : CExpr R₀.signature → List ℕ} {Asel : SelAlg RT} {O : ℕ → Asel.Sel} {Q : CExpr R₀.signature → Asel.Sel → Prop}
    {closeL localL stripL leafL : ℕ → Bool} {K : ℕ}
    {LH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → Pt.LEntry}
    {SH : CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → CExpr R₀.signature → List (Fin d) → ℕ →
      H → RT.Perms → H → AL.Sel → Fin M.blocks → (Fin M.blocks → Pt.Entry) → Pt.Entry}
    {PH : CExpr R₀.signature → List (Fin d) → ℕ → H → RT.Perms → H → AL.Sel → Fin M.blocks → Pt.Entry}
    (HP : ProbeHypsL code hr hrL outP ws wp Asel T.σ AL Pt (isLocalC closeL localL) (isStripC stripL)
      (isLeafC leafL) LH SH PH X O Q K
      (fun ρ {_u _v} e ℓ => RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ)
      (T.outSelL readers hreaders couponOutL) (fun w l => T.word w l) (fun tw l => T.selWord readers hreaders tw l)
      (fun ρ {u v} e ℓ h s tv ev c => ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)
        (T.selWord readers hreaders tv (leftLift T.σ v ρ)) (T.letters_selWord readers hreaders tv _ ev) c)
      (fun ρ {u _v} e ℓ h s => ML.lmatM (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ * s) ρ e ℓ h s)))
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    (htop : ∀ c : CExpr R₀.signature, IsLeafC c → (∀ k, c ≠ .occ k) → ∀ {E : Σ u v, OExpr R₀.signature u v}
      {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → ∀ (ρ : H) (ℓ : Expr.Labels RT.Perms readers E.2.2),
        RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ → Expr.top E.2.2 ℓ = 1)
    (hK : 1 ≤ K) (hdisj : ∀ l, stripL l = true → closeL l = false ∧ localL l = false)
    (hreadT : ∀ (z : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (c' : Fin M.blocks) (r : Fin Pt.n),
      InLines Tb.rep (M.readRow hsize [z] rfl c' (Pt.rep r)))
    (isIslandC : CExpr R₀.signature → Bool) {c : CExpr R₀.signature} (hi : isIslandC c = true)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps)) (ρ : H)
    (ℓ : Expr.Labels RT.Perms readers E.2.2) (y : List (Fin d)) (off : ℕ)
    (hcf : CoreFactsL X ws isIslandC closeL localL stripL leafL c)
    (hc : RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 ℓ)
    (hy : Agrees code hrL E.2.2 ℓ ps y) (hfit : OracleFits wp Asel O Q c off)
    (hw : Agrees code hrL E.2.2 ℓ (wordCoords ws X wp c) (oracleTurns hr Asel O c off))
    (hlu : ∀ (l : H), ∀ a ∈ E.1, M.isLine (T.lo l a)) (hlv : ∀ (l : H), ∀ a ∈ E.2.1, M.isLine (T.lo l a))
    (τ sv : AL.Sel) (hsv : AL.den sv = T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (AL.den τ))
    (em : (AL.den τ).map Sigma.fst = E.1)
    (ev : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ (AL.den τ)).map Sigma.fst = E.2.1) (col : Fin M.blocks) :
    Tb.Represents (routeIHL Tb T readers hreaders act code inProgram outP ws AL Pt Rd closeL localL stripL LH SH PH c y off ρ
        τ sv col)
      (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 (AL.den τ) _ em ev col) := by
  obtain ⟨hlen, hcore, hpw⟩ := hcf hi
  have hl1 : (AL.den τ).length = 1 := by
    rw [← hlen hE, ← em, List.length_map]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl1
  have key : ∀ (tu : TSel readers), AL.den τ = tu → ∀ (eu : tu.map Sigma.fst = E.1)
      (ev' : (T.outSelL readers hreaders couponOutL ρ E.2.2 ℓ tu).map Sigma.fst = E.2.1),
      Tb.Represents (routeIHL Tb T readers hreaders act code inProgram outP ws AL Pt Rd closeL localL stripL LH SH PH c y off
          ρ τ sv col)
        (W.fullRowOfL T readers hreaders mat A hsize ρ E.2.2 ℓ 1 1 tu _ eu ev' col) := by
    intro tu htu eu ev'
    rw [hx] at htu
    subst htu
    have hx1 : x.1 ∈ E.1 := by
      rw [← eu]
      exact List.mem_map_of_mem List.mem_cons_self
    exact routeIHL_rep Tb T readers hreaders act code inProgram outP ws AL Pt Rd W ML hA hT hS couponOutL couponLetters hrL
      HP hinP houtP htop hK hdisj hreadT c hE ρ ℓ y off (EvenProg.islandCoreC_of_islandCoreCK hcore) hpw hc hy hfit
      hw τ x hx (hlu _ x.1 hx1) eu sv _
      (by rw [hsv, hx]) ev' (T.isLine_of_mem_selWord readers hreaders _ (fun a ha l => hlv l a (ev' ▸ ha)) _)
      (by rw [LiftedLetters.moveSel_one]) col
  exact key _ rfl em ev

end Island

end SymPlGH.Record.Direct
